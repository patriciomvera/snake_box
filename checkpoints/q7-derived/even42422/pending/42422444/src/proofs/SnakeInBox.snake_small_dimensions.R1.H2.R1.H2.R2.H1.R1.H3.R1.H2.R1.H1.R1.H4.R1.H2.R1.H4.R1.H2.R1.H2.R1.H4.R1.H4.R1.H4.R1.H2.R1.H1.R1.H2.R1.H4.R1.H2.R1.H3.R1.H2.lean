import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s27235 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9297996769550045495326) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702322573477) (lf 945840589646282760) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785989) (lf 115454224154646) (lf 121510330785989) (lf 121510330785989)) (lf 140204578660539)) (node (node (lf 47282624069655) (lf 8657928200) (lf 47282624069655) (lf 47282624069655)) (node (lf 105015911276715) (lf 765688905285681164) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139083) (lf 9224281848650087874586) (lf 138003542139083) (lf 138003542139083)) (lf 3522875)) (node (node (lf 270365) (lf 115459526115350) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 1125981278890524686) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 1126015363751493670) (lf 1826977) (lf 1826977)) (lf 6641530507245635469328)) (node (node (lf 97318390243469) (lf 945853789087875122) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 7231817312605183361044) (lf 990906280989769924) (lf 990906280989769924)) (lf 16174948529) (lf 7379409283991684235292))) (node (node (node (lf 41784394874893) (lf 9372080983420424912926) (lf 41784394874893) (lf 41784394874893)) (node (lf 34638307680295) (lf 111055640772616) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834291348) (lf 1098986069003108374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139105067245789)) (node (node (lf 32437673631771) (lf 909804099200434188) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 7748371178268217606156) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 7231889378995314442276) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359063)) (node (node (lf 125355869667493) (lf 945840592800858138) (lf 125355869667493) (lf 125355869667493)) (node (lf 14430101705) (lf 801730896981164046) (lf 14430101705) (lf 14430101705)) (node (lf 16443547813) (lf 909820590465564714) (lf 16443547813) (lf 16443547813)) (lf 7527046280379342618640)) (node (node (lf 3288719401) (lf 115459526328402) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 882786895388786708) (lf 5436465229) (lf 5436465229)) (lf 65978550091828) (lf 6862972507520915324956))) (node (node (node (lf 26939175854089) (lf 9297978767246163886132) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 909834881834975240) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 738675008532152346) (lf 5973385241) (lf 5973385241)) (lf 1056889)) (node (node (lf 15944730714125) (lf 107762944606222) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 765688909715030028) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 9002920925262728740900) (lf 16980353237) (lf 16980353237)) (lf 3408241)) (node (node (lf 12416524453) (lf 90170758889508) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 882798990016725006) (lf 14564270277) (lf 14564270277)) (node (lf 136355549610152) (lf 9002920932959310135346) (lf 136355549610152) (lf 136355549610152)) (lf 9298140877041540218896)) (node (node (lf 1466419) (lf 909804095508938760) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 801722104780570644) (lf 1728595) (lf 1728595)) (lf 16712098007) (lf 8043681221830785957916))) (node (node (node (lf 46181367611413) (lf 10805583886) (lf 46181367611413) (lf 46181367611413)) (node (lf 34638576115739) (lf 765688905285615628) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 9002776804577094483994) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 8117414157133615939732) (lf 909815645347594260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 9002920912068589207564) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 909824986230177830) (lf 14967070935) (lf 14967070935)) (lf 3359103)) (node (node (lf 26941055131661) (lf 801734202965245994) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 111057922768910) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161519) (lf 1126007667170312260) (lf 16175161519) (lf 16175161519)) (lf 7895981166252251250712)) (node (node (lf 33538661834773) (lf 801722100888010760) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369429) (lf 1125981278891245588) (lf 48933972369429) (lf 48933972369429)) (lf 16712114361) (lf 6862972508620426952734)))) (node (node (node (node (lf 21991843299337) (lf 8043699237328807100446) (lf 21991843299337) (lf 21991843299337)) (node (lf 134702591025301) (lf 90162503909384) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 801734195516096534) (lf 117112149942421) (lf 117112149942421)) (lf 9372081034554964132026)) (node (node (lf 31337759301653) (lf 88520081457164) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610987) (lf 76973061881868) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245066907) (lf 1098962979259252762) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 1319069) (lf 738678859909857306) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 111055640641550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 7231925411090868355114) (lf 1777873) (lf 1777873)) (lf 8043483056850111528976)) (node (node (lf 792728653582860428) (lf 909834887673495620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 9002704743684521541652) (lf 990906280989720716) (lf 990906280989720716)) (lf 16443662515) (lf 7895918118056491204636))) (node (node (node (lf 112160656195725) (lf 8043618178033072422952) (lf 112160656195725) (lf 112160656195725)) (node (lf 11437260579666835849238) (lf 137447141064712) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12617996333166656897046) (lf 1098989367538040854) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1153060609204125884)) (node (node (lf 31887850700827) (lf 1157540562351046668) (lf 31887850700827) (lf 31887850700827)) (node (lf 8389107765) (lf 765688905285812236) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 9002776810074652622884) (lf 8389369947) (lf 8389369947)) (lf 3391835)) (node (node (lf 3154452519) (lf 1098966830100152346) (lf 3154452519) (lf 3154452519)) (node (lf 14362984648) (lf 90167201529870) (lf 14362984648) (lf 14362984648)) (node (lf 16175112393) (lf 9002956957358282653738) (lf 16175112393) (lf 16175112393)) (lf 9297933711458680799248)) (node (node (lf 3288670225) (lf 1126015363751493665) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 1098959680723795988) (lf 5436448841) (lf 5436448841)) (lf 139104933028053) (lf 6862999529118679597084))) (node (node (node (lf 82209907429036952849072140) (lf 8043618185729653817398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 1126007667169984520) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 801725399423041562) (lf 14564384969) (lf 14564384969)) (lf 2105593)) (node (node (lf 51129237069837) (lf 134151224066062) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 7453286323483111211020) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 9224317882944665042980) (lf 16980353181) (lf 16980353181)) (lf 3375481)) (node (node (lf 31888924573739) (lf 107760797122598) (lf 31888924573739) (lf 31888924573739)) (node (lf 6040436811) (lf 1098971775351734286) (lf 6040436811) (lf 6040436811)) (node (lf 16846250187) (lf 9224317890641246437426) (lf 16846250187) (lf 16846250187)) (lf 5829873772398985314328)) (node (node (lf 3892756531) (lf 93461307047944) (lf 3892756531) (lf 3892756531)) (node (lf 6040485971) (lf 7748515297854340235284) (lf 6040485971) (lf 6040485971)) (lf 17114751191) (lf 8043744272225569259548))) (node (node (node (lf 117110136348821) (lf 10804641800) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 76973061816332) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 7748434236359582302234) (lf 52232909905947) (lf 52232909905947)) (lf 3490077)) (node (node (lf 17044242358287) (lf 1098966829697499156) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 9224317869750525509644) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 1125997771565187110) (lf 14967038159) (lf 14967038159)) (lf 3506559)) (node (node (lf 59927477723179) (lf 882798994110578730) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388872717) (lf 1098993765584617486) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114685647) (lf 9224317903835385970762) (lf 17114685647) (lf 17114685647)) (lf 9297969744653746339864)) (node (node (lf 64324987412501) (lf 81371108376584) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 909811792090447894) (lf 46734814781461) (lf 46734814781461)) (lf 69827377979483) (lf 8043591150937750011934)))) (node (node (node (node (lf 1155085) (lf 8043744273325080887326) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 909817289648668680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 93465736462358) (lf 134704738771093) (lf 134704738771093)) (lf 68727732084845)) (node (node (lf 84628054252200188107210760) (lf 76968364351500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 7453178237092054122508) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 801730896981180452) (lf 138003407855819) (lf 138003407855819)) (lf 3408201)) (node (node (lf 29140078370853) (lf 765700457674129434) (lf 29140078370853) (lf 29140078370853)) (node (lf 5100863557) (lf 738675003700232206) (lf 5100863557) (lf 5100863557)) (node (lf 1925349) (lf 9002812842170206535722) (lf 1925349) (lf 1925349)) (lf 7526983229984559317008)) (node (node (lf 1433647) (lf 1098986069875916868) (lf 1433647) (lf 1433647)) (node (lf 1504253957957607438) (lf 7231862348601457147924) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 16846315731) (lf 9297870667660967264284))) (node (node (node (lf 25840603766799) (lf 8043618180232095678508) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 93465736462344) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 1126015363751493654) (lf 1777879) (lf 1777879)) (lf 14093889002893577273406)) (node (node (lf 120409073885339) (lf 1125988426924900364) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 945832893064986636) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 7748434241857140441124) (lf 6241820701) (lf 6241820701)) (lf 3440993)) (node (node (lf 1384489) (lf 765702099425329185) (lf 1384489) (lf 1384489)) (node (lf 1477229061658452036) (lf 97859890626574) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16712081609) (lf 9224471008630530801706) (lf 16712081609) (lf 16712081609)) (lf 9297996761853464100880)) (node (node (lf 11879702673) (lf 137449758998636) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7453250299084138692628) (lf 14027448521) (lf 14027448521)) (lf 139104664461525) (lf 7600896313666168111132))) (node (node (node (lf 96767761850508) (lf 8043735281518988918842) (lf 96767761850508) (lf 96767761850508)) (node (lf 16711622837) (lf 1126010965704917000) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 84669643407386) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 86322065875085) (lf 88520618459156) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341855) (lf 9224173754562449391628) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 801734195516096550) (lf 8523604059) (lf 8523604059)) (lf 3473785)) (node (node (lf 102816082665643) (lf 115454224154657) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593524939) (lf 97863783038990) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 7748542345840383574084) (lf 68727060930605) (lf 68727060930605)) (lf 8043483061248158040088)) (node (node (lf 1089973376620331187) (lf 115454223958024) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970954121427) (lf 7748542319452104507412) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139654621708470) (lf 9371927859933582409756))) (node (node (node (lf 116560313417877) (lf 90170758299656) (lf 116560313417877) (lf 116560313417877)) (node (lf 94905178124558541550665770) (lf 666609713215078412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 7453367395972985421850) (lf 50033349713947) (lf 50033349713947)) (lf 3506473)) (node (node (lf 52228882915343) (lf 90168610816022) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 738671705165299726) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 1098986069003108390) (lf 778329) (lf 778329)) (lf 7526956208386795044880)) (node (node (lf 59927477723173) (lf 945849391041364010) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 1126034055449444366) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654084772046) (lf 1098993765584830546) (lf 139654084772046) (lf 139654084772046)) (lf 9298077831044803428376)) (node (node (lf 93091568025198314593222676) (lf 107756703105032) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 1125984577425457174) (lf 64327672045637) (lf 64327672045637)) (lf 69277555056730) (lf 7379535385880762466334)))) (node (node (node (node (lf 42334217805837) (lf 9371927861033094037534) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 1125990074983677960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 97863783038998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727732019261)) (node (node (lf 118757994471572) (lf 882794047046451212) (lf 118757994471572) (lf 118757994471572)) (node (lf 9224227824150620029082) (lf 738667307253137420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 90167201546276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359055)) (node (node (lf 3490021413) (lf 882790198017556506) (lf 3490021413) (lf 3490021413)) (node (lf 125908377247941) (lf 84669643309070) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007269) (lf 882798992701292586) (lf 2007269) (lf 2007269)) (lf 6420241635954756255760)) (node (node (lf 11879702699) (lf 1098989370558283850) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 9002749779680795328532) (lf 14966972619) (lf 14966972619)) (lf 68727597867093) (lf 6862963500321660567580))) (node (node (node (lf 25290780835855) (lf 8043618181331607306286) (lf 25290780835855) (lf 25290780835855)) (node (lf 3825639465) (lf 909824986230177800) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 738675003834531866) (lf 5973401685) (lf 5973401685)) (lf 2089183)) (node (node (lf 981886983952629915) (lf 90170758299662) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 6567806579146423091212) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 9002893903664964468772) (lf 14832853197) (lf 14832853197)) (lf 3539297)) (node (node (lf 26940786647049) (lf 909817295487451172) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646789) (lf 7248068622) (lf 1646789) (lf 1646789)) (node (lf 136355549839560) (lf 9002893911361545863218) (lf 136355549839560) (lf 136355549839560)) (lf 8043699229632225706000)) (node (node (lf 16174686381) (lf 738667307118723080) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9224137730163476873236) (lf 14027432081) (lf 14027432081)) (lf 9298276040563618513076) (lf 8855274910680699322396))) (node (node (node (lf 29139004497941) (lf 9298140900131284402234) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487963) (lf 134148204101640) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 7231889373497756303386) (lf 1794139) (lf 1794139)) (lf 3490065)) (node (node (lf 121506572230797) (lf 1157518572655034388) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 9002893890470824935436) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 93465736462374) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 128655344107691) (lf 134148203528225) (lf 128655344107691) (lf 128655344107691)) (node (lf 1679437) (lf 945863679390810126) (lf 1679437) (lf 1679437)) (node (lf 61579966644268) (lf 945863681135755332) (lf 61579966644268) (lf 61579966644268)) (lf 8043492068447412797464)) (node (node (lf 1482805) (lf 81365337014280) (lf 1482805) (lf 1482805)) (node (lf 133055538446547) (lf 945837292856688660) (lf 133055538446547) (lf 133055538446547)) (lf 2039929) (lf 9371702681051725103134))) (node (node (node (lf 47832447000599) (lf 107762944606216) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393267) (lf 7748299120674179547148) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 9224254827052323602458) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359031)) (node (node (lf 999903581619609754) (lf 97867339808790) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 909808493555515406) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1098989367538040870) (lf 1827037) (lf 1827037)) (lf 9297843639466133225488)) (node (node (lf 97318390292621) (lf 1125993376136511530) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1098959680723664916) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 6346391615862070296604)) (node (node (lf 103915996995749) (lf 137447140933640) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400518164) (lf 945846087204503574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204713140459) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 40133852274697) (lf 9371783745845017919518) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702322573461) (lf 84669643309064) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206611) (lf 7248068630) (lf 134705007206611) (lf 134705007206611)) (lf 9372081034555501134042)) (node (node (lf 47282624118807) (lf 137449758998536) (lf 47282624118807) (lf 47282624118807)) (node (lf 105015911276699) (lf 882782497342144524) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 945840591391571994) (lf 121510733373595) (lf 121510733373595)) (lf 3375425)) (node (node (lf 270361) (lf 10805411862) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 90162369576974) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 134148204101670) (lf 1810649) (lf 1810649)) (lf 6862891436130552741904)) (node (node (lf 103915460010125) (lf 97863783039009) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 7453178241490100633620) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007283) (lf 7526983236581629083676))) (node (node (node (lf 112711552868493) (lf 9297942731852075089960) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680279) (lf 115454224154632) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 1126007667169984534) (lf 1761367) (lf 1761367)) (lf 1153060609606975676)) (node (node (lf 50029859676187) (lf 945832893064945676) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 738667311950757900) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 7453250307880231714852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424599)) (node (node (lf 125356406538405) (lf 1157540563290570778) (lf 125356406538405) (lf 125356406538405)) (node (lf 1695945) (lf 882795691481792526) (lf 1695945) (lf 1695945)) (node (lf 15369543845) (lf 9002920928561263624234) (lf 15369543845) (lf 15369543845)) (lf 7600833256674315042832)) (node (node (lf 3288719377) (lf 1098993765584617505) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 909808493555662868) (lf 5436465225) (lf 5436465225)) (lf 68177573347380) (lf 7527055294175667142684))) (node (node (node (lf 44531361898505) (lf 7822257255745224917044) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 945863679390810120) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 9002749782979330211866) (lf 5973286937) (lf 5973286937)) (lf 1056881)) (node (node (lf 33537051025429) (lf 111061479538702) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 9002776796880513089548) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 9224281854147646013476) (lf 14832803997) (lf 14832803997)) (lf 3457393)) (node (node (lf 101166882300068) (lf 93461307244577) (lf 101166882300068) (lf 101166882300068)) (node (lf 1663051) (lf 909820588183601166) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 9224281861844227407922) (lf 2056427) (lf 2056427)) (lf 9371927853336512643088)) (node (node (lf 32439284441139) (lf 945832893064773640) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 9002812830075578630164) (lf 50033618231379) (lf 50033618231379)) (lf 17114800343) (lf 8043699236229295472668))) (node (node (node (lf 46182978224149) (lf 93469293944874) (lf 46182978224149) (lf 46182978224149)) (node (lf 67624193450035) (lf 882782497342078988) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 9224137733462011756570) (lf 67626206978075) (lf 67626206978075)) (lf 3522841)) (node (node (lf 8117414157133615939724) (lf 945837291111456788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 9224281840953506480140) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 945853783786012710) (lf 14967070927) (lf 14967070927)) (lf 3383707)) (node (node (lf 33538124898341) (lf 801734200817762346) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625469003) (lf 1098989367538040846) (lf 59929625469003) (lf 59929625469003)) (node (lf 17114734799) (lf 9224471022924181962820) (lf 17114734799) (lf 17114734799)) (lf 8043555118842196099096)) (node (node (lf 64325524299827) (lf 882786895388639240) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995625029) (lf 9224470996535902896148) (lf 51132995625029) (lf 51132995625029)) (lf 2040025) (lf 8043564129339985739806)))) (node (node (node (node (lf 39584029343753) (lf 8043708244528061857822) (lf 39584029343753) (lf 39584029343753)) (node (lf 103915996881045) (lf 765702099425329160) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319253) (lf 882798990016725014) (lf 134704470319253) (lf 134704470319253)) (lf 9298289549712696230074)) (node (node (lf 31337759285257) (lf 725164211797442572) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610971) (lf 1125976880844029964) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356811) (lf 1125984577426128922) (lf 138003676356811) (lf 138003676356811)) (lf 3506497)) (node (node (lf 1319065) (lf 84664945745946) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 115454224023566) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 7453286339975785627690) (lf 1777825) (lf 1777825)) (lf 9297861653864642740240)) (node (node (lf 846773498580123788) (lf 945863684692525124) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 738671705299648532) (lf 1695823) (lf 1695823)) (lf 2056435) (lf 8043492070646436053020))) (node (node (node (lf 112161729937549) (lf 9298077839840896450600) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639155) (lf 882798990016725000) (lf 12416639155) (lf 12416639155)) (node (lf 1540282755513507862) (lf 1126010965704917014) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 2089087)) (node (node (lf 49480036745243) (lf 76973061971980) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094009373) (lf 801717702841647116) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 9224137738959569895460) (lf 6241869853) (lf 6241869853)) (lf 3539291)) (node (node (lf 3691323431) (lf 1125984577425514522) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 1098968476816801806) (lf 1646665) (lf 1646665)) (node (lf 16175112361) (lf 9224317886243199926314) (lf 16175112361) (lf 16175112361)) (lf 7527055287578597376016)) (node (node (lf 7583703057) (lf 1126015366369067090) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1125981278890672148) (lf 5436416017) (lf 5436416017)) (lf 139104933028021) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072136) (lf 8043681238323460374586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 945866977925742600) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 882790193923670042) (lf 16711885015) (lf 16711885015)) (lf 2105585)) (node (node (lf 85837127663781805736280084) (lf 137449758998542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 7748434228663000907788) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1098968476817391652) (lf 1826911) (lf 1826911)) (lf 3408249)) (node (node (lf 3087368235) (lf 111055640772641) (lf 3087368235) (lf 3087368235)) (node (lf 120410416455883) (lf 882803388063301646) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 1098976173398786098) (lf 16846250155) (lf 16846250155)) (lf 6862891440528599253016)) (node (node (lf 102816619602099) (lf 97859890429960) (lf 102816619602099) (lf 102816619602099)) (node (lf 6040502355) (lf 882786898073387028) (lf 6040502355) (lf 6040502355)) (lf 17114751159) (lf 8855419025868775440412))) (node (node (node (lf 98966516727957) (lf 88520618311688) (lf 98966516727957) (lf 98966516727957)) (node (lf 67623924949035) (lf 1098955282677088268) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909840411) (lf 801725403315453978) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 34636696870935) (lf 1125988427461771284) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 1098955282677858316) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 909834881834975270) (lf 14967038111) (lf 14967038111)) (lf 3539327)) (node (node (lf 59926403964941) (lf 909820594022334506) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625468997) (lf 1126015363751493646) (lf 59929625468997) (lf 59929625468997)) (node (lf 17114685615) (lf 1098989367538319434) (lf 17114685615) (lf 17114685615)) (lf 7527109335172172431384)) (node (node (lf 64325524299813) (lf 1098959680723648520) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158293) (lf 945840589646282774) (lf 64327135158293) (lf 64327135158293)) (lf 69827377979451) (lf 6863008537417445982238)))) (node (node (node (node (lf 24740957921293) (lf 8855419026968287068190) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759956) (lf 945846087204503560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1125993373518610454) (lf 134705007206597) (lf 134705007206597)) (lf 68727732084829)) (node (node (lf 84628054252200188107194376) (lf 76974471299084) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 7748326142271943819276) (lf 138001260044443) (lf 138001260044443)) (node (lf 120410684874907) (lf 882795691481808932) (lf 120410684874907) (lf 120410684874907)) (lf 3424585)) (node (node (lf 28590255439909) (lf 801729254693158938) (lf 28590255439909) (lf 28590255439909)) (node (lf 5637734469) (lf 882790193923571726) (lf 5637734469) (lf 5637734469)) (node (lf 1990885) (lf 9224173771055123808298) (lf 1990885) (lf 1990885)) (lf 7822131135164449013776)) (node (node (lf 26941189316623) (lf 1126007669787672644) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 7453223277486374420500) (lf 14027448523) (lf 14027448523)) (lf 16846315699) (lf 9371657643955939688476))) (node (node (node (lf 43432789811215) (lf 8043699245025388494892) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 1098971775351734280) (lf 3825655861) (lf 3825655861)) (node (lf 14967038163) (lf 134148204101654) (lf 14967038163) (lf 14967038163)) (lf 1720445434923302974)) (node (node (lf 120409073901723) (lf 88520618311694) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 76973062012940) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 7453367401470543560740) (lf 6241755165) (lf 6241755165)) (lf 3473761)) (node (node (lf 26940786663461) (lf 765702107411333156) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477229061658451976) (lf 107756703236110) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16712081577) (lf 7453367409167124955186) (lf 16712081577) (lf 16712081577)) (lf 9371783738148436525072)) (node (node (lf 16174686383) (lf 1126034055449444385) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 7748398204264028389396) (lf 14027448465) (lf 14027448465)) (lf 139104664461493) (lf 7822257242551085383708))) (node (node (node (lf 936845490254913676) (lf 8043744288718243676218) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416524441) (lf 115455969345544) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1098962979258679322) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 103914386186389) (lf 141297176592404) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 7453367388276404027404) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 882798990016725030) (lf 6376087583) (lf 6376087583)) (lf 3506553)) (node (node (lf 129205167038635) (lf 115459526115366) (lf 129205167038635) (lf 129205167038635)) (node (lf 128656686547147) (lf 1098976173398310926) (lf 128656686547147) (lf 128656686547147)) (node (lf 68726792233005) (lf 909834884116725828) (lf 68726792233005) (lf 68726792233005)) (lf 6198817661073102192664)) (node (node (lf 133053122248883) (lf 7247872008) (lf 133053122248883) (lf 133053122248883)) (node (lf 119861130461395) (lf 909808495837659156) (lf 119861130461395) (lf 119861130461395)) (lf 136355683942582) (lf 6862945487022662680606))) (node (node (node (lf 954862087519273109) (lf 10804838408) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 94905178124558541550665754) (lf 6272559594774731063308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 7748515301152875118618) (lf 67626072694811) (lf 67626072694811)) (lf 3457327)) (node (node (lf 52231030431771) (lf 10804838422) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 765693303332175886) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1126007667169984550) (lf 778321) (lf 778321)) (lf 7600743184681767469072)) (node (node (lf 59926403915789) (lf 93469293772842) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 765693303332192276) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957100495022) (lf 1126015363751706706) (lf 131957100495022) (lf 131957100495022)) (lf 7896134288639582126104)) (node (node (lf 101716973740197) (lf 111055640641544) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 90162503909398) (lf 51132995510293) (lf 51132995510293)) (lf 69277555056698) (lf 7527109338470707314718)))) (node (node (node (node (lf 24191134990349) (lf 9298239963929923944478) (lf 24191134990349) (lf 24191134990349)) (node (lf 1499191) (lf 93461307244552) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 909834881834975254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329366077)) (node (node (lf 118759605141657) (lf 1157532865769537548) (lf 118759605141657) (lf 118759605141657)) (node (lf 9224227824150619963546) (lf 6272631652368769122316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 1098968476816818212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391829)) (node (node (lf 99517413531813) (lf 909815645750247450) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 1098962979258581006) (lf 125358017413317) (lf 125358017413317)) (node (lf 1876165) (lf 9002893906963499352106) (lf 1876165) (lf 1876165)) (lf 6641602564839673528336)) (node (node (lf 12819226795) (lf 1126010965704917025) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 9224110708565712601108) (lf 1695947) (lf 1695947)) (lf 68727597867061) (lf 7527046286976412385308))) (node (node (node (lf 42884040622095) (lf 9297996778346138517550) (lf 42884040622095) (lf 42884040622095)) (node (lf 3825639449) (lf 945853783786012680) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 7231862351899992031258) (lf 5973401673) (lf 5973401673)) (lf 2089151)) (node (node (lf 119859250954395) (lf 10804838414) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091061) (lf 7231889365801174908940) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 9224254832549881741348) (lf 16980353243) (lf 16980353243)) (lf 3359079)) (node (node (lf 10920724719606218145800) (lf 945846087204503585) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1712329) (lf 134148203528206) (lf 1712329) (lf 1712329)) (node (lf 136355549839528) (lf 9224254840246463135794) (lf 136355549839528) (lf 136355549839528)) (lf 9298077826646756917264)) (node (node (lf 11879653521) (lf 76968364179464) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 7231925398996240449556) (lf 14027399313) (lf 14027399313)) (lf 9150688575524852891828) (lf 9150422815860589019164))) (node (node (node (lf 46731190542357) (lf 9371927876426256826426) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 137447141638152) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398278219) (lf 7453250302382673575962) (lf 51133398278219) (lf 51133398278219)) (lf 3522833)) (node (node (lf 103914386137229) (lf 801729254290505748) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 9224254819355742208012) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1098971775351734310) (lf 8523604047) (lf 8523604047)) (lf 3441021)) (node (node (lf 128655344124075) (lf 134149076582438) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535388921925) (lf 107759387836430) (lf 44535388921925) (lf 44535388921925)) (node (lf 68177036410924) (lf 9002956971651933814852) (lf 68177036410924) (lf 68177036410924)) (lf 9297870665461944008728)) (node (node (lf 31339638579237) (lf 738671705165299720) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 9002956945263654748180) (lf 1744981) (lf 1744981)) (lf 13872528070710125068344) (lf 6862963501421172195358))) (node (node (node (lf 47832447049751) (lf 111061479538696) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399583387) (lf 666609717912698892) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 7748542322750639390746) (lf 121510733439179) (lf 121510733439179)) (lf 3522871)) (node (node (lf 122058542678175) (lf 107762944606230) (lf 122058542678175) (lf 122058542678175)) (node (lf 1548473) (lf 945837291111350286) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 1126010965704917030) (lf 1827033) (lf 1827033)) (lf 5829873768000938803216)) (node (node (lf 103915460059301) (lf 882803394304573490) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1125981278890541076) (lf 121509793849485) (lf 121509793849485)) (lf 1657395039200477232) (lf 6420178592157042720796)) (node (node (lf 103915996995733) (lf 84664945688584) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 93461307244566) (lf 119311307530437) (lf 119311307530437)) (lf 139105067163867) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 40134926016521) (lf 8043681222930297585694) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973625493) (lf 1098962979258581000) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 134148203528214) (lf 121510330785941) (lf 121510330785941)) (lf 9372081034555501134010)) (node (node (lf 1253401) (lf 88520081391628) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 909804095509020684) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066955) (lf 9002956948562189631514) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 270353) (lf 134151224066070) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 2550317070) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 137447141638182) (lf 1810641) (lf 1810641)) (lf 7600761199080276983824)) (node (node (lf 6936768500368374268044) (lf 97865192800306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990906280989769868) (lf 7748326146669990330388) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846332147) (lf 7600770212876601507868))) (node (node (node (lf 112711552966797) (lf 9150395800859894513704) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 7248068616) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 945866977925742614) (lf 48934106587159) (lf 48934106587159)) (lf 9445872513900345000124)) (node (node (lf 50031738724379) (lf 945844441829752844) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 9002749775282748817420) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 7748398213060121411620) (lf 6241869909) (lf 6241869909)) (lf 3539287)) (node (node (lf 125356406571173) (lf 84669643366426) (lf 125356406571173) (lf 125356406571173)) (node (lf 1761481) (lf 909817289648668686) (lf 1761481) (lf 1761481)) (node (lf 2932774) (lf 9224281857446180896810) (lf 2932774) (lf 2932774)) (lf 7822194185559232315408)) (node (node (lf 7583703087) (lf 1098993768604794962) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 945837291111497748) (lf 7583965263) (lf 7583965263)) (lf 139104664576213) (lf 7600842270470639566876))) (node (node (node (lf 44533509398537) (lf 8043618184630142189620) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 107759387836424) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 9224110711864247484442) (lf 8120901657) (lf 8120901657)) (lf 2105599)) (node (node (lf 51129237069845) (lf 115459526115342) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 9224137725765430362124) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 945846088949710884) (lf 16980353229) (lf 16980353229)) (lf 3482023)) (node (node (lf 1400875) (lf 97865192325158) (lf 1400875) (lf 1400875)) (node (lf 5235114059) (lf 945849385739436046) (lf 5235114059) (lf 5235114059)) (node (lf 1925323) (lf 945853785531105330) (lf 1925323) (lf 1925323)) (lf 9298275985030361579536)) (node (node (lf 3624304691) (lf 76973061799944) (lf 3624304691) (lf 3624304691)) (node (lf 49483795300435) (lf 9224173758960495902740) (lf 49483795300435) (lf 49483795300435)) (lf 17114800311) (lf 9298077833243826683932))) (node (node (node (lf 46182978256917) (lf 137449759055994) (lf 46182978256917) (lf 46182978256917)) (node (lf 67624193450027) (lf 909804095508955148) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232909905995) (lf 7231925402294775332890) (lf 52232909905995) (lf 52232909905995)) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 945844442366623764) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 945832894810177548) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 97863783039014) (lf 17114587355) (lf 17114587355)) (lf 3441023)) (node (node (lf 24741897609229) (lf 882798990016725025) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1126010965704917006) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734767) (lf 945866979670638666) (lf 17114734767) (lf 17114734767)) (lf 7822203197156533583896)) (node (node (lf 29140480991253) (lf 909808493555515400) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045651) (lf 765696601867108374) (lf 64327672045651) (lf 64327672045651)) (lf 2039993) (lf 9297942726354516951070)))) (node (node (node (node (lf 39585103085577) (lf 9298086841542593069086) (lf 39585103085577) (lf 39585103085577)) (node (lf 134702859460773) (lf 801730896981164040) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 909820588183601174) (lf 134704738771141) (lf 134704738771141)) (lf 9372076526007534436538)) (node (node (lf 48929945329673) (lf 738678858970333196) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 693631310979350540) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 9224470999834437779482) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 1319057) (lf 88521021112346) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 7247937550) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 7748434245155675324458) (lf 1712289) (lf 1712289)) (lf 6346391609265000529936)) (node (node (lf 846771849111306380) (lf 107762944933956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139599) (lf 6272631656766815633428) (lf 44535523139599) (lf 44535523139599)) (lf 1990867) (lf 8855148809891132719132))) (node (node (node (lf 112161730035853) (lf 7527055302971760164908) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819292339) (lf 909820588183601160) (lf 12819292339) (lf 12819292339)) (node (lf 14564384979) (lf 115455969345558) (lf 14564384979) (lf 14564384979)) (lf 1720445434923532350)) (node (node (lf 49481915793435) (lf 88520082161676) (lf 49481915793435) (lf 49481915793435)) (node (lf 8389107741) (lf 882782497342275596) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 7231925407792333471780) (lf 6241820749) (lf 6241820749)) (lf 3375457)) (node (node (lf 3691372583) (lf 1125988427864424474) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 1125990074983677966) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983305) (lf 1098971775352274986) (lf 16711983305) (lf 16711983305)) (lf 7527109330774125920272)) (node (node (lf 11879702701) (lf 1126015364221583442) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 6567806583544469602324) (lf 7583965201) (lf 7583965201)) (lf 136905641205941) (lf 8043600157037493141532))) (node (node (node (lf 82209907429036952849055752) (lf 8043699252721969889338) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 111057922768904) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 909811792090546202) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 88520618328084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 801717706734059532) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1125990074984267812) (lf 6376087639) (lf 6376087639)) (lf 3424633)) (node (node (lf 3892674603) (lf 111061479538726) (lf 3892674603) (lf 3892674603)) (node (lf 129207314784459) (lf 909824986230177806) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 1125997771565662258) (lf 15772246187) (lf 15772246187)) (lf 7526974227183351070744)) (node (node (lf 133603213615283) (lf 107756703039496) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953392339) (lf 9002893894868871446548) (lf 120410953392339) (lf 120410953392339)) (lf 17114521783) (lf 9150566931048665137180))) (node (node (node (lf 116558702772373) (lf 10804707336) (lf 116558702772373) (lf 116558702772373)) (node (lf 67623924949019) (lf 1125976880843964428) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 9002812833374113513498) (lf 67626341195803) (lf 67626341195803)) (lf 3424553)) (node (node (lf 52228882915351) (lf 88521021014038) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 1125976880844734476) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 945863679390810150) (lf 14966972575) (lf 14966972575)) (lf 5829855753602429288464)) (node (node (lf 59926672416805) (lf 909820591874850858) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132458639373) (lf 134148204101646) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772278959) (lf 1126010965705195594) (lf 15772278959) (lf 15772278959)) (lf 8043618169236979400728)) (node (node (lf 64324987297813) (lf 1125981278890524680) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 84669643309078) (lf 64327403610181) (lf 64327403610181)) (lf 68727731871803) (lf 8043600158137004769310)))) (node (node (node (node (lf 42333143965709) (lf 9150566932148176764958) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002839869819446395028) (lf 90167201529864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 909824986230177814) (lf 121510330671253) (lf 121510330671253)) (lf 68727732084797)) (node (node (lf 119309428007061) (lf 765700456734605324) (lf 119309428007061) (lf 119309428007061)) (node (lf 7010609527555859234970) (lf 693631315676971020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 909817289648685092) (lf 138003407855771) (lf 138003407855771)) (lf 3457353)) (node (node (lf 2953117733) (lf 882790193923629082) (lf 2953117733) (lf 2953117733)) (node (lf 5637767237) (lf 909811792090447886) (lf 5637767237) (lf 5637767237)) (node (lf 1990891) (lf 7453367404769078444074) (lf 1990891) (lf 1990891)) (lf 8043492064049366286352)) (node (node (lf 25841409253391) (lf 945866983227408458) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448523) (lf 7748371182666264117268) (lf 14027448523) (lf 14027448523)) (lf 16309182643) (lf 6862945485923151052828))) (node (node (node (lf 43433863553039) (lf 9298077842039919706156) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 1125993373518610440) (lf 3825655849) (lf 3825655849)) (node (lf 1761491) (lf 137447141638166) (lf 1761491) (lf 1761491)) (lf 2089211)) (node (node (lf 102265185861787) (lf 10804707342) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091067) (lf 1098955282677284876) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 7748515306650433257508) (lf 8389369885) (lf 8389369885)) (lf 3490145)) (node (node (lf 31338833174565) (lf 801730904430362660) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 111055640772622) (lf 14027399365) (lf 14027399365)) (node (lf 16174882985) (lf 7748515314347014651954) (lf 16174882985) (lf 16174882985)) (lf 7600977371862391160848)) (node (node (lf 11879686313) (lf 1126034055919255668) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 765693307761541140) (lf 14027432137) (lf 14027432137)) (lf 139104664330421) (lf 7896044218846057807900))) (node (node (node (lf 114361021759633) (lf 8855419042361449857082) (lf 114361021759633) (lf 114361021759633)) (node (lf 16711622809) (lf 1098993765584617480) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1125984577425555482) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 121506572230805) (lf 765693303332282388) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325103) (lf 7748515293456293724172) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 909820588183601190) (lf 6376054863) (lf 6376054863)) (lf 3539321)) (node (node (lf 1053944579064430763) (lf 7248068641) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128657491853515) (lf 1125997771565187086) (lf 128657491853515) (lf 128657491853515)) (node (lf 68177238007884) (lf 9002920942854914785348) (lf 68177238007884) (lf 68177238007884)) (lf 6862900447727854010392)) (node (node (lf 133053390684339) (lf 134148203331592) (lf 133053390684339) (lf 133053390684339)) (node (lf 133055269994707) (lf 9002920916466635718676) (lf 133055269994707) (lf 133055269994707)) (lf 139654621479094) (lf 8043537107742221467678))) (node (node (node (lf 30238650343447) (lf 93461307203592) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648939) (lf 7231790286609372577804) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072629275) (lf 882790196608270362) (lf 67626072629275) (lf 67626072629275)) (lf 3424565)) (node (node (lf 104464343359642) (lf 93461307203606) (lf 104464343359642) (lf 104464343359642)) (node (lf 1564849) (lf 801722100888010766) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 945866977925742630) (lf 1056857) (lf 1056857)) (lf 7895891089861657165840)) (node (node (lf 59927477723149) (lf 1098971778372239402) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082829) (lf 882786895388655636) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084542638) (lf 9224471030620763357266) (lf 139654084542638) (lf 139654084542638)) (lf 9298113859841822457880)) (node (node (lf 101716973740181) (lf 115454224023560) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 882795691481792534) (lf 64327135043605) (lf 64327135043605)) (lf 68177976049722) (lf 7600896314765679738910)))) (node (node (node (node (lf 41783321034765) (lf 9298275992726942973982) (lf 41783321034765) (lf 41783321034765)) (node (lf 31339772796967) (lf 97859890626568) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 945863679390810134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 114852675792889672658288700)) (node (node (lf 972878685320454292) (lf 909804095509110796) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224218816401005428890) (lf 7231862344203410636812) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 1125990074983694372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424597)) (node (node (lf 125905692598437) (lf 945840589646340122) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554284229) (lf 90162503909390) (lf 125358554284229) (lf 125358554284229)) (node (lf 1876133) (lf 9224254835848416624682) (lf 1876133) (lf 1876133)) (lf 6715389541134645952528)) (node (node (lf 104465417232554) (lf 1126010968322555978) (lf 104465417232554) (lf 104465417232554)) (node (lf 14966972619) (lf 765693303332323348) (lf 14966972619) (lf 14966972619)) (lf 68727329169461) (lf 7822194192156302082076))) (node (node (node (lf 42884040736783) (lf 9371783754641110941742) (lf 42884040736783) (lf 42884040736783)) (node (lf 8120639541) (lf 97863783038984) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 7453223280784909303834) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 119859250970779) (lf 93469293232142) (lf 119859250970779) (lf 119859250970779)) (node (lf 12684992669) (lf 7453250294686092181516) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 7748542328248197529636) (lf 14832853149) (lf 14832853149)) (lf 3424615)) (node (node (lf 10920724719606218129416) (lf 945846092506480676) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1777865) (lf 137447141064718) (lf 1777865) (lf 1777865)) (node (lf 131956697792680) (lf 7748542335944778924082) (lf 131956697792680) (lf 131956697792680)) (lf 7822347307946563190800)) (node (node (lf 16174686377) (lf 765688905285599240) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 7453286327881157722132) (lf 16174948497) (lf 16174948497)) (lf 9298262528114529304756) (lf 9297996768450533867548))) (node (node (node (lf 46732801155093) (lf 9298113886230101524552) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232283) (lf 1126034055449444360) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978131) (lf 7748398207562563272730) (lf 67626206978131) (lf 67626206978131)) (lf 3424537)) (node (node (lf 121506572181645) (lf 882794047583322132) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 7748542315054057996300) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 1125993373518610470) (lf 6375989279) (lf 6375989279)) (lf 3506557)) (node (node (lf 1417261) (lf 137449758998566) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 1098986069003108366) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734827) (lf 9224317900536851087428) (lf 17114734827) (lf 17114734827)) (lf 6862963498122637312024)) (node (node (lf 64325255864371) (lf 81366410756104) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 9224317874148572020756) (lf 48933972369477) (lf 48933972369477)) (lf 1693423836756377656) (lf 7527046288075924013086))) (node (node (node (lf 29688827412503) (lf 115459526115336) (lf 29688827412503) (lf 29688827412503)) (node (lf 138001394393259) (lf 9002677717688710758412) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 909811794372542490) (lf 138003542139091) (lf 138003542139091)) (lf 3359035)) (node (node (lf 1318945) (lf 111055640731670) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 81371108376590) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 115455969345574) (lf 1827025) (lf 1827025)) (lf 6346382602065745772560)) (node (node (lf 95119232770189) (lf 882803392157089842) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 693635709025861652) (lf 114912724033677) (lf 114912724033677)) (lf 1974481) (lf 6641539521041959993372)) (node (node (lf 134702859460787) (lf 882790193923571720) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 107756703236118) (lf 134704738771155) (lf 134704738771155)) (lf 139105067163835) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 40134926082057) (lf 7600977379558972555294) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025317) (lf 1125984577425457160) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 137447141064726) (lf 134704470319301) (lf 134704470319301)) (lf 9372081034555501002938)) (node (node (lf 13745439023113) (lf 725160913262510092) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 945832893064855564) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003676356819) (lf 9224317877447106904090) (lf 138003676356819) (lf 138003676356819)) (lf 3440961)) (node (node (lf 1319071) (lf 137449758998550) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 107756703105038) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 1126034055449444390) (lf 1810593) (lf 1810593)) (lf 7822122127965194256400)) (node (node (lf 846773498580123812) (lf 1125997774183022642) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 693635713723482132) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662547) (lf 7822131141761518780444))) (node (node (node (lf 94568470151309) (lf 9297969753449839362088) (lf 94568470151309) (lf 94568470151309)) (node (lf 11437260579666835947542) (lf 134148203528200) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 52232641470487) (lf 111057922768918) (lf 52232641470487) (lf 52232641470487)) (lf 1153060609606779068)) (node (node (lf 50031738740763) (lf 945832896219463692) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 9224110704167666089996) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 765702103854563364) (lf 6241869901) (lf 6241869901)) (lf 3359067)) (node (node (lf 30239724216359) (lf 88521021685786) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761487) (lf 945846087204503566) (lf 1761487) (lf 1761487)) (node (lf 16712081637) (lf 945849387484594218) (lf 16712081637) (lf 16712081637)) (lf 8043555114444149587984)) (node (node (lf 3288702993) (lf 1098993766457311314) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 81371108524052) (lf 5436465169) (lf 5436465169)) (lf 139104664576181) (lf 8043564128240474112028))) (node (node (node (lf 82209907356971112272592904) (lf 9298140896832749518900) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 1098986069003108360) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 765696601867206682) (lf 14564384981) (lf 14564384981)) (lf 2105597)) (node (node (lf 33537051025421) (lf 10805411854) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 7231925394598193938444) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 9002956954059747770404) (lf 14832738461) (lf 14832738461)) (lf 3506545)) (node (node (lf 32438747504683) (lf 107762944606246) (lf 32438747504683) (lf 32438747504683)) (node (lf 6040420427) (lf 93465736462350) (lf 6040420427) (lf 6040420427)) (node (lf 1925291) (lf 9002956961756329164850) (lf 1925291) (lf 1925291)) (lf 9372080975723843518480)) (node (node (lf 3892740147) (lf 1098955282677071880) (lf 3892740147) (lf 3892740147)) (node (lf 5772050515) (lf 7453367392674450538516) (lf 5772050515) (lf 5772050515)) (lf 16711868599) (lf 8043708243428550230044))) (node (node (node (lf 117110136316053) (lf 88520081375240) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624193450011) (lf 945832893064790028) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 7453286331179692605466) (lf 67626341195859) (lf 67626341195859)) (lf 3440925)) (node (node (lf 1302559) (lf 88520619032596) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 9002956940865608237068) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 1098976173398310950) (lf 14967070879) (lf 14967070879)) (lf 3473791)) (node (node (lf 59926403964965) (lf 882798996258062378) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 115455969345550) (lf 59928820162629) (lf 59928820162629)) (node (lf 16174932143) (lf 9002956974950468698186) (lf 16174932143) (lf 16174932143)) (lf 9297942723055982067736)) (node (node (lf 64324987412517) (lf 945837291111350280) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 882790193923571734) (lf 64327135158341) (lf 64327135158341)) (lf 2056315) (lf 6862999530218191224862)))) (node (node (node (node (lf 39585103151113) (lf 8043735266125826129950) (lf 39585103151113) (lf 39585103151113)) (node (lf 134702322458773) (lf 882795691481792520) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 945849385739436054) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 1157515273583230988) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 7231817308207136849932) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356763) (lf 765702099425345572) (lf 138003676356763) (lf 138003676356763)) (lf 3547567)) (node (node (lf 1351717) (lf 84671052693530) (lf 1351717) (lf 1351717)) (node (lf 46184589230149) (lf 134148203397134) (lf 46184589230149) (lf 46184589230149)) (node (lf 9445732885817342951584) (lf 801734199408476202) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6862900443329807499280)) (node (node (lf 846773498580074636) (lf 1098986072023400516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534031) (lf 6567779561946705330196) (lf 52232104534031) (lf 52232104534031)) (lf 1990835) (lf 9150296715071022415900))) (node (node (node (lf 918828892453732493) (lf 7527109346167288709164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104465954169010) (lf 945849385739436040) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384979) (lf 1098993765584617494) (lf 14564384979) (lf 14564384979)) (lf 14093889002893577273406)) (node (node (lf 49481915809819) (lf 1098966829160628236) (lf 49481915809819) (lf 49481915809819)) (node (lf 12685107381) (lf 909804095509151756) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 7453286336677250744356) (lf 8389369941) (lf 8389369941)) (lf 3408225)) (node (node (lf 29689901285415) (lf 1125984577896005658) (lf 29689901285415) (lf 29689901285415)) (node (lf 48933166948361) (lf 93461307244558) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369576617) (lf 1125993373519151146) (lf 15369576617) (lf 15369576617)) (lf 8043618164838932889616)) (node (node (lf 11879702697) (lf 134151224066156) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7231889370199221420052) (lf 14027448525) (lf 14027448525)) (lf 136905641074869) (lf 7527109337371195686940))) (node (node (node (lf 114910844559501) (lf 8043708259921224646714) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416622745) (lf 1098989367538040840) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 945840589646381082) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 725164212334313492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9002812825677532119052) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 9224471005331995918372) (lf 6376087631) (lf 6376087631)) (lf 3449251)) (node (node (lf 3892690987) (lf 111059332055078) (lf 3892690987) (lf 3892690987)) (node (lf 1053962173398221003) (lf 945853783786012686) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 9224471013028577312818) (lf 68727060930637) (lf 68727060930637)) (lf 7895909108658213191704)) (node (node (lf 102266796671155) (lf 111055640576008) (lf 102266796671155) (lf 102266796671155)) (node (lf 133605361361107) (lf 9224254823753788719124) (lf 133605361361107) (lf 133605361361107)) (lf 139654621708502) (lf 9298140883638609985564))) (node (node (node (lf 116560313385109) (lf 88521021014024) (lf 116560313385109) (lf 116560313385109)) (node (lf 67623924883483) (lf 6051198665889813790732) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 9224173762259030786074) (lf 67626072694859) (lf 67626072694859)) (lf 3457321)) (node (node (lf 34636696870927) (lf 90170758299670) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9224470992137856385036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 107759387836454) (lf 17114587295) (lf 17114587295)) (lf 6346364587667236257808)) (node (node (lf 33538124849165) (lf 945849385739436065) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 137447141638158) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114456239) (lf 9224471026222716846154) (lf 17114456239) (lf 17114456239)) (lf 8043699234030272217112)) (node (node (lf 93091568025198314593337364) (lf 2550317064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1098962979258581014) (lf 48933972254741) (lf 48933972254741)) (lf 69827243499579) (lf 9297978755151535980574)))) (node (node (node (node (lf 42334217707533) (lf 9298140884738121613342) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 1098968476816801800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 945853783786012694) (lf 134704470204565) (lf 134704470204565)) (lf 68727732019293)) (node (node (lf 101165808427156) (lf 801729253753634828) (lf 101165808427156) (lf 101165808427156)) (node (lf 9224227824150620029098) (lf 9002704739286475030540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 945846087204519972) (lf 138003407790235) (lf 138003407790235)) (lf 3391821)) (node (node (lf 3489988645) (lf 882794047985975322) (lf 3489988645) (lf 3489988645)) (node (lf 117111747322053) (lf 945840589646282766) (lf 117111747322053) (lf 117111747322053)) (node (lf 16242262244) (lf 7748515309948968140842) (lf 16242262244) (lf 16242262244)) (lf 9297870661063897497616)) (node (node (lf 11142112670088899641358) (lf 111061479817290) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1712335) (lf 738671709997269012) (lf 1712335) (lf 1712335)) (lf 2007157) (lf 8043537106642709839900))) (node (node (node (lf 43433863667727) (lf 9297978763947629002798) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 882803388063301640) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 1126034055449444374) (lf 1827031) (lf 1827031)) (lf 17114816703)) (node (node (lf 119857371906203) (lf 88521021014030) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058221) (lf 1125976880844161036) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 882795694166409252) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 22542605918217) (lf 882795697723179044) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 115454224154638) (lf 14564270277) (lf 14564270277)) (node (lf 16711753897) (lf 882803390747803698) (lf 16711753897) (lf 16711753897)) (lf 7822338300747308433424)) (node (node (lf 11879686289) (lf 666609712007053320) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9002776801278559600660) (lf 16174948557) (lf 16174948557)) (lf 9298276040563618513108) (lf 8043618171436002656284))) (node (node (node (lf 1220629) (lf 9150566947541339553850) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1126015363751493640) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 6567806586843004485658) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 103914386186381) (lf 765700457271476244) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 882782500026875916) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 945849385739436070) (lf 8523604055) (lf 8523604055)) (lf 3391869)) (node (node (lf 128654538801323) (lf 8657928230) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491869899) (lf 909834881834975246) (lf 128657491869899) (lf 128657491869899)) (node (lf 68177238007852) (lf 9224281871739832057924) (lf 68177238007852) (lf 68177238007852)) (lf 7895918115857467949080)) (node (node (lf 133053390700723) (lf 137447140868104) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055538430163) (lf 9224281845351552991252) (lf 133055538430163) (lf 133055538430163)) (lf 139654218825910) (lf 9297915704756752678942))) (node (node (node (lf 47830836387863) (lf 97867339808776) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399648923) (lf 7453151215494289850380) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 9002893898167406329882) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473717)) (node (node (lf 122056529404058) (lf 93469293232150) (lf 122056529404058) (lf 122056529404058)) (node (lf 1564833) (lf 882786895388639246) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 111057922768934) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 8043465042451602014224)) (node (node (lf 97318390292645) (lf 1098971776224755754) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 945837291111366676) (lf 121509793849541) (lf 121509793849541)) (node (lf 139653681889454) (lf 1126034055449444460) (lf 139653681889454) (lf 139653681889454)) (lf 6198817663272125448220)) (node (node (lf 134702591025331) (lf 7247937544) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 909817289648668694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69277487677498) (lf 7822257243650597011486)))) (node (node (node (node (lf 41784394776589) (lf 9372062969021915398174) (lf 41784394776589) (lf 41784394776589)) (node (lf 31339772796951) (lf 107756703236104) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 107759387836438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672121417788)) (node (node (lf 1269787) (lf 909815644810723340) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7453223273088327909388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 6567806592340562624548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539285)) (node (node (lf 125906229502117) (lf 945844442769276954) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316997) (lf 765702099425329166) (lf 125358554316997) (lf 125358554316997)) (node (lf 16443547845) (lf 7748542331546732412970) (lf 16443547845) (lf 16443547845)) (lf 6862963493724590800912)) (node (node (lf 3288719405) (lf 1126010966175072330) (lf 3288719405) (lf 3288719405)) (node (lf 1827023) (lf 801722100888158228) (lf 1827023) (lf 1827023)) (lf 68177774944340) (lf 6715398554930970476572))) (node (node (node (lf 9346855575561) (lf 9298113871936450363438) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 1098976173398310920) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 7748371185964799000602) (lf 5973385289) (lf 5973385289)) (lf 1056893)) (node (node (lf 1286173) (lf 97867339808782) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 7748398199865981878284) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 909817291930681380) (lf 14832804045) (lf 14832804045)) (lf 3375473)) (node (node (lf 11879653541) (lf 945846090358997028) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 801734195516096526) (lf 14027399365) (lf 14027399365)) (node (lf 136354744303784) (lf 909824988512075826) (lf 136354744303784) (lf 136354744303784)) (lf 9298113855443775946768)) (node (node (lf 16174686353) (lf 882782497342062600) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 7748434233061047418900) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114800371) (lf 9371783744745506291740))) (node (node (node (lf 28589181566997) (lf 9298140910026889052236) (lf 28589181566997) (lf 28589181566997)) (node (lf 34638576115755) (lf 738667307118739468) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 765696606296424474) (lf 51133398278171) (lf 51133398278171)) (lf 3473689)) (node (node (lf 121508719730829) (lf 909808493555621908) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325175) (lf 909804097791148044) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 882803388063301670) (lf 8523603999) (lf 8523603999)) (lf 3539325)) (node (node (lf 26941055131685) (lf 801734195516096545) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 1126007667169984526) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175161551) (lf 1098986069003436100) (lf 16175161551) (lf 16175161551)) (lf 7527046284777389129752)) (node (node (lf 33538661834789) (lf 765693303332175880) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610195) (lf 1098959680724369428) (lf 64327403610195) (lf 64327403610195)) (lf 2040053) (lf 8043555122140730982430))) (node (node (node (lf 47281013456919) (lf 10805411848) (lf 47281013456919) (lf 47281013456919)) (node (lf 138001394393243) (lf 9224038646573628030988) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 9002920919765170602010) (lf 121510733439131) (lf 121510733439131)) (lf 3440955)) (node (node (lf 270367) (lf 111061479538710) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 1098959680723648526) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1098993765584617510) (lf 2105567) (lf 2105567)) (lf 6420169578360718196752)) (node (node (lf 103915460059277) (lf 909824992068845618) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 6272586620770541846548) (lf 121509793800333) (lf 121509793800333)) (lf 1974449) (lf 6862900449926877265948)) (node (node (lf 99517816152213) (lf 909811792090447880) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 111055640772630) (lf 119311307530389) (lf 119311307530389)) (lf 140204578791643) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p27235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3892751c4710691182618f83db0791181e30485150c0d3a8609b81149d3f0ebc18d4e9d8b263a5274dc35907b60c7a74cc51b1bae0c6c22384bf0a1d3a5e0b38e6c9d2b146c28b4e939cd21812748c2570436075a747c459068d3a360b381189d1706540a54e8988e20d1c1e483591d0f0f6c70e4e85810e0202741c6c30af53a060f481c49cff0ee402a4e7d8416049273dc25702991b2e36586d70c3939e61bf831e9cef0b7407d4e7586be0c42739c1d9038d39c61af8e6f87d20c52736c14d023239ae12b86c49cd30afc3144e6787d60f1a310c5850c42182a732c03f003d398e0f381c49cc309a40e447bf8b0a1efa72fc1e5023139761348e5b838e05340ec815d024939662a18e3e9caf0f9c1e34e558ca21ba22aac60f0af21552339c2011ca1065e0cb86730d11394e0b583650ab539462c9829103a938fe2c28d969c7b034405d4e3786ca0d126fec5770dc7116436dc38b06911b660ec81188d9f11c41e546c583b2075235ec0d100e11aee0808dfc8caf040c32b41f1854e07c22d8c4410b61026e129809a8d7318fc71b468f82021b6a2eec6410bb9033608080cc8197040406540cf8202033a318c63d0c6118b631e862c808f041402345db8c82176a026c1050099012608280488127040c049408f8206023a048c1030121187631f861c8c3f18fc30f46818d1e1a02335c68f0cd519ce36286728d671b3c35946a38d9e1a8a349c6cf0d251aa636c86a88d2f1b6434b45258dc61492353c6e30d4d149635d85248d671af429244f78d7213da358c6b309ed1abe35884f68d5b1abc27b468b8d5a13da177c68b05dd1a2634482ee8097041402546478c8e38f2029c10d00a538b60828e2c9bff09346ff4dcf849a373a028c10d00a10156086805481c3042407040e38212038a07dc10701f50276085809c8133042c04c46298c8e18a207bc10701ed03e608380f88c4f191c31346258c8e1892311c6470c4537860868e3e8d0f0af46f0413b82760bbc343866d8d9e19b2366c60f0c151a3617784f70d9a1a32341c2ef04e619f43414e4f8d060bba726c2ef0d1e1a32725c03f0075392610d85d49c8f124c1ab47998182006a39ac799002a1c7a395c72b0e6a00dc3884e45806600d43f14e4383fe01c2720c0e9007916c6080805b047e024a2d2c5a50b62145a029c1b700a538fe1de81bf00a938f616086269c770ed425c850e8af7190c2bd40e58212039271cc58f07b138de156861e9c6b13e427e83849c67041400a84b3019d38c608082ab0026033a717c58708160f5a32bc243088a13dc32b808e860f0ce41834241848204f235bc3790051196635b86589c5b06ac1d680489c5705740164e29882e0c72713c5831c4b146428b4d918a423642710c6dd0cd31adc334485b8b06145a3e8c5890a2d1efe28f85168f27216c3e887bf014e1e4a42dce211006028c42d4e23862e0e22710c0a50142206270fc26f02993876291831e9c37148c18e4e19820612d402c86da8cdf1b14337465d8d9e1972700c68705dd0c1e28d853885f315d43258645060e0be4700819c8cf7040c049804d0ca71974367865484531b5411486530cf519e637186788ccb19940664e178da6198635b86608db70ab406746578cba1b3c358464f8c9e195a34ec6db0d39385628a85b69c2714840914de3882e378a708c32b0621196e329865a83e304040f846c38c9e1b0a34ac6c50d291b5e36c86d68db71b3c36d46638ca6198a707c29b03ad38362ca81d69c17164c14881d69c130a4405a4e07810e003a702c1ed0231380e23783c89c03151c2b84dff836a046c0a14dfd8cca033a35ac4f70d6a0fe2317c4f71bfa18ba319c4f70c6637f637086ac9bf7042415982d3061137e629181229bef14740914df58b26074a6f7c4e31be637ba44dc89911360c2227fc4ff0a020c226f9c4b709720c7a342c68505dd37c60c181249bdf0ec419b850e9bdb0f4c1ea8591093d37763178ddd05dd37ae1178de98b1e07526f3c58b0b9d379613581c88d9b194c35c464d8c9a1b32332c4f70cca1b643574de38a320c7a6f0c109098e009407146b58d5e1a6e36c869a8ca3194435a84f69bbf0bbc3198ddd8d061b8637186e09bb733242388cc29bb309b46844dd78a360c726eac28902b5223e29181248ccf223c446830883e3033c0f886670ceb1b3c33a4dd38b16145a6e8c5851b81373e08d82b70421025e085809681eb041c07a48d391a2234c1844753820e042c3a94dcb80d6372c0384dcd84a6372e2298dc49b9307fc03548d991ae23641844dc78b26145a22bc10b08ae026a6e2c10b0135370e21b8d9c9b83152c28b4dad8b1636b26dfc54d0a2d36f62a385169b7715341ab4db98a920d5a6dbc43507b136d62c98daa8cfb1b8c33e4db38a8a0d5a6d8c547051e056a6d7c58f1b5b148c6d5c5430a2d36a631a85d69b4f18d42a185709b4b0d641a346338c7a18ca6d1c6d90cc93686321857b05de1b0c36286888aaf18fc32185569b3f16341ec4d9d86720ca26cdc17d004d36660ae80269b2f148428b4d958b1e145a6c9c2030d7f163c0e946a18dc61a8234cc6bf0dc61a626c8c20f0249363e21a85d29b1b06540a74d8b81d202ba6c4c5910a2d361e1bc831e9b0b0f9c1e44d83818202b26c0c0c100c935fe0f381c69afb0d7c1a34d7b82e60d946bcc0c10041) (q (ReplayFast.packedGroup 6 0x13741d38650808f141c17f85e70c4e043408380fd0212042c3c9863d1e8e401c3fd872f10b21edc3b684df096a1a240d581a903462154414883b0a6614d42b388571096213c2228003075600cc35882ed0c9e0304023468982121edc28382ff0bce189c42c84b5055a041c3fd84df05a218f407e8ddf020e1fec26f810b0eda0434397863d01fa08fc121882910ae14cc42a83ad0a6e15ec42586c708861942025c04b0c9e1a227a3c107021217bc2f58f46a00f041c08485e91e8b3d144005005821a042417f83050052063a801c91b11160d9449350018b5a145a5ccc1ad031d2e465c88b9907d232e25c8c3e707d62e427ffc27703a93ff613a81d49ff7059408a4ff9820203fc055409d849e019c229809c9fef10ec26a84f69feb15341a94f7d804a3df27f9c453083110362068413053d3fc60b3814c9fdf0d541d783569fdb12e41c24feb86ca0d1a7f4c065014a071a7b4c28d03fe073c0ea85150a263c040ac8123035a0b6c0bd8f689fcf0f6c0384fe5851a3db27f1c1d5048a075a7f0c37906a13f7e0f28119038e057412b81589d9b15247664f7385a604947b98e129fbb0fec6eb4fdb87d20f227ecc58d090a10d414f8efb07a93f5e142822d03ad3f5619c851b0a793f4e286850707023f127e8c29301693f3e0b981149f9b0bfc18281871f8d3f2e084810705fe0bdc7b14fc984ae02d27e3c10d0212009a7e2c10d021200a27e1c1e5038d3f06436813711dd3efe2ef85b89f7b163428b4fbb86060bfc18282f711520fa444c4fb98cba38027dbc2ad0c393ed60ae81189f670f6c0ec80729f63164c13c8604831b07fc6fb418983120bf40c64faf83560eb42bd465384861114048865300953eb61ad835d0d5d13be27780fa9f5711cc1e444bd86aa0e4c1cc8ee9097a12720c0c18103060a727d4c1b100553e9e2a48dd29f4b0f6c0364fa3877601527d0c17d02b103e617284ef01f13e7e25d86269eff05f47bf4f9d84960a727cdc51d1e7d3e66290885a9eff055c0ac8f491efd3e362628f8c9f2f0f9c18a4f9582fa0e227c9c2e305b2056a22ac45508a2386a7c8c54d05b60b4c0ad4f8f8c0e18342c286289f1b3d4c3138f8b856a0562224c4e108913e26124822e9eff05f478a8f791efe04927c3c6110b453c1e783861c9f0305640ab8121024a3dec1578f809eff0abc7bf4f858a8e055a7c1c29301753e0616a8f7f835e0a727bec4c701c93dee092824d02413de60be8f15049a04927bbc03f00190e1e25f829e87070e1c28283829eeb11bc1a44b8f8a8e0562224c4491bdd09f613e815886ef0fa45c7433786ee0cdc14f4f73848e3daa7b8c2dd1edf13ac07d4f6d8a9a05627b5c1b505620a727b4c24705393d9e1fa83129ecb041c084828d01693726084810b1b913d8e14b80b48ee70424085806c8eaf0434083810b0ee61bd401987569ec316541ea4f5f89d603da274c4e9053d3d7631a85ce9eb7164c0ea4f5986be0d127abc20103a13d5615e80e09ea70afc3134f518a5e145a7a7c6270a863a9431445a78b4e0aec28b85430c4d3d361a0853e9e9712441aa4f4982ae0b540ac4ee9805a00a40db80549d4f01c4036824f1b893a662a2837b06a50be617c8ee89c770be474c4dfb85f23a9a6f7c2f91c75143e17c8dee86130be46fd429f85f2143a14ec2f90611085e14e82f1053d085610b82fb04293d1e79788169e8b028c3de483d8a8a145a41dc83b107a17a441c4f4382d6052a317c4df05a218ba7a0c5911b813cfe2c58dc0909b1f0c40480a110993cf624a80b69e7720bc3cd80a10fb93cae795879a9e731de43ef80a50fb5211e0f388469e5b152c14981588c9712d4067408981121a32324c59503a91916137814e85f33cb432586490c8a14e419182f89e6f08940e24f3582ce0452799c58b1b553cc610d812e9e0b152c7824f2f90b202843e74f2d8c8a144c32485cf0c8a144432583270ae13cae05187dc9e5315c4793c38b06893c962cc83149e4711c41e44f218c9a1aba78fc32b06253c761f383129e3703440164f1988e60f2a3f5c7f90fd601e43aa4f1786f20d4a78ac17d0241199608082ab00321992789c42307953c460ae8ea09e1f11641a44f0d83da045a785c46f068d3c26135814e9e0f1b5c3564f058526056a781c34b09313c06146815a8d2f11bc1e543718d2e0dc2176c1050d621abc327865d00960bb40494eff896e127a778c5931de13bf615e818a9df7113c22383289df3147c2068ef7866e0c7277ac591092a0f5a779c15d02993b261af8315068e0f6c7644ef183fe0752777c3db0b453bb628e85169d6712547594eeb80aa00aa774c2b7035a0c22773c60d0c0a12ec76548a99152229418449239246247c1844ee58b0a16d43054ee387ce168a770c3e717513b7e1b2835f15593b7675781229db7086c0e84ed982ba39ea76bc141040e384a76ac3db1da711641e440538772014a768c3f51d9d17f60b5801e8b7b17f42de4ecf86be0c52766c60d0c060ad43144ecb857618a2761cec300513b2622c83d69d8f086c0e24ec588b23692761c2bd030d3b0628d833906353afe1ed83149d7b10141eb4ebb8a3e101c18f4eb98a863a5275bc6950d613ad620383d49d6716441ec4eb18a863a92757c1d903893ab61488e3c9d57095c0e44ea98a861efa753c0b7021203642874ea58b0a) (ReplayFast.packedGroup 6 0x19841764227855a12d41d681ab088a090c34684f701de03ac32d8e2d0182195a050c0cf0096042c3b681090f6e043439781070ff6011407e82ff0a0e135c050823f046e08ec4148849108a14cc2e288550f260eb426f82270c5214dc797884b096a110c317422782161db408487b7020e1fec07e85970b5e16ac4288f2f0962110478340cf8096041c3fd804502120bfc283863d0c7e21943c985b51e5d028602584db09ae0284085876d02121edc086872f020e1fec02280fd05fe141c18282ef0d0a380432c8661044e1b5c336884b05ce20a400085b110a2033c3148f2f0a6212d435c813d10aa043c1d68551009a20c4008818e85cf012c26d84d701420b9a26dc1070ff6042416882cb0f26171442444d78212012c3db81070ff60bfc28382a7055a211426d8f2e85cf042c3b681090f6e043439780fd05de089c29b884a844f198432c84430c59033e2cb85a91e5e12d430e40a1821a1cbc0d481ab105214cc42a404b808a043408380fd02121a2411380a105461c5402584f109ea10f422184451022201440a80cf0b861e4c17384d71c9a06a40d587d50a6a204a26bc107047e14dc3ea42e78dd618c2067c10702120b0c16487ed0b8a1e4a025c107044e0284086871505461a24022830301fa042417f80cf0faa00040d4823f05ce1e4c02588130c860eb426b82c30fda171440a852f0cf6013402b80590caa1fa4326866d0bb609042cb810f043114be11f81a90002041c08482ff060a004400980c11e72024c0c7865f021e19bc12044d7847e06a400082ef0b7e196430b404b821a041c38a80fd0ac6159440587e3074e3914162886100950b9e344823f021a041c05087150352000415180fd0c7a0b242df8e4d05de03043758659009a13cc31840cf820e089c050810d0e2a1a2402280fd02120bfc283852f019e0b9c11b824304761fb440a87e90a66204c1d685c50f26171c40884d70c621ba4328875909b716ac31440cf844e028429781070d12042406782e9058a0b0c16487e30fda1e4c2b288130c1615ac3ac84db100a172c7a8460b85fe141c31385b588da18a22b0c54b0c15136e08681070e2a15bc40584db0cbe1b0c7d744db821a041c38a83ab01fa18b432d8ff70b9a2042067c227014214bc08681070e2a011407e810905fe141c06781a303561f8c40985610a6a159c2b2880510161e4c7c783ab09b6189c31887591ca9033e11380a10a5e0434083871505461a2407e8e0105de197432c862d100a033c29b8814819f089c0508107019e1fa4344810d0e2a03f429782a31c02197417786590c5a201429a88130cd2393c33e8e4d0d3e1b7c17f85070d4618a42cb85b5101e12c41fc40cf81fa089c050852f0546380432e868900b2033c04943f980b638cc18883f88d47089c15180a1008a041c08482ff060a1d6440b86b90c3a166c2a885970fd23ce46e7811b0382061c0a282708c5b000c1d586198126185e060804c8a5f041c3218641102614cc40a40cf820e089c05082ff0a0e033c31f8f4f102d033e113810701421a2408687150006201402c81d90546011428580fd0212143428382ef0cd238cc42680cf101e0c3c18b8993070214bc2a485171d4a164420c40cf9c66042408583db096201cc71880cf1cca22ca2dfc00103523ee404942278212089c3e784d98a0e0bfc7a7446d8bf2389a113c10702121e2c1638689054a089c3e68243088a18fc084810d0e12011408380fd0bba1b2436a86e11c9a068c0d587a70f961594316879288c7075c2e68e38844f183c34482270c0e0114084810d0e12220c00180010f8214dc3cb44298002220a113c10702121e2c34480450b8a1eb4023c0750c6a241a022c10905fe141c2f38627008e089c2df85c50b860114214826d04de1a2423680a11e5e1f243d6807b08c511b6083850705fe179c31388170fda204403c8463920623e447b861103a2151c80089048853041c28382ff0bce189c3fd885910a6212403d89030c22177c48240458bce141c17f8627020e03f4085846308e611b426c86130c9e18fc02280a30c2e1fac3fc843d0d5e1a8c21440458c7e041c08680fd02121dfc38187ab0f6a01d411b82cb087a10a448186a50d4218643318e4f0d16011404844d9820e04243aa4227808e141c17f85e70c4e041c084822709b21d5605380a50bda1e4226cc10d021219e426c861701461c0c1d683a70f72158c3d844d989b2184a368c10d020e1c3c0d587fc8cf3041c08487ff01461eea327c10702123d1230bc10d020e1c3c1d683a70ffa158c3fa4613820e0424085874b01461d5226cc46d08c603f432742ed9c5a030404742278bce011c28382ff0c4e041c08482ed04da09741338613044e1f340508814844f1a2408680fd0212190412184450bba1b2436886d50cf21b0c72686170c9e377c05084dd09b203b438487c70f92089c0d1856f0b9a1e7a6efc10d020e1c547d781a3102615943f14617821a041c30b80a10e2a3ebc1d388130ac6202a30bc10d02121c247d783a70f96158c3e3461384de141c17f85e70c4e041c08487590f9e184c30b89af12e620ee2a38e268eb3028425a88168d13041c084810b0eb202843a8464f8c82090c2228f210bb90bb6086810701fa042408587fb0e5e21643db876d10ae18fc25a8243088a177436886d30d863ebc42a8563109e))) (q (q (ReplayFast.packedGroup 6 0x244c488856f0b9a38e46dd892308de246a026c107021a013438b40a18216041c3ad823704861fbc2e2881c8093011408381090172043417f85070126189c49680a1014a205c40087170bde20842b2804900961f92052c1070a0e0bfc0498627008a042405c892d0142249c3088929018a1fec2f480a51005031608385ed0bd62064052c55d1c4d02863fe88130bda206a049c63501e50126083856309b22032023c109020e011405c804700921e42025c035116d012628382ff0c4e150c3148109020e042c3a480c30b4a1df43c3807300ba233a023c10702121e2c3bf80b9008a183c2f680a1125901160868107021201140258047014e029437d80490f1a06ac1d68093018a1e4c1648226818b024c084804b008e029c0868107014a1bec024878d075a190c07e82ff0a0e03147d786c70ca212a425287910f0e189c31485f90b49033e36b861e818b0424083810b0e9210f422287890b861e3a049c1090096011c05280a7020e0bfc2838093054a0a843c8877d0c52030e2d985a68127011c02580a7014a041c08484d10f26133c3c2856f0ef60b140858749099a1e242e1878f0486043437d80490f1a01361d681ab01fa3682024c04b008e029405381070212012426884cf0f26158c3c240498096011c05380a5009a0124083810909b21e4415284a90c7e043437d810b0e92011407e865109ee1b7433886630c3a024c3c080031106028631a86068127165c0268107021213643c8810d0df6042c3a4830305fe14c429a878f0eee090c2cd8001035209043be8093021e015c10c404d820e042c0848749088611143c085310f1d012602381070096029c052810909b21e44152863f021a1bec0858749008a03f427983a707561e143c085630ace14c43c9877b0f1e0b240d182431bb9011e0258045021a041c07e810905fe141c30980470efe1c3c061804d0cf2090c02484f3075a0e9c3fe87f50ac6159c7a787930fc2193c16781a3055a3772024c04b0c26013433c84450486030c0838109008e1dfc255810d0e1e011407e80490f26134432884f70dd2196c33180a10c620ba4316813d0fe2000429a87d28093030c0258613009a19e422281070212011c3bf84ab01fa033c27b86630cb619443698243021a1c3c06287f5047e159426c87e10bb6193c0d180350b3218b402487f704761fc211fc107008e030c0258613009a19e422281090efe12ac07e80cf0ca21b1c3fe86d10af504f6331865b0c31033e02381070096133c3fa80c58ac6028602386d1020e1ff40258613009a19e4222824302121dfc255810d0e1e011426c8faf0c9e1b1c36082ad0cb219a436b80c50d72165c2cc859b0a9e15443fb87e70fe604f479c404d8186041c023804b0212033c02680a1099a13443fc85c30f25030e0838047008a042417f85070c7a18fc43287930b6a2002026c107008e012c309844108861fdc3f8823b0a621b4408387fd019e043438785370fa600040268659018508ee083810d0e1e04243bf850d0a0e004400a8e230fe5033e083810d0e1e0eb41d587fd0a621fc2050c04b020e0424023877f09560434387861301fa194435684f70dba19c46d1869b0cb6198c05087fd0a6614c43e987f1035208fc31640a18096041c08480470efe12ac086870f0c26011417f850d0a0e15e40d580a10b2e18a432786b90a9e15443f98f39019e1fdc09e87e70476386431680111c461fc209ec10702121dfc156810d0e1e0c0c17f813d0022192c02680570002086408d87d2827b0bfc2868507060a063c1c4851d02360c5c29e40cf820e043438781090efe0bfc182805b0b3a1a3c3f38011031e043c08d87d3000208fc09e40a1820e043438781090efe0bfc2838fb7100218a42d485ab0fee1f9c11d82a70c5a0fe2023c10d0212012c0518703019e1ee41d681ab020e011c3c980a109a60114113c6311d061b9a079c2ff0a0e150c7c740cf820e042402387930c7a0284086804b01461c0c2698613008a1364318864f0c0e1b9437486eb095226c432680cf0cf214cc2148794819f0434084870301fa090c22285db0ca2186c1d38e4d0f62068c2b387a0808f0434084804b01461c0c02280470f7215943d080310c6a232a023c1090096028c3098045019e19e42e280470f55033e086810901461c0c1d681ab0c86134c30980fd088a033c08482ff0a0e12a43de86270bf2042417f8507095212943de87b30b4a18a2067c65101871b1c2bd40a1821a042402580a30e06184c022810705d20b4407780eb059a0b2c3c987a10f5615942e287b90cf20eb43298001025e18d44ae404b820e042402587fb0186215405082d1059a1e4c2b288388143042402587b7020e1fec061885509b23cbc15684b502161db40508857088a090c067810d0e5e011407e80f30f26137c31886e90dd6194472683a70346213c2b3883881e7043439781070ff603f42b285631072213c0d184dd074e1a32062c6cb0bb5030e085804b0eda028442b84450486033c08487b7021a1cbc08387fb01fa0bfc283830503560eb41138f2f0c4e18a42c280f3018a0a9c15580c3018e2114418867b0b660004414811b1b82061a079c1070ff60424168846d0f25031607983ad03561a3417780c5019219643308e2d01d2023a079c1ab01e5089e0d5844504860ab411380f381e603c407682ef0cb2) (ReplayFast.packedGroup 6 0x34434381591e920a6227acb2f163a2cec59881e71d1a2ce2279cb2f163a2cec5988b3d09e3079c277c26b038d137e76984b38a261444259835489bb144c2888e931ed904760bf811c89b70dec14f44d99eda05fc14e84ff0a0e128e24e800088db108c1e343ad84da071a1cec1b1004d016623683ad0a26074c6f4822d094611041ce80588947134c28981d3045a08ac6f4863504f20a9c2518e6d09af059c5b344418a22110202cc51105360bf417f8059033a0dec1cd83f906ae15dc31c849c89a722e41fc8b26873b0f6c1ce8b6907ea1af457d44d195f60fd45b4405985fa0ac4159851106a6016401742a789220a9c259c37b1d9912ae77d84188953371422b844d0651128e45e829d073615fc6d3446d875a144c288846d0c6a074c116839b1b4e15dc2bf819c8943059c702446d8a220f0428981d30456118c1ed843d073601bc0388e9906ae371406884fb093911061cd844106a5118e2888443879211641aa844186b20c5221ec3e707d22bfa1fcc511073610d419483531d320d5c1da8fd8873b144c28884931c8e3fbc1ec839d1ee210bc6fd43ad87f214441d688c5073610d41a9842986520d6470843f985d20f041cd8dbb1d320eb42808f6509390eb628882ed0a260eb428882ed0a26056c7b681d1033605fc17742e98a26144431a828f0c0a0ba47b643d18c920eb60e98337850209d4177c22b05390bb60bc819902ad0ba630684bb1cd1030e0618eca85cf12cc33242e58a423dca168c335066d0b362c38eb48597146c7a64049888a0122164c4b51f6d0b1e28f8e2885570d047ee42a78a923d2a152c58b1b5109f62c58f5c84e70a3405e409b8216026a132c54d06a9090615e8f7c847f0b94277423b898a3d4a11bc54d02b5089e291831a834b132432341a388b2108c1ec413d857e1304313411d8a9609f2079c2f5060208ba062c4a309f2128205cc1ad0339024e0d2857a80b30ecc02a404d85fe141c314404984861772023c6350c1901162c68db680030424023810d1b32011c7e2800105fe0c1402681870092011408381090172043428380930c4e24b402c80c501e617b42f4873281e71cc42f78746818b01640228107021202e4496850705fe189c02480011222249c062810d0b1e160c489892904d6184439840c58092011408381090172000448889270a160434283810b018a24a4308870b0e621be413589131b92118c467841b00b61cfa062c30305fe1434283830505ee148428b854512360e042378923080e16dc2e183d080b301140838109017224b428382ff0c4e01240008911124e0434397874104d617ac30889130e8624a42c4852104023d5c2e285b8809b01240228107021202e4086871f0e4e024c0264047809201140838109017200044888927021a0bfc2868507060a222c0c5816b008e0e148018720808f041c08480b9008a0124000830505fe062c4938911111605ac086871f0e4e01342f386fd054612ac02384d3058e042c37783030686152423c86ab0d0219ac13980cb0382015c02c805b0e361c947728212809b043417f85070c4e24b42f687288093041c08480b9008a249c0008911021a012408381090172011445b8045020e042405c80011222011c018814a800300040798107021202e402280a1009a043417f850702ba00bc445811d00261f0c3d780c50bce17b431387c4823b041c08480b9008a03cc08680a1009a1cb439c80c5021a0bfc28385e70bda189c39d40c5820e042405c804501e60434493815d005e222c0b98909018a0bfc28382368003031408381090172011449380a1009a0004496813d0ac100062a38107021202e402280a1009a031407981a31212000428382ff0bce189c11388351056047428b4227818a041c08480b9008a249c3088d97125100060228107021202e4050810d1b36222c07980c5009a0bfc283810b003e00043b5876f044e08de496854b0ac238fc314422785fe141c08585e70bda189c3b84001800221ba0d1c10f01e60314083810901720114050804d034615844969005106620d42f6882e835714642ef8538835314642ef853a8347041c08480b9008a249c050804d027b183c2ad40f38a0e0284286838101e6147c0628dbc81e70424286850701420e14086802702ba041c05c8045124e031402682ff0c5224a42b0892d0c22156a062c107021202e402280a1009a246c4938303021a0bfc2868507060a0bdc2c585830b1e1634313892d1252244c491861108de217c1c28d9b1212084442340a582ba0562050c39b1b750136086810906b2400c0178d9b2009012e1ac8fc4809305740b580271115011e0248635008d01260798047820e042405c8045125a249c0238611125201242a8854f05fe14342838305009602843fd87f30fb61f842f4804d1005028608382ff0a1a141c18285ed0bd620243ef87e3103201362b5856f0b06145c28f8521070236ec0c3404b820e042405c8045125a249c0238611125201242a8810d05fe0c140c880a10bda17ac38a87df1032012c026880a814306440838109017201144968927008e184449480490aa2043417f83050ff61c3c3ed85e90096200c3fa804d8ad2160c28b852102b6061a023c107021202e4022892d0a0e0bfc3138049008e0c0c18282f7102e20042f782a31042028402682c50586098c13287e50fde)) (q (ReplayFast.packedGroup 6 0xe021bdc1870ade181a19bc2b91f9a0364288839509a50ba6289822d0ba50ae606c851305b20c2c17185f904220ae47e9863885730b8c2fc821105020ae47b285a51fc90ae614085f906161444174828f05720dec2d3850b064b10643b942e9850214440ac817905d21362171c0d90a26195416cc251048a174a15cc4bd06a5036618583370c32036419383250bf2113416c80dd01a20ae4180824d04a2061c2a08de10cb200aa16cc06d1df6106428284bf1dd10ae606c85f904220cdc30c844d064e0c2c7e985130a220ae41ed806d01ba10c421b829f0afa15cc2b88da70b9a0b8c70742b981b217e419b8619064a0c9c1858fd3062a0d6415c82d9053a171c32b8541089610dc1df804f053e037477443bf80520efc06e829e8caf06e40df802a8b8f37fc0dd802a877b02e47d442d98a220b5416c857685730844289851103ae171c15c85cd0afe15c215cc1870286181c01583bd0a81037e2bd864681b30c2c19b86191fa6144c21e821501be0ae410c8301049a09440c38313086210dc19585410afa0a7c06c864e85730ae415781d71ee202d206fc215066e144c32a830105f609140c381d70c9e0acc28280de8cab17e410c4619866e14447e6832706ae0d4c27086568acb0e6c1a943378616186419b8325089a17e47e9863904220bcc1268251048a15046f085650caa03440368029097e19661db83808cab166414c45658a2614440ad85650ba118e628881f50502169e176829c8503144c288828103ae0b6c0ad43378c320cdc0ec85130a22085415b8219049a094412285d1064a15042b285a6856f09d415b81588c33144431c8655064e0d5c1a984e10c32084418186578862136a30cc5110a2607d432b86531eca3f9414686191e01195e2898511051e3b9c2e681d68cab18e42898511042a086412281d7051e0a341cd865386ae0d4c27084b9093919461cc84da8c9f009c73f802c866f2c9c2bd833716491136127844d1b89192e05f80ac8bf30ae415b85f905fa0ae415b8055004d135e26b81188c8f2c94321cecf165118e615b82af1ed918c630887748c5f18442fa45998a261662316c28d02b1186e0b38b2e8c33075c30bc2db05f1184e31a8ee68c1b09a40a645e58bc617946e2460b86be0fe226bc60b09ae059c1f38b488c172d9c1f38b6c81bf037c2638607830e3baa301c3811dd117e601683b9004d136e1ba84da89a33d54015443d887a1342159c2b301c113a61ab8fef09d117be27c84fb084117b62828509084117a631a86028bb7144407d823f05c215da2e5c4e701ed16be1ea85af07b116fe17080fa8b6b042c084806a8b6306c402a459b8b362bfc0f28b528b5f12dc21045ab8afa0ed42a045a9816a127a2d3cfb502ad16960bc829c8b37079c0f68af48b3318d42e8457b96560f9c593456f876600aa2b4c45300d5153e25b84bf06a9026e19d857d0136371412a8540883f144420f44d387363a641ab8329083f0cf4294829f09ca15c21e8c08500dd0e561ca837506a50a9e147864880b30a9408e8f9d04f9013602c804d09a6107c15383db0a2615a41e8842f16cd0f46289856f085e2d12153c41f07a20a9c2b58ecf16ce10d44e98137118e144c1898f0d06562bf419483d507fe10141cb839f053d107e20f854f07a30f445b1454f854e15ac767857b0a9d137e26f81c48af70f24237847116de394458c456f82ce052c09481148ad72d8427acb4302ce074675089ce809b0164289851105da134c02683db083e07442178b6883a30f6c28983f509ea07442b485130ad610bc585456b8a2610bc2958b4e8ad310bc59b441f87b60f9c21e8b6316da0d7c1fc86bd16350fe62388346809b107c02683d19d9e2db2026c04d07a215a414443d18a220bb42898ecf16ce231c1e8404d809a0fe42b4cecf0a9f2d442958b0c809b144c026853d1d9e2dbc7d58b188a7b0a340ea404d8a220bb408e804c883f2cd45b18533083e2d32299c1e71e6e2c2220fc8c30a220bb428981d0883b107c281841c89a7144c5928b2b16523b3c1ed83e7164e10be21a83d4866f0f24289851108b211bc2388b2d162218d4149860c83a3074c19b8de8809b18d42898511051e0744026860485df0f1c10d8423054907466d8828f03360bbc0e843f987ce0a9e59a82899d9e2ce202cc51300b20a2426985330a7a153c21783f9054e1546585852b844a398a1fcc4d30a9e14441cd835306b20c541ed83f509ea0fe45a28b6b16ce12ce1358ff0885f0164144853d09a6153c0f385330a2614442178635023a0a9c2598481073618a41a98da713a20d642958527026e20947928826885f0a242a784d300b210ba2a7c8c907f22da2217c53d03ce110429e85330a2614441ed83f509ea0e6c6dd83531d320dd47c6854f090a0a7c21783d48a9f2dac5b38afb0c222c2c112806f10823e447c4453d917e0fe45a7453391760fe459b44ff84d235fa26bc4d7168913d6085810900e622ca279c5130a2215c429385d089bf086c2e944dd8846086c2ec85d2854f18d4153428980b213cc31a84b308b2125c14484f507920f9c5a48b53163609a429942898c6a12cc24084590a220bb408e84dd0512137c1f388c9053a1794789827c89e7016427f84f308c60f9c5a48b5316e209ac299cb0f0a5f08940e444ff80b2144423183db087a0e6c1a9807101b6) (ReplayFast.packedGroup 6 0x379c2e987590c6e0914117407b83e205b40cf833708e2182c352807b1e7e09a4696419f866e11c43058a5900f609a40cf86b91e7e336a0cfc47100f609a412c826104ae1b3c2138ff91e46089479b81371d42076c097819f03220fe41ad874112ee1e22221c1910e8107c60b684dd066e110c28c85831e460f6c1f4875903e2076479b8bab041e3272221c09f1e46110c1ed83e91a0e333c5f1870f1e6e147469881d90efe01bc0388123024a094c0be84df9b8a140c07144dd866e137c28c85830bbe3c8c1ed875903b2137436744df9e460f8c1ee8443136a26cc68382250a5e3cdc367826104b2076c2138a5d026e3a84097819f0f560fe2221c471088507c628c81f089bb108c26f444384da01ea0f8c26d0fc905b60b681f108863ccc28e85190d120f9c3518c950cc22a7c11281c10e1e328c02680830a5e108c12b82a50e8209f4125819b045d110e2c58f330a3215f426e84428afb08d428886c9149e15ee2978257014a3a8226ec52b1afe09a466a44439a461c3c67c423587ce079c2d083c709ba07120f8cfa7046a146428e83c108c615f422183e907ce15ec35281f10d1d110e2a484428afb3e9c11a85190a3a15240e083c10616110c1f483e70dca1b7c2be870f0d82340a2bec6ab16922b0c3698a32885310a41174235846a118e21885e304f910a61238540846b146428e854903820f04185876d07d20f9c37286df0736369c6dd8ff50afa12041c4422383b201c20b8c3e708c505b63f187ed0a3a1464214899b133e330c6b78d6d03ce046408b852b038a05c40b682350d66088c70044298a3210a23f6c7e30fda1fcc6b787c91a4a1c3c67d47f387ce33ec11281c90a5607141348cc303b23494092817d15c61fbe3308d6c8fdb1514713842987360f0404f85450fde0f9c3f68ff50ca610a23f8ce1106511fbe1cd83c908b236ca3f6cd070e1e34c23f4c26d03911f9e1f38faa8fcb160c73987588fc709b4239807a8cff160c7df465d8cba19fa1aac54906a9181e2a486068dcf03a437347e18202040c03047df888e174a3eac54719a91f4e07f810300f917ce31e863f0be51f3e2378d7c80cb076403247cd8a8a216a3e5c5830bbe16da3e4c5831b791f1e2c78dbe8edb0c541ac876d07911f1610081248f8706ec02a47c188de3f6a3ddc26d0a5d1ee633580cc8f6f0d8455947b5893600023d8c26b0a5d1ebe1368d2e80f701ec1e547ad8bf2084a2e4c5c90ae11eae1ad868c8d430d841a3442b8d4210aa3d3c12d03911e861358d8c89470bdc28382ff0532128a3cfc47119f51e5e1b08a888f2b09bc6c647938a863622041c0e901051e4669285851a451e3e23987868f1b151467c478b929a2abc7bf8cd48f130f8c1ee868c8f0f09b46c54781897e130c774477f82f639f23bec13f0c9d0d4628284fd076a12741a8477b853200023bbc54319f51dc62c187588edb1164132476b832a3b74098812e8eb3177c2dd472182fa364238dc71b0e411d561f386608e9305f409247478b061d0e2ef85ce8e83152c0ad473388ea0d1a398c5df024a04f62dd813d0b711cbe2a48dc68e5b164c6e0472983d23e1a393c54b1c7d1c862a38f7e8e3f3dfc38dc17d1f8d1c5e0ae8f2c8dcb042c28382ff02120c0c28588e908321b92387c2690a5d1c2e0ca8e408e130cac1ed83128e0707b41fa8d808dfb0fd45d946eb8a322db2151c2a30d751ba617a818686ab125c1aa4073817e01ca373c08500fd1b96108807285c7021c17145b38b661812370c2bf0c091b7e328848b0902037a03dc0af00f60722328c3570ca20d5236ec2db033901e60318079078d07c60748269015218340e481c7015e05ac10f845f03e11b5628c8cda8da70dbc368c1731cc91b3628d8bca8d970fd418a46c98a3233e2363c1e9038d169628d85a48d8713ec07d46c182ce1832344c51d0d111a9628e86a48d73146468146ab8a3234b2352c51919951a8e28e8cbe8d3f1464619469b8a3235aa347c51919511a2628c8cc08d0f14645c446858a322f52340c16b029919f628c851d198d19ee28c8d4a8cf3059408c467182e60462337c51b1a2d19b628c851b1ab519a61b78173004119960b28e048cc707b46c0466186de0c5232fc2bd02b1196e125822e8cb30dbc188461b87d2186a32bc3e907ce2f7a32ac3e907ce29f2323c1e703ca2eda31cccd902e62aa230dc3e7176d18662958c0e8c0f125c1ab45cd83ca045a2e3c4590b4f1b342d145a58a32357a2b7cd1d18f209a469d455383ca3a3226cc5190a362f3226bc6111dc5134e135814c897b07b41f58062889b07a403144419fd20f221dfc63509e50ef61f48312873b0fd46b8437b851e056219bc3e71e450ba61f583c885c707b41fa806285b306c414e40dd8a263ff206cc4e31dfd013602680d90a2603741ed842e8573034403640df89b60a7c1c9835281bb03642208647086a037c78f831506520d642fc837b0602037410c40df81b2144c2208647086a0f5428880df00d20ae40bc839d02ad0ae60ec8fb50c9d037e2898511042a0adc10c8251048a363a06cc51301b20b6417182b903b20cdc06f82e909ae037617a81d9062a0d641de8119022e0574016806901ba3b2c1df8129026e20fc2a989d2877f186c59c42e985720b8c18580d9066e17e41088fcd030e0a7432780dd05d214b4194837b075e)))) (q (q (ReplayFast.packedGroup 6 0xba441c107021202da432c15310c921c6084810b081201b2432c10d021214342838027070921860f3885690bf0c0c17f85b5064a148c10840a189463cfc7d380a090b70f2c22c8eab0001215e09b811690ab0ce46eb47b5816a1e1612b81c68e030434084803f01821c02192c50b0a0e0c922d4cfcb0947140425145378d1e04842d48f33020e140428381090dda02dc24c80b50a1a1a3c08680271fda116417f86270f6a372428581250402072c29b83cd063e1e1442a868f12d626644ce889f131205ac308836f1069215618182ff060a0bdc7f58887115e3b4444d4785932e239c4d788ad131a1c8e1b086ca8e3317442aec55d0a7114de2d785d30a6e0c6a37fc99911c21b2c4c44033821a041c39180330dfe006438680370e311bfe086810702121bfc01b86fa8067041c0848017006600543bc47238e4600543c24723821a042439180190e091ed62c787b490a3140408381090a0e21222d4cf330b511ed62c6858b0f69212e4bf88e103d22662424c499016d201643d808711c11e96148849500011e1608381090f4a00c43c2468f90a21a3c17f8305031620143768daf1fa51a3e40286ed014216442a1868e8ddb140417f850705ee1bb2402c2ff060a20140c5850b0a02043408381090a1a00a46fd8ec5118520162858501021a041c08482ff0a1a0c14402894d031600a47628dfa900b142c280810d020e042417f850d060a062c0148dfb06b21164372834712d51ed628082ff0a0e0bdc14b84990001028628082ff0a0e0bdc0504753820e042417f82f71e7a3d8a376c29b093e0002351c2251db91a3e42882ff060a145c0c585231fa516a6280810702120bfc28382f7052e16a4000462f8a02041c0848507016e02d4149849881430a543da4007818202a2002c84b01420d2c317854d061614342838f9502ba0d64002800710de391c351887c800f001c2a68ea1121a391c3478952800f15344848e470d4624f2002c3050606050c22c8805000e22e44778d8b01d2095c188815b032200e400180050ea5001e086810702160c447508115117623cc002800701d21bb2402c09f08b21404438886910da21246c5887704ae04640ec8804909304640ec81e51091214e0ec85b490970c2c286850707010286050862e909316d443545e98b1617a2423c20f0b6918be08f82ff060a062a248c0b509390d3614a8dc90c5d047e428830b1fa60d340ae83590a16041c08482ff0a0e0bdc424884b023e00042488f3d052a18be2a78e3f08411246000850b0a02041c17f850d05ee211a08fc30b1fa6057417f82f70926124414d862f0b2a192408f85168c5f0c2c7e9849109261164429897312c224444bc826d0c5e3e644ba485390a61834269892c90a7244c70f898690970d640ae885106163f4c1a688490212042c6e485b500da212c08f83cf0a2d2126185884910a621544a98e8b11892156737830305fe0c1417b88b31d16234a429c30305fe0c1417b89711cde2362424c50b0212141c08585b500da083c20c434d8a16140408382ff0a1a0bdc1a685491091214617f8305030d213e1a3814d109b116412b80009097142c280810705fe143417b80011bf60a52424c001108f37ec14d4845908239e477b829e9083103c20a829e845308a42ee409988a6026241fc4bf083520ce41981229073146c29f48338a26074a354c3610629100e3118f9f0806189a15ac2b5053509e613c8f5a88f31ab4354847885b706c42ba42d985b60b62264c4c90c5120c623880aa905706d477e440388061fd230bc24506f6185c6d840dd8a220adc06e4829845607d40e940e380d601bc26180e2904f16240ea48258b2a3a1410d81d310430764031481d896e139414f41998336066240cc8191037206c23884731aad206e6ae84751aa1206663c8c7308de31c240bc817188a30fc2378c3c902f376c23a84731979205667b8ceb06de2aba3cfc79f1a02313c23a8cf48f3f1e7c239846f18991e7e3cf8c548a9f16541eb44478a9e111a409c54d02ad200e40180c49023164c3098f5a8cbf197c05a480d901633b467883eb1741202e4058ee11749202e1fa83e919fd20163248f5b0ffe200e24e84b91fe91ffe3248f5b01891ff605a82dd03ad1fe615087f88ff716540e947f98472393a3fbc58f1b790b962c4820103a60b940ea47f58b0e0f5a1d9c02907663ba2031c08700c513a628d8f32888f111c27445e98a8617a23f9c4b7088e138414f444988920c723f6c29705ae02da224c31f08920f5a1c3c31d0636111c1c347e586f20c6a37ec3e70df91f8e2398d8a8fa314643e847cb8b1e3bb23d5c1651d151db628e8f328eb3147438d4741841e384a372c15d1d151b7e0ec8f368c6f034432745c9876e172419443b1844a18da1a8c3b106a1026e284809a8cff146433f46518a321f2a1bdc54b06f5024e1d28092872b15141ca456981a215a435e40df81be123432846c988460cac1944147826e08942978ea1028e04ba351c39b0a8a1a3e1ab835308b20d641e584230fe118de79b8195025e0444745457d9e260ca226ec33d1bdd0f4606880b484c3093c10840df8ca2120c06f422f8102076c0e2419983320a72111c0bf044507c622c8d8a814b095c052811883b707641e8419f8a3237420b6c51d1b7901ee0f8816d00f6177c28c858b03821b3c791842307b6) (q (ReplayFast.packedGroup 6 0x3fd208fc03b043e047c0c5835f1f8a22b210fc03b023e065e1b0818b8b6a0d1a08fc03b009625ec4a3822904ae14ba01dc2f705fe0a6404585010a0e000424f823703223fd41c5804b0076244c72088be80770bdc17f8299011614042838001093e3fd401d811f1f8a22c208fc00108b23f14025888b0f0e221201dc2f705fe0a6428085070002127c11b81910716047c45b803b007e21ba08fc04b03220e2c720811f04da232a08fc04b0a5e22ea045c50b0606042417f8507060a0bdc14b811f0e5e062c10984211f96087c2fb808b12f2244446c897504da1852045c1090216022c0cb892911d203043d9874b00ba1ea20cbc08b032e199446741978212065c475861581820fd43d945f78212263c4b3891711ba07a404580c10f51087e10f82cf9f8a226210fcfcb023e142c283818b08420bfc18182130e5e0bdc14b82cf1f8a087c45742cf821a0424467888711d6235c392802e843f22c4389889483170bfc17b8297020e042405a872f00960bfc17b8297000211640c5808b10a6071a0cbc04b000214bc22c85f51c3e362c31f861502c217dc02580fd029e3794167821f032d1cbe17f82f7052e000422c804b130e2584114891304de362c45f471384d619961fa81e91085047e17f82f7052e041c08480b505fe0bdc14b810d0212047c332871300522252389c08b0e251cae01488988e2704340848713005222c2389c00108b2071c2fa860f83b2183c33f466592f6189444b411f85fe0bdc14b800108b2047c4c38961122609bc6c188db1c3e211c0b28934823f000422c804b023e062e4bc891104da362c45e411f8116047c48b801105fe0c140c58665124d047e04587131326047c392c15d1c3d1c4e045800108b2004417f83050316199430681651282360c6c888e68ccb0dbc0b5882e823f012c083810b131a05ac0e487db00ea1d72045c26904d624b2025c04b11fe022c1ac810d02121c4c3328903200a0d9408f466581160d6408681090cc91c4e47f808b06b20434084868f0ccb00bc444836512050c860ec882680b7127400082650535012e025832100b6241428f883c8643016c2c189048097012c444808b11e623ea025c04b0117022c47f85450cca222445a83211cca21b2190c05b120a0c847cc88ee8643199419088888e0b05940a54665811623fc08681090d6e23ec312c72f1f89022e1a1808b0d1e3f1c312808b109e23da312c88901162c42251c5210f89047e6cd88888117016c482808b1ba20d0c02d89050a8e145c3e885870c5e128a045c05b0a32241202dc303021a042417f85970116016c444811f1b3600a47e3821104320d640028f6511f623b443886b712020fe447f411f80b622240868109023e3f1c4d788fa80b722d4332805b0e0a23ea02dc6650c4a016c1c5808b03b221c448083c908b2000412b81c711f23724477867911ee3d946dd89b111d91bce084810b1f4919961ed87730c4b26d4045859706060bfc10c88cd0cca0f6c1f583f5120223ec3128e1d11da0d64060801c8ccb165c181808b05fe084c02d89b503b2142c08681070a0e19947b2862511ee106c38980371e86240a312c59705fe022c1818213136a0044086850d0a0e02343d288ff120e1894481838506ca184439d405b8116016c37987250b2e0bfc18182130a0e142c20d84210a46165428b8545120638dc47f47258de6372447c805b01160f6c0ec872511f610243c289008e4b016c1ed87058cc2240a2d4c107021216a405b46f38de623bc36c808a8de723bc190c1731205016e045859706060bfc39581090216016c3da815d136a0c843cc88ec8643165c17f808b0606015c109810702123d94347808d120202dc1f58ed280b726d4086810902161dcc46683210e0a1bcc02d873c864326d43b988cd0b2e0bfc04583030426043457a832101821c944768f65162323dc0b5890295eb26d4086810902161c1c03683218116165c18182ff042623341f583f5120223ec7b083211c351ed603688cc8ccb1994466479d802e1e722dac4591105022e04588fb0f6a16d436588cc8f6b022c47d87b511e70dbc48147b5811623ec0868109111200a4397c0051f8d1c0608681091b36047a045c08b116908a6083810901690236249888281171cbc48085b5119a022c0f481ed11f223bc32487fb1bf2148c0928af504ae086c098815d111208a447680c10152006c018812f11e5022e42a83db0b6a233404588f9011a222411486659b0223b2114c8890b6a233417f83051eca23dc33288ef0a46062c092408d95ea23bc08c815d1f8d022e43685b5119a041c084808b11121c043da88ec811716d4466885507b6071422681c7011602341618af511de3c342d08fc104512bd6084810d0d6e148c0928d9b0d1d26d601f886c933f0cac70d472f8b6a23341f581070212267c47c872f11da26ce76980b68e5f26c428d8fab0e5e241a4d8cf2311fd267e2da899f119926be35b868e933f07a41f58785879211643c2800090230a3c2a587d11021266e48b88c11b1623ea4bbc593051e075a4aec28f1c19248e49e8dc911c924362a38e94905b05940a6480786c20d123d1c51d1b691cae3b9821880670434083810900661cac403882d00261e8a403c031006a201a484c459068e0d241c580328b53124c24b85a8823f3f1c08f8fc491a707946c0489b8d1e) (ReplayFast.packedGroup 6 0x1c00a80050a1a141c7e383888067021c02f4015802a141c286800700220e2200ac899021a042400a8d9b12ce3f1c0ae88c11d16251a00ac937021a04244a380271e2221e2003c10d021200cc395804b006600ec0448355122e2304074801505fe0c1417b801100b61164000826504ae061414a8dc9000e237202dc033015225ec01988c1007602241aa89170096266c13489671fea0e2c02d40a98066230401d808906aa245c00a815d0152266c060825711ba37247ad86d9126d0056019803b01120d5448b804b002a03a446040898066230401980fd122e022401d804b01d20054347828f0002012c01980fd122e03a400a868f02ba022401d85010a0e126c15381d91f8a226405480c111ba37242fb401580660434084802f002a226207ec03b0112041c0848e08811300cc04488c102ba3f1444c80fd1cca21e207ec03313123f1444c8365131902a6054804a811300cc7e2889912f60434083810905fe0bdc00a80fd12ce05d40448917052a09a439a8f3a811300cc4c48fc51132005407e897b009626341b2808900ea01dc42d8753131505d6019801501fa16d44b340fd806600ec0258f2d118203a448b40ed86ca3992019c033007615242b2405b9b16390412b84428067016c019871300760064076803306060434083810905fe0c1417b868f005e221c07e88a91f7626ca07ec1090076041c79e40ed806600ec00c868f0e7a0434084802f00760c0c08382ff060a0bdc79e80b5064a095c6c886671fe222b2075cebf1de900ce019872f01d500ce39780328033041c0848f3d0c5d005600c80148113042408580ed0e9900ce02d803b011205d446780fd11c21a3c01988d682eb00ec02d808902ea1a3c0cb896b132e05ac0a585fd006200520cbc68f032e25cc019c345068e0e2c22c80330002064412b814e832f1a3c18282f71c6e0e2c0ce803282eb00ec02d86cb0a9603f4713892881fb041c0848fd08113041c08488b71fa2230c04488bc81db0434085875f00261bc2044c34708b2231c000816b1cf5016e01d805b0112065c07e836101da05d445986cb0e4e23220bac3610096041c08480e90f060304473860b11ca164476440fd8096238446180c1015303a4054884d023d03b607688b91166230c6bd88c681db012c083810901d200643c18e65018221aa075c6f3062900660868107021200643c180130e21006608681070212006400b86fa8113016c08381090d1e0b3c0448d9101d625ac4b9893306c205cc795834681d73644083810901d60d84350845908e23cac7178165127903ae084810b132e24e43308fb30cf102263478109011203ac470899701820dbc0b5879a81d7027c083810905fe0bdc1b086a108b23cac000816502d60a54251894081131a3c025810701fa0424085886312d6235c4b98361018219843cd8783003a1d341f783f3068a069c0ba80ed01d60e9c04442cf8d1e016c2858507032e1084167850b0a0e1084086810911c2266437f80c107ea1e7438342cf813e0bfc17b83610d4211642388001052a153c47286cb1349065e3b9805b07b6198418a8361132d016e181810d02120bfc18282f700b6065c347873d005e227c0a682cf0cce059c45642cf821a0424017803b110a027c025850b05fe141c17b8d8b08b211c42a18001069a22920cbc05b009600ec0868109059e366c44f88851b1611c44528591032d0b3e01d854b00b6012c18182ff060a0bdc31288850cce362c22c8001051e225c6bf8e27115d016e01d825700b61cf41678fc511090b3e7e28f9b0a9600042808507013e126c17f8305059e06440c78154859f16440258e41071610d46d38635065214c42e741979d9222b202dc257000211640868109028a1a3c0178615113d00ee24882cf0cca1d2c01d8625009622c444f84750eb900ee380803b032e0b3c332874b013e012c02d826508b212443aecd8b11091c0631282ce80b7016c086810905fe0bdc44a829b005e1c04324815d0db224ca3a5c665032e00ec3a58f651f8a22523a5c6650e260b3a39ec10d0212226c44a47138c4a222a332c5010a0e087c389849f059e00ec39e891b125a0d841a3846f0cca247a39ec21f0e2600ec16781070a02141c24f804b02161cbc3a586650e6626ac238873c8e9700ec167821f0e261404283849f0e5e26743a589950a9e0f6c33089968e97012c083810b08e61cf61e5880900ee1dba397c36106de265a392c4751b151c4e01d8197043e21447b2896b059e0d843328459032e087c01d8f6512d61a8416746659d7e153a02dc50105fe141c17b805a859f065c248803b12ce3d94167826508b23d944cd42cf922e264c4c484751335065e0cb8665059d0056086810702121f743bc80150e1900de01b814e8ccb065c248814d0b6b05ac4c641978b6a199438988c3028a065c37647138cca051434785b50922053c0c8819500660e2c403894c8ccb00ec24885b50a8a05340b2816b0f9625022dac4910076043408485b50cca3bcc01746658b1e15140a688ad02ce3bb444645b5828a0434084868f0dda00bc44f85b50c2b0d1c1af88ac8bef046449b449184ae00040838109016a1404283849f043f15142b2418b8182047e07480aa8117000428081070212141c248403b820e042401d8fc90076047c045808d009625fc297894c8117022c01d862f0736))) (q (q (ReplayFast.packedGroup 6 0x1f4098821b0b72257c11289428e0f1c1c43a470d87d21f82383c103020a002409b89428367150c6d3857703661b72380c1ff1bd11bfe16982dd0169141e28382e101691bf62378d848df700ec08486f7827e048234ec22d027e00ea34cc5930d3116be2c684350b5d18760f28d4707d234e21fbc61d0d3a0fda271c4e3075e012a37ac1771f2600ea2dcc1ff1065016e19c851b086a1634194885500b60f62260c5df0b061dc426085b8820f0b4c0928123048e041a379c4510fbd1bc6228827c8ddf0bc417e819c8d330a3c0ea869903ad1bb629181250242076409880631c0e0f6c4cf42558b12147c2dd82c700de095422b41af835e050c179819c8d33091411b8f6d1f22022a347cf7b03323e12333c03f06ca17f2332c31b063a0ebc14e465f8656003a32bc35f0f2d18be05b850d017518960688e3d0a1a02da30bcebf07a9185617e83010421124e24b8f8284cb144c249826507b116ce23f8ebc84cb144c288849304ca0f5a2d6c0d1076516662898511039616ca29ecdf50b5a16621d2c1d51fc6022a1c8c5931c1608a429e41b183623e8a049c3a501261a641c845f78532085c16a8156857f188c15f8f8a8b6b05ac08c45a987ce0f1c36483128acb0b4c083454997323c140c445378b0e0b6e20583d4837f06fc16d450f8a223852286c2d701f5142e25f83b50095141e15782d5007514060e383c90b3a17d226ecc2917ee079c60a44db8676012a251c3970095126e5cb816b14dd12465c88cb5198e0fd45ca40cb9c42032a224cd0f03ce34b2223c6fd1a2e0fac5d744438c36346a20fcb8903ca31b2206cbd503ca35021e7cbcb0cae2f621e2cbc503ce2f8a1d3c16515650e1e69b83611a7d0dc6644816718c10d5e69083611a310d36127809686971024168405b89c612dc1fd804b00b63a7a19fc46f0d410c1614681d6860709ec32f42ff9ad6079c65f42f985f2283450b81e913b50be617c8a3f03da278217cc1e703ca27aa023c58b0a86011a17bc3af05cb0cfc18d40d987aa03641ec40818a360c6c1be808085b30bec12680e285a30b441ea400180020b92168c00108910b3e00082d8833300040cc429f80020e1a14ec00110810a56000884484cb000422342298002185a0d3c0011039065e00087f2830b000426e40df8002037a0c0c00109b505d6000841e80b3000402c410d80021032085c0011ed104260008180820f00047b540a180023e02046c00105a1022e00082f88103000471d4075800237ba02dc0010a1d012e000829e8077000414e402f800212dc14f881d09c6173c2968328800b000400c80051b3900661b98352800b1fcc1ab4001800211640cb400180020064017868f000a0434084850d0a0e146c19c8027070a0c6a00cc019005f00ec00281090846041c05b851b00b5006601d8005020e042431780b7016a146c19c885506360f3c43285168003006401d8001011a0014084810d0d6e012c0ba8081034e00bc01f80870b5200ec025810d020e042417f83050216382404583cb12e22394491806b1b9205940e581850e3a01d43864081807602340028109021a1adc18182ff060a0bdc1e588a8805f00ec0468175007e0434085803b0dee125c1e5803b011a022c12b810b021a25c477986ef02d6268200cc03b00020234084804b02163d940d3802f0032020404382291d5e01aa040c081009500be1e58980803300ec000808d00960f2c1128952800300ec0008019005d00060178001014208a4347810d0212042c035806d004e07641ed83c512e22294132867912450996002810b021201b420b806b06060bfc42f8537042108a61e588e48143004c01d4001805e00ec00083cb118a004e21a8eb2800300ec00083cb12e2125405040018d1e004c12b8fc70001004e02b803b021a041c1148495002600dc1a4814f006a1c52009c04b100a004a114c04b034e021c03f80370796265201bc03706910006347803b060a0bdc00084950796265413288a4834f0f2c43e402f800a069c438802f00760a5411482571eca0b3c4bf81c710960c9621a82cc859f00ec7b2804b06920e2c16788770a5e21ca167c04b010e3a1419282cf117d0c96025822511760b3e21a8756852b00ec11482571eca012c46d852f11a100be002803b034e21c42858501020e143401788e1052a37ec4438feb11cd0a560d3802f000a21c43478fc7110e2384459830505ee0992017c68f034e00bc46182951f8e227a14ac10b000a043443d804b10e2201401f84350de9004e01d850b0a02043408381090a1a042c6fd87510dee1d8c009889e805f012c01d81a70a16140408382ff0a1a0bdc01780011bf60a5c2a783db104a219c1a3836510fd00be025868f052a021c0d3868f021a04241a3834906b20e2c0178435021a0424085874f0dea1d843ab801311090a560868109060a0bdc434834706b200bc4338265833a24220d3c5010a0e12640cbc883007505d61e588c481fb0764447405b86720c6c1a583288077016c2a1803b000a02a62c78e948143001417f85071e6617a428f862881130fe474d8f2280b7016c01d82ff05ee022400087f70535022601d805b0a02141c00a849e80b7146c002403b800a146c28082ff0a0e0bdc050858d00b636fc79f803a80b702842c685170a8a3ccc376403b893e1dea00ac5451b29001e1b886ac800b) (ReplayFast.packedGroup 6 0x1202051c39b0a8a391c5f383cf18460f4c6dd834f0a9e1fd4219842d1ebe085c10f8c210096307c30884c7098a20043de80a310b11206242878087ef0e6c2a28329085a36cc1fb835288f7044c0028c1c82270b54089408d803236cc1a9848508f60234025842d06510b561cd854506a60e6c21a83291b6612140c2421f8ade087c137826b18c9087e6ec8c5882270e6c6d9800505aa12341cd83cf0a8a2d646ae8ced043e345c6c6825719da345c3d88d35148636546f485db03b202d408980bf03fe00cc5e4421f843e120416a4265891a12e413287f68903290c676848d0902095c146852f1a6912065ac83591eda08dc0ae819b01f602d412080d11cca2b5216ac39b043e12e422c83cf0a8a194c2e5849d065213f427d84e50aee15c42bf800502ea14d46398b59071235746768a4301d20b547c68f15196a04dc3eb87d90bd6362a16acb5901d2067436e8d1705e60b541378dc50fd5118e0f88f32879f0e6c2a283531b72120424583cf08c6012a1e7c3b71b4d0e761e7839d1ab20fac6af439d87d20e7236bc6d714391b666848b4b032a337a36bc9ef144601ec4fd44a9849e12a2089cced1a2e290c65a8d59026e044a362caa507ce2a72002c3390a36001418e467983ca19e2002c54507360012106c20d00751ae60b386a48d5b1b643b846a586be156a34fc203104d12d608084b51e0d1a6618e883f06350a162888593050a383432482df0b323b9a326c59703d21caa2eeccaf187a32f403d8bf6885f33cc2378cec85d7309c69f807b1ac909961d286990939068e28980830346362a089c167022507c61758171956619342178adf138a2a24534869f159a144c0b8813715ca099454a811703b2075412b81f1008910be326842f0bb91a7e17589c5156621843d4464d8a362b5a30fce91025d17760b88ae506260cac3b186e3008905c62ee8aeb11560f9c0b88adf062a0d741e48e571c063c74266843b047905c62ee817115d510be2ee8aeb0a260f6c1f3842f15c917762cb867a8abb14442ae45a389ca1d1c2f74255840609522cfc1fb1ffd0bae28e8aa2847b18fc1ad8fad0d5a193436b859f0bba0bac11e861f0b45167e2d0859f0552187a31fc63f0c82167a33dc6eb0d4a1ecc35c81370fbe19ec34f86ab032a144c362814e8d3f1a7c35c87db0f651f7e35286b90f661a7c37583b10fb61aaa362c2570d8a045a3eec5111fbd1f6e35281370a261444750811702ba07640ac815704ae0644297867b1e62074a3e2c0bf023d1ed60b28ea08f67146452c4149832a05223d4c51915d50e96289851105020e923d2c5131d911e761dc83f68f3705fc5c740538046014a045c24f01151e662898249049e074a3cbc32b0f0f0e2c19445c78b8e352423a8d3c8b8f11c42398d428993144c28885c707910b0616084c88f0b04dc703465b808e0a9413e828b0cb51e0e23882e8869b095c22c804680f301e40e2409d8a4602741a6820508ae0c723c0c47b00951dee1af8ecf06220f6c19581aa8ea710c4194453b8afe14ea0d3c44f034d18a60ea81070d7d159628e818d83fe1c040c686bf0aca0492283c2f50a0d12ee25d8628805f144c01747198a221c62121c59704851bd624a87528a170e6c28542ad82f61bd202cc2ed00b1032e15680ca84ab105c12a477985061ff239fc73f09c5130628c84c085ef146c17b47718a321dc22b2c2470ac9138e25c84e285db151c176407f80fe25ba0bac33b02e91d0e2ef85830a3216dc15d87708d07113c2c6843506761d0c0d383d8836b06240da8ec283d7059c08a8119029a052c11c81a103ce07ac16286828ee705cc750476f86ca3c2a198c30d095a3adc19840e185fa038230ec269029d12be0f6861c893710c402542438e5e0fac1fa8d348093090c024444596c22d6c1b08a688593126c0b2816714f5032e16484b5019510ae215868a87ef12e4270804a811f12bc1fb40498092111470b808e8aab05ac73241ab8ca215540d54763886a0ca23b0c3d70912012a15bc5950bad09162a3824503960adc0cc815a8ebf257411482a6874b0a3478083a502b107f60fb81fd00751d760cc815687270d847cb42cb86fe012c1c982ca8eaf12347f0466581a2009a1ccc3390a3614e41c9c45110a90c7e1cc8393053a1994046831e8ea70a4c782874f01791d460108315017e3f9a076c17301d91d3e1708f6e8e9b1d345bc8c2107d230ba3a6c74d16ee0fd460e474d87d60f9c5ba473f89f6140c781400390ba1dd4001873e8c7b139c05a46338c7a18ca3a5c4ad0d191cf616e803a8e6b2c8c09b89cc888f329465483e71941110e22384431a511cbe5df8bc307ce2eea395cb9517b6079c5df4727957a1c7656f8167153d01d603a848b1c6914f629e8f328e2b3bc40ff81071be906f62ef8511035614fc0de814280330e4c00c44018a360d2a13cc1fb04f101ae068806a87af0f641eb84330802012a389c52303fe041c0e9450b8a8a0ca428583528b77144428a85ba8e230c740d583b70219169e28985111ca20a440ec85a68e1b14143c0429f876e0a7a275c4eb0a1916e608080ff1061128e2d6835280ff16e44b283390b72259442a88f50b7225941ed807f08460ca43f088d5081e1054081c39f094501fe08180ff00fd1c1e25f804a8b7323d42dc870d11a916e6383893110ea040c08280ff0012)) (q (ReplayFast.packedGroup 6 0xc22d8c4810b57316424d8b128b47011423e867b17da168c3af852b18d5168e21a8635054a09f40d985e30205160661d857d890231022b7c1670adb0d7c75f86ac8acf059c750440b8a32374c2058e2f0bf619422a2c51b079d138609b8f0c89630d64760448584ae05740aa42cd8ab208a6267809281ef0d7c07b4201851e08a40ea40f7862a0d1c1ed84590a9d02660ec8770806327fc63e84e1170612142588523059a0f042a28c81040231fc308833910aa3b045f480990d3212fc1cd8087162a03dc1cc8efb04761d6c6f085670df200c43b342019902121425885230b061cc43e481d90402316c2778c668a8b12c46d6848489c30b3424284b109c2089c70d84bf07b6103c29ac1030a5311b46ce450b8b1e1c4c38044b1989a30f44ff84850962319c270850b048f160c2ef8e27037a20e4123871889c30ce424244b1987a121428d8c4d162a1fdc63e8c5b0937059c745448598e2313424284e10a5231fc28e82cd07ce126c28a858b190212c462d871f1522198463e452989c2121462685211cb21f2464084b118b5138624289ff189a30f4270850b90c231fa270cc3d189a12144ff8137022e17340ec8b83098219fc7588627034a0bec6e544c787b61dc2242cc7113fe313416683c118ce163c2638c7f07ce138461e848504562fa428e85651706107404b8517010e36f462d8b15032a1d942b685a8890b27fc2708c3d0d7e07fc1668b830d7e07641f3848513fd1386270822d045631f42658de904ae142c62d8d8d1629142e16683e704ea00ec17686611521138635f84cb83b2215a263cc6718e2000463384cb0456163c27084c689cb3c7c0de44e1859a0f6c1f4877104062e0a265c58f059a1afc6c981f717060fa4263c313065606f471244b18f422c52254c1ff020d0ade71c8f61056e139431a8efe891715fc01d42cd98f60b3402d8c70859b0c2c63d82cd18ce122c61e85950a3a145c2b28435008a0f5400085a3096e17b418e8eff0bfe173a245cc7b059a319c2ca8be9061610d402283d513fe0f6c25b848b07fe040c24ecf1f0ec50b366268c7b0b1a0b3461e849b97d214746de8f3318b61ec464042cd98f610d44ff82cd03ce215c62642cd98f631fc24d82cd18e1126e4ff8c7b18fe2fa429b830b09172e0c6268c7b0916086c1128c671ec21fec1ed8820891704dc5c18c7b025e17346338f611c722c541ed848b0b46065477f82a718b5122e5c181d9090b018c5f441078ff6041c324448186be028a23dc3af0e0d112e1578296885f10bc675443388de11d463440a38b1a028a1fbc3f708661ebc62f443384d609a464543f79a1e35341378c6a879f11bc19c8da506350f362c685cf034e367a00cc33506a600621cdc4f909f6106a1c4c1e909dd0d4e288831a86a3148c78a434f897212fc1e9431d8096112c2288dec85ab0ee42d8423b8476189c15d888e856707a479b42679852293c0438bd484bb0df411341b18a0a142420d818e833b0e5c2a18601051e15c42bb85810339063e19a831c822710dc24d41018c9601c2051c4350c2d010e2c6834a8083059c002c58f1cd9000e0028003073636cc22c832b0af900161cd854506a60d6418880410736001400183c1022636ca020c00500060f041e7839b0a8a3fd46dd88030ca612e422c85cb09961394194818f0aee15c478b8191036214a42988759008601044f88bfd17ea04dc724812e80872ccc5918735022a05747b680270f8e0acc06d85f68083028c1e587590322109416a82571eda1e6c0ae8199046201046798ea11975010602180e90081010e6258ea11875010612e8267023e04047d580390962010402186330d1a190440f42d59b16312c3e3852f18c9028e4fe8a490f8e175451b821b0fd10016001839b0a8a36cc1a98459090600140518389076a15f2051c39b0a8a36cc0518352831f00140c7406d80e212a4036418f80060f041e7839b0a8a0ca41a88db306a612e41c440038736000c6d9408d962e31a43d08c4e8007023416a830b073615141a984b900063bec7138418830b05cc0b38abe80070234001818f073615141a984b905aa0c2c089848d014606141c48329076e15cc2b881af0b8616aa132cd2b0c2234a20c7c08d0006151428e818f0a2d06b66168d7319fa35143d88d26831f0e6c2a2835309720b541858113091a028c0c285c90711044e1cd854506a612e41e78653093a0ca427285770ae215fc29886dd0ba9028e1cd8545091a037c0c287528093147400a4003800601241cd854506a612e416a83cf04ca1272024c08d073615141a983590091000e1cd854506a60d640468003009313843f84003879e15141cd835309720d6416a849d030a0ca40018cfd166e288c0248ab10862037a024c6d11cca325c0ae851d0141000e1cd854506a6061419483cf1f1a12e404682d5014630c458589f5185a389c2188c2f0302012c3ce8611150e0edc04d8003007e15c41fa86f90b8601243a240a3873615141a98185079e12e416a849d08b20e6c194839b0a8a0d4c16a83cf014608940e481c504ae07647b68237035a06442df812f060602d409880251bee063a051cd491a8a389c2188d47009618441db85f10c5615c2046c39b0a8a044c23d834f011a028a1a7c39b1df636cc24283cd0a15028e1cd80a30ec60e6c2a283b506a5028e1fb80a3067a) (ReplayFast.packedGroup 6 0xc44235846117b203043818d79003a059408283ab088a067c6934445887e269c25786b10d2a09c2061cd3d17a219e43818d1f033e359a02fc149000607042c9844508d229e453384a106be126c3658abf15ce0a3c0ea805f0a9618840618560894305c46da4469829211143508361062a0c4421f85e708d611a471b81730d4a19a42ab83a302320aa42ce84b488d30d845ec80c1003a2d9c01f8a52888b000c56e8bd1018219a46b241498006052422284690c161a847ed8a7a88d311a42508fdb15f1128632085970b0a12840b9836f093635e45d886851b8119061e484c987d20f9c5ea44a197a6128469f4445888a0cdc305867b1b6911160a48003088a11a67ed8a76888b000c2348af907d21984222831488d3000c0a483c907d220445e9849b176105260018471029211a453b8ac907d20794220446988e2192c18a866117a6234c1c3414988e2000c0a48a6514ee0fa456f849b157a1904147872d03da13220a4c4710006192c18a83130cc211141d4866108be11a423880030ca619743318e570c7e237c21d86af0d2609c40ec8f5b04ae0a3c0a48bb08cbb2f546c081d91eb6095c14781491a45194e0018bd31b0207644138257051e0d5c0a4c1650291192e1f483e71d622f52319c28f1eb509c642b8332812307942f5405f8c66017c0488a6514ce39c4534409188b2027c6c182570ffe076408c8d8102e60fa45b3405f8b2611642f38fdb00be168c55f405f88b2027c0c580c11b0602ac12b80ef0ffe076442b8119022e360402f816f026a0fbc048865d04e1190655e819f15c118ce2c986330b462eca319c63314ee182c53d463388b21a842c985a31761124e1b08e6e81070894041435589363512012c35509260094796403d832a00f2315ce27185d185e7138a548787389c610410187b60f0c08040e19dd2038402a46018b263f5a2ffcc1f09362c1a2fdc52b1a3502960f380a51afd17de5158abb026e3f3c68c45db9d4227422bec57d023116c653c872b0ce22f622bec1d90ea115be31a81b289430fa4469447d829a046412b81d91eb5116e0b28e6c883f07b403143e387c60fde35986ae86630574732432588fa3af216dc3091b950a062c38e2483d700c40f5828105b60c942a28c54864b0b6c0f58c39189e1634192840118a62df462884a1121a311a16dc1eb1872312c018828106620b6a1b8c2ed00750cc662a83310dfa314a198c5830a320dc46de8c4685b707ac16d8c4a850307ac14081eb187200c4198841f033e00c41fb841f98a60f9c7678c5087ef311c01883718ade3142198c1eb05b700c4627848118a10a062748c4a83d707ac01882db050213a419882b706e2146c1e780308663146c198428183d6146c3fb81eb05b600c427483f70a360f3c6318a0705023a821fbc51b00620cc61e78c4485b707ac28d805b187e0ce45008247026e321416d886118d10b6e3fb8c5d1e6a320a15bc339048d0a060b38c8a83d7107c14083c1006207ac61d8819056e31942fd883b18b2319463c87b117cd0ade63c8c3b056e31dc22d858f18ea0ba45c088290fee03743b78a8e856f20ec63c8c3b056a2e0448a891917ce0d241e584d5084a0d1c70183a106621e144fe41eb883e0a0415b81eb05b620ec1b880310a8e1bf46368bef0af6281216dc281083e07ac15b803105b60dc437e8c6118da1e8458d437198de32340f38f3717e10b6e15b803105b63b3c2b683db02ce1dc462b86df17c90b6e1fb8c6b0a5e2fb20f5c2b7006207ac41d85b108de163c6de82db06be3b3c7cb83e90d0e20a43b780dd152d0b6e2c78dbd1b0a19ea0f5c03106e211bc495892f18c6322c16d81eb19190dc62c7857d0bee0d24736838b0b520dc22d8cc8b0be232322bec58f056a15f473681671fb62e1a2becc5f1ce22dfa16dcc630ade322a15bc3c10062205c6be8c408503107c1408c7318760adc632843513fa04dc42b85cd03ce2e0429b8c76856f30ec63a858d006210d40228f6101b23bfc77d84fd0bfe16c2140c031083e0adc61f8c8719060a0463482db0b06176a16dc2db18ba15f464281e7023205742a3815904ae35fa140cc8717d6163c64182db18ba17246428dbd1402163c09b8fcf1526037441482e31709037617680dd050200ea2e4c58f0afb14646de42db82ce15b464286110d710ade20f82b70afa163421a86010b9231ac501813710ae17340f38b8705b63222300c4350b1a38e47b080d91dfe3bec27e85ff805e36f215bc57d006210d42408bed1916317c501813716321ec40ca8c6b1e620ada2bec57d0061176e64285ab83ce17aa2c0c2570b950ad634f82031b2619fc11682b4883f16042ed841f0b56152c2c5881118ca38942fdcc7703ce215c4fe45ab8bb6116e2d58c74883f16042ed858b0bce00c42fd85ff0a963a9431a845b00622fbc644835f18da0c542f5852f07b6076420f825700e20b0430245ff8bce3ac422d83711d4228122fdc58b0062168c2f38eb10bee17ec22dc5f107ce24946c2831508ca116c11e8f1d08760f1a2fdc58b06e239b22fbcc5f18c217c61af8f968bd7045c09581c48bb730ec0188c4106be3ac47cb8c428b9707646f445819d62160461f8c85124224742f38c8303d631744088c6903ce215c50045a3840225da2c0c0311d6216043c985a30b621d7c2e489fd18ee218463245c98902))))) (q (q (q (ReplayFast.packedGroup 6 0xf6001801f03d63ccc01e8d3d1aca0e44060403d8a32146c001801f03d600f469f8d331a820f9c0638d0b05261984564811d0551031e24d8d3e807b146428985111ca20a44309401f803e000c01e824b018e0bac2c8805b033a068c14282a5169614ac2058b5c854b1644764885716a2079c2058b6c850b2c1c7648b0c8347000c00f803d0496031c175819d169a215c0f3840b16c5067604f88570f2607641428649086a011413e819d090e0c72063c1370b22016c06381a304e20a942e68b4a854b3b242e68b5084e32bdc7648afc83472be45a680f783ca215a063c59100b604dc3af80c701ee068c7648f0d1d622db207bcaf701ee2bf2063c591018d092e01e801f0006273c2c8805b139a3b244e941a38b222d6c3af8270810705d43b1403d807a07041bd801f0b22000c20080830346052412581c10b223ac442b81e708923b2468d41a38006020c0e0824b00063ac419282ff0665020e2c8840105d6020c0a483a31e8210d413e85e30a5a029e0818762810727cc041852b084614dc527403d803e0dec001859108020a9c21f8137034600f4053824b90ae3a840ec815d0a9610d413e82a5049603cc16d8158807b065401e812f0716086c1df8792834704dc15385910346065430f814e83470eac2c8879310ae07646fa86490436095c0d183571d92304221fc59108020a9c21f8a371d9228f221fc59108020a9c13c875f1d620e8c0ca814f04ae0aa21d1ca2b1d9228c2153c3a3026e0a9c2a181151a7e057424d87731a162b247a4843500b10a9e1d181370f26215c0ec8df50c920a9c10d8257025e068c0ca8c0c8757132c15343a39472293424d875f14590dee00f805b003e3ac41b1c591086a16bc37883d486af17fc60543558936345217fc49b05fd0cce19284ff1e6e30a2192cc0d0a56348a053cd091d92343a01ec195007a053c053834885d7164419242c18332375401d42a98c6a162c2a1804709761812067c3590c11031e5b08e971685007e063801f019e2d142a58ea510222da42a88b4e819f2d9c0b385da818f000c00f80c7019e152c75282a9026e3a840ae8157032204bc10d82c11c820e2c31a858b09e636f2160c54b182e029461742a99476029452a40cf819e065430e8354819f343475886191a51031e40880c70b26033c0ca814f04ae0754100c54302df3ac430940cf8b26349c2a18eb11b6a3a54337835f1d9e0d141a383db08860e2c22c816f00d9031e6b280c18936347a00fc0c1003e000c06782a90402152c75282c1018e27345a5886116b90b060268f3e8403031c758820116962d6c3608b40855320442c980c71d620804147cb5b04e33a5c5a0420187f20d7c19b8b6c82e3059c23e40cf8ad6152c4088ea5169a14cc5b140c1803e030423885b9018e033c2a588111d4a05c43058ea307160e341c783f906c609c43c183cb014a3c8c5dd843912fa0802138c5b908e234e44c883cb1fbe3c8c21c86b482e3152c0b88337014a34da0b8c67b1e65033e06781710c16126c7588d091a36079c42b8a2a82e305c40ca861d1a6e0cdc7588d4a82e305c468c40cf8b7211c4067860b09363a8c4b48eb107160e341c783f91a360d8c3c183cb1e462ebc21c820187b601b43e2842a819f164c23880cf068e3a2c6c6835902ba095c0ea81d9005a215c05f811f13ed033e0678171866e3ac469640c189d2000c060854b1d4a20440b880a51aaa293c03d84dd10ad05c62a58d331a8228e472b8ea1084605747a48058818303040b8849b1a7e13fc7588d6a82e33454685807b181903062c981710936354c2a180c10b520e2c3858c2682e334547588d2307ce16a418a83c906b211641d9816f858217a20a4c2691b1904d628d8db4803f13a400f41059dce0752063cf23011f0f6c42a401f8006007c0478ad51ab21dcc521408f811e298c56b849b15763ac456c89bf10ae3a840f3815d06f62b1a047c08f16ae017c5ad408f811e1eac02f80cf1a6e3ac406381e71abd033e68c8593051e07540ec80c790ae2912047cd5302e6126c08c8d1503b2152c7528d5503ce18cc699405f88e23faa00fc00300be007c0478a6711462b744538ae506be0c5418883db065610fc1a3834508d611841c5838d0d621a54138832903b22a1c21186e700dd023e001808f14ca182c534408f811e0cdc305817115d616146d5408f95be126c04788111579023e564807b1509007e02f801f06c2031c0478b6702e615f2047c0c7019e0d8402b85e7062a1eac064854b1d4a023c08281730d4a167433841059a8a14ac616408f9ae20d84188843f02e61a9408c82a9011d033e0678b6702e6176a067c5930f56168c064cd270ee628ba063c36107f1007e001801f1aca1dcc525401f80be000c00f82eb018705cc330866902320f6c111401f8006017c00f83c90006007c18a8369062619842c985e708be3ac46b580c303b237d41008a4d0f6a0d5a061ce57087604641388ee302de033c348401f8382015c1ed83dd07ce030c0b9877306de19643348fcf0232007c0638135075607bc19986950ced030e2c9869b1ad61a7c10185bd1d49030634d851680bf052402f80c114f22b2c0f288571385030600185e701860d8418a8311087e030471b8d7b02e619a42d883470aae0e8c26788e30d4a032406385971e0d030600180c30d42000c0618361062a) (q (ReplayFast.packedGroup 6 0x160c6a0429f8a3a1cc2140c37d0595091628d8710815f0ce428d829f1d8100de01b80af048a33a464e8cdd0a8e0a040528d06848b00dc0578343036a07ac23a858d086a0d241c5876306760cf46cf83d5034e00bc1ed86830b9e36f466d85d919a2323c0f385a0836b10d46cf8459091206d436d8762836b0cec19e81b4831f09b439240af8b2a00dc0c7851b080224345fd8cdd14362e7412280af188d09162588732831f00dc2ca8343031e091421a8d9f1ec203641948459096e05d46be8dbd19b109162ca82450557151c125c3a50a2d09162ca8ec919b1063e2ca80370686334c5fe8cf31666151c28b83a503d61c9412b81d5048a075a057c0af1ec238e40728ec107f6138a057c595084610b441280af07b6063a01bc343006e165412581eb086a3d8406c83db1b3a0ca478f8bfd19e609c4599424b806e092c1c582ab1e1e38e2155c037064e092e21a80e59ec238e4194844f091211fc26d40af8ec211fc1eb403784960d0c07281eb04d200dc58e8c9d0e4a2fca01bc2690556301c5828475006e02ba155c6c11a0a09c459c428583ca0f12072c43501ca0aac6ce82f7073e06d2072c0e506520cec19e81b5091201120dac285009503960a2834307160c8c1cb839f050a040c787828507b20f4c317851307fe114429f85390f860e042bf81b5028600ac17d80e4850b11fc1e984c30c5d09c613787248497016c66f848119c9074627e8602820b164c082419f8412115a075c0eb03d5067614981ea828f1cbc12183e91a8d045e55d8e9715ad03ae13487a70c39022e2c9847104f20d241c588290c02122c6d3407384061dc201ec4711fb5007e1fc835f1769002627480088027105c35e40098012004c039803d0e6a27347998ea1022e059c0f385a4802703ac0398003003e07ac01e80090116004c048819d033e2c2c0a389d0833b2bec2c88270802703ac0398003003e07ac00480c70026299a075c0730006007c0f5803d001203ac0e085eb03b20b6c758859a81d717ac0f380c71d6229aa063c70502523fea045c9cf10ae079c7588b6280e7022c004803d00e62d042a58ea516ba398c1128b0680e7000c00f81eb00e603ac063819f047a2d12063c1d10a9606745b3835f1d4a031a0e8c013168903ae0758f2d033a05742ed40eb94c22d141b080ea80e700f4001801f03d60f04039809103a208f412581e71d622d2211ec293047a3c12125c85713910746579854b1d4a2bf421e8ece80e701cc0f381d080e701cc2a5824b1d4a2752039c0910bce0a140398b4683a3215c08c87171391031e21e831481170024001801f03d62d0c796815d03a100261758003003e07ac004803d018e0b241498f051e5a06740ae808b047a397c5e4408b9e5a3c14149854b0496022c7ef89e2859300f40638c0b1d6217ea063c009007a000c00f81eb018e0b24001801f03d63cb40ae819d00123c14149854b007a029408c81e505c208f45ed856d17b10b8608c81d91d4207040888e2705f10b262f581e703b20b2406886bd00d60f6c767831506261aac1ac832b005a057408a81310bca14fa16dc0d102221af412b83db03920c5409583591c560452164ceb10c8d067e06884951d663cf42758e3c818f000c00f81eb001200f406382931e0a3cb47da823d03ce07040cf840c811738f41e8811108b20b841e4808b07b60ae2063c2c903ce348c2f38791018d0b2642b8a2c82231af476a8e3c801300f4088803d00120794001801f03d60b2416d82848593000c00f81eb001200f40f282c905fe079479b8c0b0a963f7a17fc36102320c540ae817307b60fa47968ef51a4d0b2601e800903ca000c00f81eb05921eac38e811885930b242f3828515a6228444e819d15ba0fa47ed83c7062a0c4c26684a708760ea423c42db9f6a3cb2164c1e5023205740b98f2d1a41002600482c905b50bae01e8111832a3a2c0a781110bd50b6e745816708c5044608881c3025d0b263d58009807a000c00f81eb00120a14796815d0a9602947508ea5138d0a9e0f3885713810a167588ac30a562a020cec6f51d6500260ce803d0006007c0f585e7050a01cc0048f2d049605742a580a5054a3a9452342a586c215f2004c0091a3101ce1b281730ab6046401081e701950026001801f03d600f41428361062a0f6c1528137007e215c004801d03b2021403942a58006007c0f58361062a0f6c77a8a2f0a860f9c7528a32850b0a142a5824b014a389c5274285945a04dc7e78d20833b06741428a7305923a2a142c003003e07ac796815d1d4226da0cec003003e07ac3d5819d0ee62ed4125cf111e59067601e8003003e07ac0ce89e313be0d842a58f2d02ba0c54052811907b602644f5419d833a2ec211ece3d07a2123c2df420187a2123c73b41b38a8618d46fe8046834718d402386e3036500f6001801f03d600f40cecf2d0526150c2c58e250183150c2c586350dc20aa201ec543018200f4001801f03d606745a88eb116a6162c0098e95169e17c45a5419d8182000c00f81eb033a068c24d80131a19068e0098d44833b030401e819d09363ac42a18d110b163a542f88d08833b3ac42a18d0f1a9606542c58e951a6e053c1a68d8482df0d7411e40c78a863892060c5930a86000c00f81eb052205bc728403d8006007c0f580130006007c0f5803d169a164c72882910401) (ReplayFast.packedGroup 6 0xf6613f818687af34341f38d1087ab0f6c70143d38a3e1f221e6c5df0b0e16dc3a18402837706ec33243c19e662b8a1dfceb11a750ebe12b8d8a81c303842688ee8875b163420042618572098435e43ab83b23a320cfc417058e1af40cf82b88753126428284b91dd10e5e2a38fde82030c0430a8dca81e33eac0808f1881df03c4077878886f70d841af8aa286e72a7401a8cb686c70fac220430d892e181c05b84ed0c5d02161ed807100de02fc042801d061a002a1abcd51002634d2069c0d301750d5668680131a3d0d4e135882c866b0cd4658407d810e01f21a7c4b909310d361f48faa861302f418480b686770fac2264335802632f2192cca3153e05ac65f42ff8a3e39e432887430c4d0b961be82e485d7162412542df9e363b6471e42dd88de1402117c26b0d0107de1f5872883230de406885ad0d6e3ba478b83bb06a503ce11580f2831f3b0442a835907b60f1c2118139868a0e2c6ce4013813e00bc5938139005e027c0c78bf9044a0d0c009851b1e7e332415b8cc70672284c3f481c50a5e07ac17582570a8e0c6c0ac835902ba0d1c73284591c7a2a820c7c02f013e32d400981390a8e389c6628bf906be3b3c112818f07b608bc2484139805e325c04fc09f0026151c0178139026e21840c882250c550646097819105bd04e601781f70bd5027e0098547005e02947138cfe802700bc0098bf9005e004c04f8cb5194a04e428d82251bca3ccc6644139805e004c64b409f805e004c64b8cc5005e004c6528a13127624fc16e809f06be3b3c7ac8e75068e0cbc19684a5099e1a2c59386a70f4211da009c01305fe004c0e0802f064a059c2ab814d1d42045408c825f12a204e429287f8864b33f416581ac85ff00bc51182ff04d614bc4fa4013805e349c0178cd7145e04dc16e8325066a00bc42b81d903ca079c5d980131a510c960178a2f026e0c9419acfcf157d0c960178d1706be28bc42b831503b207941ed86bd17650b761a1802f03d60b7464b8ca5005e1c3c5fc42ff94460b2c52b42fd9fe233f216ec02f068607ac16e802f0d8233f40a4802f16cd0b7666b8a2f10c20b2c6948d2b08ea09b42fa860f075907de0f3861682eb1e845ab4117841e045a0b6c52f1615050e5fe82cb17e903e676f87b681eb11d47f540f383ee074a072c0031a2903660b681e502e9035e0ae86ec814f059c51e405b951a39944fd404581f203d416e85d6805f016c0174037976207a4691402f805e0bfc079402f80b6000c079803701ae2c94659802f1986325421a804501b23d8465184b7032a19141b980a703d5035e079803701ae039459a8b6101b213d2072c0370012035e01b80f30b2a0cec1a78335064a0aac06b8355014f165421a80451ec2039423f80a70646040c37984510456173c2b185410286363417e825706990d565d88435008a3d8451680a7026e3c346914325886a0c9219ac595006e036419a434f99d6354c06c835481af16542d984351ec2035c072433b859616543af833599aa0c9e74b8cf6864b165419d42df822a12140e4422f884608ba147c1e51745002659a80091649097619a825c82eb07a464d416d9716079c5d4403781e60c9c01b411780e202c6091882b0249028e2c6816c810708146fb4037806e016c051802f8a863a943c98435008a020c1b18f61072e0ffc01740a3806e0b7c3c9403780b600dc07984351ec20f6c05186431645028e01b834301e6165406c805b064a0a3a01bc0f3008a10d47b080a7006e016c05180b117e9028e1a180d900b6011421a8459014632ec08b8ca081470d0c06c8045086a1164051835f199a329c08bc27103d61b6c07240a7896e1a0c1fe80a6806f016c07980370686045c06c835701630d0c0798595086a016c1a780451ec212dc051865706e617bc21085ed0162127a06cc4350b2a1fdc15580d90105045e21a80f300b601147b084b708b2045c0ba8420867b3f8c10c433b81b20cf20bac6db1df5045e2ca8037068638e47b0834f08b212dc1ff810301ca0ca40f5833b02ea047c28b80bf0a8e0dcc77481170f5617da0d3c38d071e1a32079c58d05be145c21a804507aa12dc07983230206157c2f1853881e701142c6843507aa0b7c6de87630676069c1e685d70a6203cc36e857485bf10d42c6804507aa12dc04183230206178c37985cf05be158c2144083808a163421a83d5096e020a1a7c34f06f50e8e30886a486f70e041da83af06510dce7b0833d01af0ffc08140b18de63ba411580b101ae0d3610c81d4867b3d843848328806b38dc1b28f43006a17f2199c26f10b103f6135814d038e057407e43258b1a10d402283d508b20f6c1a4838b0939063e1a28797062100de01b8327064a063a193c05b05fd063e0c7805b19bd0c96240830b031e00dc67282ff8b1a3bb421a851d095200042d785e3067a06d62ae85ce831f00dc28e8793031e06d402d8bfc836b063c2c68ec91805063e17f81b500b633cc599818f18950bfe24082fe863b09ac72d431386c21cca17fcd05167206d40c78c5084fb02fc0304037806e016c2c885431d621e4c21a863506c609f41ea840507fe149c0818570853f160c14f428583820a120a3c30b028d0bae0e0864c85c3163c31442d985e6141a0cbc25305b100be0cb802e8477131411d401986e6006216dc58f10510b2e08780088593))) (q (q (ReplayFast.packedGroup 6 0xe60058b2d00061514592400b805e002c0018335019e3294408800b005e033c6528547000632f419a8cc901ea32d401c82eb198a07ac022c35f0e6500e601c802f0016033c65280f5083a12442a38003066a163c20181eb018a205c5fc80e9008a203a07ac0030a8e02a419a40cf805e002c01c8003197a0cd45ca80cf1992150c6da8e9d0cfa32d47688cc4819f00bc0058003197a033c66282b70ef632d2067c00b005e00e40018c97032a0cd42c78cc50c8a3d0c0f58aa107fe053c12b833d1bd100e6017800b0072000c19a8cbd198a09e40678cb506be180416d803b0a8618d42bf8f28819f000c09a8334807300bc00580f5001600bc01c8cb502860d0c19a80cf102e10043508aa0819f151c0674143805e002c509800b005e325c6648ca5032a0d0c0d181430c8a07aa0d1c02f0016329455086671989050e017800b192e00e465a8101198904a627c81d082030d7c0688343062a36341ed825700da38f41cf834f076500e6017800b007203d60018cbc807300bc00580390686332408081eb198a0d0c19a840101ea2a82080c547001600bc067c34308060cd201cc02f0016284c017800b194a3314333842d1541002e0058039019e04040018c9519262e2c7388c9882032e2c2a187bf19360fac0808c9103d20bbc0e241018a861efc0018c950c6a01dc79181ea819f002c01c8003192a2e2c64e846f019e3f6c64940cf8006325464e846f1716033c1748c9a819f32740018c950a3e0f3a01cc0391d62002c06783430016282409481eb02022a6402f8c9882030d0c00580390202282409481eb08e204745f983af055104a6005803902023cb411e815d153239941b28c98820300e4758800b019e002c6478c9b031e324c1f38101062a3c8c1ac8c391da60b7a080cc930d522a6201cc00b019e002c01c8c9d08de0404649834706be3262082c09b056904066d28de28073002c01c80cf8006325201cc00b193a326c01c86fd192500e60058545193900ae1378d8a801700ac41d800a8057002c758800b0056000c6518cc300721e846574039832a000c2cb8589029e095c41381d704361a2409785df045a04c429d81fc805700bc001802b102e07ac08080cf00723eac3ca8104819f002c28f80ce80570404005802b056e00e470181290f420412094c377195900ae080800b0056050c01c846f02520d1a0a1c51f079e32ac5538a190cce3332015c10100160adc01c846f0b123dd47018697068e0e2c1ed842306b20ca41ff802b020b32841f48b8c805716240798e8b1b1a057412b802b005a075c6f08fa3059e06942b981bf0b8a143a067c0cf068d04060808105063604a41a3846f195633343338aa682530c941bd8ca0820b0404005843f199a1dec65d410180160ce4163409b81a201ac1248dca808f0f9c0ce83c88017026c0058003008e32cc0178101102204a42ee41018016000c0238cc1013632cc1f3810507920f1c08084590846196c0f541058016000c0238cc1013632cc1f38db5020a040665183e71e3a0cac1e38bf708461e1c38540478136002c0178047020212440018f23025207aa080c00b0136011c0808003025207ac2388f231d460f6c362838b0d4201b43e2814282530a4c0608f2c8203002c0018047047a07ac238811d05da0b0417980598796108c02c408b8522382c1008eac808f026c0058003005e022c023810109223c8c0f583c9078e1164211865a808f002c04d802f008e095c6c68ca1088e1aa454d40478c6a162c2a180470c0a06cc37784ba8203002c001808b013600bc799810103d604a465c860b0cf504a62388f2307b6111c1f382231959040606881010c9e0f64060408b8016150c04d8003005e164c04584911e4607ac1488e511fc6086415d86351f61022e00580030116002c7058291034504160f58ed30b4d022e04581ea813713a4005407785220412005c09b005e10d400584911c0600e665d8b9b1ce23332005c09b086a10f4220846f1eea0f2c1c584231c060d1c19486c506c20cac5fa8a0f1eee00fc005812900ee00e2220cccf19760e4c553443d813610fc21e440188021fda21fc46f06863dd41e5838b071e0e34701834707b610e4256806d017e03440f5811f0b7223c4215443d813610d46678cbb07ce33347678cba886b063c04d40459ebe0112216cec110aa0dfc1be840f0853040c1b9c1131b390c961bd83728637282c4dc80351429026e04d831b064a000c6608cc3194632cc6578195197e0fee308814f04ae172c771432581360c6c0018caf0a3636541928ec110aa0dfc1be81131b3a157c1cf839908f50c9665183251d150c6e18d80031982330c6598caf07ce1fdc1d28fab03d50c6e0018caf042b146c3fb409b8136000c66187a11945026e10a80031982330c6598bf7044a3a045c98cbf17ee08941f38fab03d618443308a9f05da034431b815d038a156c0ec835900d6026c7744215842a000c6618ca30f622fda10ac00317ee151c28d833903820afc18d88551d820dfc1be81131b3a0e7c081829508a608541fd431b94222a7c2978257063605641ac8330884309ec3cd419d88b211c40ce8046881709ac16e44038b1e092a160c54b0581100616d80dc87ff17e47ff43fd89ce03ea111c269015a088c0e343fb9422330c5fb8cbf17263304043861103d21da21b1c1e906c5) (ReplayFast.packedGroup 6 0x34f20d3c1c50286046c0d386fd025a1f3c6a541a7838a050c10c81a71a8108660a181c5023601fc1f38219169a3eac14a80308433046c1f38143038a01fc095876d04d63eac01881c908b214020e2c14300fe1db40e28d490eda2dac0a48295190d07160a1807f023608643b6821f1a9e35dc5b88ecf1d1605241ed815d191a0714090421f82561db419b8d8508b2072413c8a0684331db46b7876d1a860f9c5b281951d160c5430e815d06b23c6c0184143831a046c10f8d291a3e086403f8d2706be0e8c0ae81430e66317210fc2190236087c2378d851afa34b210fc11b043201fc6918d0b07ce00e47d5803101a2303436f8dca843301fc095811b0eda34ac6928d311b0a0cdc22c8c63039303443f68e3c8257082c6f8411b831a072416e807f00161db411481d9041613bc3118d371a72002c308876d16961b646c68257043e0f4471e80d10286086416c84e71cee046c41b812b104508a6005876d024604940ae814d04be087a0e4c07f03921db400585651a7608a410f82de84531db4005814302361a8c61141c98eda002c2b28d3b0246308c11281c9043e08a40e242dd80fe002c2b28d0905ba0bbe0ec8f3718150b7600585651a121db468e812318161eec62c825f84521af203fc51d031a1db416e807f04be353c6a38d41067e2b3a12fc07f05ba064c12f8acb147634f45a786671a89097e3b683e704be0e4c7018ad084bf002c56481e3862a19841c341939a160f5c3548ab880ff0b743b6807f0326078c0968d7483c71db40f1825f15de1e84535425f8eda0d847858b7105de30da0f1c76d1ade069e3d08b6283270b7403f876d0326069c0eec12d15d1069e16e807f03260c1c3b6816c825b09ac6f2812d029d05b60d3826b0f4205b20d3c36118622dac4d689a9062a3cdc2978e8b068a0fc41f681dd03c6097c0b081a6860f1db46b482f784d614bc61241938eda0f9c0c983931c062a2c53682ef844a1daa0c9c76d03262b8c131c7a114c9064e1f3831506d20db472e8e5707923c7431f84cd087602141128de50fa611e2042c8fd085501fe3b682ef00fe064c55f8d1f145e2d1401f8361062a021436f8c0e83271db40c983930dfa2b120c9c3e71a4a2af44b68a2d062a0da41b68e5707923c7421184cd065610ec27b8329181a2d0c1c58f370a5e392c0ee81e304c6064c72642ef9a6234a4691833f15850b7e2978c2285bb002c16e8ac71a66002c51b8d091696199c69b42dd8eda002c16e8d631a361e845ae42dd8eda002c16f82dd15a62b542058ada85bb1db400582dd05d735743d88c1c85bb002c175826b05ba05d2175c00b0eda355c5af8a490cce358216fc76d0016345468b82cf95760aee68e876f1a310ad626f8dca8553000c69942958dca050a148c0031aa107c61af836103e109e61f38f1d066e395c767831507920cbc266835908b205bc16f892484df0424090409381261562114c0390a3a37346e5806b0161088e31a858b0a863b9c0608124843300e428e81090285002e274800a8403103c77b41fd82623dda0d1c1990aed027615c809d0d79002e1d6800a81f305dc37b40af880234f2005c00b121a215420784150206367421b85c1015e0c1a005c1a3021e002c07c41b184520d1a0d7c6111ca5068e42a8415081e3b0421482f7076e36741838fd50b8606bc2ba40f98006142c42a841507b63b040d680f9070a0bdc29440f990aa1054291825d052a044c1cf8d9c8017002c00481a30a4603e20d1c1b10072148c3bf8855081e10540d141d18162372a0e2c0d1028637fc03841b183622d145b58b0b0a161ec45a741b18a1606c40e281d10a8a2d0a0e8c855082a103c291826b0a8a1a040818a651b3a097421b8294838b15145a641b1831e2d92034c0031a15002e00480690072002c2918855081e10540d88855081e10541ed852301f214d468f41bf8332151c347815b036705dc143803a80d3002c28581b3037e00e42918855081e10540d88855082a103c2a28ec10686148c60787bb020631746ce8113086e0df424c862f00d202c20dfc0390a46215420784150a8a06c468641b3801606cc01c852310aa03e42078415036234920d9c00b0072148c42a840f082a063c69581b18efe068e2a3819902061a3c15685768017068c285800b032a148c42a80f9081e1054784885507b614d469e41a38016148c42a83db081e105407c85351ad103e642a841500320c7c1b9400b8a160414005833910aa3b04207841506b203e43d8834513ea0e2c3338329150e10dc04040f99476199c08180f91595002e082833910aa295c20784150cce2ba412e800a8287048409f8636820b21541ed840f082a14d207cc32904ba044a07ac02f06a903ce017835681d30c2c07c40cf805e06c204fc02f0955020e087809e808f160c07940398282020a005c10302260ca2004c00b001200bc593400981d2002c59580cf0006002401c80f5008e2c8a07ac4e9019f033c074c83b0071033e00580cf00162cb42378b2b01d2361459140e980161514596403981d200e4758800b1646000c0048b2b07ce190a074c4e90073002c5968039164603a4578800307d2380c59240e98016033c0058b1f007203a45968b1d08de03d4590826b0a5e2c0a07ac2031b26002c5948feb020a297a074c00b019e002c5918b2b0dfa2cb2067c0031649)) (q (ReplayFast.packedGroup 6 0x39c468e41bf9a2e1aa455f4193832634220b6c07f037e05b40f981f904321e8410b8af8843335bc6ab87551ad9085e03f81f303f209ac2978c1b001a1b1c52741f994ee2b8c1c48ae083e7359c6b4838917a105b60df807f02da04b40eb81f30d520fa41f38be283e735840b58e8b16bd075e53f8aed1ce22b6a0b6c1dd025a35d40b68d5c837f00ac03f81bf159234f45de8d33002e34fa0dfc07f0056075c0df8bc517761bf45e141bf80fe00ac0df81f31a9e34ec12186a883e700ac19f81271a71075e03f802b1a8e351469a82431d9d06fe5658ad1159e1bf4563402b8f4600ac0d1c5470f95048614683051fc61cf2049c28d017501266f581ce8057012401540858cc23482015c02b012614740428a2d00fe00bc68f8bb107d2069c606409380020214015807f0242024c0abcbb70dfa2ee2049c085024200ac03f802f0346110c70180931a610486015802f010a01fc6948bb3012f3b4469340858056068c68e80011a2a00bc68b807f175e049c68d402b800201fc090802b02ae13240428bd51ade2d8c0ca814f1f56095c0188fdb08b202ec133827c810b021409081570056068c03f802f083a025c5eb8af9032a0fec5e9409780fe132428e81bf00ca025c5b240659d161b2c0ae8359005a049405f8064812f273c1708b09012e07e45b080870c4618c20abc02f0056021409081a300fe10745e38d571aaa0fac28e81bf1836025c5208d53010e18443ba862303f237c2015c12100fe00ac0ab81d717c61f3c5ef41d782ae01fc1f386fd038b3b3c5f0415787d2024c0e240e39ce235da049c3e90dfa024c73886cb1cce3d9c3f0832f02de133417440939ce2296a015c0850242068c03f8093179e11bc2c7851d037e2dd457b8d8d0056095c5c0815703ae08b437d4093812626446b1846f0a3a30845238e031eea0f2c1f084d51e160b845ae83a103b23a2c3ca82e70065024e1f581270a3a308c0d38a48810b048403f809301c613240428a7700fe19845e940858242024c03f80e30992021457081e18cc235aa085c47300610216090807f0126038c264808515c614740b481a718550216090809301c6042c03f84c90a3a05a417486cb08ce11741b48e671ece18fc21d81a7010905a63308a4c821701fc04980e30242132428e8a85034e2702071c0930242068c03f8ad3178e35541f5810b1482354c03185810d01024e090807f012605a40f080e314f907861f386a90dfa29fa0b4c3e91c0607841f4816883c30fa437e86a91ce22bb2049c121034601fc0498a75179e1dbc5e540938126358c56c81d58ede357a049c12715b6358401a82e906ca05ac71b8f4308ca024a0e2ce711c0635da0b4c6a915dd0486017807f02d214740df858f05c22bec0fc8e8b1b1a057412b81210d3a075a0b4c1a3038a075401781691ace0fd428e8a4b034e30920b4c1d5002200bc28e81e1134635d44d38a55185e35c41af8ecf068a0c441708b6907de0fcc7458733065a07641c784f702d21ee401941e18a3a0fd401781e11d9e30b20f0cecf034e294a0eac02f183a01fc5e48a430a3a0b845ac81d91d1600cc0ae80bf0efa04820e2c02f038a359c5738d71006a2da20e2c07f034600bc0e28d5115ba2f441fa86611ac9071603f802f038a075453c8bd91e86065457d41d5805e1c8c7688ae4838b068c0178ad51aba06bc6ac41bf8a3a07cc0a08122836701fc06741a38002148c017807f0345033e29180cf10aa3b0425f8384834f208417041a38672215434c81979df60e642af8d9481af035c0a641619be612620abc1f91ffd050e61a806314b5049e23782e880bb05ac080401786de39ba006cfdb07d20f1c26687e104d63794006845d038e05342f98221043a0cb419781e102c21a32006c26b038e09ac6f2814f029a049c007800d00ba005c18740e397c60cfc5ea407f805e01fa062c17702a901fe06280e300fd031628e81a300fe1dfc3b6800b018a00e414885470006050a062c1a300fe1dfc3b6800b02ae28ec6a48b4f0eb2000c01c8acb1a7a06fc07c803f06c210cc062805107061ce20abc07f0e36068c03f877f0eda055c0cb81a703b23cdc0e38c3104da2faa0d1c07f0efe1db400581b3038a00e42a380030552050e0df8143103218ec1a4838b0345071603f871b0eda002c0ab800300fe1dfc0858f3703b207120d9c07f0e3606cc0ab807f00061dfc0cb81a7041e07643b681d50a8e1a3c15681a307163a8c7ba8c6e83ab34fc6a184d71a8106ce03f871b02ae01fc3bf8197034e07643b680030366151c0a181990c7615dc1c58ea31e6e3dd45f841b380623cdc0e3826d1855055e0ab807e8217307c60d8c230ede2a0a071c1ff0366042c10b851303aa074c13a80e30492069a10bc1ff0366042c3bf81c5832e069a0d9c51d0e9103c61368e7301e1069e15a80e2832f08140cb812282ef05ec13d8b8e82af1dfc01c81be82ab06640ad81b302ad050e0cc8547053200ec0bb8154823714843e6407f800601fa080cd3309a6355a03fc07f041e1db414f407f8a3a01fa046c1ff01a201ac3cc8dca80ff06340a181c5034e01fc6a387b1185d01fe10c81a7038a050c03f812b023602343b686231a8a18445a78101018a085c63484330665023603f811b028607140d3821902561db472e808d039211646be81ac8433069c0a181c505ee) (ReplayFast.packedGroup 6 0x294a042c003010a038416580c509362912070c58f005e003400583390152146c15b88550d32114421881b4818b27344eb8545139d02162c7802f1d2e294a03fc9f10016276203bc00d001101c635e807101b60a6a02ec00d03d50146237810a806f021c25e402b8a8618d403b401986f2361c3f2801908260c8c086875701c10036006811b006d0036006803700fe0174028802b03662ec2015c05d00fe00340158bbd006e148457c87a11e662f5a028c051001a017403f8a7700562ef45e980370a422ec43408f3304d62f5a032c13f1d6218ec17f874707b611b202ec06500ba021401b4065801a00dc03f802f0202019453d8bcb17b20d847858e5917c1019603f810100ba003401b8065005e1dec07c8bc880cb00dc290807f1e661f2453f812d14e501760068037005601fc5e0805d0ef62eea02ec02b00fe003401b8583005e3ae410c400d80a2003200bc5210e3605da006c02b006e0194006801700ba0216062813f0b06177c14f863b03b23b1c2e8405d805e28e469e8d3307d2396414f88211829005e081800d806e3964080801700560194017813d00ba0fa40a08169010a00343f7414180ca005c01b85210782098c55e405d95a6354c02e8d14827b2b746b28d69045e347a080c177006d005e0158065005e00dc56480691a7e34f40b581771cb2005c0804065806e14840a0871b006e396401b8141027e064c0d681bf00ca0fa409e8e03028739c4697413d8282064c0d68037027e06fc03283e9025a3b3c14f81d90285019601b806505de0a7a032c0370a42396c09e8064837f00dc72c802b006e06fc0e2c3e91d9e380c6a641bf877e18ec2378f130e8d06b601b8e59005e06fc01b802b038a1dec0d641c585d6345a0dfc02f006e00ac69a877b1a89064e0a0810384ba00dc42a810d08263be40818dc28283014401b8e59006e05dc0a0802f00fe06fc0ea81c5059e04b456d81931ac107561f486a91c06075a0e2ca2b025a29220dfc037037e07140ea81dd025a064c6b941d58ef6349a0e2ca2f025a295a0dfcad51486345c0c98d58828300dc29087c9005600dc72c802f037e05041f48e710d522b320dfca3b159635140c98d0c8367148438d41ad805e06b20a0cac7028234d20bbc3391d8238d4122413f9dae1484084826f024a04fc106413d844a3abc14f40c59d6200da051c5470a42160c0bb81550d1e081c2f0813c812f151c76b80c480a300dc29087c8806f000c01b8759012e01fc02881b317a600bc0f98a7a80a301fc04b80510366028c53b8bc709921982051c51d012e00dc03f80a3037e1aa41f3876f1e7e2f8a0dfc09700fe03e63b6876f179d028e04b802f037d014603f802f012e00dc53c8bd117b6279c1b2851d01f2033c1c18f3f0a8e2f740288afb0c22028a071cf3317c1025e00180370eb201fc04b80e3038a359c57080cf1aaa0fa40f041c581c607140ea81f703f21b2c1b782b3184d07e601583eb0cc234fa0fbc02b15920acc54241d581c600ac03f81c50a3a033c6998f331aae07dc6a941c58056025c0718d3d03d23cdc61240e3806e1d64071416d8e923de43d640e381c600dc0b683e9038a1aa47cd8e0315dd0716071816d07d21aa43b680e302da3b4437e8aec82db038c04b8037021e05b45738a550cfa0d842a38b6902eb0cc4050416d805605b40f48f370e462a1a0b6c7231595038e0718759006d038e04b807f01c605b40d98ad90a3a3ccc0ea8d6282db033c6ad40e3806e3e6c07141578a463cfa071c0e3012e01fc0d9841d0706055c0938d6082af0fac01b8e0315b6292428e80f906ca2d7c028803f0e6d050669b876f1a75038e04b807f0eda038c0678d5881c700dc2a381b307062b546ae83650a3a03e43088a4316b20144051c03f057e1cea04bc0a3006d020629187491ef210841094037800600da032c26b184500de03280371a4601fc5d8802b1a16348428e802f1e66347c0fb8d24806f00dc032807f01022ebc28e802f1e66055c5d94081806e019403f802f08860204071851d012d038e6968e711a51025e032802f006e01fc2218081012e380c7388f331a5d020668b851d1c063ccc68e403780ca00ac03f8081006e342a040c02f00fe05b442a8ec106720e6c1ac80811e4e0ca2032c16d0282038c3b6807f005607e40e281750a3a0c740178b651ad235bc1f4806482eb05d46ab41c5805e00ac03f8d411a662d34121851d00c9038e0a0816d0eda00bc10b80e300fe04b45ee8bcf17c60f9c0e240e3825a086c10e80e31ac5087628e81e907d63cdc6118e7100ca2dba10dcd5d1aea3b446b94217805601fc10b8bc5177e1cbc701421780fe00ac28e82170436090c0938d3b00ca2d5210dcd4b1ce234e210bcd351a8e3b446a2414182da148c10b802f1e6600ac03f814103f307e45de41418056148c03f88551d820ce41cd883f0102058414084551df60e6409f81410ac6175410d8e77061200c47308d411a7a171c1744217805e085a10ccbbf0a8a2f1210bc07f10aa3b0441f83591e4e3bea01bc0371e6e30320fccbd70f422be20b6c76d02d907ce5e5839d0d5106c60b58365068a15640d88f42837f01fc53c8a7514f61954767419386ca05ac7a18e370aaa0b341a3416d836600ac03f802f02da110c0c981bf006e34946918d1f1a42135c68a41bf837e0f242378bb91a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x10e020890d19d5006e0508ce1008633e400d8bfe808701046758031192a010c1e98cd4814302840188c9481ab16246de40a1808233ac0878206808300c464a80a101aa048c67c8041174607b40854123814200c41098c94814302845d183e9006232540f0810b83f22882050cce1006232540508cf9042e08d2050c10b01423352085cce10a320c2c6de821917fd03561f38cf907d22e8c039c3db00e5028667b8057006232540b381c7129e252c0a6811904ae076415081150296068411c82c5027607543698675155e028467c819303dd028605081f2806300bc67a8bff0062073c675403180623354510851d0616048c5d1818d19c20c7410c80d4806333dc7cd81a319c2073c675807b0062042c5d183e90a3a198455781b302d9042e6758cf7107633e408583e70cc22aba091c3e9034e049206ac7770a2d01d673281c680cb147418e404380862abc0b2814d00ca2e8c03a8ce104ae0c8408c40758aa633da032c257008609541638de3041a33841da834119f609a403a8031070a035405d4043824633840218ea919f633dc67a8e2700ca1f542598c948247162428f8001192a07f428b4043808633da083c12319f502860208ce100f62ffa020cbff008233ac51083e7129e252c1e48315094e0f1c78e8425084e0cb41fb401b843228842898515043605140fb8ba30402071c0528c950f1602842c5803f19ee057467d801b0c22041c05f81d91dde3a9a10dccd5043632542c1858b19f213c467d421b839e08666758219174601ec018858319f20f9c78e831506560d6472b8423065216b440a421994420fa403181e90b0633e210bc5150b0633e42c58cfb09e2029466a4213808e084c10184c7021e02a2109c02f19ea011c0878ba307d202a627287d08083095405487d5008233da106c25704d61a7c67041cf8a3a073c106871b002e033a106c1cf17462ffc42a83db1442147466a80631e66076467d82e101fa33820e7c02f19ea215419c8227097e0f6c28e82010a6904966708a21005e33d41068145039e07a40928cf8839f00bc67a81cf14410836510802f19ea015c0f081cf87d207e2020c04319ea33e40208523031a2e8c5ff83eb05c207640e7404180823252103c58f1d2a32542c781fd864e1f520fbc1e907d6073e0318a20824b071c66a8c95024a2e8c1078d91039e05740838aae824b3254092814d04d6396467d4125992a07dc67583e902ba148409281d903f3018c5ff41f781fa3aa467d41cf839e32543908521041e364466a815d1cb6183412b81f3822200c20e7c83b19aa064e2c18e250eee048e2598cf6820f064c732408d81a207fc046812300d60494129810905061bfc0e7404389d233ec021859503e6148c000810705a233e40ec83db1f0d07ce64a851b09d2010c0fb8cf90b2a0d2c5d181ed03e507de28f8407079907ce2748cfb19f2184402185950a363bbc168404389d233ec670858d00863254259890d19a9010e2c68ce109d233ec2918043174607cc67c851707121f520f9c4e9080e3aec11d8650816b02ec1fe80b483bf077c67a41e1851e338208ec11d05da0b020efc35f19f907761328d2683ab0b140d08e00838f07740ea8b3300062cd40e38eb1167907760ea8b330006077459a41d78b0619fc2608fff1ca2189a0eac1d703a90776026802f166e0f9c14441d7805e063c59b41d580062cd20e3c02f166e1f3c59c41bf9c4e01360df8b3b00120b2c5b8804d038e00bc42a83d516d1071e0018b62837f003459d404d9676058c5b8804d025a2d22026c02f16d22cec0068b0f0012275409b816316e22d740018b6308de01343fb8b5300f6173458d8aff0d42042c535404d9676000c5b1802f16d2058c5b8800d16ba013433d876f14d504b609680a6836b04ac0e441ad849e094c091419380220d6440a82271bf20cac0fe41699c4e2972060c0c102b1058e00682cb0011057e006802f1ad2004c6a480851a5504be00682b7061601dc005812f027a057c1e28856825f04bc0018a51005e063c52b412f80ee04dc09785cd02be353a097c30b00ee058c25e8087025d058e017830b00ee04fc6ba84e114ad04be0978c3709c227e20afc00d0a3602140af87f71955057e04282cb0016085451a8bb909c234c20a7cb0100162d7a0a0c25b03be071a09fcbdd0016357209eca49001627b2097cb7b0016308a08dc11b025e2ff40178c0118060d7c09e8f0b180d04f60178c011d9e0f9c7588c048237046c097c00317fd046e28d811b1e66301a08dc02f0a8a3002086cc4717f601ec669410b805e0344081c12907521892080c02f002633d207cce271a0d03861b781730ab5031612885d2814f01dc0538003010a3a840b38d3f014e01dc0428ea102be058c0b38857018a04dc1658b51032a363409782c3046635347ba8e030d2e3c2c60c8983130a0e341c784250e9503160178ea102ce3512053c08500ee272c0538e8a810b01dc04280e101f2000c2c78101018a159c5b041018b1e03142c782cb10ae3a5c0ec8b6f1c061bf41ed877116d903e603b80850b1e00bc062856716cd0386042858f01c203142b38b5a818b065409b8857029e076412b8edb025d021604280c5000603e4526849b139d03e62c780f9032a163c1658e97029e296c12b8e030dfa37a41f489e90406296207cce9713a5031601789d10936) (ReplayFast.packedGroup 6 0xbc0168f1b01ce060c0e480550a0a13f41ca8498812700ec0688093012a140c2848ee90c5e125c1c04095812600ec01780d11d4e18bc25b8419041e1d0403582531b95024e01d80d1091e02dc2768607025100ee291812b0126025427d848f1c7a0a2c06c806b040a042401d81bb04dd02560688095053a027204ac37d00520eec1134093832200b4291812b004a00bc06881c902c213f4774835908b200341a3801a804b025404980d1016e11640058025003636940688093016e009404a809b082a00bc1e88293093213f47744093812a009401780d1047a033428684fd0126366c3e18350812700940178095047a033428684ed04f608fc04d8417005a024c04f8211019e01aa04fc0d10602193a049c02f004a08f406681530125026e04a802d05721af4127809b08ae033c0cf8e1b02fe098204dc2b90d7a093c1e8827b050e0dc204ac025005e034411e8102804b03440128e3d016e36ec16b84ed01f500962a6848d004a02cc2df815a804b0f44143854d0606120c012802f0136204c0bc803b0946064406f873f012a0ae4208809e81370f440a8866505aa3c6a049c1510aed023617886e88117094429f404f8cca0ee478d4049852e02d2016c02f01a200b41468093017a0f4427385bf046d00b6027802d05e20bec0fd82770091013e027808d0382000c00d80a71946348468a8d1f0596026c0458d24823b1af47f9806a819f03443278dc505ea1b0a045c1d90406135c691402d809e0234068800b00360de4016404f8b1e013a033c187004d013e033804f00d603442cf877903a6092401d4067809e0c040688dca809f0d0c06881f503f6022c0338779009e00ea033c593039a0332027c2f501160d0c068804f09f603ec27d85031c122122027c04f00ce0344753408b809e019c0fd81f501a216542a7877908b200ec6d280e6809f07ec0fa80d1011616543bc803b01ce0ae4202840907b6033c0ec8343011a0e04027802702ba04646498ecf1931022e15c83db011500b6016811181ce061a045c08d0012033c1a180bd0116033412b811105fa335a088c10b1fe2380c66e410b800e3362067c02f0686026c00580cf0b3e03443bc81f50076039c0858e0b023a13e425c8110823b034400580cf0ef20e0427e8499022303ec05b410b839638f41e884e71ced039e0688029036e3c6a04dc00b019e026c0e940cf8b26162406681cd05061af40358453083213e428284b701f637ea066c0d11c7a0f4427384990a0612dc75340bd81a20e44146809307a2139c24c84b709720ae435e8f1b049e07ec0bc81210076145416c8f00817714740da40b18176000c00d80b1173a02f42498cd2817b323c19c80bd048e00d205eca1b07d607b40318bfa8177000c00880b10176334c0bb80ce8177006c0588493173902c600d80bd191e02ec50d80351b2202c40ae8cd306c201d205ec011017a334c76081c714360d640188e64817b043c00d802f19ae0d8435483db07ce00d42c18e250ee2082470881bc8177006c0178cd701620e4c66940b1805e063c66b407d99ae3e5c01a40598a8e3e140ac827b033100ce12b80bb017a02fc0738033038601f2003c02f19fa255c4aa80b1006a03340858d0508de01647018f750d2e3c2c1f283df07421354003410b98060334677858f011e00bc67e83c91e4611646288e5108b607645128ab300c63ab45d340cd816200d40178cfd07ce1bf468280cd00563142066c02f1e4633f2058c02f19fa05140588cef019a34142378e0307b60fa45d382030d3e364c11686a100e22aca066c02f19fa05146da86350a7a15bc2cc838b1ca23a8c62840b1805e33f428f83cf1b6a341202cc2e9174e051400883c907b60f9c6778059193200160b2800480b3148c0ff80b11c85010666e845b193900d601a8c9b0a3a0164673804119b600d464d831d1cb6341c12b822280b300bc67f80cd0216341c02c8cf10f9e340a085c5930a86042c28b40cd806a326c28e80cd0222339c3c6810b1b29044601a8c9b0a3a010466d826b006a396c64d410b806a147464d4059805e0162030c0bf04823a1c030405980b2341c67f80351936148c083c003079e006a06cc1ad1b8903367998d0680b300d46d68c9a806b340c0178cff0006006c01a80d9008700bc4058ece806b010c55a803519e2000c00d804119b6340c0b382a4808700d40178cff19e2000c00d8d0306be0fe462980d102523a3c3174035806a2ad4681804119b6000c00d802f19fe059c0a6811904ae0764088851b0112314a01acd030082336c001801b006a06c2020c04119fe151c7de8513008233fc2a38003003619ec74a87a519e101062a380030036010c513804118a601646838f0b1c060d641ed8e1d1a060d7c67840418006006c744804080b3071c001801b05263cb47d0815d156a39941b28d028087033455a80431a0e047417980030036067402c40cd944e326c001801b038e03b468140439936010c67380030036071c4ad895908de289c1a483cb079205041c7838d08720f6c7858c05095a1e3c27b866b019a1a8406cc18f19e10336629804319ce2ad4066842104c22ea406c80328087010c62980a18b1e0aaa021c02f19fe000c00d8215008333c41fc835f1a0500c631c8167074d006e00d802f19e9006e00d804319aa00c464a80a119c201046758eb9020d)) (q (ReplayFast.packedGroup 6 0x8c5d34041808226ea013cba100462ab2010c0030036051401380c101160084040c5450075008601380cf0236000c00d81c70042020405b82570526362c0f540cf828a03041e9808a819b02fc03640cb879e00ea060c003003600840048027019603041f48e030076152c4088fdf19c903060658c03019a000c00d802701820cdc01a84710196071c03d8d8b04ae1a7c67240cd81962e9a060c0cb0042000c0f58ba70196000c00d802301821a8455940cb8042000c00d802706be0fe401681eb00460d1c060c0270042000c00d845908de00ec796829301a61522033c02d174d009e03383591d82009a033c0270006006c010804f005e204401d8733189e0d141a3838b08b2151c1398f010e9e3672013c00300360084027802f192e05140018067005e20446008a23007603046278027074a2e9417180d5006903060178003003601660ef87328043016401781450006019c087802103be071c511851d0a8e1c6c0ba8ab080b3030401785230e362ac4511815700760164017800300360d9467e4059838e00bc38d8ab10006006c3998e6500b2313a060c145021e0084291800300360f3c79f803a80b71b2c01a40418046277201ecab100462e9201dc02f0033016c6798d0100322eac1f480030196006a00cccf30006006c01d8c9d00322adc1b08079006a071c6c8815d1cca28a201dc03b021e00f201dcd010076000c3cf804100322ada020c0030d42006a01dc10f00462adc01d80350d3e1624146804080f300bc03c80198032000c00d80c101973b3c68240c1805e34041ed83e707d200d407c8bab0bbe080c2dd40bd8762029a05dc163029d02e6017829081470524053409f8f42029a04ec00d0035023e1af816e811303fc07740818686067203ccd01007700ec55b40618b1200d202cc15d1ef6016202dc08d005e063c6804017802e0ada024c2a5003500f651480191a0a327455b86d3038d006600c803d19e5006600c8bab0a36008c62a802f1a020224046401999d200bc680805700b631541b180350a3e0064024405b80c2016c0044061980e33a40178d0103ca023c03c405b980e28a402b8ce900b63374051808080b7148c0438057005e035c12b803300061bb40b080610c7900f65148ce9005e3404185809d17560fa402d8009007a0f2422c851d1cba396c62a8033180d02760178d010046315404bc07b0235016e674802f1a020fa40f2805580f2046a01eccdd0043022c004803d02fa071c0ae817b0006006c074802100aa39945388e71156501564dd849313b9008600d80e900ae015402d8f0b012e28944dd855b00420e4c06540979cca2adc2a5803902a9015607483f8807b002404b8003003600f46c8803507ce03a418a403d803600f402a8f2d013a0d847858bab1ce2341204eca710f822ada01ec4710d4200f45384055803600bc5468b7d0d421c8c02a879e812f1d64004408b8006019e5fe8cd3005e019c0458811085e00bc67683c908021fdc406804701b9022e00d8aad005e33b44088cf30ede33ba033c01b19a600bc67680671896022c04e8cee811700440338c4b19be00bc67681c70116324c2a3809e8117022c7cd8cf280cf287c66f802f19da02e40118ba1010e0cec01a809700cd02e60e38a1f005e33b46778aad0ede3b7c67987171cc902de2a380c0816734f40f28bd08137389c6a0406b805e305a033cc9319de337c2a3806b19e61dbc5568fdf00cd01ae0e38c9319de02cc05b8c4b00d6026a05bcc93072239441d58cd2816733bc6498cdf143e2ff40768aad0a863ccc04f8c4b00462e843ee855319a5027e677894908e201ac75186cf1e460fe46c5811f19a60e3c1c68425095a09647ef86ba813b017c556409b9022334a04acc93012701ac677408d8006006a045ccdf04da000c599801b0e4a2ff2035c1670d82337c70f817119e5019e0118ba080ab396401a4053822a04642ac813103ce15e40d48034809f00bc0098ce2809716d473586808093022400d403b80060e4c00d402d86be0c2c0178311062a0cac1ed81ab101900a60538d0a804f0e446808ced0036179c2c784010a8e092c558879f0d41009630880e08047014c01380290046013c78d8665004a00b402484b90096139c1e8809b0895009e0118027005a15a401d82b90822185431b403b80aa0f44011803b0ad1015601480230ad20094016844b05ea18da024c029004a00b471e82af039100a60118f1b06b200a424b81631d1e006a014c0d1016e014c71e827f004600a4024802700463c6c029802d082e0c6418b8211049a022a029c023009e1994035856900aa0c046e2402981a202dc011802900930ae401dc24f019d00a671e827f01a202dc011804f1e36009c01684bf00520844208804b070213b43034029813e008e0138025011a009401680d1016a0ac414b830d0076008c1ac8027005a034405a82b1004a0a5c0b180b900360d1c22c80b70c5e13b403381b9005100ee01380d1016a0ac401281108053150c2b94027804a00bc01680d10126012401380290306072401d84b909fa0dd424c403b81a20124014803b004e009401680930306072425c838101a201240148025005a024c0138183039212340c0802f0e7e3bec0364049812600ec012802f005a034404a83b900a6364405d84b9023a082c024809b85ea015204ac093004a) (ReplayFast.packedGroup 6 0xc4401f8314807b009c002801d001200ac01c803d004e0fe41a28311062a071c487890b007f0e3c1c6832f07c500f601786d68073009c02b80b7004e0d7c0028009003a31440158337006a36440ae835f0c1a3392015c02f00ae01f4671401d805600740e3402b805e0024001801b0022009c0078a230d520e4c1ed80350a42045a00ec003003600fc0138361068a1aa41c583db019a0072002c02b0012000c00d8005004e00f42c98589007200ea01ec0030036003c74b810a800b00bc0158c9700ae0134627800500790136046802f0056325c600802f038e09c400c859300e900ae017802b004e015c28e87150076000c00d804d007a0164627404d8a3a1c5401d804b800200e637e8034805700440ff800f007214740e84027808a00ac0258cdf0b1e015c0268c4b004e000c045807f08b6324a03fc02f00ae009c00d81ff1ca233bc2178fea809b0114015804b19be022c2b280928097011401580030036287c045804d155a012c677404d80560114045802318960254017802b008a003c012804d0eda0062026c02301e2312a015c045001e003401580e50006035c04f8b568057003c022804d014e00ac684404d808a003c012804d02c63474515846f00da008c0788c5880db00346508abb010a2d02026c04d06860114006802303d6058c09680a316bd0136006804500ae04b400482cb027a1ed456d4025805e33b468b800d014e004c05c400f805e011402b8021001a02041658025001e02e409f83430a8e03cc201840103d62b5439983651ab1003e001854701020084022800f1c4e35540268d3310c22902026cb570042003406b85470806100460d81eb15a61f8c6a982570b9619c2007c02f0a8e008404082cb008a003c40c846f0806389c69d80a51ac5003e0408021008a01341e4834907960f6c1c5842300da0ca405f832b011201fc09b885703b6003a03fc00d00ae01fc4df811f019d02261a3804506ca2914042c137010901362a380810042011402b80bb1c4e013404d808914c5026e2a38401014a2d2a044c76f16b502161a48f7707960e2c36440258042020400680250046021400181eb013611c41fc8f231d460d7c1ad83db071601b405f80db015602b412b80210a8e05640ad815d03323a8408a81190462274c44081330542022204dc02500460084006800303d6021404082cb0a8e100404d8d4300f630aa04dc0f10fce026a042c025010200841658085000600bc0118021001a07ac6b48c250f7602ba042c02301020084165800d0686004c0f58401005e3524399835f1a890096017808100420b2c00680850006151c0128ae915ba004c56587f7080607c439981ea804b021404080b5005e000c2a38e271ace00841658d69004a359205ac02f010200840068013016a28ec3b98d44816b00bc2a3800300420204165800d080607ac3508475018635ca042c081004201140018085016a034c06f80ef0b5628e2077c3e7000621840f140df854e2b22069c5470006034c7138ae081a7000c2a381bf010220ec52786d31ad502d604285470042020405a80d3037e1aa41ed83610102008416586a108de0d141c5806d017e007401f816881a70b2c7138aef0f9e2baa05ac02105960e4c05286fd15a102162a38021001a02141468f010c5a066c05a82bd173102162a3800301020084165800d03d602141fc81f10fed021606987e70fa20212069cae3018635b2042cae101a63652040c077004101f601e80df189d01d674b8cfc80e715142748018809705ac1b28074808b0414017800b085a2ac40228c97005e002c2858ce30a36008402b80ef1e6600bc01d822f19f90116216802f00162ac4010805701de146c799803b06a6338c2c7804b19f900ae02b8343003e008c02280ef001609540118aa9005600ec3b78cd8808b0d0c022807300a101be0378051008a007c03e820303ad01f60068b8d05962ee43e78bb480df0144022801f00de2ebc30d8ecf176901be011806f00e72aec006808505960aea037c00d00de32a41658d310f9e34b2037c3e707263b3c560405199a6007c5ce802315520d840288203098e1aa2028c02f00f901160178cd7005e345c68f801f1766008c55f8361001a3294165858f0b3e349c0c48383030a15b40ee86231069007e017808100ba01145d78bb1003e2eca022c02f00ba02040228d1f00360274651896d1a2a0b2c6928051181a3484037836706de0dac5a183c90796047c6c583dd084e0a8a037c02f1a3e3e5c18a80731a450116017805d010201bc68b8cd7001a3294165815f008a349a037c05d010201bc2c985430a2e3a9477680ff0596334c19b86d481ff328419b8ca880e311c41fc8f231d46047c6c5835b06ba0f741c782a280df01740378cd3007602c455483371c0600d41ed8d93040601c434f406f801a0b6c00484711d463c8c1e5838b07b6108c0368329034a115c328806f03b2215c51a8a2b0fce28ca040c0ef01fe04d40058081003503fe0778b9d176200345c680fb859603e62a2812e81df00bc5d9800b19ad017602e8c4681db000401a40938126324a073c0a7189101c6169807081c3148401a40df8a3a397206cc0a719bd035e65982cb1aad024e0e080a701250216649808519410356393816502e63482069c0c30cf503464868bc6819f008c0f540c19c06006a05bc35f01d2))) (q (q (ReplayFast.packedGroup 6 0x442a38003177a389c6a0801d897a021c60a401b8026001401082cb0036008416581c4803700bc5e2846f0a8e389c0a383c8802b151c04080210b1e04dc42b811503b2057435f8ffd04561d72008c003005e0204008800500262efc2a38e271a8e051c20f802f184a020c0354011805e0084002858f0b92020409b82cb001a215c0ec87f705561afc0f5822b01ba00447868ae71f9e19ea008c02f17a22f741898a78801f003c0048005002a00440068013173a334400080350006006c3e087a300f100560178014802300bc0088015801e32940068cd68023000c00a800f002202746474015802200540078c8f002633443d18cdc802b00442a28cd2802301dc007c0070596004400e80150006003c68e8a2b1a2a11bc036400f80060074008800f003e004c55c401f803a000c0078007002600aa00ac003021e001c00e8015003e146c1e78a2d0052218415b8d22803f001c165812e802b043c003800b003a004400a8a73137a0adc540803715850056003851b059604bc00e8015079e000c690401582e6146c00382cb025e00741e78ea1002a28b200ec02f0022001c0648abe802300bc00e80070596004c0088d0d1a2615140344011805e0074003800b0a363b0442a837f0022065c20d401d803a00940138013005a007c605402d800e0b2c6848d130f8201a2013c025000a2dca012c01d004a009c00280130006003c5d64027804a00145d74025821e001c00e82cb004a34740098d0901ca11bc1748d1b008e1f4451581bd026e0cac7034025803a0fa400382cb002600946898e0300d1009600e801f8006003a00ec02f003e00bc00e8d17004a043c003858f145e04dc04382e31a52011c712865f0379009601780051765007e0098d0c803b00bc6074011821e0ada007c30b002200140074011821e0fa40088c0d145a021c25e8d23008e02a2008c30b00de1f0400382cb0285003e5d8806f175d001e0088007001e339200bc01119c9001e001800f0042336400d8007001f00940138167001e005c002801d1741005e0078027004a004406c400f821e005c007811b056e00d40028013173e00dc50e400f805e005c0078ce2802f00bc013802d006a059c702801f0006005c00d402d8b123a5c013c021004a334c010800300362fec0138a1a802f146c2a28016804f00bc0108cd7000a2e7401b80350a3e3aa40654025800a00b404640238022338a00fc0051749007608c8e6d03da018200bcdb50075004e008800d001200440488011002e00741658005001a004c00f83db07ce00944f6802317c500960178011002e00740068013000a070400f830b025a00942a385eb1c4e0be42bd874c804b0f6c002861b13be008e04c8856803f00442f58011002e00741658005001a004c7018315050a0d7c28c80e2803b01dc0018091059607040028bd715f2279404f88571762079c2a38e270819005e0178011001a070400280170026002400180b310ae292a00bc011003a005c001800d000a2f1c52080f71965005e008800d0012000c0088005059604bc00f809f002e27941cb8a2c802f0704002813710ae21842e6840d002e2ec200fc011001a0024002801f03ca000c006800910ae273a00fc00315f100760088077059603e40088077003a00141658a4901ee2f3a00ec00500ee04b4237801d1e6e079c0f28baf09b21f245e6401d96ea302c2a382e9078500460028021001e004401d801d004a022c5d0800304d6006c7e18c93024e038418e401d805e004401d8021003a007c66b83e90006030200fc01d002200ec0e0800300361f04032804e803b0014033808c80230014001801b004e019c001801b003e008c013801d00623b3c5128f230792314422c851d002100c60108e7119b1007601380030036008c7678a251932079400e4027801e00140458ba1004e324c2a98cee804f00140078ba10046007c72c803503d20152011c02f003e003c002800300362034011808b174233bc2a98e591925008e1f48066803f00bc00780050382000c00d804f19da007c72c880a803f00bc001800f19da077c18a400f801e000c00d818f0201003e291810f1e6600ec007802f1e6600ec010810719ad0076031811a8023046c0198e5a801f03f40044005800a003c00880c700ed0046002800d001200440018005001e029c006801d004603aa00ec2cb025a29b2008c003000a003c053800d032a18740f58023017a0b2c04f8a8a801f000c002800d004e003c02280570022007c037802319462af40618d20802300140068027001e03d400e8163002228b419f8a348023003400480110062003406a8ea08063058c35483930d42215c1ed846f03b21dc4698402b801a01a464f82cb067e344a00ec00f000a003407a802700ae007403489631572008c02e8b3f00e2302200ec00f000a003407a8163003a07ac0118abd153626f4562885710c2380c0ec84c7158500760078005001a03d4013807b02c603c46094005805e003c0228057000a335c001801b016201445548cd100460432002c003004e00740028165009100160178027000a015c015803119c6251407381c7011a01c408d40318056009c00e810f000607ac04b8100805700140118aab004e0074007800300362acc074803100a50076046801d001200140138057005600e401e80230082224c44881c7068a) (ReplayFast.packedGroup 4 0x3400780050f82004c0258b9e801f00bc0068023001a000401a802f000a00345d28ed119f9002e017800b002a004400780131a69003e009800f10760054008800b003634e40078021059634ec0018d3308de0ba40028bba8017004c00783d3005e006c0078021002a00740058a3b026e2efc7868d46803b0074007802101f6006a00ec00f0042002c00180150036151c74a8013059228e400e8bbc803702040074015801e008400685470006005420181ea802b00bc00d8003001e005440880111036007c1e584230b1e1fdc06e822b018a074a00fc02f0006003c00d8005002a0044408881b0792163c3fb85190e9a007c5ab80d103162b4a00fc02f0022000c0078005003600543fb85191022206c1e584231d460e2c194832b003e017c53a82e915b1007e00787f7004200140068009002a004452287850d99006e01780150022290c0078021001a00240028bc90fee138433640158b1e24340074011801e004400a801f005e001400189e70a8e185c1fa801b0629007e010800d000a000c00f8025014207aa012c3f908e20d7c7ed89e8803f000c0028021001a204405081eb14a20d344f2401580220054007401b805e294c1af8a4a802b004c0178021001a000c0048a39003628ea008c00f004200340048013000a0054008801b002a)) (q (ReplayFast.packedGroup 3 0x2ac4760835910aa148c1728003013a1c340898138800300bc0058009000a000c04e8523001a3ccc01d800f000233f40d78034801f00bc0058005001200342918f33007603f4671400580120044005800f0012004c06c800d000200140178ced006a0d0c5d0880d05d23c8c22c842f1896169c6da400f80120044004800f00320054002800d002e004c7388b9e802f003400b4019800a00bc00a800d0032006c339880d00ce00bc00680190ce600d47ed8ecf0d960ef42328a2512aa0cbc047401b801a03b42cb83370086314200ac003005e00340028013174a338c0ef800d0002016a007c009001e0046001809c801f) (ReplayFast.packedGroup 1 0x4c00080a700150006003802f000200240028003013a00340394001805e002400680050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27235 : (runProg 6 (evenMask 217) (s27235,get4 s27235 0) p27235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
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
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s27235 := ⟨⟨⟨⟨⟨⟨Z158,Z5266,Z158,Z158⟩,⟨Z1342,(R Z6786 u68 68),Z1342,Z1342⟩,⟨Z2167,(R (R Z7325 u75 75) u83 83),Z2167,Z2167⟩,Z3147⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z6011 u68 68) u118 118),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1503,(R Z6920 u75 75),Z1503,Z1503⟩,⟨Z2329,Z7467,Z2329,Z2329⟩,Z3596⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6266 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R Z7052 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R Z7617 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4755⟩,⟨⟨Z1133,Z6506,Z1133,Z1133⟩,⟨(R Z1971 u118 118),Z7192,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 Z2876 119),Z5063⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5312,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1371,(R (R Z6810 u68 68) u83 83),Z1371,Z1371⟩,⟨Z2188,(R Z7359 u75 75),Z2188,Z2188⟩,Z3190⟩,⟨⟨Z621,Z6071,Z621,Z621⟩,⟨(R u32 Z1520 32),Z6952,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2346,Z7502,Z2346,Z2346⟩,Z3716⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6323,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u99 Z1796 99),(R Z7084 u71 71),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2557 113),(R Z7662 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4804⟩,⟨⟨(R u32 Z1206 32),(R Z6634 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R Z7217 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5104⟩⟩,⟨⟨⟨Z359,Z5596,Z359,Z359⟩,⟨(R u32 Z1431 32),(R Z6840 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z7406 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z676,(R Z6130 u71 71),Z676,Z676⟩,⟨(R u96 Z1561 96),(R Z6977 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),Z7543,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3827⟩,⟨⟨(R u116 Z1030 116),(R Z6382 u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1858 116),(R Z7108 u71 71),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7709,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4896⟩,⟨⟨Z1254,(R Z6723 u68 68),Z1254,Z1254⟩,⟨Z2083,(R Z7243 u118 118),Z2083,Z2083⟩,(R u123 Z3028 123),Z5152⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z5883 u71 71),(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1478,(R Z6889 u71 71),Z1478,Z1478⟩,⟨Z2304,Z7431,Z2304,Z2304⟩,Z3437⟩,⟨⟨Z720,Z6202,Z720,Z720⟩,⟨(R u96 Z1606 96),Z7013,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z7580 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3880⟩,⟨⟨Z1098,Z6450,Z1098,Z1098⟩,⟨Z1931,(R (R Z7147 u71 71) u118 118),Z1931,Z1931⟩,⟨(R u119 Z2817 119),(R Z7762 u118 118),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4960⟩,⟨⟨Z1313,(R Z6753 u68 68),Z1313,Z1313⟩,⟨Z2140,(R Z7286 u118 118),Z2140,Z2140⟩,(R u123 Z3082 123),Z5224⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5280,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1349,(R (R Z6793 u68 68) u83 83),Z1349,Z1349⟩,⟨Z2171,(R Z7332 u75 75),Z2171,Z2171⟩,Z3155⟩,⟨⟨Z568,(R Z6038 u75 75),Z568,Z568⟩,⟨Z1507,(R (R Z6927 u75 75) u118 118),Z1507,Z1507⟩,⟨Z2334,(R Z7480 u118 118),Z2334,Z2334⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6294,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z7060 u71 71) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z7633,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4763⟩,⟨⟨(R Z1144 u118 118),Z6538,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1976 u118 118),Z7199,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 Z2928 113),Z5067⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5368,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1385 u59 59),(R (R Z6817 u68 68) u83 83),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2212 u59 59),(R Z7374 u75 75),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6076,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1532 32),(R Z6959 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z7509,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3735⟩,⟨⟨(R u51 Z943 51),Z6338,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R Z7090 u71 71) u118 118),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u116 Z2666 116),Z7670,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z4811⟩,⟨⟨(R u32 Z1218 32),Z6649,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R Z7224 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2984,Z5116⟩⟩,⟨⟨⟨Z377,Z5658,Z377,Z377⟩,⟨(R u96 Z1445 96),(R Z6847 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z7412 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z680,(R Z6158 u71 71),Z680,Z680⟩,⟨(R u32 Z1576 32),Z6984,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z7551,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3858⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6411 u83 83),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7115 u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),Z7717,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4904⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6736 u68 68) u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7250,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R u123 Z3037 123),Z5178⟩⟩,⟨⟨⟨Z504,(R (R Z5958 u68 68) u71 71),Z504,Z504⟩,⟨Z1483,(R (R Z6896 u71 71) u118 118),Z1483,Z1483⟩,⟨Z2308,Z7437,Z2308,Z2308⟩,Z3456⟩,⟨⟨Z735,Z6222,Z735,Z735⟩,⟨(R u32 Z1629 32),Z7021,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z7587 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3885⟩,⟨⟨Z1104,Z6455,Z1104,Z1104⟩,⟨Z1937,(R Z7155 u71 71),Z1937,Z1937⟩,⟨(R u119 Z2827 119),Z7802,(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z4989⟩,⟨⟨Z1317,(R (R Z6759 u68 68) u118 118),Z1317,Z1317⟩,⟨Z2145,(R Z7299 u75 75),Z2145,Z2145⟩,Z3108,Z5242⟩⟩⟩,⟨⟨⟨⟨Z247,Z5298,Z247,Z247⟩,⟨Z1355,(R Z6798 u68 68),Z1355,Z1355⟩,⟨Z2178,(R (R Z7338 u75 75) u118 118),Z2178,Z2178⟩,Z3163⟩,⟨⟨Z590,(R Z6049 u83 83),Z590,Z590⟩,⟨Z1511,Z6938,Z1511,Z1511⟩,⟨Z2338,(R Z7490 u83 83),Z2338,Z2338⟩,Z3653⟩,⟨⟨Z894,Z6302,Z894,Z894⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7068 u71 71),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2507 113),Z7640,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4775⟩,⟨⟨Z1148,Z6559,Z1148,Z1148⟩,⟨(R (R Z2002 u35 35) u55 55),Z7205,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R u113 Z2936 113),Z5071⟩⟩,⟨⟨⟨Z308,Z5459,Z308,Z308⟩,⟨Z1413,(R (R Z6824 u68 68) u118 118),Z1413,Z1413⟩,⟨(R u123 (R u99 Z2223 99) 123),(R Z7382 u75 75),(R u123 (R u99 Z2223 99) 123),(R u123 (R u99 Z2223 99) 123)⟩,(R Z3235 u55 55)⟩,⟨⟨Z654,Z6098,Z654,Z654⟩,⟨(R u96 Z1547 96),(R Z6964 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z7515,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3760⟩,⟨⟨Z989,Z6353,Z989,Z989⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z7096 u71 71) u83 83),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 Z2671 116),Z7686,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4857⟩,⟨⟨(R u96 Z1235 96),(R Z6686 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z7230,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2989,Z5140⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5733,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1452 96),(R Z6862 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z7418 u83 83) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨Z702,(R Z6182 u83 83),Z702,Z702⟩,⟨(R u32 Z1582 32),Z6991,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z7567 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3862⟩,⟨⟨Z1070,(R Z6421 u83 83),Z1070,Z1070⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7123 u71 71) u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2749,Z7741,Z2749,Z2749⟩,Z4916⟩,⟨⟨(R Z1302 u81 81),(R (R Z6741 u68 68) u71 71),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2130 u97 97),Z7265,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u123 (R Z3047 u115 115) 123),Z5186⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z5974 u68 68),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1488,(R Z6904 u83 83),Z1488,Z1488⟩,⟨Z2313,Z7445,Z2313,Z2313⟩,Z3514⟩,⟨⟨Z739,(R Z6239 u75 75),Z739,Z739⟩,⟨(R u96 Z1643 96),(R Z7039 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z7594 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4742⟩,⟨⟨Z1113,Z6466,Z1113,Z1113⟩,⟨Z1950,(R Z7171 u71 71),Z1950,Z1950⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7824 u118 118),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z5027⟩,⟨⟨Z1333,(R (R Z6769 u68 68) u75 75),Z1333,Z1333⟩,⟨Z2153,(R Z7306 u75 75),Z2153,Z2153⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5258⟩⟩⟩,⟨⟨⟨⟨Z267,Z5306,Z267,Z267⟩,⟨Z1359,(R Z6805 u68 68),Z1359,Z1359⟩,⟨Z2183,(R (R Z7348 u75 75) u118 118),Z2183,Z2183⟩,Z3167⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z6062,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1515,(R Z6946 u83 83),Z1515,Z1515⟩,⟨Z2342,(R (R Z7496 u83 83) u118 118),Z2342,Z2342⟩,Z3680⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6311,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1755,(R (R Z7077 u71 71) u118 118),Z1755,Z1755⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7647 u118 118),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z4799⟩,⟨⟨(R u119 Z1178 119),Z6618,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u99 Z2014 99),Z7212,(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z2958,Z5091⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5537,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1424 32),(R Z6831 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z7398 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨(R Z668 u69 69),(R Z6114 u71 71),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z6971,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z7528,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3764⟩,⟨⟨Z1001,Z6370,Z1001,Z1001⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R (R Z7102 u71 71) u83 83) u118 118),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7694,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z4871⟩,⟨⟨(R u96 Z1242 96),(R Z6717 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7237,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2994,Z5144⟩⟩,⟨⟨⟨Z471,Z5745,Z471,Z471⟩,⟨Z1472,(R (R Z6875 u68 68) u118 118),Z1472,Z1472⟩,⟨Z2295,Z7424,Z2295,Z2295⟩,Z3397⟩,⟨⟨Z706,Z6188,Z706,Z706⟩,⟨(R u96 Z1602 96),Z6998,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R (R Z7573 u83 83) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3875⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6437 u83 83),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1924,(R Z7130 u71 71),Z1924,Z1924⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7749 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4932⟩,⟨⟨Z1307,(R (R Z6748 u68 68) u75 75),Z1307,Z1307⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7273 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3052,Z5207⟩⟩,⟨⟨⟨Z522,(R Z5990 u68 68),Z522,Z522⟩,⟨Z1499,Z6910,Z1499,Z1499⟩,⟨Z2319,Z7452,Z2319,Z2319⟩,Z3572⟩,⟨⟨(R Z774 u71 71),(R Z6250 u75 75),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1647 96),(R Z7045 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z7609 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4749⟩,⟨⟨Z1124,Z6490,Z1124,Z1124⟩,⟨Z1957,(R Z7185 u75 75),Z1957,Z1957⟩,Z2840,Z5058⟩,⟨⟨Z1338,(R (R Z6778 u68 68) u75 75),Z1338,Z1338⟩,⟨Z2162,(R Z7313 u75 75),Z2162,Z2162⟩,Z3133,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5267,Z159,Z159⟩,⟨Z1343,(R (R Z6788 u68 68) u118 118),Z1343,Z1343⟩,⟨Z2168,(R (R (R Z7327 u75 75) u83 83) u118 118),Z2168,Z2168⟩,Z3152⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z6026 u68 68),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1504,(R Z6922 u75 75),Z1504,Z1504⟩,⟨Z2330,(R Z7469 u118 118),Z2330,Z2330⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6274 u75 75) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R (R Z7054 u71 71) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R (R Z7624 u83 83) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4757⟩,⟨⟨Z1138,(R Z6513 u118 118),Z1138,Z1138⟩,⟨(R Z1973 u118 118),Z7194,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u123 (R u113 Z2921 113) 123),Z5064⟩⟩,⟨⟨⟨Z289,Z5338,Z289,Z289⟩,⟨Z1372,(R (R Z6811 u68 68) u83 83),Z1372,Z1372⟩,⟨Z2189,(R Z7361 u75 75),Z2189,Z2189⟩,(R Z3206 u118 118)⟩,⟨⟨Z622,Z6073,Z622,Z622⟩,⟨(R u32 Z1522 32),(R Z6954 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,Z7504,Z2347,Z2347⟩,Z3719⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6324,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z7085 u71 71),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2558 113),Z7664,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4805⟩,⟨⟨(R u32 Z1209 32),Z6641,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z7219 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5106⟩⟩,⟨⟨⟨Z360,Z5601,Z360,Z360⟩,⟨(R u32 Z1432 32),(R Z6841 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z7408,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z677,(R Z6138 u71 71),Z677,Z677⟩,⟨(R u32 Z1573 32),Z6979,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),Z7545,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3829⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6401 u83 83),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1871,(R Z7110 u71 71),Z1871,Z1871⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7711,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z4897⟩,⟨⟨Z1255,(R Z6724 u68 68),Z1255,Z1255⟩,⟨Z2084,Z7245,Z2084,Z2084⟩,(R u123 Z3031 123),Z5160⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5907,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1479,(R Z6891 u71 71),Z1479,Z1479⟩,⟨Z2305,Z7433,Z2305,Z2305⟩,Z3439⟩,⟨⟨Z721,Z6205,Z721,Z721⟩,⟨(R u96 Z1607 96),Z7015,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R Z7581 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3881⟩,⟨⟨Z1100,Z6451,Z1100,Z1100⟩,⟨Z1932,(R Z7149 u71 71),Z1932,Z1932⟩,⟨(R u119 Z2821 119),Z7767,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4961⟩,⟨⟨Z1314,(R Z6754 u68 68),Z1314,Z1314⟩,⟨Z2141,Z7291,Z2141,Z2141⟩,(R u123 (R u116 Z3086 116) 123),Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5287,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1350,(R Z6794 u68 68),Z1350,Z1350⟩,⟨Z2172,(R Z7333 u75 75),Z2172,Z2172⟩,Z3156⟩,⟨⟨Z579,Z6042,Z579,Z579⟩,⟨Z1508,(R Z6931 u75 75),Z1508,Z1508⟩,⟨Z2335,(R Z7482 u118 118),Z2335,Z2335⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6297 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,(R (R Z7061 u71 71) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z7635,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4766⟩,⟨⟨(R Z1145 u118 118),Z6542,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1977,(R Z7202 u83 83),Z1977,Z1977⟩,(R u123 (R u113 Z2930 113) 123),Z5068⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5388,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u123 Z1390 123),(R Z6819 u68 68),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z7376 u75 75),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3211⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6081 u118 118),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1533 32),(R Z6960 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7511,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3741⟩,⟨⟨(R u51 Z945 51),Z6345,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1818,(R Z7092 u71 71),Z1818,Z1818⟩,⟨(R u116 Z2667 116),Z7672,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z4817⟩,⟨⟨(R u32 Z1221 32),Z6650,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z7226 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2985,Z5127⟩⟩,⟨⟨⟨Z378,Z5712,Z378,Z378⟩,⟨(R u96 Z1446 96),(R Z6856 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z7413 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z694,(R Z6166 u71 71),Z694,Z694⟩,⟨(R u32 Z1578 32),Z6985,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R Z7558 u118 118),Z2401,Z2401⟩,Z3859⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6417 u83 83),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1899,(R Z7118 u71 71),Z1899,Z1899⟩,⟨(R u113 Z2725 113),(R Z7724 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4910⟩,⟨⟨Z1281,(R (R Z6737 u68 68) u71 71),Z1281,Z1281⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7252 u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u123 Z3038 123),Z5183⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R Z5962 u68 68),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1484,(R Z6898 u71 71),Z1484,Z1484⟩,⟨Z2310,(R Z7439 u118 118),Z2310,Z2310⟩,Z3458⟩,⟨⟨Z736,Z6230,Z736,Z736⟩,⟨(R u32 Z1632 32),(R Z7028 u118 118),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R Z7589 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3886⟩,⟨⟨Z1105,Z6462,Z1105,Z1105⟩,⟨Z1941,(R Z7157 u71 71),Z1941,Z1941⟩,⟨(R u119 Z2828 119),(R Z7809 u118 118),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z5003⟩,⟨⟨Z1325,(R Z6761 u68 68),Z1325,Z1325⟩,⟨Z2146,(R Z7300 u75 75),Z2146,Z2146⟩,Z3109,Z5247⟩⟩⟩,⟨⟨⟨⟨Z261,Z5303,Z261,Z261⟩,⟨Z1356,(R Z6799 u68 68),Z1356,Z1356⟩,⟨Z2179,(R Z7342 u75 75),Z2179,Z2179⟩,Z3164⟩,⟨⟨Z591,(R Z6051 u83 83),Z591,Z591⟩,⟨Z1512,Z6939,Z1512,Z1512⟩,⟨Z2339,(R Z7491 u83 83),Z2339,Z2339⟩,Z3654⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6306,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7072 u71 71),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2508 113),Z7642,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4777⟩,⟨⟨Z1154,Z6566,Z1154,Z1154⟩,⟨(R u99 Z2004 99),Z7207,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R u113 Z2937 113),Z5072⟩⟩,⟨⟨⟨Z309,Z5476,Z309,Z309⟩,⟨(R u32 Z1414 32),(R Z6826 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 Z2226 99),(R (R Z7389 u75 75) u118 118),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z660,(R Z6102 u71 71),Z660,Z660⟩,⟨(R u96 Z1548 96),(R (R Z6966 u83 83) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z7523,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3761⟩,⟨⟨Z990,Z6354,Z990,Z990⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z7097 u71 71) u83 83),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 Z2672 116),Z7689,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4858⟩,⟨⟨(R u96 Z1236 96),Z6705,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z7231,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2990,Z5141⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5738,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1456 96),(R (R Z6864 u68 68) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z7420 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z703,(R Z6184 u83 83),Z703,Z703⟩,⟨(R u96 Z1599 96),Z6993,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z7568 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3863⟩,⟨⟨Z1077,(R Z6422 u83 83),Z1077,Z1077⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7125 u71 71),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2754,(R Z7743 u118 118),Z2754,Z2754⟩,Z4921⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z6743 u68 68) u71 71) u118 118),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7267 u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u123 (R Z3049 u115 115) 123),Z5197⟩⟩,⟨⟨⟨(R Z511 u66 66),(R (R Z5978 u68 68) u83 83),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1489,Z6905,Z1489,Z1489⟩,⟨Z2314,Z7446,Z2314,Z2314⟩,Z3540⟩,⟨⟨Z740,(R (R Z6242 u75 75) u83 83),Z740,Z740⟩,⟨(R u96 Z1644 96),(R Z7041 u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z7596 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4743⟩,⟨⟨Z1114,(R Z6474 u118 118),Z1114,Z1114⟩,⟨Z1951,(R Z7176 u75 75),Z1951,Z1951⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7826 u118 118),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z5030⟩,⟨⟨Z1335,(R (R Z6771 u68 68) u75 75),Z1335,Z1335⟩,⟨Z2154,(R (R Z7307 u75 75) u83 83),Z2154,Z2154⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5259⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5308,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1360,(R (R Z6806 u68 68) u83 83),Z1360,Z1360⟩,⟨Z2185,(R Z7354 u75 75),Z2185,Z2185⟩,Z3176⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z6064,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1516,Z6947,Z1516,Z1516⟩,⟨Z2343,(R Z7498 u83 83),Z2343,Z2343⟩,Z3708⟩,⟨⟨Z920,Z6318,Z920,Z920⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7079 u71 71),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7649,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z4800⟩,⟨⟨(R u119 Z1189 119),Z6625,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z7214,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z2959,Z5093⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5540,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1425 32),(R Z6832 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z7401,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6118 u71 71) u83 83),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z6972,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z7530,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3784⟩,⟨⟨(R Z1014 u52 52),Z6373,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z7104 u71 71) u83 83),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7696,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z4874⟩,⟨⟨(R u96 Z1244 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z7238,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2996,Z5145⟩⟩,⟨⟨⟨Z472,Z5746,Z472,Z472⟩,⟨Z1473,(R (R Z6877 u68 68) u118 118),Z1473,Z1473⟩,⟨Z2300,Z7426,Z2300,Z2300⟩,Z3399⟩,⟨⟨Z714,Z6190,Z714,Z714⟩,⟨(R u96 Z1603 96),Z7000,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z7575 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3876⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6439 u83 83),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1925,(R (R Z7132 u71 71) u118 118),Z1925,Z1925⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7751,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4935⟩,⟨⟨Z1309,(R Z6750 u68 68),Z1309,Z1309⟩,⟨Z2136,Z7275,Z2136,Z2136⟩,(R Z3075 u59 59),Z5211⟩⟩,⟨⟨⟨Z531,(R Z5998 u68 68),Z531,Z531⟩,⟨Z1500,(R Z6912 u118 118),Z1500,Z1500⟩,⟨Z2326,Z7461,Z2326,Z2326⟩,Z3579⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z6254 u75 75),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1648 96),(R Z7046 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z7611 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4751⟩,⟨⟨Z1126,Z6494,Z1126,Z1126⟩,⟨Z1959,(R Z7187 u75 75),Z1959,Z1959⟩,(R (R Z2865 u52 52) u55 55),Z5059⟩,⟨⟨Z1339,(R (R Z6780 u68 68) u83 83),Z1339,Z1339⟩,⟨Z2164,(R (R Z7320 u75 75) u83 83),Z2164,Z2164⟩,Z3139,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5272,Z160,Z160⟩,⟨Z1347,(R Z6790 u68 68),Z1347,Z1347⟩,⟨Z2169,(R (R Z7329 u75 75) u83 83),Z2169,Z2169⟩,Z3153⟩,⟨⟨Z565,(R Z6030 u71 71),Z565,Z565⟩,⟨Z1505,(R Z6924 u75 75),Z1505,Z1505⟩,⟨Z2332,Z7471,Z2332,Z2332⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6282 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),(R (R Z7626 u83 83) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4760⟩,⟨⟨Z1142,(R Z6515 u118 118),Z1142,Z1142⟩,⟨(R Z1974 u118 118),Z7195,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2924 113),Z5065⟩⟩,⟨⟨⟨Z293,Z5349,Z293,Z293⟩,⟨Z1374,(R (R (R Z6813 u68 68) u83 83) u118 118),Z1374,Z1374⟩,⟨Z2193,(R Z7370 u75 75),Z2193,Z2193⟩,Z3207⟩,⟨⟨Z628,Z6074,Z628,Z628⟩,⟨(R u32 Z1523 32),Z6956,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z7505,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3724⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6329 u118 118),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z7087 u71 71),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R (R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55) u59 59),Z7666,(R (R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55) u59 59),(R (R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55) u59 59)⟩,Z4806⟩,⟨⟨(R u32 Z1210 32),Z6642,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z7220 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2978,Z5107⟩⟩,⟨⟨⟨Z372,Z5603,Z372,Z372⟩,⟨(R u96 Z1440 96),(R (R Z6843 u68 68) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z7410,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z678,(R Z6142 u71 71),Z678,Z678⟩,⟨(R u32 Z1574 32),Z6981,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),(R Z7547 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3830⟩,⟨⟨Z1042,(R Z6407 u83 83),Z1042,Z1042⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7111 u71 71),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7713 u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z4901⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6726 u68 68) u118 118),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7247,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R u123 Z3032 123),Z5163⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5951,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1481,(R Z6893 u71 71),Z1481,Z1481⟩,⟨Z2306,Z7434,Z2306,Z2306⟩,Z3452⟩,⟨⟨Z723,Z6206,Z723,Z723⟩,⟨(R u96 Z1608 96),(R Z7017 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R Z7583 u83 83) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3883⟩,⟨⟨Z1101,Z6453,Z1101,Z1101⟩,⟨Z1934,(R Z7151 u71 71),Z1934,Z1934⟩,⟨(R u119 Z2822 119),(R Z7798 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4972⟩,⟨⟨Z1315,(R Z6756 u68 68),Z1315,Z1315⟩,⟨Z2142,(R Z7295 u75 75),Z2142,Z2142⟩,(R u123 (R u116 Z3087 116) 123),Z5233⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5290,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1351,(R Z6795 u68 68),Z1351,Z1351⟩,⟨Z2176,(R Z7335 u75 75),Z2176,Z2176⟩,Z3157⟩,⟨⟨Z580,Z6046,Z580,Z580⟩,⟨Z1509,(R Z6933 u83 83),Z1509,Z1509⟩,⟨Z2336,Z7487,Z2336,Z2336⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6298 u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,(R (R (R Z7063 u71 71) u75 75) u118 118),Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z7636,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4769⟩,⟨⟨(R Z1146 u118 118),(R Z6550 u118 118),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1981,Z7203,Z1981,Z1981⟩,(R u123 (R u113 Z2933 113) 123),Z5069⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5422,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u123 Z1399 123),(R Z6821 u68 68),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R u99 Z2217 99),(R (R Z7378 u75 75) u118 118),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6082 u118 118),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1535 32),(R Z6961 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z7512,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3758⟩,⟨⟨(R u51 Z954 51),Z6346,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1831,(R Z7094 u71 71),Z1831,Z1831⟩,⟨(R u116 Z2668 116),(R Z7679 u118 118),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z4850⟩,⟨⟨(R u96 Z1229 96),Z6651,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7227,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2987,Z5133⟩⟩,⟨⟨⟨Z379,Z5720,Z379,Z379⟩,⟨(R u96 Z1450 96),(R (R Z6858 u68 68) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z7415 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨Z695,(R Z6170 u75 75),Z695,Z695⟩,⟨(R u32 Z1580 32),(R Z6987 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7560 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3860⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6418 u83 83),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1905,(R Z7120 u71 71),Z1905,Z1905⟩,⟨(R u113 Z2726 113),(R Z7726 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4912⟩,⟨⟨Z1287,(R (R Z6738 u68 68) u71 71),Z1287,Z1287⟩,⟨Z2110,Z7254,Z2110,Z2110⟩,(R u123 Z3044 123),Z5184⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z5966 u68 68) u75 75),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1485,(R Z6900 u71 71),Z1485,Z1485⟩,⟨Z2311,Z7441,Z2311,Z2311⟩,Z3510⟩,⟨⟨Z737,(R Z6234 u75 75),Z737,Z737⟩,⟨(R u32 Z1636 32),(R Z7030 u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z7590 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4734⟩,⟨⟨Z1108,Z6463,Z1108,Z1108⟩,⟨Z1942,(R (R Z7164 u71 71) u118 118),Z1942,Z1942⟩,⟨(R u119 Z2829 119),(R Z7811 u118 118),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z5007⟩,⟨⟨Z1327,(R Z6763 u68 68),Z1327,Z1327⟩,⟨Z2150,(R (R Z7302 u75 75) u118 118),Z2150,Z2150⟩,Z3115,Z5253⟩⟩⟩,⟨⟨⟨⟨Z262,Z5304,Z262,Z262⟩,⟨Z1357,(R (R Z6801 u68 68) u118 118),Z1357,Z1357⟩,⟨Z2180,(R Z7345 u75 75),Z2180,Z2180⟩,Z3165⟩,⟨⟨Z607,Z6054,Z607,Z607⟩,⟨Z1513,(R Z6941 u118 118),Z1513,Z1513⟩,⟨Z2340,(R Z7493 u83 83),Z2340,Z2340⟩,Z3656⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6309,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7074 u71 71),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2515 113),Z7644,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4779⟩,⟨⟨Z1160,Z6602,Z1160,Z1160⟩,⟨(R u119 Z2006 119),Z7208,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2939 113),Z5077⟩⟩,⟨⟨⟨Z310,Z5479,Z310,Z310⟩,⟨(R u32 Z1418 32),(R Z6828 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 (R u99 Z2229 99) 123),(R (R Z7391 u75 75) u118 118),(R u123 (R u99 Z2229 99) 123),(R u123 (R u99 Z2229 99) 123)⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6106 u71 71) u75 75),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6968 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7524,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3762⟩,⟨⟨Z991,Z6358,Z991,Z991⟩,⟨(R u99 Z1845 99),(R (R Z7099 u71 71) u83 83),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 Z2673 116),Z7690,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4868⟩,⟨⟨(R u96 Z1238 96),Z6707,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z7233 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2991,Z5142⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5743,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1458 96),(R Z6866 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z7422 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨Z704,Z6185,Z704,Z704⟩,⟨(R u96 Z1600 96),Z6994,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z7570 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3864⟩,⟨⟨(R Z1090 u81 81),(R (R Z6429 u83 83) u118 118),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7127 u71 71),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7745,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4926⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6745 u68 68) u71 71),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7269,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u123 (R Z3050 u115 115) 123),Z5203⟩⟩,⟨⟨⟨Z518,(R Z5981 u68 68),Z518,Z518⟩,⟨Z1497,Z6907,Z1497,Z1497⟩,⟨Z2315,(R Z7448 u118 118),Z2315,Z2315⟩,Z3566⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R Z6245 u75 75),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1645 96),(R Z7042 u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z7605 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4745⟩,⟨⟨Z1115,Z6482,Z1115,Z1115⟩,⟨Z1954,(R Z7178 u75 75),Z1954,Z1954⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7831,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z5040⟩,⟨⟨Z1336,(R (R Z6772 u68 68) u75 75),Z1336,Z1336⟩,⟨Z2156,(R Z7310 u75 75),Z2156,Z2156⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5260⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5310,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1362,(R (R Z6807 u68 68) u83 83),Z1362,Z1362⟩,⟨Z2186,(R Z7355 u75 75),Z2186,Z2186⟩,Z3181⟩,⟨⟨(R Z617 u68 68),Z6069,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1517,Z6949,Z1517,Z1517⟩,⟨Z2344,(R Z7500 u83 83),Z2344,Z2344⟩,Z3710⟩,⟨⟨Z922,Z6321,Z922,Z922⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7082 u71 71) u83 83),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7651,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z4801⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z6626,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R u119 Z2017 119),(R Z7215 u83 83),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2965,Z5095⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5541,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1426 32),(R (R Z6834 u68 68) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z7403,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6122 u71 71),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z6974,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),Z7539,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3787⟩,⟨⟨(R Z1015 u52 52),Z6374,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R Z7106 u71 71) u83 83),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7705,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z4876⟩,⟨⟨(R u96 Z1245 96),(R Z6719 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z7240,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2997,Z5146⟩⟩,⟨⟨⟨Z475,Z5772,Z475,Z475⟩,⟨Z1476,(R Z6882 u68 68),Z1476,Z1476⟩,⟨Z2301,Z7427,Z2301,Z2301⟩,Z3434⟩,⟨⟨Z715,Z6194,Z715,Z715⟩,⟨(R u96 Z1604 96),Z7009,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z7577 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3878⟩,⟨⟨Z1095,(R Z6446 u83 83),Z1095,Z1095⟩,⟨Z1929,(R Z7134 u71 71),Z1929,Z1929⟩,⟨(R u119 Z2815 119),Z7753,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z4955⟩,⟨⟨Z1311,(R (R Z6751 u68 68) u83 83),Z1311,Z1311⟩,⟨Z2138,Z7277,Z2138,Z2138⟩,(R (R Z3077 u52 52) u59 59),Z5213⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z6002 u68 68),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1501,Z6914,Z1501,Z1501⟩,⟨Z2327,(R Z7463 u118 118),Z2327,Z2327⟩,Z3589⟩,⟨⟨Z777,(R Z6261 u75 75),Z777,Z777⟩,⟨(R u96 Z1649 96),(R (R Z7048 u71 71) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z7613 u83 83) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4753⟩,⟨⟨Z1127,Z6495,Z1127,Z1127⟩,⟨Z1963,(R Z7189 u83 83),Z1963,Z1963⟩,(R u119 (R u116 Z2872 116) 119),Z5060⟩,⟨⟨Z1340,(R Z6783 u68 68),Z1340,Z1340⟩,⟨Z2165,(R (R Z7322 u75 75) u83 83),Z2165,Z2165⟩,Z3140,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5277,Z161,Z161⟩,⟨Z1348,(R Z6792 u68 68),Z1348,Z1348⟩,⟨Z2170,(R (R Z7331 u75 75) u83 83),Z2170,Z2170⟩,Z3154⟩,⟨⟨Z567,Z6034,Z567,Z567⟩,⟨Z1506,(R Z6925 u75 75),Z1506,Z1506⟩,⟨Z2333,Z7473,Z2333,Z2333⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6290 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),(R (R Z7058 u71 71) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z7631 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4761⟩,⟨⟨(R Z1143 u118 118),Z6530,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1975 u118 118),(R Z7197 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u113 Z2927 113),Z5066⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5350,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1383 u59 59),(R (R Z6815 u68 68) u83 83),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2202,(R (R Z7372 u75 75) u118 118),Z2202,Z2202⟩,(R Z3208 u118 118)⟩,⟨⟨Z634,Z6075,Z634,Z634⟩,⟨(R u32 Z1531 32),Z6958,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z7507 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3733⟩,⟨⟨Z941,(R Z6330 u118 118),Z941,Z941⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z7088 u71 71),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u116 Z2665 116),(R Z7668 u118 118),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z4808⟩,⟨⟨(R u32 Z1215 32),Z6643,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R (R Z7222 u83 83) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2979,Z5110⟩⟩,⟨⟨⟨Z375,Z5645,Z375,Z375⟩,⟨(R u96 Z1444 96),(R Z6845 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z7411 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z679,(R (R Z6150 u71 71) u118 118),Z679,Z679⟩,⟨(R u32 Z1575 32),Z6982,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z7549,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3831⟩,⟨⟨Z1044,(R Z6410 u83 83),Z1044,Z1044⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7113 u71 71) u118 118),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7715,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z4903⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6728 u68 68),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7249,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u123 Z3035 123),Z5167⟩⟩,⟨⟨⟨Z501,(R Z5954 u68 68),Z501,Z501⟩,⟨Z1482,(R Z6894 u71 71),Z1482,Z1482⟩,⟨Z2307,Z7436,Z2307,Z2307⟩,Z3454⟩,⟨⟨Z724,(R Z6214 u118 118),Z724,Z724⟩,⟨(R u32 Z1628 32),Z7019,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z7585 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3884⟩,⟨⟨Z1102,Z6454,Z1102,Z1102⟩,⟨Z1936,(R (R Z7153 u71 71) u118 118),Z1936,Z1936⟩,⟨(R u119 Z2823 119),Z7800,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4977⟩,⟨⟨Z1316,(R Z6757 u68 68),Z1316,Z1316⟩,⟨Z2144,(R Z7297 u75 75),Z2144,Z2144⟩,Z3105,Z5236⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5293,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1353,(R Z6796 u68 68),Z1353,Z1353⟩,⟨Z2177,(R Z7336 u75 75),Z2177,Z2177⟩,Z3158⟩,⟨⟨Z588,Z6048,Z588,Z588⟩,⟨Z1510,Z6936,Z1510,Z1510⟩,⟨Z2337,(R Z7489 u83 83),Z2337,Z2337⟩,Z3620⟩,⟨⟨Z883,(R Z6299 u83 83),Z883,Z883⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R Z7065 u71 71) u75 75),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2487 112),(R Z7638 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4773⟩,⟨⟨(R Z1147 u118 118),Z6558,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1992,Z7204,Z1992,Z1992⟩,(R u123 (R u113 Z2934 113) 123),Z5070⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5455,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z6822 u68 68),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u123 Z2218 123),(R Z7380 u75 75),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R Z3234 u59 59)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6090,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1546 96),(R Z6963 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z7514,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3759⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6347,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1833,(R (R Z7095 u71 71) u83 83),Z1833,Z1833⟩,⟨(R u116 Z2670 116),(R Z7681 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4854⟩,⟨⟨(R u96 Z1232 96),(R Z6678 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z7228,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2988,Z5139⟩⟩,⟨⟨⟨Z395,Z5727,Z395,Z395⟩,⟨(R u96 Z1451 96),(R Z6860 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z7416 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨Z697,Z6174,Z697,Z697⟩,⟨(R u32 Z1581 32),Z6989,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z7565,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3861⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6419 u83 83),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1918 u97 97),(R Z7121 u71 71),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,Z7731,Z2748,Z2748⟩,Z4915⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6740 u68 68) u71 71),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2115,Z7256,Z2115,Z2115⟩,(R u123 (R Z3046 u115 115) 123),Z5185⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z5970 u68 68),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1486,Z6903,Z1486,Z1486⟩,⟨Z2312,Z7443,Z2312,Z2312⟩,Z3512⟩,⟨⟨Z738,(R Z6238 u75 75),Z738,Z738⟩,⟨(R u32 Z1642 32),Z7035,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R (R Z7592 u83 83) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4736⟩,⟨⟨Z1112,Z6465,Z1112,Z1112⟩,⟨Z1943,(R (R Z7166 u71 71) u118 118),Z1943,Z1943⟩,⟨(R u119 Z2833 119),Z7816,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z5024⟩,⟨⟨Z1330,(R (R (R Z6766 u68 68) u75 75) u83 83),Z1330,Z1330⟩,⟨Z2151,(R Z7304 u75 75),Z2151,Z2151⟩,Z3121,Z5256⟩⟩⟩,⟨⟨⟨⟨Z263,Z5305,Z263,Z263⟩,⟨Z1358,(R Z6803 u68 68),Z1358,Z1358⟩,⟨Z2182,(R Z7346 u75 75),Z2182,Z2182⟩,Z3166⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z6058,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1514,Z6943,Z1514,Z1514⟩,⟨Z2341,(R Z7494 u83 83),Z2341,Z2341⟩,Z3672⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6310,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1749,(R Z7075 u71 71),Z1749,Z1749⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7645,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z4782⟩,⟨⟨(R Z1173 u55 55),(R Z6610 u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z7210 u118 118),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z2946,Z5083⟩⟩,⟨⟨⟨Z320,Z5530,Z320,Z320⟩,⟨(R u32 Z1419 32),(R Z6829 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 (R u99 Z2232 99) 123),(R Z7396 u75 75),(R u123 (R u99 Z2232 99) 123),(R u123 (R u99 Z2232 99) 123)⟩,(R u123 Z3250 123)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6110 u71 71),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6970 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7526 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3763⟩,⟨⟨Z992,Z6362,Z992,Z992⟩,⟨(R u99 Z1846 99),(R (R Z7100 u71 71) u83 83),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2674 116),(R Z7692 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4869⟩,⟨⟨(R u96 Z1241 96),(R Z6714 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z7235,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2993,Z5143⟩⟩,⟨⟨⟨Z459,Z5744,Z459,Z459⟩,⟨Z1466,(R Z6868 u68 68),Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z7423,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨Z705,Z6186,Z705,Z705⟩,⟨(R u96 Z1601 96),(R Z6996 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z7571 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3874⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6431 u83 83) u118 118),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7129 u71 71),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7747,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4931⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6747 u68 68) u71 71),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7271,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u123 (R Z3051 u115 115) 123),Z5206⟩⟩,⟨⟨⟨Z519,(R Z5986 u68 68),Z519,Z519⟩,⟨Z1498,Z6909,Z1498,Z1498⟩,⟨Z2318,Z7450,Z2318,Z2318⟩,Z3568⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R Z6246 u75 75),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1646 96),(R Z7043 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z7607 u83 83) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4746⟩,⟨⟨Z1122,Z6483,Z1122,Z1122⟩,⟨Z1955,(R Z7181 u75 75),Z1955,Z1955⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7847 u118 118),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z5057⟩,⟨⟨Z1337,(R (R (R Z6774 u68 68) u75 75) u118 118),Z1337,Z1337⟩,⟨Z2159,(R Z7312 u75 75),Z2159,Z2159⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5261⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5311,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1363,(R (R Z6808 u68 68) u83 83),Z1363,Z1363⟩,⟨Z2187,(R (R Z7357 u75 75) u118 118),Z2187,Z2187⟩,Z3182⟩,⟨⟨Z618,Z6070,Z618,Z618⟩,⟨Z1518,Z6951,Z1518,Z1518⟩,⟨Z2345,Z7501,Z2345,Z2345⟩,Z3715⟩,⟨⟨Z927,Z6322,Z927,Z927⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7083 u71 71),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),Z7660,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4802⟩,⟨⟨(R u32 Z1203 32),Z6627,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z7216 u83 83),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5103⟩⟩,⟨⟨⟨Z354,Z5570,Z354,Z354⟩,⟨(R u32 Z1430 32),(R Z6836 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z7404,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,(R Z6126 u71 71),Z671,Z671⟩,⟨(R u96 Z1560 96),Z6975,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z7541 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3826⟩,⟨⟨(R u116 Z1028 116),Z6375,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1856 116),(R Z7107 u71 71),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7707 u118 118),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z4887⟩,⟨⟨(R u96 Z1247 96),(R Z6721 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,Z7241,Z2079,Z2079⟩,(R u123 Z3026 123),Z5147⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5809,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1477,(R Z6887 u71 71),Z1477,Z1477⟩,⟨Z2302,(R Z7429 u118 118),Z2302,Z2302⟩,Z3436⟩,⟨⟨Z717,Z6201,Z717,Z717⟩,⟨(R u96 Z1605 96),(R Z7011 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7578 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3879⟩,⟨⟨Z1096,Z6449,Z1096,Z1096⟩,⟨Z1930,(R Z7136 u71 71),Z1930,Z1930⟩,⟨(R u119 Z2816 119),(R Z7760 u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z4957⟩,⟨⟨Z1312,(R Z6752 u68 68),Z1312,Z1312⟩,⟨Z2139,(R Z7284 u118 118),Z2139,Z2139⟩,(R u123 (R u116 Z3080 116) 123),Z5217⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R (R Z6010 u68 68) u118 118),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1502,Z6916,Z1502,Z1502⟩,⟨Z2328,Z7465,Z2328,Z2328⟩,Z3593⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6262 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),(R Z7050 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z7615 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4754⟩,⟨⟨Z1129,Z6502,Z1129,Z1129⟩,⟨Z1968,Z7190,Z1968,Z1968⟩,(R u119 (R u116 Z2873 116) 119),Z5062⟩,⟨⟨Z1341,(R Z6785 u68 68),Z1341,Z1341⟩,⟨Z2166,(R (R Z7324 u75 75) u83 83),Z2166,Z2166⟩,Z3145,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27235 ok27235)
