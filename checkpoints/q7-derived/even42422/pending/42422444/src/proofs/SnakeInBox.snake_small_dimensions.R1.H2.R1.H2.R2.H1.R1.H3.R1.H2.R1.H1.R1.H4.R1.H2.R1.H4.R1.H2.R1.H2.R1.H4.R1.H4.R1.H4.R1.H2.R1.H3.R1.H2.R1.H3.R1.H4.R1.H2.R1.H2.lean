import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s41448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 1098968476817358884) (lf 90117)) (node (lf 7046766629) (lf 7526956208386795044880) (lf 7046766629) (lf 7046766629)) (node (lf 1486230763086635018) (lf 981886985562701882) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 860197) (lf 1157560360137310318) (lf 860197) (lf 860197))) (node (node (lf 13624500363) (lf 3342703) (lf 1071972167417921618) (lf 13624500363)) (node (lf 131403384971407) (lf 7527028270378879615000) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 9371909873022863589454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161131920359472) (lf 9076707886164538376200) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114910844559497) (lf 1144003925751349272) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639145) (lf 7379454321087469649950) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 909815644944941070) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 945832894541742092) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698143891) (lf 1144009973803499566) (lf 14698143891) (lf 14698143891)) (node (lf 499761) (lf 8855337967672552390696) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 1157540564364312618) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 7305649324896429572116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 909820590197129258) (lf 13355786375)) (node (lf 32438747504683) (lf 7895918111459421437968) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 963886880704348244) (lf 14027432139) (lf 14027432139)) (node (lf 1958123) (lf 9002641686692668473352) (lf 1958123) (lf 1958123))) (node (node (lf 112711552868493) (lf 3473785) (lf 9224480056511715786868) (lf 112711552868493)) (node (lf 7583703081) (lf 7379508360984463310872) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 141300532297761) (lf 16174948559) (lf 16174948559)) (node (lf 8121131093) (lf 6272532573176966791180) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751533025091626) (lf 1080963976731164702) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1108004270019068102) (lf 1157515274120101908) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067229371) (lf 666610817155891214) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10537312397) (lf 117659959320662) (lf 10537312397) (lf 10537312397)) (node (lf 1450145) (lf 7527055302971760164908) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1157536168196784198) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170948) (lf 3244363) (lf 9224471008630530801706) (lf 9740205152083657170948)) (node (lf 26941055131661) (lf 1116992772810670096) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139599) (lf 7822320309438543102010) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554573144268) (lf 7748299118475156291592) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 9961593105863934074890) (lf 3473791) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1482805) (lf 7896134288639582126104) (lf 1482805) (lf 1482805)) (node (lf 118211795902611) (lf 1157555955245629448) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004367540) (lf 9002677717688710758412) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 954862087250813074) (lf 837761900606865448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107757) (lf 7895990182247599030312) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 1157518573728776228) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 765690008958222350) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 954875282128011340) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 1144014372588208174) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 1157540566511796298) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 1107966880113295380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3342675) (lf 9224471024023693590598) (lf 1138699)) (node (lf 6936768500368374268044) (lf 7895909108658213191704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 8855365006862502707272) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 7453250292487068925960) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296204436) (lf 9297870667660967264284) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530389) (lf 141296640262156) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805995245751) (lf 8781415867995595816972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007061) (lf 927836092177694764) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228243487) (lf 900819992307105832) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439179) (lf 1098968476816801825) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388959) (lf 9224281842053018107918) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3557138469) (lf 1135024764781297750) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877768) (lf 8855364992568851546158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1098993768604794962) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 8781541981979301953572) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 9076870031144286797860) (lf 1335431)) (node (lf 57727112224777) (lf 5829873768000938803216) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 1144016572148334650) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 1126034058066739316) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3457393) (lf 9003083080138081812562) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 8043537104443686584344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 9150666037728258162766) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731607728) (lf 9076743914961557405704) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674638256168252850312) (lf 810737553593761820) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 7600833264370896437278) (lf 12416622745) (lf 12416622745)) (node (lf 7986733143) (lf 88520216346638) (lf 7986733143) (lf 7986733143)) (node (lf 9445854497302812229816) (lf 9224317869750525509644) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 837756402579685514) (lf 918833290969448500) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1564861) (lf 8855364989270316662824) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 141298653528106) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 8781388850795878055956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 9224281857446180896810) (lf 13745036271621)) (node (lf 1342097980676988938) (lf 7895963147455695224848) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 13758980237) (lf 1080981570527821910) (lf 13758980237) (lf 13758980237)) (node (lf 16846282987) (lf 6051171642093026263048) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702673) (lf 918834389742878744) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 725160912994074632) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 639588119879991308) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981046451145187332) (lf 918823944785068062) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16845889723) (lf 7600977379558972555294) (lf 16845889723) (lf 16845889723)) (node (lf 5973401685) (lf 891801246838079508) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 9224038647673139658766) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14832345229) (lf 138550680248444) (lf 14832345229) (lf 14832345229)) (node (lf 14295867593) (lf 7822320301741961707564) (lf 14295867593) (lf 14295867593)) (node (lf 6376087639) (lf 108862456528966) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 9224263830953043476500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 9076707920249398837318) (lf 92919001325703)) (node (lf 11068316686594672459788) (lf 7896125277042280857616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556295) (lf 9150485882748046737466) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554572898476) (lf 9076464691784659927048) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96216999387271) (lf 734172510832263184) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094074901) (lf 9371927857734559154200) (lf 4094074901) (lf 4094074901)) (node (lf 120410953375891) (lf 725160913262510092) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511255) (lf 7305649320498383061004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 18656509976) (lf 954855490918711336) (lf 18656509976) (lf 18656509976)) (node (lf 12685107357) (lf 9297942731852075089960) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 909817295487451172) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 9224137726864941989902) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319069) (lf 1117004868713644108) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 9297996778346138517550) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 1071967772794011722) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 9224470996535902896148) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2885804043) (lf 3391835) (lf 9002956974950468698186) (lf 2885804043)) (node (lf 3288719375) (lf 819742003800817688) (lf 3288719375) (lf 3288719375)) (node (lf 131405532717255) (lf 8855401035659521736776) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407143362735) (lf 9002776794681489833992) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 756694357796782104) (lf 1187857) (lf 1187857)) (node (lf 135252682408119) (lf 7600815248872875294748) (lf 135252682408119) (lf 135252682408119)) (node (lf 14295916693) (lf 1157559254048997388) (lf 14295916693) (lf 14295916693)) (node (lf 9372063017957968363734) (lf 7453376395475658784780) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 972878685320454292) (lf 1116987276527599660) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 981884785599922216) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 1107975676205760545) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 9076743918260092289038) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413531813) (lf 1144034163059310682) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 8855401021365870575662) (lf 13490512009) (lf 13490512009)) (node (lf 1777825) (lf 1126015366369067090) (lf 1777825) (lf 1777825)) (node (lf 3211559) (lf 7748542328248197529636) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 89070240874630) (lf 3326259) (lf 9224480012531250675748) (lf 89070240874630)) (node (lf 101716168319113) (lf 7600761199080276983824) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982156300426) (lf 1080973873946427464) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584161833) (lf 5460866824533992112136) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143965709) (lf 3211639) (lf 9224480037820018114642) (lf 42333143965709)) (node (lf 3288719405) (lf 9371702677753190219800) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9150666042126304673878) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 1107960283043528712) (lf 16846348531) (lf 16846348531))) (node (node (lf 1728659) (lf 927831143905607708) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 8855220868584682405918) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 1157555955648282638) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 9076870017950147264524) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983818330250) (lf 1116991674574110772) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 2105535) (lf 8855401018067335692328) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1098971775351734305) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 7305676346494193844244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3260743) (lf 9076743933653255077930) (lf 40133852209157)) (node (lf 96218878664843) (lf 819750799357100048) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027432077) (lf 1080983769551077466) (lf 14027432077) (lf 14027432077)) (node (lf 16846250155) (lf 7748272096877392019464) (lf 16846250155) (lf 16846250155))) (node (node (lf 17043571204107) (lf 3375485) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 981884784526180376) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 1157518571849728008) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664576213) (lf 9224011624975863758860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 1080953531370700830) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124085) (lf 9150512888952648220702) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 81370840047636) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 7748371179367729233934) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6375596047) (lf 963872585778118714) (lf 6375596047) (lf 6375596047)) (node (lf 1736908) (lf 837769597926457390) (lf 1736908) (lf 1736908)) (node (lf 6376054863) (lf 1157555959406379078) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 9224281845351552991252) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110511187435657) (lf 3408207) (lf 9076743949046417866822) (lf 110511187435657)) (node (lf 103915460059277) (lf 9298140877041540218896) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271330887) (lf 8855364999165921312826) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856700463) (lf 7453223270889304653832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198713999) (lf 783715955024183312) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 6641539521041959993372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970819895442) (lf 765700456734605324) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672243) (lf 8781388846397831544844) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 18656968734) (lf 1116985077504344104) (lf 18656968734) (lf 18656968734)) (node (lf 16980091061) (lf 7600869298665473605672) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 1157540563961659428) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186097745982) (lf 9002902898769591320590) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1400995) (lf 1117005968225271886) (lf 1400995) (lf 1400995)) (node (lf 1035945575865450695) (lf 7896107279136445759534) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 1107996569813041226) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 765702103586127908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155211) (lf 3473761) (lf 1098989367538286666) (lf 1155211)) (node (lf 34637770743823) (lf 7895918115857467949080) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 9150566955237920948296) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7748524298456525225992) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 100066498117656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16510337207) (lf 900819991501799452) (lf 16510337207) (lf 16510337207)) (node (lf 134704738771093) (lf 738678859104550926) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957162926262) (lf 9076689873965052117004) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12550660253) (lf 900815593925050414) (lf 12550660253) (lf 12550660253)) (node (lf 12819292319) (lf 7379535391378320605224) (lf 12819292319) (lf 12819292319)) (node (lf 16846151899) (lf 891806189405683745) (lf 16846151899) (lf 16846151899)) (node (lf 1056893) (lf 1125977980356329486) (lf 1056893) (lf 1056893))) (node (node (lf 19730382888) (lf 1144050655733727352) (lf 19730382888) (lf 19730382888)) (node (lf 14564270217) (lf 9298140893534214635566) (lf 14564270217) (lf 14564270217)) (node (lf 1925351) (lf 134151224066152) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 9076707901557701165092) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1409392645) (lf 3391803) (lf 9002902914162754109482) (lf 1409392645)) (node (lf 101166412497032) (lf 6641539514444890226704) (lf 101166412497032) (lf 101166412497032)) (node (lf 1679437) (lf 963883582169464910) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 7453115184498247565320) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3342711) (lf 1108019656671527016) (lf 42334217805837)) (node (lf 3288703017) (lf 819750799893970968) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9298276037806919712880) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9076897037348888281096) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1116982328255512604) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254890043) (lf 900819991636017182) (lf 8254890043) (lf 8254890043)) (node (lf 135804653068487) (lf 1157560353694859278) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122097210) (lf 9224479999337111142412) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478164982626875768844) (lf 109963377926216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2105533) (lf 9150666016837537234984) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1107978977626996778) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 8781415872393642328084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 1125993373519118378) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 8855220860888101011472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679501) (lf 1135039059707527280) (lf 1679501) (lf 1679501)) (node (lf 16980517069) (lf 6051198663690790535176) (lf 16980517069) (lf 16980517069))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 8855234388183685070992) (lf 1144014371111813144) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505580115) (lf 945844441561317384) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 7453151215494289850380) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136316053) (lf 774711505823563816) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 6641611585233067819048) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1098966829697499156) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 9076536752677232869390) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966841503) (lf 927851485340483656) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762757857351) (lf 963870387493060654) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1157560357452955718) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 9076743921558627172372) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900803498022609030) (lf 3195219) (lf 1107994367903989830) (lf 900803498022609030)) (node (lf 11879686285) (lf 6346382606463792283672) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929432590) (lf 9150566947541339553850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 9002749773083725561864) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198697607) (lf 927831143100301328) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702322458773) (lf 7895918118056491204636) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200349672429731860) (lf 1157536164304470028) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672183) (lf 7305676342096147333132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972893717) (lf 810742501865848876) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 8855247895680004816936) (lf 1564735) (lf 1564735)) (node (lf 67626341195859) (lf 1071946878649925665) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578889919) (lf 909805197034340366) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3020234789) (lf 1117009266760155220) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865442438) (lf 7600977388355065577518) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105567) (lf 115455700910113) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 9224137738959569895460) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476787339) (lf 3211631) (lf 9076870052035007725642) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 6641584554839210524696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491791) (lf 9298276015816687157320) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 9224263824355973709832) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 7527172387765978988572) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406036) (lf 765700456868823054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295481) (lf 8781559983183671934988) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643851) (lf 963865988708352046) (lf 12550643851) (lf 12550643851)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 16846119115) (lf 909820594022334506) (lf 16846119115) (lf 16846119115)) (node (lf 2105597) (lf 9076897040647423164430) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 6346364587667236257808) (lf 1384489) (lf 1384489)) (node (lf 43435877294091) (lf 963870387895713844) (lf 43435877294091) (lf 43435877294091)) (node (lf 1925283) (lf 137447141605409) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 9002956954059747770404) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 17314168836) (lf 3457327) (lf 1107975676206317604) (lf 17314168836)) (node (lf 3288670217) (lf 7600743184681767469072) (lf 3288670217) (lf 3288670217)) (node (lf 1486237360156401674) (lf 1080966177365033018) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 958501) (lf 1157562559160598638) (lf 958501) (lf 958501))) (node (node (lf 1155085) (lf 3375473) (lf 1098993765584797778) (lf 1155085)) (node (lf 855780697969082510) (lf 7600815246673852039192) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8781650092566125265038) (lf 8855419053356566134862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 9224281838754483224584) (lf 16175194321) (lf 16175194321))) (node (node (lf 6493974569610265067656) (lf 734173611149213724) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 8855193846986918133790) (lf 12416639129) (lf 12416639129)) (node (lf 5839151175) (lf 1157536164438687758) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554745) (lf 8781596011980690964492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373279) (lf 100067639058484) (lf 14698373279) (lf 14698373279)) (node (lf 466993) (lf 9150485872852442087464) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 93465468026913) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 7453223277486374420500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8781559999676346351658) (lf 13355835527)) (node (lf 25841543503883) (lf 8043492064049366286352) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912724082829) (lf 1080980471016194132) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 9076428662987640897544) (lf 2056427) (lf 2056427))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8043591147639215128600) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 108862456733766) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 7305550241306580729868) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801187861) (lf 100066498166814) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107371) (lf 1116992773750194206) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101254) (lf 765693303332282388) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067032763) (lf 8781316789903305113614) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861589) (lf 119858982576218) (lf 12684861589) (lf 12684861589)) (node (lf 2105521) (lf 6862999537914772619308) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 945864784204152902) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 891794097059708948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083657228297) (lf 3260747) (lf 909835983359918150) (lf 9740205152083657228297)) (node (lf 24741897609229) (lf 1144014370574942224) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806791) (lf 7896107285733515526202) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554573144236) (lf 666607518621007880) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 9961593105864873607183) (lf 3506559) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 3825639461) (lf 8043708241229526974488) (lf 3825639461) (lf 3825639461)) (node (lf 133605361361107) (lf 1098966828892192776) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513849524) (lf 9076464693983683182604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087519248530) (lf 900812295390167080) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107741) (lf 8043564134837543878696) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 891802896977936420) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 8781415869095107444750) (lf 16980598973) (lf 16980598973))) (node (node (lf 270361) (lf 963882481382768716) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 7600896323561772761134) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070879) (lf 111061479784522) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 1125981278891212820) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3391829) (lf 9224480031222948347974) (lf 1006739467)) (node (lf 1433647) (lf 8043483061248158040088) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9150512912042392404040) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 7748398197666958622728) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842271574581174410) (lf 1144003925214478352) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1098981675319459988) (lf 6420223628153316507676) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832804051) (lf 1071945231396356108) (lf 14832804051) (lf 14832804051)) (node (lf 140204310323415) (lf 9002776796880513089548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007049) (lf 954857689941966892) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341871) (lf 927841590071377960) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139091) (lf 1098968479837356068) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310257855) (lf 945833994053369870) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3020201989) (lf 1144031964036055126) (lf 3020201989) (lf 3020201989)) (node (lf 12101532535098593320968) (lf 9150512897748741242926) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810593) (lf 1157559258746617938) (lf 1810593) (lf 1810593)) (node (lf 3522847) (lf 9002902910864219226148) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 9224443983734231646244) (lf 1204363)) (node (lf 57727649128457) (lf 6420169578360718196752) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221707) (lf 954873084379824200) (lf 120410282221707) (lf 120410282221707)) (node (lf 135255904018630) (lf 1157562559563251828) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 15944059559941) (lf 3482023) (lf 9076870056433054236754) (lf 15944059559941)) (node (lf 1071961176731410574) (lf 8855193843688383250456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 9298239990318203011150) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 9224317867551502254088) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 100066498150428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 819750800296624158) (lf 16711622837) (lf 16711622837)) (node (lf 7986667591) (lf 141296774479886) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315055288) (lf 1098955282677825548) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981871590655541386) (lf 927840490224205876) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1564857) (lf 9150512894450206359592) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1071950177184858145) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 9002749779680795328532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541129293829) (lf 3547567) (lf 945849387216158762) (lf 22541129293829)) (node (lf 1342104577746755594) (lf 6420241635954756255760) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14832738507) (lf 1117010367546851414) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 6272532570977943535624) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 3244411) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686383) (lf 927841588997636120) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 738678858701897736) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 8781289767206029213708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645284720644) (lf 927831144039825438) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16845856939) (lf 7896125284738862252062) (lf 16845856939) (lf 16845856939)) (node (lf 5973401673) (lf 909815645347594260) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134042) (lf 6272631653468280750094) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8117414157133615890572) (lf 139650191876222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14228750536) (lf 7896107278036934131756) (lf 14228750536) (lf 14228750536)) (node (lf 6376087631) (lf 141300532576326) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 7748542319452104507412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 9224281872839343685702) (lf 110511187370119)) (node (lf 11879686315) (lf 9150512881256066826256) (lf 11879686315) (lf 11879686315)) (node (lf 43435743043599) (lf 9298059835337991585850) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 9224038644374604775432) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 734173610343907344) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557072917) (lf 6198817663272125448220) (lf 3557072917) (lf 3557072917)) (node (lf 1089990970954121427) (lf 1157506477490077708) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 205617131094135) (lf 7453223273088327909388) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 152837887868952) (lf 963862690173468712) (lf 152837887868952) (lf 152837887868952)) (node (lf 16980091067) (lf 9371729708147047514152) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 909817293339967524) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 7748524301755060109326) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319065) (lf 1135019267223158860) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 9371783754641110941742) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587343) (lf 1071967770646528074) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 7305676355290286866468) (lf 3326231) (lf 3326231)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 9076743951245441122378) (lf 5033287691)) (node (lf 4228243499) (lf 7379409281792660979736) (lf 4228243499) (lf 4228243499)) (node (lf 113813078204559) (lf 9298122893429356281928) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 9076563770976462258184) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9346855575561) (lf 774708756306296856) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682408119) (lf 7895981168451274506268) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319253) (lf 1107974028415385612) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957968363702) (lf 7748524300655548481548) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972878685320454280) (lf 810743601377476654) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 1080963977402253352) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 1107975676944629796) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 1071934784022577166) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 94569275629730) (lf 1117024659922944112) (lf 94569275629730) (lf 94569275629730)) (node (lf 114912455614601) (lf 9150548926545760272430) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 1157562557281550418) (lf 2105553) (lf 2105553)) (node (lf 3227943) (lf 909817291662245924) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 872488965) (lf 3391797) (lf 7453376411968333201450) (lf 872488965)) (node (lf 828759099802157192) (lf 7895909104260166680592) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1053955576194228362) (lf 1117002670965456968) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121032777) (lf 6051162634893771505672) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217707533) (lf 3252619) (lf 1099009158747635816) (lf 42334217707533)) (node (lf 3288719401) (lf 7527046284777389129752) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 9150666044325327929434) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 1125974681821446152) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 954852741669879836) (lf 1220629) (lf 1220629)) (node (lf 9150418326558640242840) (lf 819754098831556638) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631495) (lf 1098966829294845966) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 9224443970540092112908) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952547978) (lf 1135006073083625524) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1548473) (lf 9150548923247225389096) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1098971778372239402) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 7453250299084138692628) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 1071950177185366058) (lf 22541666230281)) (node (lf 102815948431499) (lf 7527055287578597376016) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432077) (lf 1117012566570106970) (lf 14027432077) (lf 14027432077)) (node (lf 15772246187) (lf 639585920856735752) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 1080963976328511512) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 891801246032773128) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 6051198665889813790732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 1116982328389730334) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124077) (lf 9298086841542593069086) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 88520618999828) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 738668411193950222) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10551960982613844549646) (lf 1116994973108994106) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 900819992709759022) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 1098987171535028294) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 945837292588253204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261177481) (lf 3457359) (lf 9224317901636362715206) (lf 110512261177481)) (node (lf 12684992683) (lf 9371927853336512643088) (lf 12684992683) (lf 12684992683)) (node (lf 52232104501263) (lf 9298086856935755857978) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 7748371176069194350600) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198697611) (lf 100066498052112) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716973625493) (lf 819742004069253148) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954113170) (lf 1157518572118163468) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538391) (lf 9002749775282748817420) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1253401) (lf 1134999476013858856) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 7822230227550390878248) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 90166933094433) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 9076689875064563744782) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351717) (lf 1135020366734786638) (lf 1351717) (lf 1351717)) (node (lf 963883583378350214) (lf 8855337970971087274030) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827037) (lf 1157560357721391178) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 8781415881189735350308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476770955) (lf 3490145) (lf 1107996566927245386) (lf 11476770955)) (node (lf 61026049810447) (lf 8043492068447412797464) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491847) (lf 9298140907827865796680) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762365821102) (lf 891787499989942280) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849072136) (lf 837759151089598488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 963870386285101084) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 738668412871671822) (lf 16443482325) (lf 16443482325)) (node (lf 9372058511608756486326) (lf 9224263826554996965388) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14698143901) (lf 918829992434565166) (lf 14698143901) (lf 14698143901)) (node (lf 17114325175) (lf 8043618178033072422952) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 891806195512819754) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 9003083042754686468110) (lf 1056889) (lf 1056889))) (node (node (lf 19730382888) (lf 5756068777307456864272) (lf 19730382888) (lf 19730382888)) (node (lf 972891882211819656) (lf 9371927869829187059758) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990887) (lf 141303619682408) (lf 1990887) (lf 1990887)) (node (lf 3522857) (lf 9224281854147646013476) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 2483134469) (lf 3506491) (lf 9076689890457726533674) (lf 2483134469)) (node (lf 101166882300040) (lf 819742003263946768) (lf 101166882300040) (lf 101166882300040)) (node (lf 12249052440094493458444) (lf 1080977172481310798) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642281) (lf 7748263089678137262088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 1126034055449444456) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 7600842268271616311320) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 88519813898248) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 9224470989938833129480) (lf 8389599349) (lf 8389599349))) (node (node (lf 29138736029701) (lf 1134996726765027356) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228341803) (lf 927841589400289310) (lf 4228341803) (lf 4228341803)) (node (lf 9076798002144061571270) (lf 1125988427059118094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936633724986) (lf 6051198666989325418510) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164998020239958036) (lf 112162401181772) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1515697) (lf 9298239969427482083368) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1157560355573907498) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9002776801278559600660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098951421956) (lf 3457353) (lf 9003083058147849257002) (lf 9740061028098951421956)) (node (lf 8633913990596238000266) (lf 900819990696493072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832738445) (lf 1144046258962284656) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 6272559592575707807752) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 2506804) (lf 8043681219631762702360) (lf 2506804) (lf 2506804)) (node (lf 185823505596499) (lf 88519813693448) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664330421) (lf 7748299120674179547148) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 783718705078321192) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 819750800967712808) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 1157559254585868308) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227422780) (lf 9224110705267177717774) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 999903581619609742) (lf 963880282359513160) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179225630408775) (lf 1080963977804906542) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523603999) (lf 1126008769299300422) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 9224317874148572020756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900812294115631238) (lf 3227987) (lf 1126008766681907270) (lf 900812294115631238)) (node (lf 12684992677) (lf 819740904289173528) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 9150666026733141884986) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058031) (lf 9076536749378697986056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198828687) (lf 963859940119330832) (lf 113811198828687) (lf 113811198828687)) (node (lf 846777897163456660) (lf 8043492070646436053020) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308438262711230484) (lf 945844441829752844) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775308983) (lf 7453250294686092181516) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 100067102187564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 9150395800859894513704) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694859) (lf 1071946882073083940) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824415) (lf 8781559984283183562766) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 29139809902597) (lf 1135023665269669972) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 7822347324439237607470) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 115459526295634) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 7453376408669798318116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 3244399) (lf 9076897073632771997770) (lf 13624270987)) (node (lf 131403519221931) (lf 819747501359038488) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125297862) (lf 9372062992111659581512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 7748542312855034740744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 97316511015049) (lf 963859940656201752) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 6346436652957855711262) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 1157518572252381198) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 9002920912068589207564) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127499) (lf 981880387217866798) (lf 14698127499) (lf 14698127499)) (node (lf 9371806279240076607646) (lf 7600959370658021179432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029675210) (lf 1157536166317735978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 9224470993237368012814) (lf 2105593) (lf 2105593))) (node (node (lf 3288670245) (lf 6420151563962208682000) (lf 3288670245) (lf 3288670245)) (node (lf 50033081278475) (lf 1144014372990861364) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990819) (lf 141304022384744) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 9076743930354720194596) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1138823) (lf 3506479) (lf 1125990074984235044) (lf 1138823)) (node (lf 3825541129) (lf 7895891089861657165840) (lf 3825541129) (lf 3825541129)) (node (lf 1486237360290619402) (lf 1116994974384062522) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577847527) (lf 1108019657409740916) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3408241) (lf 1108000964973756498) (lf 15944059559947)) (node (lf 1071961176731410602) (lf 7822176175558769311768) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194289) (lf 945830695518486536) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674566190327676371080) (lf 756694358065217564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 9371702681051725103134) (lf 16711622839) (lf 16711622839)) (node (lf 7986667603) (lf 945844441963970574) (lf 7986667603) (lf 7986667603)) (node (lf 136905641107641) (lf 9002956940865608237068) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373267) (lf 837768497676632116) (lf 14698373267) (lf 14698373267)) (node (lf 401441) (lf 8855355982071061905448) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 93469293740074) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 7748371182666264117268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 108861181722759) (lf 3473729) (lf 9002920928561263624234) (lf 108861181722759)) (node (lf 10994520702001000833034) (lf 819747500822167568) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14832738507) (lf 1144030865799495764) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 9224002615577585745928) (lf 1925323) (lf 1925323))) (node (node (lf 774704907479523466) (lf 3539321) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702701) (lf 837769596450062360) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 725156514947497992) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 7453124193896525578252) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801122309) (lf 837759151492251678) (lf 46732801122309) (lf 46732801122309)) (node (lf 16845873339) (lf 1135007172259708958) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568553951430) (lf 765700457271476244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204578857147) (lf 9002677718788222386190) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 14832345237) (lf 131953610481776) (lf 14832345237) (lf 14832345237)) (node (lf 2105505) (lf 1144014372453990444) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1157540566243360838) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 9002902902068126203924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 8781560015069509140550) (lf 92918464454791)) (node (lf 33538124898317) (lf 7527172381168909221904) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523106831) (lf 8043681238323460374586) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957100478636) (lf 8781316786604770230280) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 9961593105864873598986) (lf 3539327) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7852204085) (lf 8855419023669752184856) (lf 7852204085) (lf 7852204085)) (node (lf 120410819158163) (lf 1125988426656464904) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982617780) (lf 9224038646573628030988) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 954862087519273109) (lf 918826693899681832) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 8855220874082240544808) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 1157533966891794468) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 9002776797980024717326) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270353) (lf 981896879892283468) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 8043618181331607306286) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038159) (lf 141300801011786) (lf 14967038159) (lf 14967038159)) (node (lf 3211543) (lf 9076870022348193775636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 945866979402203210) (lf 2885787659)) (node (lf 3288719403) (lf 6198817661073102192664) (lf 3288719403) (lf 3288719403)) (node (lf 131405666967695) (lf 9371873840927309676616) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 765686710423339016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174406) (lf 734172511369134104) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424645268) (lf 6641584557038233780252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 1157555955514064908) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310192311) (lf 9076563773175485513740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828750302635262088) (lf 963864889196724268) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523341855) (lf 954863187835650088) (lf 8523341855) (lf 8523341855)) (node (lf 14832853203) (lf 1098968477689872420) (lf 14832853203) (lf 14832853203)) (node (lf 9445881521099734106334) (lf 8781596013080202592270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3557072901) (lf 1080983768276009050) (lf 3557072901) (lf 3557072901)) (node (lf 14027399367) (lf 9298086850338686091310) (lf 14027399367) (lf 14027399367)) (node (lf 1777873) (lf 1108000967859552338) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 9076689887159191650340) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 9076897052742051069988) (lf 1335435)) (node (lf 89464347826477860678565896) (lf 819740903752302608) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 963880283634581576) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 1157562559697469558) (lf 8121098345) (lf 8121098345))) (node (node (lf 42332338626565) (lf 3506545) (lf 9224444009022999085138) (lf 42332338626565)) (node (lf 1071961176664260750) (lf 9150341748868272947224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965263) (lf 9372081009808703979598) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 1071931485487693832) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220755) (lf 900809546141335580) (lf 1220755) (lf 1220755)) (node (lf 12416524441) (lf 7600842271570151194654) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 1071934784021995534) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 1107962482066784268) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 981886983952629906) (lf 954862087988478004) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1564849) (lf 7896161319033439420456) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1071950180607967274) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9076536755975767752724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338245) (lf 3211591) (lf 8781596028473365381162) (lf 40133315338245)) (node (lf 1342104577880973322) (lf 7600833256674315042832) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13758980237) (lf 1135024766056366166) (lf 13758980237) (lf 13758980237)) (node (lf 16040943787) (lf 7305550239107557474312) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453732493) (lf 3277179) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686313) (lf 954863186761908248) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 765686706262515720) (lf 14027399313) (lf 14027399313)) (node (lf 7852433461) (lf 9002650696090946486284) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645553156100) (lf 963859941058854942) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004373065261226) (lf 7896134291938117009438) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901719) (lf 1157536164841340948) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134010) (lf 7305649321597894688782) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1302559) (lf 1302559)) (node (lf 1671368) (lf 9150485875051465343020) (lf 1671368) (lf 1671368)) (node (lf 8523604059) (lf 1071965570347876385) (lf 8523604059) (lf 8523604059)) (node (lf 3244303) (lf 909808495569223700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111943) (lf 3490125) (lf 945864780378947654) (lf 110512261111943)) (node (lf 95119232770189) (lf 9298086833846011674640) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104534031) (lf 9371846811632964010042) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 6272631650169745866760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96217938927759) (lf 756694357259911184) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852171301) (lf 6346391615862070296604) (lf 7852171301) (lf 7852171301)) (node (lf 981902380739747986) (lf 738678858970333196) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 205616728432726) (lf 7748371178268217606156) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 18656968728) (lf 981877088682983464) (lf 18656968728) (lf 18656968728)) (node (lf 12685058221) (lf 819754099502645288) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 1157536165915082788) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634747998) (lf 891790798524825614) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319057) (lf 1144026466477916236) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 7600959373956556062766) (lf 127008023109831) (lf 127008023109831)) (node (lf 14966972575) (lf 1157555959674814538) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 7453250307880231714852) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 9224317903835385970762) (lf 5033517067)) (node (lf 3154468879) (lf 7526983234382605828120) (lf 3154468879) (lf 3154468879)) (node (lf 131406606491851) (lf 9371909869724328706120) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017742) (lf 9224137723566407106568) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26939175854089) (lf 783715955561054232) (lf 26939175854089) (lf 26939175854089)) (node (lf 16510288055) (lf 7527055294175667142684) (lf 16510288055) (lf 16510288055)) (node (lf 16443449557) (lf 1125988426924900364) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968232630) (lf 891789699013197836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7969822190145161560200) (lf 100067236405294) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325179) (lf 1116992774421282856) (lf 17114325179) (lf 17114325179)) (node (lf 14967070931) (lf 1125990077601628196) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 1098956382189453326) (lf 2105473) (lf 2105473))) (node (node (lf 98967322140834) (lf 1144046257687216240) (lf 98967322140834) (lf 98967322140834)) (node (lf 119310502125705) (lf 9371909855430677545006) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 130852689133672) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 8781559996377811468324) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1409359877) (lf 3424565) (lf 7748524317148222898218) (lf 1409359877)) (node (lf 101166882300068) (lf 6198817656675055681552) (lf 101166882300068) (lf 101166882300068)) (node (lf 1053962173263995018) (lf 1144024268729729096) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8121032745) (lf 6272523563778688778248) (lf 8121032745) (lf 8121032745))) (node (node (lf 42333143932933) (lf 3277175) (lf 1108016358136594536) (lf 42333143932933)) (node (lf 3288719377) (lf 7895981166252251250712) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9298239996915272777818) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 9003083039456151584776) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496389) (lf 963859940924637212) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 7600869293167915466782) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 1157559254183215118) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 9076897039547911536652) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9150566937645734903848) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1157559256062263338) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 7748398204264028389396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 1098971775352242218) (lf 40133852274697)) (node (lf 129205167038635) (lf 7600842263873569800208) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810637) (lf 1135026965079621722) (lf 1810637) (lf 1810637)) (node (lf 16980517099) (lf 8781289765007005958152) (lf 16980517099) (lf 16980517099))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 1116992773347541016) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 909801896485855240) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 6272559594774731063308) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516339658901) (lf 1134996726899245086) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124061) (lf 7896161313535881281566) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 1071945231933227028) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 1144016570873266234) (lf 12819095695) (lf 12819095695)) (node (lf 47834058006599) (lf 927841590474031150) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 1157559257941311558) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 8781596016378737475604) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3539279) (lf 1071965570348154950) (lf 110512261243017)) (node (lf 11611234445) (lf 5829873772398985314328) (lf 11611234445) (lf 11611234445)) (node (lf 61028197523471) (lf 9371873833230728282170) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648379043718479918) (lf 738665112659066888) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938911367) (lf 900809545336029200) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7526983236581629083676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 891801246301208588) (lf 1744981) (lf 1744981)) (node (lf 140204444672231) (lf 9076536751577721241612) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1677893641) (lf 1144006675268616232) (lf 1677893641) (lf 1677893641)) (node (lf 16980091053) (lf 7896017203845363302440) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978131) (lf 90170758856740) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889967) (lf 9224263827654508593166) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 29140078370853) (lf 1144027565989544014) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 9150485876150976970798) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827033) (lf 1126010968322555978) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 9002776810074652622884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 1126010965705162826) (lf 13624254603)) (node (lf 4228243471) (lf 6346436649659320827928) (lf 4228243471) (lf 4228243471)) (node (lf 122609439662223) (lf 9371927884122838220872) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 9002902895471056437256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849055752) (lf 900809545872900120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 981884784794615836) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 1157515273717448718) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 7748542315054057996300) (lf 2039929) (lf 2039929))) (node (node (lf 12550643859) (lf 927837191689322542) (lf 12550643859) (lf 12550643859)) (node (lf 12819226783) (lf 8855274917277769089064) (lf 12819226783) (lf 12819226783)) (node (lf 14698569931) (lf 1157533967294447658) (lf 14698569931) (lf 14698569931)) (node (lf 1056881) (lf 9076870019049658892302) (lf 1056881) (lf 1056881))) (node (node (lf 2408488) (lf 5829855753602429288464) (lf 2408488) (lf 2408488)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 1892515) (lf 135250735710312) (lf 1892515) (lf 1892515)) (node (lf 3195179) (lf 945846088681275428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 2483200005) (lf 3350935) (lf 9224263843047671382058) (lf 2483200005)) (node (lf 828759099802157192) (lf 7526983229984559317008) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1495245659191222284) (lf 1117005969500340302) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 62129453998121) (lf 630578721601978376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293082253) (lf 3424633) (lf 1126035154961088616) (lf 95118293082253)) (node (lf 7583703085) (lf 8043564126041450856472) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 88520082333708) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 5460875833932270125068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46730922074117) (lf 756694358199435294) (lf 46730922074117) (lf 46730922074117)) (node (lf 8254906427) (lf 963870386419318814) (lf 8254906427) (lf 8254906427)) (node (lf 999917878962176198) (lf 1157562552718147598) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140443) (lf 7305577264003856629774) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10478164998020239958028) (lf 113261912809550) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515681) (lf 9298275998224501112872) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1157562554597195818) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 9076563777573532024852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277828) (lf 3539273) (lf 9076870034442821681194) (lf 9740205143287027277828)) (node (lf 8633913991695749628042) (lf 918834389206007824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1144050657008795768) (lf 1695823) (lf 1695823)) (node (lf 16174915757) (lf 7305577260705321746440) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863536651) (lf 3359103) (lf 43433863536651) (lf 43433863536651)) (node (lf 20535787572) (lf 9150485864056349065240) (lf 20535787572) (lf 20535787572)) (node (lf 120410953392339) (lf 141296371826696) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 666609717644263436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 810733705035423890) (lf 810740302842593320) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8389107765) (lf 7379481348182792060968) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 1107974028952256532) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498824769596) (lf 7453250295785603809294) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1318945) (lf 1080973872671359048) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 1116992774823936046) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070935) (lf 1157562556476244038) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 1071938082557460500) (lf 3195157) (lf 3195157)))) (node (node (node (lf 900812294652502150) (lf 3277139) (lf 9076870049835984470086) (lf 900812294652502150)) (node (lf 11611185293) (lf 7379400274593406222360) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967755) (lf 9298239979323086733370) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 9224110701968642834440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6420178585566483398790) (lf 981874338628845584) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675520925860) (lf 8855148809891132719132) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368595) (lf 1157540562351046668) (lf 14564368595) (lf 14564368595)) (node (lf 140204310421719) (lf 7748398199865981878284) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341791) (lf 9371756729744811786280) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 1071946879925600292) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578824383) (lf 9002920913168100835342) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3557105701) (lf 1080981569252753494) (lf 3557105701) (lf 3557105701)) (node (lf 57729259986953) (lf 7896134300734210031662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 141301337882706) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 7748524313849688014884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1400971) (lf 3285391) (lf 9224471026222716846154) (lf 1400971)) (node (lf 131403519221903) (lf 6862945483724127797272) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 8855401038958056620110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 909801898499457032) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059465) (lf 1080953530968047640) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 6420223629252828135454) (lf 8120639513) (lf 8120639513)) (node (lf 5973401683) (lf 891801246435426318) (lf 5973401683) (lf 5973401683)) (node (lf 113643749955258445145505848) (lf 9076707888363561631756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373277) (lf 1080959579020197934) (lf 14698373277) (lf 14698373277)) (node (lf 1056831) (lf 7822320299542938452008) (lf 1056831) (lf 1056831)) (node (lf 1810525) (lf 945849385739436065) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 9224480000436622770190) (lf 2105585) (lf 2105585))) (node (node (lf 3825541157) (lf 819738704729014288) (lf 3825541157) (lf 3825541157)) (node (lf 1486237360290627659) (lf 9150666023434607001652) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 133056612319394) (lf 1157559260625666158) (lf 133056612319394) (lf 133056612319394)) (node (lf 3326251) (lf 9224317882944665042980) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1204359) (lf 3162419) (lf 9003083054849314373668) (lf 1204359)) (node (lf 7046766601) (lf 8043465042451602014224) (lf 7046766601) (lf 7046766601)) (node (lf 120410416455883) (lf 1135009372893577274) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 1157560360539963508) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3441009) (lf 1126015363751673938) (lf 42332338626571)) (node (lf 1071953480082866318) (lf 7895963151853741735960) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1712209) (lf 9371927887421373104206) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 9002956938666584981512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 774708756574732316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7527046288075924013086) (lf 12416622761) (lf 12416622761)) (node (lf 6376054855) (lf 1157540562485264398) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315284696) (lf 9076743917160580661260) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698373259) (lf 900818892459933748) (lf 14698373259) (lf 14698373259)) (node (lf 96718788214909369626001440) (lf 7896134297435675148328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 93467146256426) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 738671709728833556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3506497) (lf 9076707904856236048426) (lf 1122313)) (node (lf 1342104577880981547) (lf 6862945479326081286160) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679563) (lf 981902378725490774) (lf 1679563) (lf 1679563)) (node (lf 1925291) (lf 5460875831733246869512) (lf 1925291) (lf 1925291))) (node (node (lf 918820095555379338) (lf 3187075) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702697) (lf 900819991233363992) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 725157614459142152) (lf 16174948557) (lf 16174948557)) (node (lf 8389566549) (lf 7748272099076415275020) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182836931263069331460) (lf 900809546275553310) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819325099) (lf 1144014371514466334) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 1157518572655034388) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 9076464695083194810382) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12684861581) (lf 136351656992888) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 7379535393577343860780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 108858631045153) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 9076689878363098628116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 9002920943954426413126) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 7600977371862391160848) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104534087) (lf 8855337977568157040698) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554170245292) (lf 9002677715489687502856) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 87420906365063) (lf 734170311808974864) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094074917) (lf 9150566928849641881624) (lf 4094074917) (lf 4094074917)) (node (lf 133605361377491) (lf 725157614727577612) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 6272631652368769122316) (lf 2023543) (lf 2023543))) (node (node (lf 5838725145) (lf 927833893154439208) (lf 5838725145) (lf 5838725145)) (node (lf 12685107373) (lf 9150368779262130241576) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 909817289648668705) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 9076563774274997141518) (lf 2089087) (lf 2089087))) (node (node (lf 1319071) (lf 1080976071694614604) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 8855274920576303972398) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 1071967769371164705) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 9076897043945958047764) (lf 3277079) (lf 3277079)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 8781596046065551425610) (lf 5033271307)) (node (lf 26941189349391) (lf 6420178589958019465240) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439695047) (lf 8043744296414825070664) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452463) (lf 8781415865796572561416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574514024582) (lf 734173610880778264) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12752191671) (lf 7379454319987958022172) (lf 12752191671) (lf 12752191671)) (node (lf 16443416787) (lf 1098966829160628236) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 9224137725765430362124) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972865490711117960) (lf 1080958479508570156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 963870387090407464) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 1157559255659610148) (lf 14832853195) (lf 14832853195)) (node (lf 9445881521099733975230) (lf 9002956941965119864846) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773132750418941878276) (lf 1135026963804553306) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 9371873826633658515502) (lf 14564270279) (lf 14564270279)) (node (lf 2105561) (lf 1157560358258262098) (lf 2105561) (lf 2105561)) (node (lf 3162407) (lf 9224263839749136498724) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 9224471005331995918372) (lf 1335443)) (node (lf 97318121808009) (lf 7379400270195359711248) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398221003) (lf 981894682144096328) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584161865) (lf 5239505895649074839560) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3539313) (lf 9224471030620763357266) (lf 24740957921293)) (node (lf 1450033) (lf 9297915701458217795608) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 9298140915524447191126) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1098953083654569992) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 918823944650850332) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 7895990176750040891422) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 1071945231530573838) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1125976880844701708) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629898) (lf 963869287243235380) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1564833) (lf 8043744278822639026216) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1157555957527330858) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 9224110708565712601108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666164741) (lf 3227975) (lf 9002956957358282653738) (lf 22541666164741)) (node (lf 102816082665643) (lf 7895981161854204739600) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712333) (lf 1144031965311123542) (lf 1712333) (lf 1712333)) (node (lf 16846250187) (lf 7453124191697502322696) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3342715) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 963870386016665624) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 765700456466169864) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 9076437672385918910476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108257235091) (lf 981874339568369694) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 8855364983772758523934) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 945844442366623764) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 7453223274187839537166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4228112399) (lf 954865386523361338) (lf 4228112399) (lf 4228112399)) (node (lf 1736904) (lf 7600869301964008489006) (lf 1736904) (lf 1736904)) (node (lf 6376087583) (lf 1071965573770756166) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 9002920916466635718676) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 8781596043866528170054) (lf 92919001391241)) (node (lf 11611234469) (lf 9150566924451595370512) (lf 11611234469) (lf 11611234469)) (node (lf 61028197556239) (lf 8043708259921224646714) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7305649318299359805448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124972175) (lf 774708755769425936) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171285) (lf 6420178592157042720796) (lf 7852171285) (lf 7852171285)) (node (lf 1089988771796639890) (lf 765688905285771276) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 205617131085910) (lf 738667311682322444) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 152837887868952) (lf 1080956280485314600) (lf 152837887868952) (lf 152837887868952)) (node (lf 12685058205) (lf 7379508369780556333096) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 945846092506480676) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 8781541969884674048014) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351843) (lf 1080977171206242382) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 7822320302841473335342) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 1157559258209747018) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 7748398213060121411620) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 1071967769371410506) (lf 9597722763)) (node (lf 7449468971) (lf 7600770210677578252312) (lf 7449468971) (lf 7449468971)) (node (lf 122609439694991) (lf 8855419050058031251528) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 7453376393276635529224) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898505) (lf 810737553325326360) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682408119) (lf 7600842270470639566876) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368533) (lf 725160913396727822) (lf 14564368533) (lf 14564368533)) (node (lf 9150697582724241866934) (lf 9002902897670079692812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671595659) (lf 837765199141748782) (lf 10671595659) (lf 10671595659)) (node (lf 12819292335) (lf 1144014372185554984) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 1157562554194542628) (lf 14967070923) (lf 14967070923)) (node (lf 1056895) (lf 1107963581578412046) (lf 1056895) (lf 1056895))) (node (node (lf 98967590576290) (lf 1135043456478969976) (lf 98967590576290) (lf 98967590576290)) (node (lf 14027399305) (lf 9150566940944269787182) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 141303216980072) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 9002920925262728740900) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 2483101701) (lf 3359035) (lf 891806191687614506) (lf 2483101701)) (node (lf 96768365985928) (lf 6346391609265000529936) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053962173398212746) (lf 1144026467752984652) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7047028777) (lf 7305541231908302716936) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217674757) (lf 3309943) (lf 1126030756914511976) (lf 42334217674757)) (node (lf 7583703087) (lf 8043555118842196099096) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9298276025712291807322) (lf 7583965257) (lf 7583965257)) (node (lf 1126035163149394130) (lf 9224443968341068857352) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 29139004497941) (lf 981874339434151964) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124075) (lf 7822230222052832739358) (lf 4094124075) (lf 4094124075)) (node (lf 135804116164807) (lf 1107974028549603342) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936701104186) (lf 9224470992137856385036) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10478020867438799912972) (lf 102266796531770) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1548449) (lf 9298140890235679752232) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1107978974740693025) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 765693307493105684) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 1107978974741200938) (lf 40134926016521)) (node (lf 129205167055019) (lf 7895990169053459496976) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738445) (lf 1117024661198012528) (lf 14832738445) (lf 14832738445)) (node (lf 15772262573) (lf 9002650693891923230728) (lf 15772262573) (lf 15772262573))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 1135007171857055768) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 909815644542287880) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028021) (lf 7305577262904345001996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108525703317) (lf 1144003926154002462) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107771) (lf 8043735266125826129950) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 1157555956050935828) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227619420) (lf 9002749776382260445198) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14966579343) (lf 918844286085726280) (lf 14966579343) (lf 14966579343)) (node (lf 1468220762757857351) (lf 954863188238303278) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 1107994370789785670) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756688309946753158) (lf 3162451) (lf 1098987168515031110) (lf 756688309946753158)) (node (lf 11879686309) (lf 6198808653873847435288) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465358) (lf 8855419042361449857082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740299874350) (lf 8781388844198808289288) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124955783) (lf 918823943845543952) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025301) (lf 7600770212876601507868) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 909815644810723340) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 9224110704167666089996) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3825410069) (lf 783720904101576748) (lf 3825410069) (lf 3825410069)) (node (lf 16980091037) (lf 8043591156435308150824) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 141298250874916) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889951) (lf 7748542316153569624078) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 24741763391493) (lf 963886879429279828) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575462789254) (lf 9371846805035894243374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1827025) (lf 1157562556744679498) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 9076563786369625047076) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171595) (lf 3539297) (lf 9003083075740035301450) (lf 1171595)) (node (lf 7449468943) (lf 6420223625954293252120) (lf 7449468943) (lf 7449468943)) (node (lf 131405532684431) (lf 9298239987019668127816) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 9076689871766028861448) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 79724190736521) (lf 927831143637172248) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 1144014371380248604) (lf 8120639541) (lf 8120639541)) (node (lf 16443416725) (lf 765690004797399054) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393833) (lf 909804097522712588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127507) (lf 954858789453594670) (lf 14698127507) (lf 14698127507)) (node (lf 17114325167) (lf 9150422822457658785832) (lf 17114325167) (lf 17114325167)) (node (lf 16846119123) (lf 909820588183601185) (lf 16846119123) (lf 16846119123)) (node (lf 2105599) (lf 9224443971639603740686) (lf 2105599) (lf 2105599))) (node (node (lf 2408494) (lf 6198790635077291409424) (lf 2408494) (lf 2408494)) (node (lf 50033081294923) (lf 9372062977818008420398) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 141303753916520) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 8781596025174830497828) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9597689991) (lf 3375425) (lf 7748542331546732412970) (lf 9597689991)) (node (lf 1400875) (lf 7600770206279531741200) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 1144027567264612430) (lf 14027432139) (lf 14027432139)) (node (lf 66527500509225) (lf 8781280757807751200776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479126669) (lf 3449251) (lf 9076897093423981297774) (lf 112710479126669)) (node (lf 3288670225) (lf 819754098428903448) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 93469293944874) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 6051171644292049518604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 783715955963707422) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873643) (lf 981884784928833566) (lf 8254873643) (lf 8254873643)) (node (lf 1108007568621101266) (lf 738678859507204116) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204713140411) (lf 7453151216593801478158) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736230924) (lf 116560447692884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9372062974519473537064) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 909835987185123398) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 9224137730163476873236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083120300036) (lf 3195211) (lf 9076897056040585953322) (lf 9740205152083120300036)) (node (lf 1417261) (lf 963870385479794704) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 1144052856032051324) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980222125) (lf 7453151213295266594824) (lf 16980222125) (lf 16980222125))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 2506810) (lf 7896125281440327368728) (lf 2506810) (lf 2506810)) (node (lf 133605092925651) (lf 1071945231127920648) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863540) (lf 8781316788803793485836) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 954848893111279762) (lf 100066833752104) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009373) (lf 7600842277067709333544) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 1125988427461771284) (lf 14564384969) (lf 14564384969)) (node (lf 16980599029) (lf 7748398200965493506062) (lf 16980599029) (lf 16980599029))) (node (node (lf 270367) (lf 1117002669690388552) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 1135007173333450798) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070927) (lf 945866983227408458) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 1098959680724336660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812294652559497) (lf 3293523) (lf 9224444002425929318470) (lf 900812294652559497)) (node (lf 12684992653) (lf 7526974227183351070744) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300559) (lf 9298276008120105762874) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 7305676339897124077576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600770206283894702214) (lf 1080953530431176720) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520925844) (lf 9150296715071022415900) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771155) (lf 88520082128908) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421687) (lf 765688909446594572) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280490633) (lf 918828892922937388) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341883) (lf 837769597523804200) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185290) (lf 1157555957124677668) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578693311) (lf 9076707889463073259534) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 2751766533) (lf 1117010366271782998) (lf 2751766533) (lf 2751766533)) (node (lf 12101532535098593321030) (lf 8043708253324154880046) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810641) (lf 1157555960211685458) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 891802893152731172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1663115) (lf 3309935) (lf 9224480033421971603530) (lf 1663115)) (node (lf 131404458746027) (lf 7379454317788934766616) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781587041621250719886) (lf 9150548944137946316878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991730552880) (lf 8781559980984648679432) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114910844559503) (lf 1116982327987077144) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 819747501761691678) (lf 12416639157) (lf 12416639157)) (node (lf 6376054867) (lf 1157533965415399438) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955257345633878072) (lf 9224281840953506480140) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550660243) (lf 1116988376039227438) (lf 12550660243) (lf 12550660243)) (node (lf 499769) (lf 7896107275837910876200) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 945849391041364010) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 6272631656766815633428) (lf 3162371) (lf 3162371))) (node (node (lf 2751766537) (lf 6862873421732043227152) (lf 2751766537) (lf 2751766537)) (node (lf 12175256455500821782538) (lf 963872587053187130) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 958569) (lf 1108016361022341230) (lf 958569) (lf 958569)) (node (lf 3457325) (lf 1071946878650482724) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p41448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f4240860707ad13f68bc82478a9a05be2a483ae82cb00a401580ed01de071405780150026005c01381c702ca1bc4179838b0376169c2e185c90b9a173c123817102de13f45488a89150e29f43b7835f0e2a29ec18282ff151a29e43648331151f1d3c2aed1ab070d13f61cd838b015e0c048d290a705160a0c316823b049e085a123c0af038e0e2c0dd85cf0b92170c2e985a7073e0e4c0e2824714ae2a445448a870ede161426c8199150a1f443e9879d0f26219c43685d109fa14b42ae8a8d0e1e1c4459d8a8e848f02bc0e3838b0376173c2e685c90b8603a418091a506020c3c376830707360e2c123810d173e2ae48bb8aaf0d922ad28bbcf8d1d860934141424787360e2c5d3830707360e2c0c891b1048d43de1e291769893073c10946f18de20dc40b28029005629ec3788c43871a009c10d4c41884e1052607c3e708f92f3e20383b0878b0f1400846f182ca071c014802b015e009c0dd85cd179d1bb637685f30de12f3e5e782e714f52f3e5e7821a981701c40524bcf854e0b9c8d24bad8d221ba25d5c2e70de52ea618f82be973f002c052919d1d6521de3cd887696771ad43a24247827a02948cc81cf1d6505960e381ad005a00ac07680ef038a02bc00a8013002e009c0b282f307160e6c184830d06060c440dd85d50b8617242e685cf02ce04345cf8247026e2da45b384d916c9091e0158b9f01da02bc00a8013048e2e9c59d8190974f01f41414b9f8ede1dcc5cf4b3b862a00a40a482bf0f8b43dc3e24af18f2a2272432c1990a5317443e988b510d9091e0e282470a520cec0cb87d30f2620841c38b6f06c62cea294cae9016e2b8a123cb39016e2d420b2c1c702ca45e429385d50a9215342a78543037604341b5837106ea0de41238173181614a43b7877318f514a6607857f0a52303226cc57f0a51091e1238b6086ff46240cb424782862bc41c6837f032e1f4c3ea87d70f261e543cb886d10ca1ffc10e81e9048e162c26c824917562eb43b984fc848f2ea46208bcf0442091a1bfc38906fe0cd419f8c41188631245d3858b0a1207a434c82dc8a5316a429451b3875202a28d8c22f050514a629484b50ba213648d7c86d10c722d443148738f3221cc2e851ad9fca140c7fd480186822002426c3c5004920062c68249083a200443a884ca357207c8d4c8bf1179469e45487c4902722d440951a5953202dc55545098ee6136c431879310da226c2e885090df5468e2a5870aa343188c323519f89ee0b728cec00f03dd466e3118644a33304f40f78eb29adf0ab41a681e904c135b66b68d6f074d465e0f4821ca32b067c16887d5113e20528c9c6310bf946460f4918f869a0b728c6c1cb02c9462e31185fca3131f641c38799104d461e0e381cb14c9460609e91810285446e88d87c4a30b21f43fc51838832100a8c0c54922f145fe6928d27074d45f600090d188024344115517b839615340b55179839605aa8bbc025002145d688d87e8a2e7446442d5171a23a12ea8b7c6070bf945b631985fca2d718b48b251698fd61eb644987aca2cf18cc20b44fd89fe13f42e851658c0a17f23c1c82d0f0620fc20051638eaa18143794817917e205a8b0c6071ffd457e3d687870fd607ca3a9c76f0b6e1d4a8aec76f0ea5456e45a87d2a2b30e1c444888b1049455e27484d0a2ab216c455c8931155454e039824d0149454600283d8909f22fc427514fa1a2435a86cd0d90fe9453616c81eea297181437751498fda1f1e43e87c6991b1df43bc8777191a193c645514784de09dc67d4b778bd60e941d180a1020d2dd63be877b16ee2dc430c8b74a1e71a4c8795125a24a0eea8a2c86b1065450e2029141a1a208b289fc06904da08b289ec01f01bd44ee3f287e69923004400f821a8ffb1df43bd8c908f231e443fe51398bfe378a89bc7fb0f1b000c3c5c78d0f1544d686283baa2671e443f851318fe244be1df912d8f2220d2895c82d077d1eae45487aaa1df43bc0fb51298776449e0f99125906621ac3f7512387b60eb261bc77d0ef6187430f8c36a24312ec88fd11d077d324630e861f19214476416911b9152216288cc893108143fe3be877921fd445e21483b0a22b216c25c51038efa1de488147bb914e1eea60dc6530c9e306a889c60d187544462ff8deea21f140487e510d8c3237ba885c69f0d3a442615e90fb0971441e435885ea20b21f442e5103849e190a880c77d0ef61ddc61e8c370c9a307287fc4270c8143f625d82bf21f7217c435880ea1f309dc0fb50f79152202287ace01089236e2879c77b0eee0e7c1c882e70dd543c60fa90ef8fd243b63c190eb90120afa874c8a90fd207d2119c1d1002208cc0f750e7a15e2022872c10f21c91f9645387e4a1cb13a40a144eb8ef61de427586bca1c721f440650e18806437e001884111261e1286ec0470211436e07b801f00de038286cd0af03e5435e0368402a1ab01bc86650d3a19e1012868c7fb219f21ac42250cd80460042865c44921931014863c3bf218b42dc41f50c38ef61ddc28b86e8a18308fc11450bf80de007c00850bd80de004285dc7830fd207da85cc7fb045942de454882ca16b224c3fb50b383ee42c63fa90af91521fa2856c449077d2ff63be877b0c3e18745fe50ab84de377a854c3a30722429e0e88282a14b125c150861d0cfd428e1d1839f0429) (q (ReplayFast.packedGroup 6 0x70c3bc8c3f15ee16441a1819b0fa61e4c3e6815b004e21b43be8c3b13561db42f583a5074601c400886750c6e305c05384930212174406580c7183e16e459346758efa1de433a424996d2044c311862701061ddc3bd8c3d0efa30ec3bc8c3f13560e641c881d304ba2e940f7829d068209243ff832d0f2e30243eb8b8d0d3a309409c813b15722bdc0e18591033d2e36705831f1b292da63be877905ca2d9612e867588721922172c7770ef630f43bc8c3f073e0e641728bfb0d3e359c1658d3a8ce719d42f8867296c71ddc1cc85e1074a06ac57b8d3b073e2d8c55c811705be2fea5b1c5e7074a0e7c0b44b4d80f20042574c5e1074a0e6408681aa955b3654674877707460e645568d6695c716441a1819b0fb21e6445d873c957b042c5218033043a2dba556c26104862e92552c69515012a860358400953336f42248e0295230c7c87e4a8f80ee064a284c509151b1df43bc86210c812a2e1968192950b12ec42ec00310ba21f43c44a838c0a19b2453c60707b11f9e01f87e70f3f229c3cf4a818ef21ddc2bb872a90471fc489683bc8fef0e8c1c8802305051e1e08880108a1305e46e6877d0ef219043118e030bee363c0368649047e08a43fb878710b6208c3c28a81076213542748508950337f43bc877d0c9234dc3018d5f04ba339400c800294d70444426c0770021208e3bd87790d7a135427385099bbe13662ad84b8832f1dec3bc86bf05820c7c15e41798efa1de4313864082cb1ddc2e585ee81df0e1c37e80ed95e2208a016c02d005200ac07680ef038a02bc00a802702ca065c0e48ae905e60e7c550817914ca29fc05981af036202d453b8a83151621345428ba70a4e17542ee853f0a962a1c54684d914f62a2417f8a790d4a14242c38c0f1501213624f88e9073e07242cf85450bde2a3c2e585c515122a445438a7b060a0bfc5468a790d92299c53e884d02e905e655081c501d202bc1808a9916c606bc0d880b514d62a9a0bac17902e929ae1878301060e0e7c1798a6b154a2d3455e8aae954b07245568aab153e2ad429986a50a121dcc2be858715c62aa42df8c0e94d70c042a28aa5169a29ac5574b4d86022aaa552c5450b3e2d441878301060e0e7c1cd839303922aac54f8ab5093e2a3c2f78ab10b962ae43648a67154a2d34098817921ed2d8e1808a6882eb05d40084b4d8b3e07240d58179237246ca54cc30115422a6255ec53f14d52a860e2830d06062e7c0d880b516c20c44181830d06120e7c17981c90a9a059c09b8b63093e2a3c5a68aa116aa2e4c5c68b8f0ee614cc352857f15792d365b48b4d16ca2db42bf85330d4a14225cfc303061a2bfa574c165005a00a40158027173e2ba453280b314ee066453d4ba7950a127c5478aa1151213645434aa1893e07242e28aa096fb01c40544ae9a2f62c040598b3d03322d82573c49d07592b8e55684d915612af62e891af09b52a3e0e48a8e95430ec42d185ee951f16646214a6785ee1dcc5334a6b893e0f041f94a6786621c545474a5d83920d241b383a6917b13dc086814086ff04dc1d7419986de0b9a0cbc165005a00a401580ed038a0054009819705e606641bf8a7f16022b9c1848311035e2d3c45e8b8286ff0bcc183830d061e2a845358a5d14ce2af20ccc19707360e2c1798165005200ac07681c5015e0054009802703322b8c5328a57016606bc05a8a7715062a2c1bf8335067e29f48d88a749517127c1cf839b0ede1dd45488a8b0cd61a22571c39f073a0e6c1c582f3038a02bc2a6830906060c440b38ae315fe06bc05a8ae9021a2e9c8bf818a96a30e6c1c590a695d32d445c588bd15d12b8e0e28aff016606bc59c8ae3117a2d1a0ccc197073e0e741cd838b02ca00a405780150026005c1838301061a066454c8d2d1d66073c0f78b7d050534b60748d2180e2332e21c80a696fb08bc8be818c94cf06bc45ec33b0ee60dfa432c0b7016a299a0ccc197061a0c1c8c4419782ca00b4014802b01de071400a8013004e2e7c0cb8a7f16022b9c8bc81b10a4e15242a78b7d1706162c3b98864832f2e7c0b28029005603bc0e280e9015e00540098017004e45ec53288e9016606bc0d880b514ee2a0c0cc819719963acc66481ed03d645fc1a682a5031a0da41d34197804e45ec541849f11d2065c53c91bd18160d341528071014e005400b8d2d1a4246ac0c6818922a61654203811105120b7c2bd86690cc61e7634685fc832f295c00a80130676065c3e8879d117a46ec8dec36f14f546ee60582a500e2029c5418d2d031a06242df8595080e04442408a7b0af6198433582eb0e1e2a2c54886c70eea1d3a0ccd17b14ae043409f83a91502163c0cc87d70f2e212c20e51b986d246c28dac82d0779310e2df85ee973f310c5cf418f8a8a13e20c6c18f001606328bfc49f22fd46962a283b0973f2e7c0b28029236a009c8d251b78e42191a8dac2e7153146ae2ec85db074d45f6534919d016a2aac24f85bf22f9303e2038c0ea2ff16fc8ce917da356303a696c419047e005400b8315068e34848a9917f22fa46d41d384291a5946d62148d2aa3572f3c2a285eea34b0a9c10d519d8b2616541d84d219a42347c1d35199855a086a8c4c10d027945de53780b3153520864108386981f127c60785ee953329a40598a98973f009c27e4b3b8a9a0eba378c00500fe) (ReplayFast.packedGroup 6 0x479603e91e700c2211443587fb063e08aa523c07d07ea4792519ca33148e02fc50e51e78be617c43be877b0ef2190421384191af6479c6c7807719f6113c55088411126216c8f48d9d23d6365417286bd1b0247b626a84d8a3d717fc6c451e98be617c43bc87770e5a061c39551e78efa1de42f88641084e479603b91e0a3c710e432051e18bd617648ef860708f931965e68c650c9e31828efc77d0eee0e8c1c882830ce51ac635885fc8d031dd4150861d0d0147761578106a3b7195420090cf10fd47662e0876aa3af171c28d47db863e07dc0b5d0b1044d0126024816a8fa312bc15b8108870306cc3ed88bf0f621f4407883810339475625285950bdd19fe3ba867ea3a712b408351d1852e19f20d5c6bb0b3a1d120bac1c9035503260648174a39f0d0c39d51cd8606470a8e5c53f0b8a127c2f751c98c4219da8e3c63f0761471603a8410a387150c0b4420f803e03ec107805aa3831a4439651bf84de37ba8dec82303e9430e30490c2a37701cc00851b987d2087268acd151a161bdc68c51b38c4e440a8d8c2fb0419430e34990c2907b10a403a80a68f731ee4415883ca35f0e942ec83910375467e44687b790ea1eda86ec3a50bd60e8c86e51978546126c078519580e21e1a205c57b08162d9241dc39f072220ea571c1c115c52bde1cf8399039e0b6c57b517d87d20eb28accba509aa1af2896c1cf16c9444e45d87d990ea1f6287bc68b0bf9429e1f4805c9a77074411a85fc8fc71de43bb872e8f371e6c3f14d378c360bec8ac86809a5b0fa402d472f8c461cba3ccc01f1099066e0e0815b0f32066a674c2610c85339600f8b4c992307040cd44eb8d1e13aa172c77b0ef20b92076c0ed070d310e0d0813e8a5307042d7852903391f3e17e86fb02b6228c43a87ce987f36ac6e284491bdd2af634f8abc987b0e7c1c882e7018d30ee3be877b0ef21af42fb8642984b0e8c1cf9196983f1df43bc86428f6b043409f47978f2e1ed260bc8bf0fb53056008801f07e5303e89a8400981313541d84bfb8d9e2e9e4048891915222425d2c77b0ef21ddc34586e90d7e13ec1608b9f896e43ec15d4b938ef61ddc30486ea971f0e7c1c882e696df07d43f68b69a1c60aea5b2c10d00212bde3bd87790bf61afa556c55b152107b60e781ec948704ec35e48b7865a0622459c4f70761227e1cf839105d522761cf8399233e0b6a409c1c123290b4616888130f9901361d1839f009a086a444c5eb074a0e8c029810a910f0cac396483b85d2031a41cc72d1bf520de3be877b0ef21afc2fb86408fe704ec16d47d380e200423ccc7d3116a1f323cac79711111e4e450876d911620ea34dc3db075d162641c889f110d0e0e1d1839f192109263cd87f2819701fc00840c7818e1ddc3bd8c3d0efa1de4320869b04921df43bc80c70c82032c3bb877b187a30fc45b811307061a7434f8c2517f604e409d83a915722bdc60a81c30b220d0c2c487930fa6066a2c4c7770efa30ec24b877b187a0bf43b685e70bb220dc44d83df0dfa142c363851f185d0e0e45b811301961ddc3bd8c3d0efa30ec3bc8c3f0eda17ac1d283a30b122bdc0e085910686205439e838305f60bf445988bb16de2ae43c98799110a1f64340819f092e126c0418c15148601540854589916e044c3be8779018e190432180cb0eee1dec61e8c3b0eda2ab437f889b113a228c3c987950f3222cc44387cf0b122ae40e1815b004e19d45218b638546126c34045898ef21ddc61f876d026e04d46128bfb0b122af619e873c955b0bf417b8ab9026a2fea45bc2490efa1de406386410c861ddc2f083a5073222dc5568af7014606aa556c0cb0eee1dec61e877d18761de461f876d0bce0e941cf859106861cf440a88b307060bec17e879316de2ae4442816d0d02015424b8c14916f1ddc3bd8c3d0ef230fc2f385e10d321a7427c8c24902b0d0c2c886ff0e7a226c3ffc8b511651a6e2998537184a0ea460a46758bd60e941d180a1021509263bc877b04920b9634784e70d7909263bb877b187a1de40658c3f02671a6c6f940cb8eee1dec61e877d2225031e3bd8779073e0e642fb80c701960b9416d86be81971ddc3bd8c3d0ef230fc34d80cb0efa1de45b240cb8196031c31186270bee1ddc3bd8c3d0efa30ec3bc8c3f0eda17841d2839903562bdc2c883430e7a22cc3c9888502661af433a83a90c92305c0f4849316de0a8430d868082670e641cf82de8197031c2fb87770ef630f43bc8c3f17f61afc34f824916c5031e3bb877b187a1de461f89ab0eda044c06381d301962fec0f7869f067a0bdc31b82d1182e20542c68795116e1cf2065c0c70196188c31387770ef630f43be8c3b0ef230fc1cc8391065a30245c6869d184a19d41d4864903d22dbc30d81328ceb1ddc1c88399065a30243bd8c3d0efa30ec60a86190267362418f8dfa819717dc3bd877905b21afa063c6230c4e17dc3bb877b187a1de461f83990722032c0638bfb0d7e1a7c7058d95063e0cb460440cb8bee1dec3bc80cb09ee1af2065c62701962ab2063c5f70ef61de41cf8399018e1af416e40c78eee04cc09c813b018e2ae2065c1130eee1dec61e8779187e17ac1d283a3073e1a7434f8c2517f604cc09c813b15722bdc0e182fd0a7616441a1819b0fa61e4c3e6815b004e2af4063c7770ef630f429d82fd0226))) (q (ReplayFast.packedGroup 6 0x43f2895c391073e0ba46d88dbd23ce36e26d2c749112621ec32b4cf587220e7c1748c810fb6087c0cb85f50be21df43bb85e70bb2192c1408673047a10f418a8cf5030a05fc0888523018e44ac5a5cb4b1b4a36e25a5c50b169544ae5dc8c29163a309c1b18297037e16bc0d9880584f21f8443a880499eb0e441cf82e9032e17d41c18c15108a37dc15f8809115236ac285912a99031f6c2f88d0b0c02440c67a4c1b8efa306a62dc77d0eee32045ee4c1ba1de306c0634bd584c643ba3edc7db17aa33ec3bb85f30be21de4395872d032e17d41d1839f0722060c0c28c5b0c0e182401182851b120e0c17480e70786211262dc7770be617c43bc872b07460e442bc8d7b0bd617646ba8c5b0c0a0a149008d8e98b71ddc2f985f10ef21cac2bc8c5b23f946d6121822a97ab2f5430487770be617c43bc87db0e561dec2f385d90aee44465c79110a2031df46144da58a0a36923fec77d0ff9341e2818bca97ab1ddc2f985f10ef21f6c395872d17aa316c683802307460e4414281970bea0e7c1748183030a039c1c183c3079a21148df8c871bed341e2f887770be61de4396872b0aa6316c68383a307220a143be85eb0bb20e7c174857908f6031c60d8b8b176a43d46e94d07862a38045528ddf18d3141487e4c5b8c0e1ddc2f985f10ef21cac2a9872d062a065c2fa839f07220ba40c28577182a0e0c4228c479b5637dc8878ddc97ab1ddc2f985f10ef21f6c39585530e5a0c541cf83911a322a942bc8d0723de47841748d1121fa30f43649100973730f43be877b17361c4c5ba8c5b0c3e311a5cdc77d0ef61de45cd4b91982a0e0c4224b4b8a06379a3fecb910ffa31a25a0c77d0ef62d025a4c61b0c3a2f525a1c7790eee2d2c5a4871116852d165fa8b450c3e2f4a42fc86b10be12ea888c51d0dd930de2f9857509a52f168f48df68fb72f143ed4c138aea4442608c50309752d065f58b410c362fa25e2c42717892f2e1df8bc9800620b44548780978b17c43be87790c812e0e2f8877d0ef21ddc5e58bc90e222f14203864096db22a48da48458efa1dec4228c371822186c6094b6b8c1e2e0a422c77d0ef62dac5b6861916c11f6e3ed8d9d108a363c6bd85eb0bb20e8c1c8828523fe18246ba920188f611243be8b8f018e306c5da51ff9b1e42ac6cd51fd9b360e441cf8d8f1af617ac2f385d91aea11ec224852305de142c60c514798522d9c30d8c2a908b18141c8839f0732181c6ce832d05d2031c6ba8d9b0ef2179c2ec85230a162ffc3898c2c8fb71f6c4228dcd07460e44142826f1bae0e641c8832d171e2ec25c5c5e70bb20e7c1c8852316bf0bbc64347db908a17ac2ec8b5f0c1211ec3ed9147171547ee03687790eee2f9c5f291f58e261c448a14b8b87460e4442282850bd61764304847b0ef61ddc2f38b8f0dda14740888c1523ea2e2618f90ee96f72e245c5861916f5451e8a391bf23f30e441cc832d171e1df43bd831f18061834602514784de380a3edc3a307220a143bc87771a3a344467f914708922f9c5f287130fb547de3a48656a3eb37ec54c8bcc990f1dec6434bcd8efa1dec5f18be10c322f328f4cdef23cf1d240634c819902193c63e4b5f908a2d7c6424c87977a031c3648bb896bf21146438b5f07460e444228285073e0e6419682e917630c7c5d850ab8e9220ea43cc8a910f12d7e42291e7237e0e4464381970bea0e7c1cc832d05d22d7c1c181112156156c2828a9096bf1df43bd831f1806301430d8b5ea3cf09bc7004d6da26207da643ce0304de321a64cc6011ad9321668e8d1114723462422c5e10bb20e641c88605108a375c642857b193132166428dc4a22317cc2f385d90222148c26950d19c0e0b946f34845908a098c6434509a1ae10642844c8780da17c43be877903ee314e3f488a90fea314c11448458c0a0e641c888451bae321c64cc31f065a0e7c1c882e91801321e6e285e10bb215ec642c5ff05ca373a422c77d0eee19cc21e86070c0a01b4422831f0fb52e6e64c8b9b0c3e31da60ac1970bea301e2f585e718291f6e2f8877d0ef219043218419047e1f6a600c779018e30043888c0698ab1c5461e4c53847e190a5cec77b0ef2184c30b8b9c908b17c43be8779108a100420c8640908b20fc454882d1089313e5238c870e263212588c6111925291e3bc8777189e31543888c52908b37ec7068dbd0bfe0efc705850105ca37aa3edc06d21a1065e8f485f10efa1de4321807d23ce065c3ed807f1b9a291c1398dd700c208fc11487f5115220b44228dd314731d2461e4845948e01f48f381970fb6373413980af23de0e8c1c882890efa1dec3048dc51b4211541dd8be10c322f8a420c64d147202d458847db948e02bc03e807f23c1065e2f8877d0ef2190c8f4807d148e02bc1fa91e123ce01842f985f10efa1de411f864108321f6c5508841108a224c435880b0ff608a41398e03032e44423edc07d047e47a452380af07ea47848f3844f1c0609b43ed51f38bfe37f2888d1111bf947c62ff8e0aa3df17ac2ec91e10901291e03b8a469a2b17fc6e74a47948e01fc6814a47948e17c460f4a47948e08fc2f8877d0ef2190420c80771a2947ae8a7822aa3cb194c61e4d1580fa479c030877b0eee0e8c1c882891a2247a468e91e521ae10042ad84491a0e33fc17286091a323454137874917ed) (q (ReplayFast.packedGroup 6 0x304c5c7818104ee36c430583150ef61ddc5a086ed07b613ec61bc3bd105b43b44164c13846604445c3c181015e1df43bb85eb0bce17643028673170e11f25c5c20703e92d7e11985f116be2e2c44f8aa51825227e363889e9827181c64383c7167a37bc8f38dfa97db1f6c5f5c575082d2e2e5af86c717152fa63648c1c96bf2d7c3638391073e0ba430382330302065c2fa82771bde044442283cb00212d7e3638181015e1df43bb85eb0bb2182c3398b5f08f92e1e2918b8697a308cc2f985f10ef21ddc2b9872a970f30dc1194b5f8d8e304c1194b47822222b62918c36912b0efc443c6cd1062220643e8894907321f44564233830202bc2f8877d0ef20e8c1c888870c0e1824145823309f62e1c900883903f222046438d9b00d2314c0f94881910e182444f48398302221c3038b87240202bc1c883a3051618240cb85f1073e2d1c41c88811bee366c59f844f1ba6105c2bc8e0d05d22d245d84b3f8efa1dec59f8be30c362f82440c181110e181c5c39201046613ec057839107460a2c304839f16bd20e65a38181110e181c5c39201015e0e441d1828b0c1217cc2f887790eee10f41e18b3d1bee36240fb87f10fd2207445488810fea195c89f8749062a20e25c3c88707222d1c0cb85f1030202bc1d18607051617d411e831516f709dc8774b47910e181c11986091c0214146ef4a3796be37da3fec2e9108908ce0c080af110e18242f385d9046646bc28f81810c0e4804057839107460a2c51b8181015e0e441d1860705161ddc9008bed0ef62fac3be8be90c1217cc2f8877923de0f0c5e886191bde37dc3a48b471bf508ce0c080af110e0e441d18607051618240cb85f50be20e942f585e70bb20e7c11c823d0ffa2e1c10a821b049a07a40108107046605fc28f843d16f52e1e44386090bce176428f87fd030202bc44383910746181c145877d0eee2e1c8f28be90c9a2fb25c3c8870722181c304839f188e37ba3fec5f107460e7c8888181015e221c1c883a30c0e0a2c30485e70bb21ff428f877d0ef62e1c63e8c7f18b6186c6f747fd830202bc1c883a30c0e0a2c304839f07860f343fe8def1bee09dc5af4b7b946e02dc05f8a20910f2e444434b3d8ef62cf25a0c1810c0a09dc4228dee961f1df43bd8b7a910f182c1c88181015e17cc2f887790eee0e8c587828323c2477c5a4872d1682221c636826d17070c7c5c14c6da3fa366a5a0cb0f030202bc1d1839105060e7c17485e70bb2146c5a090cd18da086c1c8839f05d202bc3be877b074a17640dd8c291856346430c8053181931b61c8839f188f0ba45eec77d0ef6451a5a4c5f30be21de43bb839907220cb45a3c5790e55221e6de88871c192d063be8777190e19cc6dc8df7087a449a587cb0f07220e7c17485e70bb2146c0c080af074a06ec5a58181015e065c2fa85f1074a17ac1d18bb9163a19a460c80b5147e041c5a08b4584aa08ea5a0cc6d17712c3e0c080af0efa1ddc2f585d904c619cc23e8b4b030202bc2ec83a5072206ec0cb85f10bea098c11e831504720e7c17485e70a361df43bd85eb074634646148c2b16ee041c20a824d0aa608546428c46946f02bc3be877b0eee0e942f583a317ba2fa45f68beb161e193405a8def146e2d0430c810900a62f423edcd1d0fb636c259ecb4516922d1c30c8b3ca24f1df43bd8be917d60efc30d9126a40309b413b8d8ea18309b403490c0a3fb36042808d74a19b09b46c44d1d889e11546d04d19947e02cc58e4c858c362d9a443c5011bd51f6e2258dcc83031f6c2f985f10ef21ddc4438180978b0e441cf82e9178930ce3048391073e0ba430383c7178b47f44228bc489931d246ef8c331b9906060c084c9032e17d468c8c851a39346626481810c12065c2fa90cd1a31321651c8c849a3b433468e4c858302132430381970bea4334688440b8c02357a0c0c4c90c12181c3ed8197000e32149008181240e11ac06f8111032e17c490384130c120e7c00385f5074a179c2f085d9081606140b4823b0a3e028433a83d31112429a903c5e10bb2480e088857aa403065c9018111240130066008c55240d48063038609240a0e441cf82e90bb2179c28f877b241237ec7068deb0a0a4404615861b24022d9a904c0c70efa1d246f38dd30ab6481c61883150c9e43ba903c779018e30043898c34a40b0e441cf82e91c0638046e68c330222377a619c0c70ef61de42ad8c3518661c4c36490fca40711ac8b34c578efa1de461e8c950e26315a264c7db0be617c43bc8777110e13226dac419075931b62f88b6b8efa1de489747fd8ef62dac3fe4c6b8bfe36d2632c77d0eee3192633c7790eee31b4633871118d533d689281f690f7224c43d4c81a1be10125b5c60d0c222daa264c7db190233d42648b90a40317c41d191ff873e44468818214982b183462c4b918ef61ddc2f385d9222113260cb85f5099236ac0888b8f1721132630281970bea1dec3bb8111070630545c784c90dd92d163be877b168944be1178642899313ec4228def09920c5487782bf23ca44bc40851fd908a37ea601c1f70f17000c3c587ee8993031c27d81970be217d411e82630efa1de40fb87ef10d620cc1df83bd087a112432683db180630e43898dfb1bae21148b384c9070533d667a860aa3d30e441cf82e90ef2380c7008ddf0a02031c61687130e22) (ReplayFast.packedGroup 6 0x1d3237dc7730df503d60e280f481e30714078467b8eea19ea0adc1c302b51ce63b887388e7b1dc439e47378ee21cda39dc7710e7519f63ba867c8fc321d43f0478f903a1e3a408c81d10211f2e40e87ca8f4f20743d347c990d61f223e0c86b0f811e9643587a490a7222c429484b9116212a401c88b100521a645a8868909322d44244867917e219a3dfc87d0f7d1ea644987a88f4322a43d045d190e21742413c86f0ba1209643685d0870f209c1c3477f904a0e1a001c77f00051e3e3c780028f031e0400146818efa01143bb866c836706fc0d940f3838a03ca24bc4970d01314e3bb91d883571de40d54c518ef6468a627c1cd23b9311e0e691d29867072c8e14c1d838a465a5b1c77516c5306e183919098334794646410b839a042a082c1cd0209040e0e68102821307340844107839a041a60ac04521e506ee0e381ba8d131df43444c138eea42920b6c1cb02d9059e0e5816682d3072c0b44c078c4a43fa386c77b0e191dae3bb876a8e171dec38547098ef61c22383c77b0e0d07ae0e781ea83df073c0f7423b83a208ea11ec1d1047908e60e882388ed31ddc3b447678eee1d9a3b2c7770ec91d163bc8744963701cc58d47d1839a1f425ffc1cb23992fb6040916697d3065c6ba4877857e20341154829870e174443b8828903f207c1c3482b870e20ac4144bdd857e08b4406d18510192f4630a86cc978b181c23b802307b12ec603780f701512e4625c8b87883230225c1c4d516eb154c25c4b41880a12168b984ba88ff14045a0428d890a175c23f4287850e0e341464b4b83a233925a4c44910312d1e6e985011b812d1634985fc9683156c8904b318306039a58ec6950bf92c6e0e8862716892aae3ed84491a052a9660a8c568467074411947898f12000a540c61d16e9065e0cb804521e62e42525c32b148f1de43bb91c09033291c62a88189067189c2fe47af987a1df43bc87ae90331de43bb8c4e832f189c0cb47af98a21c4c64541978f5e044403e819703a217ac2ec8aa510322fac2418383180e2f1240cc391073e1ebc02281d10bfa0ba43478aa5032e1dec2f585d908f620646eb8e0d1bf6382c54c86f7183920663d7804503a217f4347881921561fc46fb4819832e1a3c3f88dee8fbb01e407347af8c4e179c2ec851b032e087c0e8877907460e7c1c88a4b05d201f411e8263051602bc5a580c703ee2ffc61687ef06be1c4c19b886b06421f2440c88b50fba1ebc6d88db919421d2c0d981508f5f07dc3f7886b10660e441cf82e90bce176428d877b169630ac3be8c29018e1ebc1de864d2219292e0cb832b0bce176428d912b23d20e441cf82e9062a306c1c8839f05d2179c2ec851b0efa10f45a587af018e193c614483ba16e20223f8c5ff0c02440c6b34197808a1ddc3be862d0cde0a042f5866d0bb2065c23e47af969635b2119c0450bf9065e31690fe830321ac3d740498a160efa022c3a3073e17d40cb82331076011410d80210f0d01161198181015e065c2f885eb0bb20e8c1c88049050601145c7848324022fb45da43a58fe2101440e8846809317c41d191ff1075011641d82330302065c2fa85f10ef6179c2ec83a3073e0e44302821b05d2292c1d2804902222fac0088523008a031c6298a810d922f746dc4a81963a02d451f43a5830202bc8d7404990760e7c1c882e9032e17d41d285e70bb22aac008852300922a02555c391073e0ba411983a50bce1764087852302d22a0658d8aab028e3062525c6050466060405785eb0bce17645a3847c946f008400848ad966202cc525483b9076060405783a3073e0e4414188ad15022d0430386091866480451b4a81846617cc2f88a80968306045a092010bb217ac057848307460e441418233032e17c43bc877717d61f6c6098be696830e8c1c88181015e0a0c3be8777073e18143398b49219a36ac174843d1ada13ec64348ad87460e4441d8181015e0a0c11985f1073e0e644568b4924022d043048d9b05d22a941968bb11c192d061d18391107606040578283115a2d249008233032e17c42f585d909062d025a4c3a30722060405782830efa1ddc302867323c2366c5a48bd104da2e0c7064b4197da2cfa456c3a3072220ec0c080af05060e7c36382e9115a181c9008b3d078e321a456cc470d8e20ec0c080af0466179c2ec860b115a47823c2c78500052116214841290770604057839107462d0414586070c0a19a41318233032e17c441d8df71b722e1c11985f11b7206040cb83db108a33d25eec44b1ba52e1e587884588962e1a41dc2330be20604057839107462d0414586070c0a19a413181970ef60e7c17488451b5620ec5ee844b17d637125eecbe91ad921160c080af07220e8c5a0828b0c0a0e7c1748845030202bc1c883a316820a2c302839f05d2181c33481970bea1dec1d285e70bb2311c0088523037643745ee80c70d923074629cb23016a2902623c11104652d7e37b86cc961f1df45878b5f0c3e186c6304b5f8efa1dec644861d18c51ff61cf83910ff92d061198181032e17c45af8b410c0e18246fb8e0104ee2cf41e18b3f089e2e1e5f58dd296832d040cb85f10466060405787790eee17ac2ec8111170e120c5f587db17ce2cfc609cbe503021f6c11985f1154a37bc6fd8dc50e2201ac20287e9907e22a43f490f89683065c2f885f5047a)))) (q (q (ReplayFast.packedGroup 6 0x13466c80650c6e190c11f826f04521fd485781f30c2a18445fa4637980e065c0c3813324ee37346e285eb0bb211ec31b8c8917a518de6038197030e04cc3d786371b8a0ea461d8d148f5f301c0cb8187026635ec0268cd900ca49dc6e6877d0ef2192411f838384de46ba026d277180e065c0c381331b9a35ec6d08dc50bd6176423d877d0ef2179c21c8641075a188c1f98dd721b6340c4458273167e01345e141878efa1de42fc91e3168504ce93b81331bde0e0c6889277180e1f6c0cb8d8f0bd6176423d81871c0648048fd438380ee0e0a21fc4190c910e0e93b81331bde36c40cb8d8f0bd61764603847b0efa179c3d78819003e0e0c1f98cc1167a1ff493c8b0f187a0f741358b81087e1d4c444c8710f2a230240cd2771bde17ac2ec8c0708f6065c68887db24022f340268b3e8f5f49dc0998def180e1ebc68880110fb6065c2f585d908f60e641c881871c06481c19688188f5f49dc0998def24ee176460381971b1e01b4022877b0eee179c1cf83910022061c701831f0f5e17dc44482eb0dd229ac28e4889a40e01143bd87770dd648123d7c1971b1e1df43bc8643047e21da0c3c0450c461e748f94133980e17ac93b85d908f6065c2f391bf17a60fcc099844f187e47942248bf719fe436c00f807701c222245a1818700221ebc54c4b438efa1de41d18399039e17e467447af97d2065c3be83990722481c5a1832d0c360c7c5e34187808a188c3ce8c6a826717ac2f392770bb2301c23d8197008a1df43bc83a3073204cc0c386230c82190c21c8261039e17f434a86910a36316c1378874830f04cc2f585e724ee1764603847b237e2f4c1f981970f5e36749008cfb003e061a3d7c26f0265061e61e8c190efa193c38889cf0f5e061c64141338bd649dc2ec8c0708f61df43bd8be117c618340994bc38ef22f943bb8be712ea1c4c3888bc317be061e9038187002104ce3bd85eb24ee1764603847b17c61de45f28975032e011409951bf980e17ac93b85d908f6065c022877b0ef20f6c9408449237e2f344ba8be517c604ce6c491fb1bf6188c3ce8132a37f49dc0cb927f237e3622940cdab24ff17ac93b85d9180e11ec6444bf7a3ca1df43bd877717ea19345fb4c898efa1dec307861317ea47946444c658c4631825ebc625108b01d44224bd38efa1ddc63291e517a619345eb527d80ca08a293dc065063e21da1c1c007070549e666082071bdd32f60ff8201197949de022877d0eee188433752758c4219b2939c625082549c6335876aa4df01ec008526d87ce0eba90ec6950aee4872935cbc9077549a618182e8a4cf039c06f92658552042a931c449080107c613781f090431ffc4105261a26e08aa3d4c7a90f09497e6b684fb24bb15dc0889214a4b7073c2fe510d847e443292cc0190f15495e03b80e0a4ab15dc39952538c0e0f5266eccdd19b60e9a928c55321ad493e89b8228901b07e440641f183e21fac3f690b521c608a463e82baa49b0fa410d480d83da07ac160823f05762034114524b8a1643ca924c54902d1491e16081eca48b22043f65243835a0542920c50502a148fe28083bca47b15743a8523b860e086a91cc50521e548de26a84b8a46b19c4919c2b701c148c62548c4ea45f0f6c27d83d6a45b4784423522ba1c61e22914c46123a5489e2e3876aa44b0c143844c6d889631b2911c22b101a0af2910c3e907ad487e20c83b0a43b044426842f193420bb6178838b05d931b663683baa437154c20c90d6a433139c1d743e387c61db63b685d08ad7080470e45638ac615ac2f7521789ce0ec290ac69509a5339667284baa42700543c4521188921e0c856520f87b60eaa906c449009145ce20291730971482e87182bea41318a43ce51cfa39e10028ffc18b039206a42f751fd89ae12da8f7c1810ff547a642e84b6a3cf0aa414251e18f2208a28efc4d523bb0fa41d751d985fa20a28e9c3e507a9473e8e78842a3a309cc11451cfa20a12da1dbc449076d47363f08386a3872204533481b8fc2206a8e0c26d03ed46be8598228a347214c2e85197875e0eb429e859b0bdd46462a08708a30b1ffc4425177896e459e1ed914789aa0eba895c6cd0c3e07d2893c26d045144461ee83bca21b07e40f550c78896431c2005103875a0ec41ed84d521ff0ef488e84b6a1e7055400a90ed829a1f1c3c450dd8f1a203c15d50cd89aa12da855c0150f1d36e61928db8a14b0aec08f84b69b7b12a40844db986520e9a6bac54f028134ee2d2835702e934de21b83b09a3b00543c64d1989f610f41ec4ce5a2e6435a650c53d075d323626b82cf173d322e314860718c1200e401877e990b441c25b4c7f84560af463ec23f058207ba636c40118c70f6c6da4b6d96da1e02630c1cf0f391f16038810d0342064208ec125023a0aec3e2814c97d70fa45b2c02100b12af622583be955719f43ca85d094cf1b3c25d87470aa61cca1c0c1c1070122fe1508d36916b0d7c53347fd8d8e1ff2420c653108122a60228d3a90270cec40948158ee220523e7c7730f9d14a62c2852891270c040cc488b8c962aaa378c0770de12196432917690fb01fc5f54875832e31b2438c77523a121be3b891ce90db1dcc55e486b80e22d9240ec30105cd1bfe3b986fe8dfb1dcc37e419d838206720cfc1c1033d1d3e3b7874e8ea31dbc3a8474d8ede) (q (ReplayFast.packedGroup 6 0xfa4546847b1a8a2d246af46c58ef61de441b83a90d892a963be87790c920ea461d4a99954a30f2340c04d008a1df43bb83a307220a1414186210d0121d6022877d0eee0e8c1c885f921520a14340c4770cd908c6284804d10ea07440cb86271532307c11883c500221a044544ab38c4e2dac0264a9990ea189c026877d0ef244bc603870f240e2a62552c77d0ef61de45528c550e22317462f861b16f12a963bc8c57154a186c5cb871316e52a963bd8779192e1c4c62c4a99873e0e441748c0090eb01341d183911b3617fc6ca8875050922761cc8391065921d66038d7b008a1df43bb86210cda10f430a8be905ca11fc6c04615951a10643bb8621008a1df4336843d183e301c6bd870f009a1dec3bc85e10bb20e641c88477215233ec2fe8aa10d1e210c196857b1b0244142ad84b90c2a315c26a86010c1a1b146a081e917291fde026877d0ef2189c3fb8643045e21d23fbc70f180e0134022877d0ef217842ec81d10c4e17f4321822f0fee15ec26183ae90eb31543bc877715311fde3bc8777188a31d43898c728a1321d42ff86010fee12cc868850905ca359c8d98d948a1317fc3008ab3154a0134131806d228214223fbc5ff0c022acc552870f180e17842ec857b113a156c3fb489d8efa1dec638860d18dd1fde387804d04c601143bc877707320e446a891b30fee0cb46c083d5189a312c21e889c954b1c3c60387790eee17842ec83990722373c6a682e5236615ec1968c45153331343888c4a90eb1c3c60385e70bc217642ff8aa51566301c2ff8875009a098c036822d0ff6433c2848a9921a2156c2024ab38ef61de43bb8ab30c1a31e43898c7a95671df43bc8c3d0e2631da284cc07009a098c3be87791566183461e850918ed2ace603804d04c61dec3bc877718f231ec284c7110e921422552cdcf05ca15ec28d8c67168e368243ac1970e1e179c2f085d91b2a0b942bd851b10ea319a54ccc071ba601143be8777087a49d487a48a987460e44011828a8fc701143bc877707460e643468c610e5a22a41304233809a1df43bc912f0fc5031e10081f4809b08cc0268625018e01143be87790bfa19042168b428467013431280c70465294e13b81f294a300841eb404d818e0114026883383a220ca527c62704aa01cc11c4a39929e2554327893a913f2604326897c911701b43be8779216a446420290d723ca222a44ec06d23e9222e114843f847e10fa444c02314d520663ff88248ffb2d8c8cf8c1c8dc3434c3fd404d873e0e4402686c705d21ff402686e1018e01140c385fd0c460e641c8832d24ee1dec2f085d91032363c600831f0af6301417286f71bf920660268a390ffb1b840638045030e17f431192770efa1dec3bc8e031bae367403687fd0bfe382c13786bd0d7e2ef45dd889d0c3607c23fec89f009b01340638045030e17f4311839f07221ff470682e717251ff63fe8d9b063e1b840638045030e17f4311839907220cb440c84b30bfe434240ccdd30ef617842ec857b1bce156c55247fd8dc201340638045030e17f4311877b0ef21ddc86186e909f61ff46bd8d810ab612ec87e886110220aec2ff82c10d7e2e323fec0c7009a430c022877b0ef21ff46e085ff22b2373a3fec0c7009a01143bb877b0dd213ec86192770efa1de40368aad1bbe0c7c5ee8877057e479411f880f0c92433c20c840a8dc301340638045030e17f4311877b0eee37146c48dfb0dc237dc86186e91bba1fc627d8aac8dc337ec93b8a391bdd18563be877b0c2a2c4225fca391bf5102e0368400818f031c20584bf04de19d630185ff0cea355a063c7f1171e1a2c347868d097e102c3be87790bee190421380c70bc217642bd877d0ef2179c32786e1187230c4388851f1c1a141488047f1881612fc2fb8df304de13263f88d94897f30f425f877d073e0e4434882e90d2a1a343bd84c91be62ef43068bba89930e7c1c882e90bce1764264851f190d1ebe03e832b047913262ff8df6897f0e7c1c882e7081601343bd8777097e430c34584c90dd918de203857a89931df43bd8779177a2eec5df864d176a0f045d986191bf637746f98711099112fe3be877b0ef2179c2ec8bbd177e1ff43a48c870a3e12fc17286370f5d1ff6706871321dd1f6e559814716411ebe611864f176d1b866f387491bd519d68d98d88881749dc2058c071b99102e1fa804d24ee1df43bd85e10bb2102c36390c30d221a2c6ef8e030af637f42ad87db0cea30f41b186e10e26132487e8c930b66126c444915c8dc30d8c363877d0ef230d464a86e10936323c43885b3110646a48ae4675a4ee013420590c31bbe1a44701855b0bc20fd42ec857b0efa1de42fb86430c8201143bb87af14a619d406347af809a1de43be85f70c82190c1fa840b24ee430c6ef86911c06156c3fe868b1bfa17842ec857b08321dec38984c9057e293c4078b77219e1ebc21e83fc8ffb178486185d90d2215ec022877914a230d433acb770cea1b8401192208fb71dec3bc877717e62fbc5f884c98e26442a205d2771c0249dc1fa85f7008a17842ec8def081617fc6fe8c3d05ca3184701857b171e1322205c40b1bdd1ebe0268023008a0f543bc877d0bee19042f583a308720fa408592568f4f156c67246378d3a382a099c7a7106901366039277032e1df43bd8779030e04cc6e28d7b1b9a) (ReplayFast.packedGroup 6 0x2dae21c83ac969301cc11c836904752d1e2ca859b09a12d0e05580a7055e0422272c4e5028604fc59fc30922f101160229196967b01148ff4563808a158a588c0451b712ba602291d4956701148e54a5d808a45fa2f7c04514b90e9e02285ee85c701141d342e185c60e4c1704a998d120aac546c24b04712a062a9843d082d292e0e8916c948f443411348a983f207b2450c1d1237522761b287509117484c43ac7c70291209e569814714b52076348804c8ff346a43a847f7822215dc0c547b9981212e20bbc17700211e9e0be872c8efb17e42fd872b03061cb23bdc0f700b11de6318832b04751dde33f879511411b161dd8c63081519d614b864f093619fc8cf80f28c2b142c8de461395fe2d9c0a38a7a8bd713a41d845e7862a482a2f0c6310f5d176603980a889931ee41f044c195e2209a25fc071034202aa21fd10509710e8e03480c0873f06840868142873306b413180e68723007c535423380fe15d420a4197a3de03120c3c081047505e6040823c825f0f6c06cc44b226a2a82069c175031101360e89192808b1df43bc804d180e05e41ed80d31b8a036431380451bae190c11784c9187a2e745cd87131501011606c862703a201142fe8c0701a6036431382330eee374c8d98d4d1b8a05e43bd839f07321a346e782dd0dee0b342648bfd16b5036660380d301b2375c6e2812f0d1a3452097c0d3180e03646eb8623008a061c2fe40d98e1e301c0698d7b23f23712069c3a3072204bc02680d9032e034c23b90a90c42011433a8d950f3a18546ce43a3872205e43be877b07460e7c8d982150c2e184c3078b98872303640cb80d308ee342c0978d8923660e8c1cf82151aae01ac310843d009a098c3be8779151a190c20c8b770fee20fc85781f3197a0b960108d2c825f034c31080d9032e10f402682630efa1de4546812f0c85034e0bc83db05ca0eb402680d910ea01141c885fd0c4610e445483d7032e17ac60385d90902036c06983af00221b14574889d03190e460bc83db05ca0eb421c8419009a036443a804511520f5c27d81970bd6301c2ec848101a610f4131877d0ef217dc321823f0c1a0ebc669801109aa130403391cf1b010b9606c804502f20f6c02688a907ae301c2ec877d0ef217840e88627236613242fe8643045e0b941c8843f1aae2a64263857a887f036402688a9008a05e41ed83d705ca189c0e885fd043e180433a8def1be612fc3458df687230e8c1cf8399072232646fd42e58c4e01140e885fd0bce176434886950a3d08c63cb87de832f05e41ed804d008a2c4445483d4825f08fc20c860c81b3065c0bc83db009a098c3be877907460e4414282830c422c4454680d90c8610f406980d1083208fc3068d8917d2061c21c83dd19a632c41d7806700b6016400881f9025e07cc92c8d2682f308c4603877b0ef2371421f82e51bba05e46c487a70bee188431186bd1bde37ec26a855b111644523d3cc07046237140bc8d8900da061c21f82e51bba013413180450efa1de460f86410f3a08fc20c8dfb0452156c8a74179846210fc1728ddd180e371402281d10c4e46cc0bc879d1aae106421c8dfb19c2156c340c0670036438221fc2311be6301c1188dc50d02065c3d38d89087e20bc1dd8daa8d031a0410f86748fef301c2008dc4887f01b402682630efa1de485a9119045210fc20547a7980e10f45888c3e846317fc11844c9a366428a118c4c90f4e189c60382310eee08cc0cb91b303a201141d1839f0bfa1a2c70587f723722a623d3cab309911dde0cb90c30bc21764525857a899308c460384c91a2a08c43fc8b3d148e01341318391167e2d0c3bb87a7103a2a623d3cd9d00da2f723bbcb3d148e1324022877d0ef61de43bb86eb0dda1a4c27d8641083247c42ff8de30f4e36525a1c2310ff22cf452384c90bfe2e3259fc2310ff22cf45238c070bc2176460a857a967b1324022877b0ef21ddc1cc8391062a0cb4348872b0dd2154c2bb84fb21fa44e2587c06d22852bde21e8d6c8ff301341d183910ff1132602683a3072213243fcc62105091b162f085d909d712f42bd44c98ef61de434586bd09aa1afc60380450bc217642758c1f09921b142bd8ba5180e2c3c6e046c58ef61de434586bd09aa01143bb839907221cac1968a99174a37aa264c1e9214508c63bd87790eee2bdc118862309921a34396872b0d7a1afc18a855309aa0b0488444c98d8a08c43fc86230bfe13223fcc06d0c460134131877d0ef21ddc3218641047e106411487fb0ff2433c87190d70aa61cbc41bc315057d18360368836846308c457b8e0d096617643bd85e7073e0e4428f82eb0a0a44043068c2a95ef08c457b8deb0bfe0b947054b11808a1df43bb927495ef1b1457b9139161f188c02682630efa1de43bb868d183e1904396872b047e08bc20c85531b02435c036922c95ef188c022869509d6496c2ff86011acd13ae02284eb15ee17f23f1c32b16351b161188c071bae188c3be87790c86190421c87e31a2914260fc924684630e641c8870f0a1208c410f832d0d892a9631085fc8d8b17fc3624837a45a1002362cc07043e013413180450efa1de43bb86010d8a373c703806d187a1d246fe86210cda2a3421e84190802190c423823f23c11b163878c070bd617842ec82e5154a15ec54c86c503d235bc6128d4d0872))) (q (ReplayFast.packedGroup 6 0x7240e58bd5199110fe03081c9039a332a204c40900c601ac66b44099a02019c6634089a2460eea043c087098a154c204843d0112135420383ad07b60eec21f883081132f3c2044087810e1024203840d19260e841c78469051613141ce81cd038e07240e585531ace2dfc0bc831505ce342c66390fd14b6209c0a38089010a287252dc1c903962aa40448a5a9a17018c5bd8ce2947b33240318cee810f36a42048407098a0e740e681c703920e3c0e580610aa628f46ad8087000e043406e82e71a52098c5eac1f70fde1fb488390e3097612e415d8123104d2e160e681c9014e3352043c4c50812101c51e8d5b08e20e842f686890bd20e740e681c703920e5c1c781cb00c2154c2bc8189062a0cb46858cd517aa0374173801f04360fcc65990fd104e021c10380890c1e2e12685c1cd039202b41178d0a9ab707340e48061014e2c0251ec409080e10340e681c9192611a451e8d0f00c601a46718d8d22a618046ad4a3d8812101c2068c9307420e3c234828b098a0e740e681c70392072c2a98d6716fe05e418a8b7b198e0b9c87e88270112021451e4d67839a072403080a69abf1d545414d2d862a29fa204c0610812109c2094409839a07240308633081218ac68880a716fd34460e681c707420e3c14280e296ff2dfc6688069198d2dfe032806319f12c0666a806319f92be62818c8c94ff140c87e4a45839a071c89e44c59a2234b42f485db073a071c2f683a1039601846af80631ace3624262821b07e6291457c85751972376c28e820716fe29fc0a38b0095f315d468a4a458aea368a043c1cd0392021c522808515f1345665c83dd1bb5131603081cd038e34546968d111abe018c6b38d890396007c6c780dd01be07e4131843d080e2d2c02c83db076213148948da29b1f07340e580569b1307340e3802308d6037a6b3c5751a09355e1ed80589a2334446964d159a5a34546ab4d5f873a0e5c1d0838f0aea33726abcd2d0aea35fa6a0c1cd03920292696cd2d1a8235366a6806d00d633e26a6cd7900d234026a0cd2d039a353468080631a82335a6a6cd2d00ce01ac66381cd1a8310e45fa4d2d873a07340e381c9072e0e841c780610aa635346968d570c5a0a0411e80dd01c60c54011843d014e35040338cd519ba0afc4048b45216e01246754d4180c207340e380dd047a0c546df87af1a81355e2ed81cd038e07242f680611abe11ec07180df04c6001c6ab4d5f9a9a0e740e681c703920e5c1d0838f00c2008c06e82631ace019c6bd8d5f19b935ee0e681c9014d34b60e681c900c2029c69348b782221fdc45b4d279a5a349a6a6c1cd00c2071c6a680df087a037413184190aa635ec6b34d8185960af26bdc3fd217620fa6b3c263038e07240308dbf1abf04446abc189062a43ba6a6c0070832071c0e48061031235346a887f71b7e01b46bf4d51872e0e3c1964d4d80c2001c0e481c703120c542ed81cd0bc6154c195857b1a823514071843d07fa482c4214d45862a2f525a2c0090c0a2d126a0c38f073a0b9c01185db039a071c2f68d9f1baa43bc15f82631012202c07190b7115610f423d83bf00921c6c27d8dd10e8e181434986f29a5b01b40328cd69a4f33440338d789a2b0e741cb83a1071e01942ba8cdd1a2307340e4883c9a1707340e381c901c6101c0534d038b760d940d9473986861ce267fc2071aa933ee91582be96c307340e581f90066017c6524a3b839a072c5b08aa7006628ea674c0dd198d283e0598cc6810f07340e480870112283a072c25d03dd038e071800501c933960c48ce18b3205d266cc44b1795334e02e80570a7e12b41d345258546126c33f45218a4a17542904cc185fa1bea65ec5cf037532c621483ac9933151429e83d684b7096c12b82e2992f0dcc2e386e50ed532561f383d683570d440d54c9380f611ac2094c8f986a1a24257805a991318ac2388412990f140c25b4c83895a042263dc5bf090531e60aa812698ef1704393876698eb18cc1bb836d02f131ce2a58c718a8e0eba637c377181131ae1b9876698cf16f41d38c5f8a7e328262ecab30b8a0ebc29e83a698b70ec420a83ad0a8a16fc2c9849f074d31663198c2517da0f541ec8bfd8b7a2ff262bc30305cd31562ad9172987f08ec11c81eb03de30ec1a28c3e989b18b411c4c4b8c0e19c2622c32b032130fe1b482a705c5168e2d18174987b167c0ba4c3b83de0c1c0f54c39842207b261ac4ab0d1130c61a88bc2984b02042094c238ab612ea60fc49d090130662a0870c982b172c3b44c098b9649c2603c15500812d062ad8b40980b16fc2e284d2980308f41a3823897fb14fc5744bf7889e10125fac2550bb12fce21283e7074d2fc61b88bef8b9206ea5f4c36b03752f9e2e685cf0ced061e319818697c70ab41a382e297bf12ac1f94bd380d21e3a560c1cd038e072c5608a05016a29c25e6c3510c7206ac1d84bc78c8619141a885a10e892f0e2f886470c862efe2538688977b05441df87cb10692eee29e8bb78b8a0e9a5d9c6050eaa1ba25d2c57308292e763c581f4973719b4068866e973301ec31784148db71b6c9124b978a821c2a5cac53d097a147a5c9c30f0e192e3e2c88099171b0674889873a97030bdc34f86fa96f3109c939416d8a9e0c440b64b778a9e05a25a9c54f0e192b9653c8b5302322b925b9c69122c9) (q (ReplayFast.packedGroup 6 0xaa40844e0b86ee1da23cdc79b1149097e12f825905c538262a1805c9c071d543754defa23605326e7c5930b3610526e0c2011b8137162a387069b8307d46d5d24516bd108e03a845d0846104a6c4c3bf15032a0425d45738ae62d8c5a384169abf211c2014d0b859a0aea66cc2bf03ee330618a8263047932f615582829927217425c4c6d80d631b263bc1c31c051f3629a87cc81df070c0774b3d80d633620cbc069032d22fe0388b3c916b1dcc45f45ad8b5a22d262dc07519252fce1f28bf29883316c2094c1b80d6431a3e7c1c30f9d2eee24e889a90930a8c424467f852e19fa40dc42710352e3e03691ea819301dc0644b738c522dca1a0c341171d2b8e3b88ae28dc714ec3714bb38936382a39cc5910e712e963128c40843313dc1d7421784320e6c10b4b958c52357a5c9c53b19812e0603a8bba96ef16f45ca4b638c5e2e925a9c69122c52cde3488bb2966b0084853486f8b2221ba481c633120515661b68558964b0d4c6e24b218a8e370258bc0791b552c5603d8d8895c30de46854adf86f232f256ec54b17252b6e1888b528db7150436d477980fa1de2568c31116ed2aae1b68c7682f318cc0bc4a71839e4532536c55309f6134a534c24f03dd29560088059021a286618681689207020420a48a3884e45f244dc49f075921b622a82771ad9218e1c6839b05cd212624d80f1233e382a39bc50b07791c963a285dd0e19165e2cb87448e430a9414146df86961c843a246dd84ba07aa33fc6510cfd1b461b782828ccb17c420f83ad093e104a2acc7270b821da2260c6652186176c0e381c9072e178c1c787250ece1a2c34986dd0dbe1b443a2832d00fa062c0868b250e6e15642c884c08ab3178c2f484f9038e156459b85a9166915660e381cb0d3a38246f08d390ab204645394737838e2c8a260c7730bb60e3c86187250ece0e5c1ce868b0392071c196807d0316043416f85e30d2617a427c86df0d8e1da433281cd037a072c39b889b1092288c539848f0a7613044314737838e072c32e873710da29a244dc1c7039629bc58a81170d3e34e2436c3430ee607340e381bd0a76218c44d88a322b621cc648849b022e2862424c5db071e430c3928767072e0e7434581c9038e0cb403e818b021a0b7c2f186930bd213e43a286dd0d8e1da42fb85f30cca10f4424912f0ce121263b981cd038e06f432f82390c7a212429d88631136228c3ff887310da123c50c486385fa14ec6e78b81162d21263b981cd038e06f40e589f514e229b429683f710911cde0e38b208ccb430c0e381c90cca2b6a371c2fd0df919960e381c9039a2824332849b091e2b7488a8ad68ccb071c0e4890310c62b842c1877114aa073450485db037a0e3c371864b0c421cdc32e8add155616a456c8ad10cca1d9c39285fc95a3071c0e489030c4218146f747378dc6192c0e381c91206218c57085830ee229540e68a09037a2b5c2d5873715562b72431c71f10c51cde0e481c70c42240c2ed838f0cb217f439287670dbe2b4a371ca55038e07242ed81bd071e1da4387871f15c21dc42c186e315ae16ac2e888730f2a22ec39d873706820cf434c8acd15a2071c0e485ed07421a2456f8adc8dc7071c0e485db071e1da438f8ae10b061dc4392862314aa240c0de8b63111a21cc2d486e315b12d8e0e381c90bb60e3c3b4871f15c2160c3b887250e1e29540de910b15b216a443988bb0e761cdc1a0833d0d322b345688adf222a2b7256fc1c9039a071c50485e9073a1c3456f8b6318362b2a885c623038e072448186e38bfa176c1c786650dc61daa431c3970bc6442c3a247cd8232136e0ad84db10c61f325b1c61b16c544562f683a10cba1a22885c5db071e1da43b391018d16428a39bc5830e6d212624a8091104a212420d50f5a30a19f2870d237027d436e03a8414a1a318e43364c098e621cbc3488c08a187071c0e4818ca153181487b50a38c0a2a92706c6930a2e134a5eac47117a9382e151867c9c0f18d42fe4aab8546126c5554e038a764762700c7490d9d37f63128075085a1052242c485080537ee2808d6c9bef113c139860c964b071c59240ef85fa14ec0774df3804603726f5c7ff0e7529560e481c703962954297853b15b237ac56f4def8dba17f244ec5bb113937ae2f4839d1bcf1b5c3854de38eaa1bac60c9162992710a44228415192629741d647838a0247f21dbc449075e0ec41ed84190f060eda6efcc99074d377603491268f3317d43cc4dd784e619526e9c59d06ae04dc0ba4dcf8a661a7437d4dcd80ba0422612c6331849371605185a29b830c2c35c870c9b730abc0854db189da13cc1d34dab8c5a0a0411e4da187ae127c1ec4d9d869a0b6a6cdc355054a09820cbc1970459365620a849d082d359e311868d0e7e1cc25e6c25d01ca10e43228bcd0c8d29461f48a509ab7113c6404d0b8b9e1d9a633c595075e12946334ccb822221f42ba85f709a52eee2148410819309545278b1b03a210e42ec80c901552d1e24e8695168e1a5490a8bbb09a12f563158416979f156c52dc4b922aa1c6240dcb790b7e10523d7c68d0c621cfc398872d009a0ddc3338c52898b008c06f443f86ba0c8440d81b2810f01842a981cb071e178c0e481c7073a176c26284b3010e15ec21f8d270c620cac3d7818904c604341738a5b00ce2f546954a5b838e) (ReplayFast.packedGroup 6 0x164c2e083a6827304e40b4427f8c621cca13dc27f04f54d4628285031fc9377e6ef8482a69f0ad40f54b139b9e2c4a60fc5bf183d47de41f887923ed4d3621e8b78a697148428f853f07a9205634f881485eb0cc417a5349895e1a2217ac2f5103d4d1e3478007263a133a9a2c68f09a14d0e15d8809216e1cda9a0c54b0e0d4cfe34686c30d7a152c185870aa67b055400a812aa677191432083550b3a1d1299cc68f09ce133a99bc5f30be2105426884d30b362c4e29e8b12a66b0f7493553338b2614f42de83a6a6631af41a882daa63b4c741d7532f9aea1b02996c37105d14cae6ca8165082d1fce35f86bd0dde0d3c17f87f2a653153c188870aa64f0cb41b5818aa64b003c00693238342062a990cbfd084a2acc20b531f8b8e1cca98ec3b117fa134298dc98713160ed44c753198312170c0c8531780c64b02982c2a526094c5616c81eca62711ac8c248a9858222a45ce53118fde203c94cd29903ed4c3e3049002a61b018c7635275906a21846c45201802a4802864c06b21911f362c587cca2d707448b54c07802a301a2b9c62f0ae5319e63383b08cff008c93a448d891a19fa40dc62510351dee00f877aa4e301fc938518580fe4612129c07d04a5108e3158422a61703dc00f805aa61309b479a5307862a064a982c19326070dd414553018342062297fc30905b94bf62a98192a5f709b40348c02a5e7053497982baa5f315bc20b52f784da43ba87bc1cf21ed09ee13d82e2a56b074495a52f58e7e1caa94bc78b19f64a5c0fb52f38582054c0a052f1839e462a41cc1d110711b7e040824f04761914321842b0dbd48960119224a3431cfc8d04c398e7e190a16ac2d518714bbe418883521c64afe899929ca53f1a3495f52718c5e49c28c2c62f23092a063c78bcb10c22a02168c501253d056e168815aa5db08048de52eb84de291a973c1c125cd4ba60fc81f4a5cf070c09452e58ab6443a523d2e505820af4404880b215e42d452381f2a5cb07b40f781f9047e05ac0f952e38a7a1bba970c1bf0386052238bc76f0ee21c5a96fc55b0892445296ec3db22794b6e0868fa4a5b318ac8544b318c662cc239ec7ff0e7920e6345916a8e6b1a2c8718839057a1cd438c4c3f9b8630fc7f552d78e7e1902916c5052459094e3138253064608ea88dc2b30211314e88d84b6978717cc39f8d670e5a2f0c1c68c52a48f491c11d52d581ca1b74969c2c103f22dba968c3790ed50136346804ca59f017402c92cd85660852965c859096d4b262828b9ea58f003c90452c5801e188c3ce52c3847e1912960c78b21f14a2639f92891acd4afe39f86c2a57b019475852bb84de3d0295cc505253f4a7c25b522d8ab6380491684baa56f05540a652b58c4e43da959c24f03d53a960328ea4a56347540954c3f8c4e30fa939c60924e54abe036831f19f54ab6329871aa4270c7c90952ab80da101261fc00b049e30fa940c31f00d24a02954c55b1ab701ac6ad52a7978e07ba952c0ed0df54a8e3f781f4a543171c3b44b1d8c522c727ddc1111f7545fe034917ea40f481c374529f90b221848578811253b07d428482baa5370c7c72e4b438b3e2d0a5fcc50517f20afa94cc2bf252f098c18a8178835306a45a14c85a37e1414642529584de08a488681f2a52704347bf5291821a3e3a947c10d1f114a360868d2ea5170dcc17352898e564a1e1b6876a972f1b0c35e830b172d1cd639a82c10d853eee0868fba903b182440e5285859e3f8a941c3770cd63052940d137227d49fe13b80c4a177098c85d4d45949e351458d5279859e0aea3c9c6fd0f260f8221dc433087549de1c9816888eb11d423183a6a4eb146423a83d894ab295402d52738a3211cc1ec52718af210528bfc78d22fd496622791daa49f03dc05347dd84e6493a0bfc007162e0a0423b817f0fb9495e0868f80a48f351411c52378a0a2d7c25b922da20e225a912c46b162a3162910c7ef101e3362909c26f21dd2cc6003800b08e22cc2905c10d1f05481e37783731829481628883d6a4030f740aa8207008147fe10381f2a3fb135c25c51fb860a1c32864c44b219147e61fd84baa3eb04347cb51f3821a3eb28f8c1111fd147be18f822ca3d704440868fb2a3cb04440868f8495e304347c346e395e21b8a5e4cbc92279478e4239262907720ec15e51e1862a2c5a443c8870e6d47660fc815307b60172458c8b10e75447689e911d190d47563dd8806a39f015c623805ca37f1fbc40791bea3970b2c76051bf80163362458c8b110cf219c2af51bb80c61e328dccd0b21ce031a8d9c5450a921dea8cbc6f70a1622528c9c50b177946162bc8416a2ff1fec6ee517384c61782598cb31082d195e13187470cad45c68a49240a2db45340a880bf03ed459607b8056a2c7054c0a6515b8a0645c489e515983f2015a598cb1705022cc28aac2cf0255453e07b80070ef6286650c805aa29b140c1df514384de493a8a0c503223f447c643485d90ba321a89ec503077944e62e985dd0a3944d617191ab0bd2147221dc43b074d44be10081ff1c6502a615882b7015136f60528dbd015544a616e834f027d449e185870ca2470c24890c54322f144562819120a1f70d1416e4bf9a1f612da5d3cba716bd2ede1b382e29627105c6ca8bb6953f2fe45898147153d442e1ba81baa18f072c0e4813ca14f))))) (q (q (q (ReplayFast.packedGroup 6 0x9a611f81cd038e07240e582690896377413687fb219e1be450589fb0e52435c2a9917f031604540868d288e5308fc20c8d7b19aa02548bf46f99bba1fec867826d0896071c0e481cb10ca02d456786f9080610640488b848df3154c8bf8115011634a466a810d275109a611f82692742131c0e581c710ca08fc20c8d7b012233546ee826d0fea42dc8578840898f071c0e48aef01662b5a134c1cd04da28d206cc3830bb617b423e838f0e42353426181cd038e07240e58d791ae633e4225872901b2287c50188851ae6112c0e481cd1422071c134827519a2131c5198095075a0f6c93544c79b0a18840e481cd1422327c2f485db073a071c0de838f0c7e18f452686730ce20d0c2c886050ece1c2c6cc870f115a1cec37c882081b31ca4225864b0bb6071c0e4838f039621940598ad701b233443108091165218fc31e8b330ce619c42638b2e81b3112c0e681c90396029c20c80d915420f6c01a883f195e42bc974805e8e53112c0e681c70392072c54d8b0d0e5222160538419028e306a394c1cd146a0724577864b0bb60e3c668862101222f6431f863d17ca19cc3388be1098f0d0c2c8860517661d9c442870f1bd5130e1c193b5047e176c0e681c90bda0e841c7847b050a344412e84c31af2363467c8cd1277209dc5778a350122131a261d3b504ba176c2f6838308f634446a683a1071e0a1411f81cd0392130c3948a311b5e343c671844b04da2d82518c72907420e3c14281cd03924ee45188cc704de2d865778091146928c61d0838f050a07340e481cb04ee08a45778a9b146a1fd404890b7215e3354420c1f316c20f6c1dd44c389863722394d3a319fa37dc6d744c787420e3c14285db0bda11ec9d28d788987340413b939f22fd0e0e1c185db073a07340e385ed071e131c057872109863634240826d05ce2ed451880b51615130e1c784c7015e1c849da85db072e181c394862124b61a4c34a8767065a19bc861863d09860ec2394d3b5039e37cc5b993b51be6322c30384c70e52001400580710bb617a428f83d7276a0e5c1d0839d039a07240e58beb249a07b416f813f09aa21049da823f178217fc6c98ce726ae330a5e0d2b91be921066f085ff1bb51ca630393b51be6322c2f485db073a0e5c1d09159000e043428f82df10820f5a263c383276a131c5e087289be7176c1cb85e3071e0cb42bd90c29783181c0e7823f116e01dc0388cf9198e188493d85fd0d2a346a394c383098e4ed411f872900e201dc6638cf924f6346c6458d130bfe3422394c383098e181c9da823f0bb6071c0e485e3098a353467c8d011be6001c0c5857b0e522f026f9c4c51a0a181c1ce8397074244b46778df307ae21dc18f8d1b19160b7c4204df389f62ab46468d1b1916344a262c1cd038e11dc26244c7839a071c1d0838f050a343c03b8df2870708fc263915100ee01841c1515187420e3c3258285039a071c0e491510316021c6f98383870633e28acc5db038e07242f1818b0af61ca4978515187420e3c3258285039a071c003810d22a122de0e381c9072e0e3c45b515181ba353467c8cef04de08a43fa90af0ff607340e58d1d26b645646534841a49a07b2263c5db0bda192c0578481108218241ce83970bc60e3c17391510ed20cb426386f32186145c2bd5151908218243488bc1a5e24ed2420c5ed0c960e843448840898f176c0e381c9072e178c1c7832d218615ec08884c722a20622420c38f0bb6192c3b582770bda02bc24083a1050a0e741778bb5073a0e3c17781cd038e21045e053bd8bd217b41f953bb839a072400580a6a77311242278cfc8dc31b8411453b7839a071c21e844f01be329a9dad3b507420e5c13080711af54ed61d08397087209829d9c5db038e07242f1818b03120cac2bd53b18a062a129d7ccab0c0232ea666cccd0c02337a9d6c26d03e54eae6a890c28e53176c0e381c90bc615ec3948188a75317a42ed81c70bda22fa9d3c0dd01c6008c23d53a5a74a36bc67e8df71ae54e960e381cb2746363467c844f04ee306c54d814716194e8e9d18d0f0c1b09bc224860ca747112c9d0c26d0c194e7e00091aea73b13bc27a83a682c305840a051998b4a05d2893c30f23312b766398add224e07b2937c01f24dd4e6e2a48166a733441c64353978b3613e29cac5df07e535d62a38d7497c707b45f181eea727151c26753918a86152426741398a9204e29c7c53d0b3a0e9a8a5c76922961d9a9c6c309026a05a29c5c71f0ecd4e2638f8ae0986704dc61944c98a6e00dc30f84c901e54e1e1fb858110d320942afc8690abd0f861da83e0a70b1b1c1764459876a11629c1c07500214dfe9be937f00214e0612488a4a6ff23ac11088eca6fb23cc008537b86a609829bcc36705cd05ee157826082ef05ec0bb4925924a00426a9c09d189d34c66a982cb1a614dde15482389bb304345a54da79b4e140c6ec5375864e08f29b9d1bb25454dc627b8140a6df10bc1d6536d9b2217fc6c1536b8a0a12da9b4d147190d4d9e643916722794d961ed8218a2430c0c8905363860645e29b0c36103654d7e03280190f014d7610383dd0c292ede17f8bb6a6b709bc0f94bc78c421a145e352b189ae0b3c9589278a6b3078415e512b912242bc85b8501225648fa9abc01322fd4b4e0f792d303d505fe03c817f00214d5628091bca6a7) (q (ReplayFast.packedGroup 6 0x72c05f80b713e9344e310916e941b0b3c1658de121ee353a04ac1cd039202540468a0c9a23176c0e381c90bc6430c901818899ff18943234cc389720eec26a920e948b04445224c61a2ee48fa5e4c2d909ee05125c2c1cd0392302a5a2c1eb256603623d4c10f1689026e3d4809a96cb071c0e4807f1792062a5b1c55319252bfe0478aee948b071c0e48a44950f071c0e48a86956b03646054a8780ee0622014c079005129162ba807f031528ee55a81471855289601483a1071e181c14585e08dbf07340e586df00be29149d78a450dbe2bb41ce838f05ce07340e58a3b144a00d453d4a45a5661b7e1ce81cd0742072c5b2821a805307340e58029003e291436f8a8707860162543c1cd038e00a400f80dd050217b41d086890c620e746c78ba1042a093c21386449453109c5b146df945207340e38029003e037414085ed07421a24318839d1b1e2e8410a8c610dbe292a514c029039a072c5f548ad8c124ad2014c1cd038e330c014802301be22b4576839d0742086c1ce81cd038e0e3c0e582e714f62bfc5128147006a2d9c1e08a3a915b0e841ce821b256500a66618029115a0f749de81c70bd2176c1ce81c90742086c67f92b31aaa2e141ee8a290a06345490c86031be128a60e681cb145200d45434cff873a0e8410d92b315d922b69de839d071e33fc17388ac99ff17a42ed81c703922e163fb851c805333fc661839d071e0b9c1d08087170a1fbc10d80290f19330e0e381c90fee330a5d0c5db039a071c2f680df17420372661ccc319ff0cac8614cc38c62154c04385790bc232dc9d98281000e32fc9db90d3237d00fe1c1803e8fcf1f9c0fa4b4d83a22d3264fccd5003234a2606c43d0775208e41181f68f171e2c0f94ba1850211ea442c1c703922212576c1ff19fd292639f86be945f154c5424a13942628bc04c8a48946707340e381c9098e28cc6068ba1011e2bb2606c0b3016e2ca25ecc0870aa62f625f2c6890c892f8600c8a8497b3435c202843d098d2f262ba857914592f0603b88b6970b2e2c6d44b61838e072403e818a96332c646544b53872e0e3c86184d10d2a0cb25a2c1c9039613a409f4b33a45649e2597c42707592c660098cc8961b33bc1658cf095ef457c0604acf950a2ae63c68553101e20dc8614aa78892303a526d22b057928d603e8a2d838e07241cb838f1be60cb403f81889457005400c8ca4941700643c744c7839a071c2638a2d1416026450b80bf1455282e0e681c70392282c05f8a08945b071c0e48093016a024456644c7945a02442634a2d839a07245168099142128c634892f093f71a4c3488df2915b071c0e58aa7181a051c58c488580ee062a432c5030a16379237cccb702aa34aa334cca721e633ba331c5051919130e55a8aaf0d922ae21c1c7a10f0103661ce838f05ce130c43293b5070603643318005047e0e740e683a1039619a40f681f9043601641ed80770df121969da8841839e2dcc6f987f58d26428a37cc1f50fde451437c86150776112c68b46f99ae6089c67e4669847e0b040f481cb000a073402b806121ba00a4657822700ee329a014c1cd039619a4512802914f519a60e681cb005e00ac4fe466381b20184005800507064ed433481e9218e198c69546699b86367c2f481cd0bda072c02b8cb707e60f7451d46639b3e071c0e481cb03da07e43318b9d09f6209c0908a9e8cc70e740e683a1039607e410d8d5723790e961d28d9f277236ba1d2c44b08aa3722134c1471795089e37c8ddc844b12f41d840d9870608941138d7301b209a4261823f073a071c0e4839707420e3c0e582e7116e44d46d18df316a636dc43b8505062a2abc57990c30312154c0868a85022a34a2112c38301b2089c13484c3038e072411280070cc606241d281c70392062418a8553276a08fc0e68b8f045610643fd90cf080a188421e80e30cd2190432d88b722b119a61cb838f0e460cb2331c007038e07240c5422581b2089c0e681c70392037406f8263087a08940c58553038e07240c48315161e0e9645b83150aa629fc6bf422581b207340e380dd0986037c331843d0cd2098c1c1822704d24ed42ed839d072e178c08882252186154c2bd8c61021a0b7c0f681f9074a07ca112c383073a0e5c06c81cd038e037426180df0cc619a4088843d04c6089c13493b5047e0c546f9810d18c20b7c0f681f903e61fbc3f59145216a0efc11285031afd09a60e681c70392021c03693ab031635cc3fb80071afe037406f850304c62bda113c0d909860e0c0e681c70392367c113826301c6037421e8007003e09a4043818a84d332dc00381c9039609a4695813f09aa45042748dbe84d342ac41a914d009236fc6e886211689089e6bc90b3047e08a411f808721860c5411340d984d2340406c826d1a9a08fc11482691a02036437cc7f5215e4702134c0d90706176c2f6847d071e1c846a684c3276a073c11f81c7039209a467e86f9083235ec6638621075a0f6c420822b062a0624086811119de341400c8bc890831fd43fd90b71082004439b913d1a2e2d146824841821a1e3400c8cee9043485c2ff8d128df34ed41c18d4d071e1c842ed85ed08fa036413486f90aa6100c394c83f108642bc871929c8df3353411f90c3062a08ac3fa87fb215e4ba40e681c70392072c0c58007021a015c6778d1d194d) (ReplayFast.packedGroup 6 0x17c0e681c70392131c54980771a4e1fdc3c788470cd2008c06f843d150a10146df466980be2a146d144c7815a353426386691a9a017c34d8d4d039607248c482c11447017c86e48bf80be1a6e5428d2e8cd3017c2bb8a952185131e6a680ad00be17a42ed81c70392131c6cf8cfd1ae62f4c54288471b46101492e87f7074a148c0068b72898f044c6a681cd03962fac26386688cd7145c92e44c7839607345f58d4d098e43cc65744c7839607345f58d4d01b219ac18a8b85098d19ae02f878f108e044c0e681c70d3604442bb88bf0cd6101468e80b7144522fe37c88be8d37017c3c091a7070205540a5866b150a36fa335c78f108e361420244c780be35343c7884701b20e841c790c30aee131c6df866b19b5131e02f8a848703017c5428cb8815b017c2ed81cd039217b41c0869b1b3e36ec23e8cfd00d61e3c423840308322a1c06c8d73015a335454484c6952b0c5467d469b835e1a6c0888b61010e2a1e03e8d11062a1b4e02f8cfa8d370e5c1c78a87035e1ea434d8d2b1a7e33bc6928d4d01b22e1466486d31513098c02f8a63863e3472369c05f17b22f4c423469b9a9a03640e581cd17d606bc08887a90da6340437c88bf0d362e1466b469b839607345f58cb70f521be402f80eb140a1e0428b8b770f421a6c01e48bf8bd2176c0e681c7039217b40e588bf14c6281c54b808f19ad1b4e1cb838f0da62a1e19690c28da7017c6a6878f108e036487986d294e707340e481cb14c2281454a8ac1011e331a369c1cb039a2fac0e483a1071e329c65790d7083202b4652866b85062f621c0c1af02221ea40e681c7039601dc4428087070219ac5f580230df2037c21e84052232017c3c2466b950e0c54442808700be367c6948155159a32cc5a58d72870306bc0888885010e06c602f90ec835f17a42ed839d039a071c0e483970bc60e841c781cb0af6430c18a8b210a3a2c2c5398a63140e06bc057802300ee37cc06f80dd098a0f0411787691576302c54b8ac909320ebc04783650b760e0426a8cd719da33742c88bce835f2c2c0e581cd0bb617a4590851d0bc615ec569839d039206bc59380611a9a102408a91531a8236745868aa2835f07340e58a07038e29cc5f586c70bb60e742f683a1036206bc05a80b315862a741e084811576192c330866b158a2b248ae88c10f2a1494609861915122b1c10e86d3155d2c9e02f8a851a092c2e0e581cd0bb617a4590851d17d6178c2bd90c3062a0e5c1c7832d00fa0454585815521fa32e2591c155022e04646c94b218bb6178c2bd839d071e2c661738c26961743f46974ad38bd2176c1ce838f0a3e0bac6134aa988962a82549c06f0052363a51dc695099528d65768cbb040232aa309c1c70396184a3edc39d071e0bbc1d08285146a1f6c2f4839d0e160e3c2ed876b147630bc5dc8c2b16ce193c30d8dec947717a41ce870b071e176c3b581c714762c2c5938b230c9e1b246ff4a3b8bd20e7438581cb028e28ec2618a7b0c3637d23edc1c703961f6c6144a358bda0e843444a2d80be31e2515c4270c4a19024fec55b080507a6304851e80bf017c0e481cd107a10e454941158f5204349d940958bb607340e385ed274d022e695844f1a69017e08a8ad3012a04544fe805f0115025608a801913fa073c00081cd03961ea404a8d3317d617fc64f8d3909ce485c1d78419084e0f6c5a28d2b03f2303c30a84491a7a440469a411593fa073c00081cd0396337c2ff8ce7145602546648beb193e07a408a910109ce485c67183af0832109c1ed8aa719ad04564fe8cdf0bfe339c51581cb039a02545f58c9f199217a42ed839d072e0e841c78cdd0a3a140c08a4a2b8392072c5e449fd999a07240e580190036347c6aa85ff1ac613dc3da409594562c62045c019002632a40e581cd17d634a42f485db073a0e3c697851d0a060b9c6d7405f8bd2176c1ce81cd038e07241c781cb0f52017c175851f0115017e3d485e90bb607340e381c90396366402f86090a3a022e6d78147104e022c4fe405f839607248c4810d027e2c8426a82c10f52004c0e785e90bb607340e38ceb16e628b451a8b610312154c18a8d9317d6147404a8daf00be051c1d48aa89b5f07340e48af3011628fa675c1cb0392043409f84d523120b043d4839d039a071c1cb83a1071e33ac002818b0312154c18a85590dda44d45f58d93a21232e2675c10d0f5244b45188a34955f073c302916b0bfa18ac4204115873a0e3c17381c9039604520f4c3b30bd2176c1ce81c9071e072c1778ceb0a46142c08acaf3022a2aba02fc1cb039a017c6c981e9218d36a61678a9e95a707340e381c91b322b4a0f4c1e925a536661ce838f05cd2136086884c9b2707340e5800700b12b4e569808b1435363e06c8d4095ab28044f9809114b302644fc49f3839a07240e58a0114b2024c4f94a93839a072405680a700e6036252fc1c7039201f43fb93b2943b0b0486e4a17943a285a500c1c90396297c0e681cb1526023c5004a1d839a071c0e48d8f15aa023c50e4d8f839a071c0e4809901262822644c07b19112c1e11780dc959b07340e3878f1a3a211c1318405087a038a50bc1cd038e07245838acd0122285a6c2c0bf1a3935ee0e481cb14b202445494d158c5634526abc5532229353e5228da29a3b1e3485c4d1580fe104a4fac1cd038e))) (q (ReplayFast.packedGroup 6 0xe5e2ed85ed07420e3c06c847d050628ca177ca1705de051c0e681c914250e06043805f0f1a1fec0e381c9076602542a9818d062a44fc66842ef839a072c5008a5913e50bae1d9824d846a025211bd271275508d6043805f157102b6043805f0f1a203c0e381c9015a20dc0c641ed80ee07340e3800701be10f4043805f1a0d02b60568553039a071c0f6843d01c6098c043805f180507b606c8087039a072c0d88a1703da2b5210eca01012635ea0f6c05f012a021c13440ad80ee07340e381c907420e3c64480ad0312001c14280dc815b49c46a84087838e07241cb838f00c2021c0c6818b03da4eec0568b7f1a4e2e6419640ad838e07240308087031607b49dd80ad000e240c5d0840883db0184043821d174a07b210ec21d1a9a10a45bf421d815a071c0e48061010e063418a81cd043a02942048b010d3618cc11b421d838e072404380ad031a0c5411a821d08521a6c5808237857e140c030881124e9087621c840883db02b40e381c900c2021c0c5800717420bba056c1c703920184043818b000e06340e680ad01be0374262846b05d60bbc3878d99045e08dc0e581cd17d6043408885e90bb60e741cb85ed0bc60e84344821b0c864acc3a282db03da0f3495a851e8163072c0e68beb021a0e741cb83a1043607ac16d81ed07820eb2056c3810766025405681cb039a2fac0e381c900c2021c0c5810d073a0e5c1d0840701b2102412682db043a28d453c8a6513ee02c45864407810e01845d24381810e072403081cd014a2e9420442eb85de0cac0308dd500d6019c17542ef839a072455a8d2685d707340e381c9065633b468d8b07181502b60e581cd17d6071c0e4855300c2062c08690c3015a0bac0aa82ef0df2156c0368d3f06563492177c1cd039220f458a8a3c85d7072c0e68beb03920bac65b883d162a32940318ca685d7154c861855b00da33141958cae815b04449468155197102560568095010e071c1ce838f05d6051c1738b1e85d7021c1ce838f03960b9c5584145839a072441e8b15198d045621383b0812b017c3c780ad012a21841778d29028a367c42384fb070204541758da309ae101a175cd29073a071c1cb838f0396044426793390d2636cc16f82eb1b510456056809505de34a402f87890f7e045427d9155097236cc6d1811126710e06056809505de34a402f87890f7e045426a9155097236cc2738da285df07240e587a9021a43846d14145815a02540e481cb1a9e12e426a87b5015a025402f8d2921ba02b404a8d4f0a0a36dc26b8db30d16135416082cb0d86350c8e381ee822b02b404a805f0392072c08a8d4f0f1e437443082c10972135408f81451a510456056809507020bbc02f8d9f022a1e3c3c68d2910c2211c4079279080f36cc8c183b1242e135425c8da285df07340e482ef107a2ad2177c0ad012a017c66a82ef1a9e1e3c43084270f710bbe0568147012a017c1774381815a051c04a805f00e201f403f8cd505df03646cf8a170f1e10646af41b180be437c0d84095812a01fc03e80d909f6001403b8071039607345f5839d03920e841c78283043607ac51a861305de18241ec843d0fb601fc03e80d900e2017c0e681c70392051c50a8acb07022bea04ac1cb039a2fac27d8407028e1b7c45f8095022a0e741c782e7072e0e8410d81ed25660b6a04ac1cb039a2fac2ed81c7039217b41d0838f01b20a1404a84810d66062c0c48559073a0e8410d838f050a07340e48c0b03d6131a45fc1cb039a2fac02f839d038e07241d0838f178a22fc06c8283043607ac6058a35142a2bf45658afb0f1e023c4238cc7016e06c245fc607039607345f585db073a071c1cb85e3071e074408a862d05ce2c7c45f81110af607b43ce82de917f297c54346df940e07340a381cb17d613ec36f839d039a071c1d0838f04360b9c50d8b1f0c2615e40198caf197e484c66244c78bda0e84344839d043607340e381c9072e28d41308a1515fa2c145658b03117e2bea203c4c70dbe101c06c83a1071e0a0c0e581cd17d60e740e483a10436302c0f58a350fb7295c4fb8a7514ee461c0478a0e8d67072c0e68beb073a0e8400383d9114e086c30487da880f071c0e489ff174a06240078007021a2de427d8a45081a101c1e183d7039607345f584fb073a178c1c785fd07620b9c0c786b303d90f0e1e183ac940f11a45bc49ff8dbe2e940c28b64917f023c3278ce28dbf07340e58beb09f60e741d0838f05ce086c30992b3146919a620383ac83db0e741d0821b0c2607b451a44c7839607345f584fb073a071c1d08b150046037426380291b32344410d822f0c2607ac51a44c7839a071c01183a1098a03741c7828487031e3c04788470363101466b40ad898e06c405681c9039a20f458a8b7f03962fac522805f150a2d941c08d7f1a0a336c94680eb02aa281c2bc81851bd20c7c4ff41b1815a29140e481cd00be072c2638beb0cd20e040d88155117e28748c4469b948a07240e6883d1a0a018c66d4669962a07240e6883d010e2d840868a3d21860c540e58beb148a0e741c782e715ea2c8c55844c7815a29141ce839707420e3c89a8669010e2c62056c4c700fa04540e380ad03921fdc19590c3010e22fc31881d100be0e740e6839703961e0433487a117d6289436f83810f3a0f6c16f8c0703f207b457644c7815a) (q (ReplayFast.packedGroup 6 0xa45db43a580522f8a1d1c02926410e860148dde873b00a421d4399805211d21cbc0290ae5097e014825e871f00a46d843818052316a12dc02904b50bbe0148cd285d700a45fe42e38052319a144c029168d09c60148c5c84d300a45f9424d80523162122c029188101160148044848300a42b1423780522c4211ac02915d108760148ab283db00a452e4165805205920f4c029074d073601482e283970f9420f83ac839300a4011807b07a64ccc20b41bd8052119c23483a70b3a06f20e3c427000a00240038b79078a0eb20dec6410c8e06c61588c34835f11ac5bc41598ab612120abc1f722ea12da0a2d241073207da06cc07b17a902c60508db8815b095c9a7409580f6206a045c077036e499a043c107189e4dda02fc22f031900a60e481cd1a42021c02f81c9039600a4005808b027e13543c78861012a321c04a80b100be00a403b808701161ea43c7884700fa02b420c8d051afe112c2054095810e017c045878d101e072c0e491890582071c04a8553031a0c5415e40c583d20f52058c05f0052021c03f808b0f521e3c430800b0396072409f80ad0752135400285db0bda36fc64384b71b3e13ec37883d2811700a403b807d00fe0364058808700be07340e5808b018a35e468081451b3e2fac65b86f901d627e43c082430f42352401d81f916890516014807f00ee022c0628d0100fa35e42f6800d0162021c02f85db03920e841c783b30f0a11f43d6814513f6428c1448dc9074a09cc3ee8aff0745051602f802900ee021c3c7883500fe176c2f683b308fa022c062807d01b200142f481cd03963744291850b0e6e29cc1ed80590df10316062802900fa01dc67c805f010e1e3c42380ad00fe00340058005083217a42ed84030802154c21e844f089636346b9862124a6181c45383a90bfa27ec5a9851e818b017c0148077010e1e3c423878d0ff602b403f807d01b200140588419039a071c0e481cb21ae102c2a9818d062a08ac1168245048609040628cf103de2d1416081f9028a329c5f58059277233f41ed8d0f0c2a08720a2c08700be1e043d087890f7e02c40aa8a2d011e00ea062c5ab039a071c0de81c9039611042258271017e02dc4fa8a0902ae05540ac85851052328c5f58c9a811702b4014807f00ee01f40068419010e017c0e381c91a4a34ac6778bd30f1a211c3fd90d70816154c21e844b011606346948621062a181c11685fd04c602fc2608676805306c412680290a06017c0438a2f218500a6056814500be0934043878f108e106401480c5062a430c68885530aee36fc86b8d7e8053017c043878f108e06c404381c70392430c0c48d110aa604440148dbf1a0a112c1ff4145884e02b2058c08700be071c0e480b119a207b466b81af012a33542a98145031a4eac18a91851a3a11a41398ce2835f06bc66d808700be140c56741ed816202b420c808700be07b403b8cc70f1e0e044238aa919a907b60588cd1010e017c0e681c7039207b404a8cd50aa606340c58315000e34741c0826319d107b60d78cdb016233440568419010e017c0e381c90a061e3c59e8847198e435c2a981ed031506be0588cd1148a335c08880ad0832021c02f88b717820014663878f108e435c5508553087a112c2278b5319aa338c1d492528163021c02f81c7039201f40d78111016106be043805f19b609a40d78cd719b6071c0e485530ab606341958cec835f021c02f81c7039208dc3198cdb00fa021c02f8503150102c654a8188815b02b403e81cd038e07240d78d99046a02542a9818d110a0bac00380df01ba08bc0584235835e00a411a808700be176c2f183b305d64a5c2bd42eb80fa22144818007174106be11a808700be06bc6828269038e07242a9818d12060cac680855b1a3506be11a81af049a017c043878f106a112c04441af810e017c0d7832b24e2430c6df855304d34ec404a41af810e017c0e381c9035e08de04a8553152a06320d7c08700be1e3c43081af0aa6240c6df83b10a0643320d7c3b30bb617b40d78c250c6610f4241805f010e2f2c0e481cb10ca140c3028237058228348c48d2e846f021c51141af9b7e140c0d74235838e04440e4807d031206c618a80c5810e1b4a056c0ad05d6031466381b11042342210ec8411a2d06c667e808700be17a42ed8d050a3a140c3c78847036208dc2a98b26836333e40e480d91a0208d417790d70126024457540c585d602b402f821d19aa03140d88cdb0a060e5c59e8cd6836333546688c9d010e017c2ed81cd038e07242f681cb148a1ea423e8cd71992112c0d8878d0f1e154c3fd8847031a102c18a8d1d045602cc5018a1104d2056419f84910a510316175821d19aa334464e80ad010e017c2ed81cd038e06f40e485ed03960e7452287a901b211f466b8cc908962ca458481b1143e2b5c3c2829b067e16043d6819d018a29bc3ec827102ae0e1a1cec2eb043a335405685e90bb6071c2f68cdb0a3a140c1cb847d19ae112c596439785d63354281808700be28bc11b421d85d602b42f485db039a071c0e4839700fe291493882370a3a154c04a821d047e2de421e839d07722cac56c809114410e761d683db039a072c13483b9073a28121dcc5031afe49ec6f4439d8392072c5308091157d09a6043805f028e1e3c41a83b8843b0254043805f142e0bbc05a82690439) (ReplayFast.packedGroup 6 0x3c004800d0bf207442fa83d923a60ee450881e8945f073c4c18a2f059624fc1008e42945f38e47278e5b1caa394c280912b0bc528b62b88730944b251c4a183b51295288e019803911a928862e3872a943f073c0e8929b1c99287649f803913311cf6297873d09520e6c21c810a943716f40c5473d8e7a0eb24f1c5c90a35244e3008e72904b26840a389228f9b047c08b89128e7b14bc382819d0bf6003c004800d0bf207442fa8393071612b40f483f307b20ec42de85c90b8e1ad44f1452f8e061c1434c819d00120c3c18583050622015c02e84ad03d2169c3e686b513062cd41d484e70a42286c478899b135226844ce81c30b1a12243b8833d0a5e1cf44124a1b8bf6003c00685f903a20e4c1c585bf0b9a172c4f14a1781a22d42508c5c90b8e278e3958a8a8f9b1c14188830f0e060c2c18287cd0761204e4ad809d12151f360078141033a002402e8057095a07a448b80270d32073c0e882f307260e6c40982610b460fa44f18521133e28443e6890a9423073c47788eb11f622c40ea8f8d0a0a3e12409c00900ae1a6417980830142027c409433f866a0cfc19d8ba29027009c4f1899f1216162c3e688ef11d622c40ea881293c7252447487cd120922fe0e788be8b7716d42dd89e28df71a9417b86fa941f073c09a82da940b283c2e685bf1402284450b8a0504da09bc7a984731ee9285e50882ed0bf6003c50785c50b7e134c2e68a01140a268413685031ed128465088a0f08f20bb42fd800f0b8a16fc26985cd140228144d0826f1427140c8454a11941e11e42ea819d073217342df8a0120ba09bc5024a0f8f6606dc004800d0f66039c1768263015e169c500806d001e248c5ee835d062a0c7c0d987e111861d3c4d58a0d8b82064a504c00f001a064a502ca0100da003c006930717b925ee0c985ed801e00340e883690bd91ece007800d0bf207442fa87b30b7a17242e3897b141a0a1a4bdc7b30b8e28042fc85f50cee28147ba826f12f52816500826d12f70bb44b647b3940a28042fd800f001217e42fa83d91ea609b43d98975089e417433b875b0b82418c269897b0ab641423d9ca01140a17d400483d91ea609b40e78fe50baa01b4007800d0bf207441438b5105da1ecc4d08ef1141217042e1866d12460aac0a3828311e20da498081689413280403685fb001e17e426989a320a2156c5ee9063062a1d6c3994a05940a28240e88287001e00342fc85f50b7a17242e38a0d8cda0aac141836903252826504844b05da2672504c1cf1e7228247b4891709ce180c7bc4a0985da140c4d04a05940217ec00785f90bea2814136826f1eea19dc3ad85c70b823df4269831f1ed2281e2ad8a7e940b17ec00785f90bea25d422584491eea19dc3ad85c70b823df4269897b0ab63da24f7c5fb001e27ba270c5fb001e13842674a0385962dba34dc1d11cd6073c7eb8f9d05960bb40aa89830d3623c2500c1d1039e3f5c300903693ff26841da899893f70a9c14149f58e3a19024f7c5450a7e133a4f3c5fb0bf217d4868872a93b7067400485f507ae494c2e289cb88c207a24c9c4390761246e3008f6e922f17ec00784cf0b7a134245dc5fb001e00242fa851307b216fc26947ff8a2607a23d9c243003644dc93e4495892a1634078873b0ffe1eca458c123023e2392442c9ef13b61a944c9483d8bf6073c170830926611f6e0e782168faf253c4a8861912851ea61568c488afb003c004800d03a206dc0c580e7031215c41b4841b86960cb20cec5f9107a16742cd89f5033a191a1a0c4f3107906762fc800d107a373c2cf859d0b36164c1a085df0ba615f42fd800f068e221432087db0e1e1cac04180a70316245c3d4819d1222246c48783f70b560cf4458419d922e20f42ce859b068215f419d819d0fae1f6442588bb10de272c4e983f70912106a48bc83d0b3e16742c983410afa279c48b833d171927d6006883d0b3e164c4fa49f98b3a0ec24fbd11319211ee632e8c148de308047cb4341907a1bc42fc859b0b3a167c2c989090f72191c1a3834093eb003c0c849b7839e074415689b693e7073c0e889b7868e098245fc30d042922de16582cd1f7d229e1668fc886830d04442c00f001a0744993486589120fdc22b484183a20a9414243418de226244c983430afa1c3c192834110de256445d87db0fb2020c0ce483d886a0ec2378c4350de120de007800d03a20d149934829801e00340c44821870e1f6464847dd811e02444af46f18de20ec23edc5f9039e074432082b104c11ee6007800d03211ed60ff89408f53033c32e84808df316ac24493868de3177c2e981cf071e110417046df98860b6a104c1cf042e24e4475896912c617ec00789590d820504352811f0ae63e2c1048fbe8da70bec30d86fc8d670a8c079469b8612463230ac10f09d200a2309c5bf03d117b60c58349065917a60fb914902a1178e40488592149176e22791f7080916162808809101e42dc8838c608ae715cc72c82cf1c7115ce16682cb1c8d158e74782cd1ca915662e283ad0a53127402244c78d1e139c01444c580d6112c5a040298052133a097c3b1075e106409744c1893e12ac5ca4475936e17f2014c029263909ee014827a888300a49ce443b80524e3a204c0291625101e014932a87ff00a49a343cd80524cda1e0c02926a50ee60149332874f)))) (q (q (ReplayFast.packedGroup 6 0x1ef43df87a10f1200f403083db16d6333c0338d7714f315d45d248758ada29e20a5c1c3037e0ebc1ed887502961f1c41883bc90eb1e8c6be84fb0a16365c3498111099d1e8e0e18875037e1e8c6b8814b234e21643e3883126cd2ee61ed936890eb1e8c2818d708f47070c0df8bb907d232b402188750f452ee65e08d970a0a2ee41d74bc1875e18245e08cad09aa2ee427d83d707a2008c21e8cf71792348c27784f50186362c4e5c47313952f260e181c1037e005409487bd234e05225dcc4d5038606fc5dc4bc1837e00841d783ad09aa166c5e08d970c1229441ea8bbb04e12f062828c5324812ee6629814a976f451c9734043838607141ed80431747081c6c14ba18bfe3642068c4a301a12e6628084b6971b1e8c3e392e0818707140df827721f245a406142f78c3e14dc17b938123612e162a990c896ff29941ba818896cb00045b0c31f2445221e37b850b110d2d4e3e88109168f12a43224b45a0c217fc82d4b3ba28a433c636481387b2474c4094b2d80d62fda595c6090a2e134c26783d91b4216fc2c98c9903d108c607882311569096e0e6825b186207ba546c62715190e9e1a283a6965316fc24e81e8964f17140224b238f8e438c9794b218a8e4b8a58fd0b725b92c6615d91d526792c561c48395050520b641680488747001c00284e922ae17dc20a83a3075d2c4e2e485cd199522ee0c9818b0692168a1d1c3a909a213342fb83a2879301fc2ba83cd1176032c58983a907921332589c41f084a0ebc26e81e90a26119c1e848bb883e17ec45d84d304d20112068c0d1214d2c466fe8bd70b7e10b45978bbb076215148ce81e8849b181c234824c961b09bc93e4b0b85fe0ba41c482dc961301f411dc627049e4acc11d823903de30ec1538a64960f0c3410d4b05884e3222099c3ad075e12742204041826601021cbc081072d2c0e89481409603062c5f4819095ff0e541cd82dc95fb0cac58b4afb80fe15e462240f981f2029a57ac4e924392bb61ec8da102c92bae024850b106222047004ae98552320a56cd2f104c12b5e3aa86290cdd2b56256804702112b4e24c8ab288b3122c22c4acf819e2b7a54bc5c7152d2b361bb87669597138c1d84ac98c82366c3224ac783fe280a562c53f03d12b0e1a581cc958317042bd4abf8a4a467c359486f881601b486f48198382164440c886e95770ad461a42f785ee1bfa55cc6b50e192ad61ae81b2956702cc14a80f28df714cc37d43118622153c8bc4ab1809645ea557c4a503d102c625480b09553153c18887088927124c33e44598b621162551c1c30a7621ca54ec6d723212a5e1b6938a952b1dd41af864d0e2616dc91e46b389361aca549c137249129e6349851509a529961a28a5d86d2073251ecb79174a07b45974a2389ba07a2447c633230a17842bc832b1811204e88b83b917011f6603691ae8ec3137459d471b8a1605321ffc4e707fd163e5fd82be8a5f1c6c116874704c64722182c55b063e315425c885b216a22ac956822c833f0c142fa85fb0a5e067c2c785d50b96171437987068ea72094478473d8a96127c0f4458f833e06746398bbb03d10cee511873d118d0c3e1008249859a424a0cfc311060a23c40e1899d0616260c5328a3d14ba14bc0ce8009039e074418782f307260e6c1c5824900ae01742a5934103d20cec4d2855d050a25b40cf82010b1e19449848fd28b1f07441cd838b0aba0a142fd8009001a17d453c80e70b9e1bca2aec5f90bea1d84336433b8d8e26740e781d10bea0bcc1c9839b0d12192c3b091c913562d44066876f01ee248c130836512b61d4c19c82990ab90926182830b1306299452e852f039e158c100820d8bfe39620cfc1cf03a2260c4d2896d05421234446888f0fb2092410681d512b6098405080831026266c19d81170b1e067a544c975139e193c4ea4a87801e0024006937e94cb28f452e852f033a00242fa8311004e31cc0f48a651512231c01b8a8711e92a2651e819d18e607a4532802714ba14bc00485f514462a1e38383f3150714641ec4a65873628f401381090a5e17d418783050622299450e88f09503230c3f08d0294f3002400685f903a217d41cd838b0b8e1724336828501cd29962a587070cfe0fca51eca3d06220c2c1878a7714ca0c144c14a778012015c256805c947b0c44182830f147a297253ac8ed0066234251eca3d11e1299652e852f039e0744182839b071629dc1428a65039e07442b1820114ea393253bc30514ee073c29785e514ba17ec0e885f507260e2c38385630de61d54100832d143e265a53bc52f0bca29dc36b870694ef14bc0e785e514ba17e40e8830507360e2c38385630402393453b8a6514c22a0a53bc1d10c960a1453ac26f12d929965328e5694e712a4537c4ad075929961668e9494c3129c25583ac94bf074419687270e1e1be44a64a5d860a0c3c49f4a59806a250a382c5f90c8914be2978705060a0c445dd88f1033a07a42e285cd1049291625483ac947b00cc46984ad143928d64dc84ad11b11cf601b88f48a5f0c44297873c9467081c7c3473d860a23c2297c30f0a5e0c1449f452f8a5e1cf4182803311a514be007830b06224dc42974a1184023942297c52f0e061c14187830b060a0e4c1c58a110d6a24fc0e78983133e047c517ce43040238e2508c5fb0d86139c517819d0bf6) (q (ReplayFast.packedGroup 6 0x265c62c813913060cc41b2876f037e340c057895705e60c345a8882b04ce0a624abc00f001a492409b8188926f0c5439185bb007a1c3c17689ab0e9e230c3f08d0325ee2802490c2c3058e2e8a473c82511cd184e0ce80090bea368430983d88e4700f417689228cd300f4176458b8e7a0eba01ec5f5175a067c2fd86f3033200f2150c58b0b0e243a01ec5f5007a2eb40ce85f90bf61bcc0cf82e706ce1ccc2df873d15120a8457380090bea2eb40ce85f90bf61ccc2df873d07ae19a423d42a18bea2b5c2508634807b17d45d6819f0bf61bcc2fc803d26f21cca01ec5f500120f640e78bad15121adc2fd86f30d8e003c00685f903a21c3c3918bab06b20e341b7867701ce0a84492892d126e24ac490891f0b66194c4ab891d05261fe46d6803d04da34324abc19f103f073c10a42a1833e073c10a85bb037e17e42fa8677039e1adc15089b513aa26544aa8981052602fc40f82f5182e2ad240fc1cf03ba33ca150c1bf039e1dbc3a788c323521f8464e8299017e194c64f8f35130a250416381fb0586207a14cc96b1276326c150829912fa18ec4ab4c9f817e2ad264ec9ad1316251c4ba829305e92eae2fa8bad033e17ec5d54c9b92de0bd449d4c83833e1c32544c5f5175a067c2fd86f30bf24de4396489f9512227c329865113d931e60e790fa98d711940f44c6785322e8a620c71d0e3e064a185c7750ee627aa0c2d29f030a3104346873f0d7a0c2c1a68c4898cb0ddc1b4872c98c3171c9434c5d893a2ca40b283a2942b06fc0e28a14903316c440c4c418e7e310499f83ae98831a3439f86bd0e02188c3208435085e31040f44a338c023aa2517ca2f03fe28ca62dc0b31ed531660d684fb0ea5314e1588688989f1bcc9944c498c461cfc34682b1046e0734396875d0eb21a242f2870a97930aac9194ba18b2a16f40f44af3846e1cb2413c50513411b564138af2830b4684311873f0c86129c34686bd253e0c2c0c285fd033a1b541d18d6706da0d140e68685174207a43809288974317545d046d58d1a188c0c285fd033a4b148d0873f0c86129c35e929f06161b5439683451792313a622c7b320d52f262b8817d03d2153c09f46d58d1a188c8d0873f0c86129c35e85c1179207a232cc60120990616311873f0d1a1af40c287310e5a1b5432c41858d1a1cfc35e86230c86468425381850a9e4ca436a8c45074506166298329253e0d14346873f0d7a188c321830b039a1a140c28c490745314e8d0929f0d1a1cfc35e86230c860d1418582db18a61a1411b481989162062629c4a7269e1a22627cc6505b5312636a870b0baa4a22622c5950ae207a2620c757186315c41d14185830a05f409f46598c461cfc3218aab0cb22f0a1e8c6090a2e0f42615c535184f15b40f44c0b884e46945974c09884e2de440d824c8e0f1c1c16782cd1d65164e36c8c6a87431a4c269424d87620eb424f8440838f489404081c703962e9440d8b79022a09342c983a082730c2409c4bfd8046494a5fdc26d21b237725fbc0130f192fce0d08c0a88b715d403f8233082217dc233845b09a2134c580853d0b3e07a25f7d35b21622c32134c46708b611040998269076106c639f83ad234206c43204beb8016131a5f1c1d100fa0cac2f08011032603541ba8bee97b30b3c7fc46378baa177431b4bd5876a02d47a94bcf864a1cb25d0c7570eb61c2c1cd86888d6f0d4435b46358c6a31cc0cf8ab917412f262a583ae9783045c08c898c976f0ad410a46af98a20eba31ac6af0c692e8e3b7923c8d5f1abc5b88ba18c720ec25b8c6b51b891abe30286890c722dc435786b507612dc630286390d120e6c39f8ba094fb07fc1008e64944f07fc1008e8c8e4b2dc453e8035144d18d631a87250d22381a392c6351c0e1a2c31c872507262e8638685470a960eaa5cacf87171b17fc7c549f99f0a0b347db47258c7227e43a24707a3963b4a357c39507361c9231ac6350c7217f435793410e0e151c1d547f98ede0d7c3fc82f48d6f0c2c35b82dc8e9f0d943a7451d8bae179428e45158a2a2e54541c4a703d11f0e21781e88113106404447bf883e07a21d1c68d0c464bd2065c1110c2a0e8c2fd80ca8f47139c9a24095812a01ec1c7845f16f11e8616c8a71262a449c360479f8dde1bac1b692a08a6b134c268851309c607a226dc53509b5055e28281568f0f1824541414f87ca07a20a5c38b07260cb2094c49f095a037a061c5570b6612ea021c129007a35c43d18d7d008600841f48a5107a6181c21e91dd1b16138c26e8399018633da021ccad038606fc02187c30291010e0a58d23002a1e7c3dd8043176d052e3d18d7d09d20ebc5c6804282531e8c6be81c3038a04a4656814b029e1f0c3cf80430076005469181c189d20eba0a7c4fb038606fc0a7414b82522e8c6564129807a35c43d18d7d0a2e365c27d81c3037e0fa46c1814f0f92225c5af92191b21026e2e48be8807b1e8c6be814b1b061e1c66783af07b600f400c8d230c2a1a4c3478d97110e364201ec14b0f0e333c01e8cf700c60ec420c81c1038a026a01ec03d003e1e1c667814b0f4635f40e081c5076210643d0800f021e04a4691801901351e866c187a31afa00a43478ba08f0f264c0a5c7a31afa139c9b641298f4635f40308786807b32b43d18d7d038607040e2814b09aa13a469180150252) (ReplayFast.packedGroup 6 0x24fc3b9852d05f60c6c10081fb0dfa369c0764407839e209c2858fdd209a080449f41018e7216444fb403d880e1794080819f007a1c2a1f0c2a7050902d605a891f016e232a14cc4a5082502d605f80b511a103be0cf8298807b00f408086d90eaa1d640cf85f50012101c6d080ef039e239c18880270e9e20941f08055009e2edc246891f124e232c4988589125619441da80b71e9d162614a8487001e002400685f90e1e127414689291b2a1c743938935124a163419b873b11721e5c3ca80f304ee124a246c487001a17e40df85b512da26944cc88d30eea14ac0598ad30f621e5c42785d1091a267424e828d133636542c6871d13511236328845887c320940138487001224fc094892312da26943af805b1332128c295861d133a0f842c4848c8ebf073c256849f11a626740598651157e1b4e1008f348253002425784ab00b504062fa8009080e3684077803d0bf6074409481010eb21d54377828705ce0c0418188ed14ee1b4c0a3891d1266128425784ab12560cec4658927076a02dc71646d394ee23a45308932820304a43af85f50012101c6d085e501de00f417688e702020c348bc8055009e248c4cc88d30da612845ea899c8da726644d381cf03a2269410a8619054e0d867b7903704da25b214cc1cf176d0406176893f116a248c01381d1134e14b414c810112da0ddc143828318de192c32f82a9133a2694469861b016a2afa080c0270bae00240e8826306c20cbc080876b071a323c4d2861b1ede09b481b4101801217e42fa875d039a1a1c0808671093e016a1b0c29306c20bec3b981bf090e1dfc4158797114a2acc36988d3095e269214cc1bf0bae073c0e8838b07360e4c1848b510ed6260c14c896c916b0bb449f85e50bae073c0e8917907160e6c1c9830916a21dac49181bf12da269c4c1829986c20a644ad81d51e7209b47eb4299890e17ec2fc81d10bea2b6421986830c82269438f88b50662265a094c009080e175c01e800d025227841bb8ad708ca0a6256bc5fb03a217d43b5828510c61bba4f0c009001a037425180e68ebf49743af49958bf2127425086408ebf1b1c176875e93030aa4141475f924617d400484071b4203bc00688270a1610bc1d68129095a127c7a588d3016a2672203c9e1132a05bc20347578d82057c41e4407801a067401e8165001207a43af875b148a039c2fc85c1080e003c2fd84d30eae17d44ca83d701de26045028c450a0641224c0c03d033a05944c08923133a00340ce803d02ca00240f4875f0eb6291407385c1001e17ec26985f5132a0f5c4c080ef133225b41da80bf104e3d2a4cac9e100122604077803d033a00342fc85f50a9a265457681e902ca1d5c2e0875f0eb6101c52280e7124626744b680bf1512209c2858f4a951328147af4a45801200340e88285050e0aa406f4a438012073c96749e181de26044734995801e48544f7824091cf3164473498181de00f40ce81d106e626041cd819f06020c0c17687570eaa07a414280090d12265449983f100b924ce4998a2703a223b41378a7c91db247c0a388ec9267073c0e88a43028e24cc48f89e11261290e0e781d111fe23f447689e18c363f441378ffe932b24740a388e893034a2c01e497f848e07a24abca7d1c9a081c7e8492d840e073c0ff8f32904b002400688248e9f07443a78284918b07440578273050e25e2077c03d01de0bc43ac8956904b03f406e474f8202002400681d1050e0a9c094805a867b17ec0e7834f05b6290c16e40ef8e9e23ec077898f05fe2092077c74f11f6067c4ef877307360e2c496833d13620d7401e81d10662231417683010d8e1d544a5828512f20a4c077861b0c3e277461a89ba918b1d3c41288fa8e9f0c0c4d0433d807a1c7c4f0833d118a209447d897f033e0c243a7497f807a1c7c4f0833d118a209447d869918f2263c34f8adb13bd0cf601e836d067a25fc4ef433d925a00f44d0871f13c21dc41b681bf03a20bb443182e706021b1c3aa83a7050a0bcc181894b131e25e447d833d06c20a4c0768b9292ff067c4abc2e7134124de9c681370d85231617688630db20e9c3a7c9df0d3e263a391cc1705e919a64d9822112fd0b0e16182cb059a3e92161d2851f0108d61f7936e807b0b0c11a8723007a0bb430989a726523162309c6c9135516ee0cf8c50858b154c86542c3807a0bc214cca4501bd099e257866c846b1c8c01e8267046a0c5400785fb099e16ec0e8870f05da26ac4cf89a118b21d3c46187e11a060a6428184b513460b0c97b901a858700242fa86128533074497b9030846b17e42fd872d007a073c33482351fe21cfc301907a846b00f413385f90bf61ccc14c800f0e460034036823503121e343f787fb101e0aec15f82c3039e35ac1ae83310bf217ec39685bb0e7e403416288c5044207da309c3d70a9a184a462c06d037e45fc49b8228858716ec036878d101e0afc1ae82bb06621fec16182cb059a23140d08185037e381478a824324fa45fc49bc265239a4d82462c1851f8d08d62b8800f001a073c0c488c5126e3e340d08ed5002608d249bc1cf002a08d611a8e5a918b006c00b801d118a068411a8e48918b388c11ac3b1075e0fc411a46698bf217ec2bc8732853300f450042678e4616ec01e85fb0bf21c3c49b872d0cd226ac4d0874f118623148d487e11402))) (q (ReplayFast.packedGroup 6 0xa645dd889f06ea0a141cd874f07de45ea3bac9d10c36273a3a7c03d01fe17d42fd86e905e21d342d98a7305322eec44f83e103a20dd4142839b0012179430cc05b22f10e1600680a5122223644dc89d1139e258404786191e190a661c28bbb05310e160e7900903a20dd4143884107c202bc84a8201119a253c3eb8939094a0e144a242998012003407082988e9b0dc493442998bea00246d0800d0bf207447ba903d20ba09b44bc8975076a112c4b8829920f116ce2d989a68d93073c804905d1f8a0b2c98d42f194e60bc22e8c1d106ea479a178c5f501fe175c01e80090bf2073c17887db00b2127c33683e10ba206ec1c58613871a08522d9c61313410f860e8837507c10bc607f870f14ee1d3c24f877505e22554466894f1296251c2d986c90c9a1d3436cc6d911810bc607f8a770e9e127c3ba85f50bf61ba40e7877713da277446f88fd0d9200cc17882011cb51dde07f8a770e9e127c3ba85f90bea19b41ed85fb0dd2186c3cb82f112021ddc3ca88f685e300cc178479791c6236c51a86c90f2b193484a47758bf217d433689f113d6238447f895113a200cc326867a8e9f29dc07f874f0eea1dfe3bf89eb0c3a26fa3bfc61b0c3e26f23bac0ff14ee1d3c19d87748eef23ec48086c911fd1dd62fa85fb01fe1ba4178ce9105e217d40048da11ce6140492e8e848e9f17d42fd86e912aa2544466894b11d21f5c4a186c9006a3a4238fc1cf067619ec37c84491ce6080472746f9839e284473e467b839e289c72b45d1801200340e780e1093e17422d8cadf007914ce4a888cd11d225144a6853b0df10a76007800d0b6103fe539853301fe1d5401e83790cf6127414e467b8eaa0de41d6849f053b0a7417340998126026448345b18e3a1c7c0c84533801e0034299871d0e3e19ec0c840938126023c2d840939192024c48746fd8b5603d44cd87b107ee160443346f9838a1be233dc5f50bf603fc377853306ae067437e867b02ea10c41d847278866097c5be467b8bea17ec07f86ef0a66003c37e81cf0d6e19ec0a046fd833e179455c467b8bea17ec07f86ef033e17948bc813707de0eba264c5fb0bf213222d8c8d701331f7404c88ce8a6703fc5308755007a0de4004800d0bf2265432086430952210414d4525839e0acc0278212853f03d4151829512f90a761bc8009001a07441cd82850537038456f40ff94c200f41bc85d725a203fc1cd85f50bf2074414d80af05061bf214dc0ff033e0a7c4f5829d07260e6c2eb803d25a2192c2fd81d10bea0a6c4b48ad90927020c424429b81fe067c14f89eb053a00f41bc85d725a21c9c325838513920a6c2528525137e107460987d6870b024c424429fa4ba03fc14e8385111a1edc14f867b015e1dd42eb803d25a216242328419038a067c18583790e4e1d3c1c9839b0c96179424385330eee020c60e89cf092616c42c64777883217e40e781d115911dd61c9839b039e07444ee8c1d0106024c13089648a6706740e781d10a5a14ec29989dd11f6275c60e84f901060244049813704c2241a33dc29f083200f41bc85d725a203fc1cd85f50bf20744141889b0ce10a7e1c2888d053a071407f819f061600f41bc85d725a21c9c3a7839307361794243819d0bf6003c2fc81d10bea0a6c14f895f13862b64296864127121c7426989c50b5221cc3e2857f09f2270214fc88d0f6e220c427864b090e17e42fa849d094a19c45a880af053e10743ba894a883b00240e7867a853f0e4c1cd81cf03a20a7c07880f3010600dc130895c853722343db8883109e0a7401e85d725a203fc0cf864b0bea00246d084870bf6003c2fc81cf047e0a6c20e849d094a19c45a880af01e6009c10b86430e3a134c3bb89bb006e252a3bbc2ed039e085c2038775928e11644a144c982e605c43984385853a00f42eb92d10c960e145d989dc870b0a7401e83790bae4b4439380ff07260e6c32585e50bf607442fa852d070a13243ba8ad9073a2ecc4e3477592ce257c29284a50c322572264c64b05362ecc24380090bf2073c2fa89c7093a129433889cf137a2d441da80af0992253c33dc30d0ba3016410b4385853a03fc0cf830b007a175c96883930736192c1c284191766124e2fc89f513c910762fc92c2870b10640e284870bf216a42c085d110964b0c2c084870bf607442fa8bb312ce2b64041841c853b03fc0cf830b007a0de42eb92d10e4e0e4c1cd864b0bca121c2fd85f903a217d446d88df11c214b414e88cf15b20e7432088d70e3a23742d485810eea223424988710cf60e14468861916a231bc51a80af0b191dd60cf88e10616121c55188c70606234a14ec8df0c96121c2fc85f5047e0a74322867d093a1294441867111b223544278b51015e1162393c4af0e4d1d3e530873f0e9d1d7e3bb86fe8e9f03fc0cf85d7007a4b4432585f5001236842fd86bf05fe0c1c56f925d015e234c4d08591927e101e20389a70b222692393c5f90bea128c39380cd0ce11ce6485810113511c9e2fc81d10bea128c4c086708dfb2eec33846d98f2a2eca2c8c1cf0c36400c0ff8abe8b1b21942c091a28b131194004800d0bf217d407084af0ce103fe2eb803d25a20de42fa80091b4217940068adf08ca1c2c17481cd04fa03fc07042e9807a49741bc82e9039e0e541978325042a2684246c1cf080e28048d689a7132e) (q (ReplayFast.packedGroup 6 0xcfc5e48644867f058c01e870905e200cc0da874d04fa073c57f82e70b6617d42fd86ef230a00241ec8099033a024c0f485f9048e462422c85450d920cfc0c1872b0c72227c1f085d1148600d438f8384867f17d400483d902c600cc01e81b50e9a09f42fd82e70dde16cc1788099033a024c0f4824723121b2492e85f90e5a242c31c833f113e0f84246474d8bf617e411b81cd0e861cb2174c2e903991ce608989a90e721a74220899e852317d42fd86ef05211c2601e803302c606d404985f50bf60b9c377876b04fa073400483d905d109f6004800d0bf217d413e923482c716c40b142b7856e4d220b1c5f50132067404981e902c631cc5d6461b8f9a2f04477416382c600f41788099033a024c0f480330bf617e40e7932d03762fa41c4838d06ea1cb4123861b0e121aec16e47098132067404981e90a8a151c01e82f1231220643ca461b833a07a42fd800f039e04fc16d861b0a961abe36084588c37003c09f85f90bea19dc00483d90d92105e344889e82c700f4178925d0132024c01985fb0bf21b1c0b181830e5a4cb40ce81e9082e17d400785f9039e16cc0dd86b70a8e35d41c68375130619dc3e68689113e209c7da44178d8e153c3a685b282c7003c0068b00812700cc01e85fb001a17e42fa85d50b9a170c2e7884b082e1cac1b5834b02e246ac0db82e70de6024c2d987090d6a1aba049c5f903a217d4049866d050e227c1354093801a0adc31d80a502c618e404941638f663bf2019c099007a06742fd8009001a17e40e885f507160e6c0cf803306060c24377925d02c615340f485cd0b9e06dc1ec91850efa0bc42d98283188a2f9c135889f0c7618e433d861b1b7a2d4c0498ef11d5e3b9428188c48c3700340ae8051014a024c7788f1515f23b0a135c7b320f1058e01983090606067c1cd838b013200f40ce85f903a217d4135861b02c605740f485cd0b9e06dc141879517ce1a2230dc19f06060e6c1c5819d0c361f760b781e88c3717d42fd86ef0bf2073c0e885cd0b9e06dc2d9828317ce1a2444f8a27201109ae0198303061a24fa085c33b119a296447440cd8c064262019c099007a067413580330e7e06143be85450b9e07a2019c26b019a067c1cd838b013200f40ce85fb0bf2073c0e885f50fba0bfc17086ef0066151409d81e90b9a173c0db83a90efa16cc141893f17ce042c25f863b113e427c80491b92129042e1cd81d107160a0c1c98009039e098462391cf0126388c7888ee504de29d2019c00f0fba0bfc2fa85fb033e1bbc0e782e104d6033492e839b0716026401e819d027e0bc426481a10b9e1dac56f81e90c9602bc49f83b107e218e4085840711a623ec30d89dd00662afa3eec26b019a067c04c803d033a0c4c3ee81e910ce003c2a28141033e0e4c1cd81cf07620fc410484390216168c43888ef127a24245e08a2e90e3073c3e68a2f12a2252446689050d4a023c760486784d602640ce803d033e033418987dd03d215141c9839b0bf607442fa899315b120ae1659006903318e41d64591965e11f2135c19f0736026401e819d04d6173c0f485510b220bb43aa868910320a74220882a90ab39543018e8e806b002402e81cf11d224f44a187d7119a00d42b1482b96d634ea40cc393073617ec2fc81d10bea190c320843915b119ee2fd8a488b2302640ce803d04d6173c0f48527033e03340e7870f06262064170873f099216440e780cd033e0c4c40c82e10e7e00f41358adf0b9e0e2c2fa85fb0dde1dac32580af24ba0e4c1cd85f903a219ea40cc03d04d6173c0cf8099033a07a422085508cf72b3c32e88d30c862b64041884913ba101c4a74591934e26644d0890b133a26a43b9881884d7067c06685f5001201741cd838b013200f42fd85f9039e07443be86e905e21cfc17683130b660b842c88283037637342e68be704d624fc44f833b0cf5164600781cf033e17d42fd86e905da0c4c170813f036e1102135c1cf0c7618e45f980931e1a3b548dc8f14819b49740cf838b007a0674180830704d61df417885b30e7e462422c84f9031e17541d681bb0c72107406780cd0f2911662fa85fb0dde23c44d38983133e1a9408f8fc684d7003c18085f50bf6067c37783070716026401e819d0b9e1dac56f81e9178a09ac2a2818502820a4647889a1134e260c4cf86a5023e3e942858fc684d70c0447881d1039e0e4c0cf803d0b9e0e2c2fa85fb06021bbc3b5841d15be085c3bd817b019a033c5e280af0c960c1c92e82f3038616444d3899912b625b44c1899d0ee60ed422c833905222154415826b1402141480a459186022682203cadf015e2f1432585f50bf61bbc2c88acf080e234a2c8c0af178a192c2fa85fb0dde17e433880cd0b22234a30dc9df0c362772427c6011c3920560cf82f312a224f448289530fae2052425c5fb0bf2170c2e787328f9b22c43e688f8904b073c2b98155145d1f762fd85f50b9e1e5e37482ec8f2b17d42fc867100120f5c2fd86ef0b66227c3644777871e1b0204cca61013115ae2b58e128533289c33d80ff840e3ffa04cc03d01fe1df404c85e50532067c55c83b0813300f407f85e50532067c252877d15720eba049c0930132257a3a7c5f925ad0bc62fd85f902e605c4399429981fe17d42fc8299177619b214cc0ff007a17d42fd86e905e21d342d981d114e6) (ReplayFast.packedGroup 6 0xba40b185230dd61d541788ae701c10bc6004829107c20e6c30c42e9812200cc0478543049a17242fd85f505d22b7c375851e8123073c019808f053a150c048877d0d6e2b440cf800f05e22ae40a140918b920de423d86d70a45023e0478091091a073c09d82e10d761322246c29d075d11ee2e4819d03d2058c0dd40a58efe2152048c08f053a093401985c9033a0bc41bc8091091a4874052847b194207a223dc727083a0c4a052c3790b9215041da86d713b6278a048c091053a00cc2e4853281231324047c29d006617242fd800d011e029c05280910ca61744361863d07d6003c09e847a8ba300cc0ce85d08ca7003404780a50c7e029a048c00d011e0294053829d0c7e00cc2e4819d012216c42e8c53d086607a22d8c5fb001e073c09f86bd05c111ee23d856b833e306224bc871127911ee0048059039e11d63ed8a2f00690cee019819d0bf21cfc0c291a10c8614f4541408f811e00cc2a0833b0efa1cfc641433b806615040cf8de6812300cc2a0819f0b92073c23d82e10d6e0b6c35c877d0712487436b83b513b6146a047c009053a016412685b1092e002414e80590bf617e42fa833b0ad61744329861f121a2354048808f08ea18f44ae465391c22464048808f139218f44b4461b934e187c4cc45d180120a7402c833b0ad6125c12681cf03a2399472a824311a6242c4ad80910c7a266a24bc009053a01641268033035a13ec0e885d106761dfc732861b092e09344cc4497892e234a30dc24d1349125e24b888d0f6e1acc13685e88ba3002402c85b1839e085c49f456b839e15aa2d4c00900b2073c2fa8217006617ec00785f903a219043a786450e862b6457f813d006a28bc1f58533a6de10ea246c19d001e0504246817489830a5c15188d088f7073c35b819f00661df454e800f039e1ae435b84c9027d0a7601985c9033a14fc0f484a5053a08741c681bb067e12ac38243eb8f9a186c48443b58dae1daa14ec0330b92067429f81e9094a12ac10e8009001a17e42fa829d0a46147c1f582e901c20dd4148866d076a2a5c32044078a66251a1dac0330b92147c90e8577039e085c12685fb001e00342fc873103222dc424681cd06660c4c09d86bb05c10cce09b816685d300cc2e485fb0bf22b7c5f49254853b00cc2e4819d0a7e07a410e85fb001200342fc84c10522038456f8be90e6615dc1f2851c852307441ba8284849b00cc2e4819d001200340e88bf106e2218c176824d043a14fc0f484c1095a0a14070424d806617240ce8ca126de07a20b1c0090bea118c1ea4099839e0b8447d88ef11ea23dc1da82c28127290c3ed403d933a25b432989aa806700f404c82f100660ba4264816301260de41a9863f033a097c126817481330ba404c819d012607a4019803d0bf6003c0e78333053a152c2a2813f1b3a1b041488407166e4cb422c8adf0b65101e1488099033a024c0f4829d02c60f9c24142918132067404981e9053a15142fd854b00660ba40e7800f066604fc6ce86c1007a06d417385b1052211645e2876b0b650a7617481630132067404981e9007a00242fa83d70b52151c2d885d1036a0a743b5847b0efa18fc938429d807a058c00485f507ae0ccc04c819d012607a42d485470ba2036c06780330b624cb4174925d0bf6073c34d829d0cba101c35f84f11b39101e00480590f52073c8c79189006a101c47d8825131d1a6e2fc85f5070a19ba2d4c3330132067404981e918e61542199c099033a024c0f4854d0b510ba604c819d012607a400485f5192a0ccc04c819d012607a401985fb039e0ba42a6854b0a8a1b2414882e105b61d0435e4291806600f42e881b505ce17ec360829085d300cc01e83330ba206d41738099033a024c0f485fb0bea0ba459083ae85d30ccc0b1803d0ba2033c04c819d012607a463882e88ba3058c0498099001e003423e857916010ba601e82e900664cb42d985a90132067404981e90aa21354364833302c610f492e8009001a029402c869b0ba2019439c87090e3d1ce647288eb011e231a38fce89228239da384c01302aa3ee442e8fa68ba323c471181551d850ba62d48099033a024c0f48551007a00cc996816300120de456f8acf00b2174417446c9866602640ce809303d200cc01e800f039e1c3c09e813f0a8e13c42d882dd265a0cbc1a88739134d16c601985fb0bea2eb43ac82e70ddd16a604c819d01261f72199c099033a024c0f48247007a0bc42d88099033a024c0f487090a8a152c01e82f106f200cc24681cd051e05c40b981630bf617d406780db05ce1bbc3b5865d134e0c2c47889a112b6265c4b689a51346234c4cf833306b616a42bf849b18ed07160e286c88e1300f41788379006612340e684c902c602640ce809303d200240e785b1019e0b9c02c85d10aa21adc38445d186f217ec0e785f516421dac32e85d08e1302640ce809303d2003c2a8814102ea1dec31a803d06f200cc0e681cf0ba3085c2e846c98386231a2e8c0cf01b60ae20b1c099033a024c0f48c7302c512361ab84c8867f002400682af054a03820b1c03d02c61c2439f877c82c717d42fd803d02c606d401982e70dde00241ec925d0bf21c242d9833f13420e143368841113e284c82e43858bf617e431d82b115e50cfe01e8163036a00cc17389a10e1200f40b181b50066002400685f90e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2400681cf05d618e404f843301ba085424083b486a3023c007800d06a20d2c1ab818886a317ec2fc8bce81e300cc2fd85f9039e2bfc17f8b0b074e0b7437283510e5902460ce8033012208741d680330122067410e849d164d024601b808f006606742fd8009001a17e40e885f501e20a1c52280df06d20ddc1878733073a07a42bb8090873b12bc5a340f1801a023c00480e7073a11e44b6860301e111e6126896c88c30b34078424d839e07441268f3481e307440788f72873b023c1c2434d8a7e12b40f4430f806617ec2fc85bd263d02462a086eb269500de0478033033a003c0068037012202741a6853f095a0c3a1c2c923133a02fc4b6434d806e024405083ac861f286c0f442f183a209bc715429f8bfe38da048c03318be024214ec77f0fad09361378f2a81e309bc7a240a980da1b82048c0910c7600dc041808f006606742fd8009001a073c0e885f50e1e02a41568217042a0c04013838b033e107439f863f043a037c390840701e21bac2e3871d03d2121c4d288d31346130437e899c81e317d42fc867109f6073c05a9227113d02d67b58f351ee637047ba40a9812218ec01b8033033a073c05480f1053a0e2c39f870d231e02d410e8b6a816b023c0198009001a073c0e880df050e093444f847b01690a7607880a9006e023c019800f0012003414e82e900b60a7c05182af85d6062a14fc0f11082024431d80a9053a00dc04782e90012015c126889f001a020c019819d014e0abc0f485a703422ffc174802711a60a7c3d88c1705e225d449580b326c10bc6004800d01ba073c23d429f853e123c24d89ce855f00241f7805a853b00cc0ce821d0b8a2b9c0f440f1812218ec047819d001200342fc81d10bea03c41128721049a19ba112c0df08f231aa078c0910c7600cc0ce85fb0bf217d41c5875d0cde19b439f863f06d20dbc10e85c50e1a1ccc37589db044a146a054c0910c7600dc04181d1119a253c07882a50152192c42480af0da224fa078c94f09360a8c047891d0e1e24ec05980f10f6246a460b829d0e3a25342d79360853b28e444e895484bf074495d8f6a8153024431d894f119a023c48e8037010600cc0ce8009001a074439f80a912762104143838b015e037c38687fd043a1f5a054c94f119a067405987fd109219444a3821d0ad61f5a048c0370106023c0ce8009001a0744387847503d2024425380a9094212ac05380df06a61a0c143829d04be0e2c20e84c9191e0ba450a8953128a25444a18947055e1dc429b8a5e85d30744006800901be0a1c0e78299091a24b417482011c510abe48e88cd1276254c4a28941052a02cc19b849484bf024401b819d08ea07a400484a1095617d41ea80330bf617e412f838506da1d64398857723ad0a760cf8c490e19024623a8091006d02d60ce829d043a0c3a052c4610a4502462fc839d0c8100de047819d0bf6002400685f903a217d401b863d0c7e11d405a8091014a07a44ca80df0ce2319439040a5812200dc0e881cf0c7e029431e80330a7a15042a18185006a16c457f937a806b0024019854300b2150401a4091839e0744157817b05e24dec1a68090816b00dc31f80a50066002405a851f01623824178451f816a00dc31f80a508ea00cc294851e816b074401b863f0bf617e44db8d6f016a1cc228fc1d1001a023c00480df050e00dc31f80a50c7a00cc2fd85f9076a067c2a0870d0e16061436b86b9016a1caa052c0330a7e02921dac3b505390f8628881e8876b002402d800d01ba1234299893b129e19444a340b5806607440e780370c7e11d41f0851f26f60e343b586e5076a023c004835302f6003415280dd055a18f42bc82eb183e0a74004805b001a03744ce89a5016a194449d85338efe0ba228fc0370c7e13262fd85f90f4e1caa23ac0330bf617e42de8a2087c3024401b819d0f850bc601b863f033a17ec2fc82af095227cc51681e8806b19ec01a40a5806606742fd85f9094a0bac51081e8806b073c10b803502160292048c1cf006e18f4019800f0bca14f42a085430a7e06140a183eb012236e423a40918012073c0e88a4300b20e4c0bd403783a2073c01b82b113e64dec0478828806f07440e7808f006617ec007800d0bf217d438786410e9e2b241aa809115b20ab401b85c50b7a171c44f818b05e20f846e983b0880f02d449588d9016625d21f0c5f50bf219c40048057080e1b6c004800d01ba073c26483e11e69132605a899c880f002402b830b0532101a01bc1d10bf617d40e785f90c820d5456c839b01221d3c019819d001e00dc0f4843b0a82150c29f85a9160605d2246c0b504ee25d201bc5e5039e07443a785fb0bea17e4320835515b22bfc156839b011e0024564800d01220374019819d0e1e093434d8037043a227c178829905de2b6c187847b816a1b4c7b5430f839e262c3ba830f1ffd0f860ff8e3485e3227c48e88cd12aa253c36c889c8533073c14c40378012003406e81cf00b61c3414e8a390efe0ba413b896b12e2234401b856285d324b4719429d8012016c0e7829d0efe289c7ff429d8012003406e891d119a24ec3eb8c5a849b023c007800d1881058e62f80328123073c0e8835502f5023e019808f0a7e17242f28044811f023c01985c9033a29cc0f4408f849a00cc2e4819d0bf6002400685f5053a023c2a181e90122) (q (ReplayFast.packedGroup 6 0x532294c3e70a1a0f5a28fc20726b5146e00a8e5688db11b40f4451587ce4812288c437075513265288b3509f6458a24dc06300321e2224bc4d72211125640482ba891b31d43b4448180da47ba23ac20714a511862b081e888b700cc3039208886701ac13b9258878315141e043f7895618d21efc14d229207da1e4c62103d210bc3418640873b29441f4837d164e0f521becbbb23a50d961c68b7e860b01b41824337866e2a521a8c4f1265d0d3e2bb8be2869b044422d434380d6176a0e4c46b0391022e2eb808a82ff008c0bf410389aa040a080c34302010b4e08883c882c30b4c0b0433b8c6e0b72065c57501950ce603491d0835f01ec0d7422980da08a2187c60724510bbe23b8bfc85bb165459442b58c1219fa157c62317850aa637785c70dd50a265b5843904ba1b740728abb23360a22029c4ad00a6446a144c1eb07620eb40d586490c8e188455d404187ba081c0209110850714741dc42678de61bac89c851d0b9206fe2a081e882c70b2c79a413d90b2140c01cd0b7077a42bc8d3814d007207d2078c859234e4ada077c28705522d2414540a58b0e1db41ef409185fa269a01bc1d106d232f201ac5c50b8e19da019c035006600dc2de85c7074500de01b833b0069023e4ac88eb023e258a01ac091006a00cc0e7808f014a1504157886305dd029607780a5051103be04780a5012200d401985f90bea171409e867701de224c157408f814a024401a864b011e00cc2fc81cf03a217d4387830f02c60b7413385a70b8a16f423a813d0cee0ad41b482830c7206fc10a40a5806a023c019819d001200342fc81d10b8e1d743aa80f1006600d43aa80910b8e02942a1853f0125040e08188850d3a2642052c19d0bf217d40f4881f0d0e0a9c0528670861f067c8c840f1873603c419c804485d7002402c87da84cf0674004800d0bf217d40f4826705d60744187426788ca099c112430f86d227ea177c30104290b761878289833a0a240f4427189a24d2a078c5e5033a002400685f903a20ce44ed85228123023c0e7809101e20b7463c834f105103c60488271039e03c457f8035006e023c019819d001200342fc81d10716067c18482af05de0ce44ad893f0c3623c450e81d91ca90ce610e853f069a07a429180df09560a0c6254271839e2bfc01a864b011e00cc2fc81d10bea1c3c2d385c50b7a171c23a830f027a19dc35b8a6506d20a0c31c81bf815e06fc49489cd04132a0444e4091806a192c01b808f006606742fc81d10bea1c3c048821d04e2175c2d385bd0b8e11d41878209027a19dc1b482ab0c720734141863505e602bc0df8339131106fe1a881bf03661f7c3f0885311861d444ea886513d10d46495892f0b0221941fb855f10a106fe0df837d06ca27544f889e9135612242c683030a76240219cc92912be27344a281bf06720d9463342718066024429f819d006e17e40f484a50919040e3558884812300d40818685012200d401985f90bea011409ec5c50b8e19b2048c103073602442eb85e504e1040e1a88103027a00cc2a180350412276c0488adb055e146c047857714110d4609e8393046d07564ad81d513050bae33784a10ced04f6048813d02050a2601a80370bf217d4341866d093a191209ec0350066150c4ed813d033e0abc291852108ea0a2448b8b6b1ba50abe2fd85f51c050a260478033001e003450d413d806a00cc2fc85f504e207342e285c7061e0da433b4103812200d4019800f0bf2073c2fa813d02062c0c29e82710b8a171c187820914ba19da081c103075d09c601a80330bf617d44ed8de30a45082623a834b061d04f60cf8312820700d4019819d001e14f427c89db075a12f414485150a46171c4f34091806a00cc2fd85f90bea02443ae836f06ce19bc33b873309420ee41d740918066003c081813d224202440a0413d8012315c02e4091806614f4081800f26c604f40198035012217ec2fc85f50c2a0eb410486e5099218e42178b270cd90826019851b23ae17142de89e6820700cc01a819d001e0ebc29e84f9075a12f4144851505d902464ed851105d900d6019819d0bf6003c00485f9039e02440788c9705d60e6c1808303020600d423a84c90e560bbc0f4813d0772149c29f83eb145e1a2440a403582060bac1cd838b01220c0c18080370bf200d45f281d1050a023c019800f0012003410480e7020e373404f82ae84130674138403585d60674081839b03a20e2c142809106060c040198c9701e2023c0048057041218e41a8821d0b8a00d40f443518012003406e81cf080e227c1748f351ee60b3449e420985d60e6c08180370bf22f92081c2eb073607441c5828501220c0c18080f100661b6c01b808f0bf2073c53b89e102060e74104864509561284085840705d238a449e84611275082631c84a5093a0ed2081c08f05d60e6c0e8838b050a278401980910db60c041818a770bca325c0788037033a003c00681cf099204f46de81030fee13e41f58209145e125a175c0330122325c4318091006e00cc0ce85fb001e00242fc81cf0bea0d440e68367061e1cb43998433090215dc28e82eb07aa1274250864485d70bac246c4ab0c8912060f4843b0a862c0a219c351033a17e42fd8091039a0d9c3968733061e0dbc01986db006e023c41481750af210cc322934916f911ee167882a8867) (ReplayFast.packedGroup 6 0x11c42bd819281a715640cf814b10ce07141c38301071617d400483d7039e085c20e8a1710ca04cc0694093838a024c197838789461072197c5f50bf615640e2809306020c1c197800f09a615d426787d500120f5c0ce81cf08fa07a427084df0cde034e0a58393033a003c006877b0e12034a049c09303890cbe40c81c58ab206742fd800f038a20ac4338387099e0cbc08584a314450cbe1c381c50b1615642088465033e0cbc173836f13c111962ac800f0bf60e1c26781c51056219c2c5819d08ca288a208c559001e17ec1c384cf09a60714415886705da162c004805d006606740e781d10bea06d406d817305ce067c17f84650dd246240f4841109be0a742b98e931cca0c7c4c24387838a20ac43382ed0b16002402e85f50ab20f5c21e819d0bf6003c1c38499151e207c0da82e7033e119437481e90822154414e84d51ce64504742449980660cec1d6438790ce17d4019819d0bf6003c006810b0946033c0f481930af611c46389206838b162c2ac81c5019e1d4a197c19d0bf6003c3ea87b0838b042c2c580af001201742ac8033033a17ec007800d039e17d4469861b01ba06d40db81c50dde1bcc0cf8c150b1207a4590870116060b8433741c582160714004805d00660744570893f12da26644d588f105260be424c876f06c603cc3db8387065e0cb44cb8a1f062e29f230dc58b0ab2036c3a9458b801201740e8858b0216186c14386d10cc2212c42a466f8ae6260a30dc85b0cde1284004805d0b16042c2ac819d10aa1d4c2e6893f0c3621c663881e890b719bc25080090bea15641eb819d0bf60bb4415886703d2120c32e8c710dd119be004805d0b16156442d887115ce19ba438c19f0bf617d42ea85cb10ce1c2c434c82b0de519be004805d0b16042c2fa885510b615641eb80330bf2120c33785931095162e2fa80090ab20f5c019819d0bf2074425180d102121f441c6839510c60cb443381e9090619bc2c5876690cf003c00685bf0b9a064a432c0330bf617e42fa8483229619ba42ac03303a2215242dc10b0012017401981d1053a21567198e930b8a3992428c6c315b5023e0478a8712ee047c4b544658012017423284a109460a7408587b88cd32a1c3e7866912d1212e4cc893f0c3a26923dcc03303a23a4c73292131d19104601984110cba1a241c687b89083073c517893e9057052c9bc481f81b6003c40f8a8e9053090c93d414b806607440a54827854e085240fc03301b617b240cc0270fb519364a789550c9a251a208c009001a12842084815839e0744804826f1fad204e3b982cd058e4a923fed02704de41e20a3c00f001200340a3937c8b1706742fd85f51642162c37747e7871a0e2c40f47d7a26207d20a3c9b1028e24923eac5fb001e30123e6c1d10e9a3d6a368c1d110c61b423e1c03303a23d3c7bb8f651e861efe18f8a7e844327fc4ce408f811e098c1108a870f6726bc08f89848f634e4c0f447a9935a275438989d28f4f06741d783b10a7e2aba204c69309a210241d0479587ba44948ff477d84e634723bacf95003a3f3a0a2c505000e002c85b91a7215e0efc21e81448d531aa43568a5a8ee3439c93c476d8dd247ec379475d9d0a0804729446d86da1da222ec62b081e1174236475189562cba1aac62514562e941aa86448e9f189499d455f88be157a1aac3550b2d1d3613b826f1e79104625780e0869b01fc2ba834d08211d0e03a8a3c8ba7174c2ea84f88e83309448185bf08ba0e3a39cc3c103da19da399cc2503da240a393c5f30bee19c22cac3af0222165425283a907ce309c266471fa0de17fc83b4241848228ea2cac5950b36133238ec4e9021e1332265c4e70d1e132a384c0cf01ae016237ec2070fcd065e0d681968dcb10a403f8111019622ea235c3c327050f3608883cc869b11ac1a646e389d247722d0c68f172e168490b451189c61442370c8970db71f2495b46d986fa01122efc5df0bca13e436bc3e5075d0f8628c83e08da70fbc0f446c9974e49e20b6c57f10d1048e26a81130582048c08f86c10d8605b469d8a568d73139c0c246b3886a2b2a355cadf04cd1a6e3498614879b01fc2ba83cc8d0f0fa410c46858fde47fa078c0f1097519fe00c801b002638e233dcbc7247515a676985ff1d9d11862b4846088d3109c234442b88561efa234c4691a29194e0fa92450d9d194630090868c9309b48ff463b84de42cc586463980f6109c6058ba50762467404a84f884170ebc9cb83ac833714ec648819b0faa082c3714637905e216c9b346358a022af230cc699059e27e22f3ca8d039908f613188310bce08f22edc06b0f191746225847e8b8b0c7c97b45af80fe28a22d4c50124e9169e274812e8b334ce43d184fb170916360198b7286671524199458786d22b0a28ec93b0021013e186804f22f103162f285d7018a14720d9c5b90365160605092308ad701dc073456389520412233c08101b232242388b170502060c62680b101c502fe0389300817b01a4136878a8177113c1398b0e817302e42f48151177a1f1c05e8788817302e441a83bf017e02ec60140b9a2661e3c05c81f6881b2b840c481930b322b021e1c007001610a488b8cb1081a47148be83c319320f942358467168607a2206c007070217c420688128ac3373c2a2855f88de07a22a0ce01112e22443e485338bc6))) (q (ReplayFast.packedGroup 6 0x18e42bd43458676040c16d83450b6617d401981ab0bf61bac0ce836103d20e3c2a285490e8a0d5c8c4834a86c300cc0e8819b036e2a24502835ba04e171483f434b811e00242fa83d9039e260c1108fa705963f9219dc2db0232040c2fd85f505ce0cec3cb83458b9210ea19dc033033a17ec1c982ff0d821d1216dc103033a0b6c0f4833b08761e9c19dc5fb0bea1ba417682470ea50b6e0ce8033001a003c08c82a103120d5c3a28213020617ec2fc85f50baa16f4374829505da16cc9c686c1066604dc6e9924916d601440b28b510e720bea150c03303a2106a109c033001e00340e8818b03260d5c19641198206023c0ce800f001200340e781d10bea0e241c5838d0232084c15081e906160b6c13082950b7a064c2c3836701ce472419ac107080e11e401ec08f03a200f44ad8eab04863d0a185c00f001a17041b6819285b70e341c583890bf6003c00685f505b60d9c0c985bd0f2d0b6e047800f001a073c2fa87530b7a064c992858705b6058e8e48009011e003407381cf130600f41c2816285f7066c0e242a1842604640ce803307121d14047800f001a1754150853d09be0c2c5eb857b05f6064a185c11904260a8429e819d00660e243a284f1001e00340ba818905f70d9c3a942a18baa084c08c8103054201142a842a18a7e0a8215cc36f0ea50a8614a83730ea50a562fd85f50dd20bb43a942138232067401983890e8a0e341c581030bf6003c00481cf037206d40f48213052a15143f386c10dbe473a14ac21302320e2c5214213833a00cc1c4808f06f217d41ba91c9037207a41b8810306d606d408c8745071a0e2c084821308761e9a109c1cf0426149c2fd85f50dd61a6400781d10b660a542a286c105b6044c09f8c4326f624fc1508a7503fe2052150c1d10cd239aa14ac4ed0aa104660ce8119037225fa08cc19d00660e243a2838b0206046414a81e90572492415c819b071a0e2c04785fb001e00342fa81370afa06240c5858706ce0a8215cc19b033a00cc1c48745071a0e2c04785fb001e00342fa86c1107a04d41b2857d0312062c1d382a186da16f437785b3239209ae01e826a852b17ec2a48756823306744bf838b0baa45e2081c19f052a31440e786b702061ad408c819d052a0a842a581e907ee067c047800903a21e1c2ae83f3076218fc21c82fb00a2059414382b9039a06e43b18407113e3dac3008f3485f7023c019800f001200340e8814100ae168c2be8c47071a0cb498c42a1833a152c0f4819f0066003c00681cf03a21f6c10a8055071a0ec40a08439065a168c98c429582061ad41d7421d8336073c0e88a0512b646b481382431df9058e0b18f228337023c00685f925f105960478009001a06dc06f41438bf2027c04e86448233040c35a81cf0d6e067c0ce800f001a0d5c1a58143031206442e181e90a96153c38083eb265a290c3ed8840820700cc0ce800f001a1d141ab834b0312064407ac5c301db31cc0f440dba33e03d2049c10301262632069c38d072a0cb2059c03303a20d1419640938206221434f89d8812300cc0e890a1063e40fa047c033033a17ec2fa8093043a127c04882ed10561b1c433873d03d21ba4903854d0a8a4a0c1b9865d05ce0c2c179830105fe023c4a089511292253c474893b127a0a5c0e1835b066203b437d408f833a02442fa82ed0bf6024c10e882b10ce1cf4374837305ce0e4c019849f03d2151417f86c10e8a003c2a68141240e197494185f901660fac0ba83f1019e023c0518640819f073c0e889568167067404885f505da17ec049821d1056219c39e86e906e60b9c24f81e90a8a0bfc007854d0282073c1f88a2e81230674049821d0bf617d404886f30dde172c39e40918126067410e8033012202cc2a6854b0b662b843a940b3833a024c24f8165043a0e1c048c0930b76034c049849f006606740078009001a036c04881e90b7e17343ea8867052a268c0c585ed1246052c028819512da0374469837f016612d47b44091812207e404980090baa15344f783ed00ae034c048819d012608740e781d111ce46b4067820122160d8206dc091134e0bec3b980d30126127c0ce821d0066036c47881c3052a07a42a289ef133e239c57089ab0822265c1af841d13460cec0b982a11216046419a819b1041107638a84b52121104601985fb001e060c0b88837027e1aba14ac19d012608742e6875281b7024c24f819d0a9a45ec0f4814b10cd0246049849f033a087449f809103d217344338753029601548bd4091833a024c10e893f0b7610442d989ab01a6269c29681cf0baa15344f787e711e2239c0e18091037602bc06780db11a625b414a83630fb6009c1f691ad1026260c15d830710122edc85789a5018e19d2208c0330b961f9c3b343878b7616ca069c19d012608744d04093875a034c1c38093061a00cc0ce800f001a073c0e8849d082207a416e85cd03160d24309832c882305bc0494387875a219c049819d093a1f721bfc99f1526242a0e2c1d1140a1ff44b640d3812605bc069917902ce052c433813281a7024c0b7819d001e0024006805b094607a42df85cd10ce062c0a5837f02d1024e0e781c501264b34069432f80ca090c00d926081a70bac0e2409381a615640a58867038a0e1c2fa839b012600241eb81cf042e1a242c8886700660674007800d0e12) (q (ReplayFast.packedGroup 6 0x3b407a81e9020a1c2a07ac19f0a96290a076c1cf042e003c006809f0326023c04c819f020600cc0ce80090bea03b40f481b9036e173c2e4810505ce0f6407a8c510fa2042c4d589a3132e088438a8e7881eb023c2fc81d10bea19b4143899d11e226a44d58997127e26944b681c305f20a5c19b40ed98e6026204fc099033a03d40ce80990232067c04f82e70ea5027e004819d0132046404785f5033e17ec04f856b06de0ddc37980ed0baa1c2a076c19d01da026204fc19d0132027c2e080ec813f00240ce80990232023c2fa83d90572027a08cc5bd037d027e1c6800d001e0624081808f0bf204642038d53020e027c3234119811e17d42fc8677071a154c0068119082615d43e18bbf113d04661bd808f0bea17e433b838d06b2040c019800f001200340e881191e863ddc7a78f5b063e1ea42238925136a06cc3f088c3270a457208cc08f0bea17e433b8416820b046404780090f0e17ec2fa81048233003c43a4105837206dc17386aa8133040c047819d0bf600240e785f5020a04640a3837110560bb417386c707260c0417f86bf02e606dc0f4852702f6024c29e8545193201740be8099145e05544128991130e187c0b1417b8a4e17ec35f86c7011e00242fa81a702f614f42a28c9900ba05f404c8155104a4c6c73a41a78066073c0e88f9b1f923e2c18f89b311e625040ff87ce82f706741f581a702ea05ec004916482f705ec0198ac71d3605ec0e88ac7063e39a20bdc033039e0744807831f1fa905ce17685fb0bea2fc456f86e882c7023c98d898b1322261c17e848b0f25051e08c8105020600cc0ce85fb03a217d40b1855302e6170c0f4817b0d7e051c3778b210a1e13ec04983eb1f363f245488fb6828f05ec0ce811902c6170c0f4817303060414081803315c209c41dc83eb028d09c62fd86bf0b6611642a2834a8427263c34f809082f704640b185c302e6041408181cf05c20e3c2d841638232041408185fb039e058c17086bd071e17ec2fa81b90b9e0aa405982a082c704640828103033a17ec00785f50d7e058c2ea85cf0b920aa426985b3054213e420841638232040c082819d03d2058c2fd85f518be1bba0b1c5fb0d7e00cc0ce800f15c209c426985b308b2063c1a5409d839e07441a9809d02f5046608281030066003c00681d10232062c0c985ed02960d2419e832d06da0d9c04785f502c5046608c83b905c5069e3d988f2828f17ec0e786bd05c200cc4d389a9132e26ac4c1869f0e263f2208cc105020604640a381a70ea506ae1658a4c834f17ec007800d0bea20ac17681890dd206ac61e41478206041408c8009011e17d41ec80330bf6003c00681cf0ea620ac176886303121ba43f981a706e60f041708099039a0c0402e817d145e051c4128155143e4c6c489417d839e0b8404780090bea0f6449e8a25058504662fd800f0bea1af4267821305b61bbc08c829502fa00cc007800d222e103216dc5fb001e133c019819d0bea0bb437485c1222e15ea109c5fb001e00342fa875310560bb40c486e919c206ae1b9839305cd04662fa85fb0dde073c170800f001a062422c8aab0b650416081819d0bf6003c0e78119035605cc08282130d7a050458182ff0ea616f45624213820a04640d5817307720f0414a4105823206ac0b981a10206023c0078009001a084c02e810501be042c147840716a20cf40a083b90da21d4a147c1cf1c5209f63008e32820b023c004810524ca15aa109c119035605cc0d08103011e17ec0078009039e0bac15981070ad6084c1dc86bd02820c1c581421391261d4a0d5c00f035600340c9821306f2173c0dd80330426003c0d5800d0326173c0ce81e915c217ec2fa827d0dde14fc022427d8232068c04780330426003c0d5800d0326173c1bc876904fa073417f84410281084e00781ab001a064c0ce85fb0bea084c37485c918be07a2109c00f035600340c982130232068c081808f033a00242fa82ed054207a413883d909c216cc4d082db051e0e6c19e88f1134e265c4d589a31306070c2d642db85da073c0e68345235a265c301809084e3023c2fd800f001217d429e827085430bb4007800d032617242d9836084270464081819d001e0e2c0dc833d03d213bc0a041ab823206840d1808f0066002400685f9039e07442fa817102fa0cb42f6838d06da0d9c073867704c20cd208cc033033a462408c81e9032202cc41b836d037216f414a4191801e003498c4119801e13bc09f410380660b6c08c833b0ece06740f487690542040c047800f001a084c1a8819106ae0d940d5836b039a09f40dd436b806617ec17f87a722950d960ce8033001e0464150800d06a206441ab874502060b6c19d85fb0eed0d461b2811905b60cec019819d06a215ea1b2c10302320b6c19d819d03d200cc3b385fb001e27bc287939109ba15421a8c11905b60cec0ce8c0b03d10d162fd800f05ae0d42109c2a1011e00cc0ce85fb001e0034109818906ae1d141b2857b17ae0d148cc827d06a20b5c0e643658bf6003c4f7850f2722137c2a84345801a28f219dc5cf0b82084a16dc2db068a0cec2e487a6867717ec08185f506761bac16d85b306c20cec08185b3068a003c2fd84cf0bea1bac16d8119054200cc0ce81e90376091c1b281731342265c4d5899f083a268a1b2c19d0066003c0068191027e) (ReplayFast.packedGroup 6 0xcc0078009001a02cc28e8e0b0c9902ce04e81cf042e00dc2f285d7011e00cc2fd80090bea0ba404f82911c160e6c4319179016612941ea810b0f720a74385870d2432099a059c08f03a2027c1438291067e1c1204fc08f0012003414d889e813b29cc01b403d806e023c004800d04c600f453980e081170c7c878403d84c6023c2fc85f501160264338803c813300dc00481cf095612bc0948059061a2eda01ec08b04c600dc2f285d7011e00cc00481cf01321294254805900b60c3410a8169071a218c15681bb0ed22fcc203803d04990266047808b006e0244049c3ef0961024653780368117098c01b808f001a17e40e782170122024c04c84ad094a104c045840705d209343e68945128e005c1fc8b9c811700dc04c84a5095a098c02880930bca175c04785f903762b7c1c5889f22f2022c322409984c602440288093039e085c01b85e50bae023c1d684a9021645e4188838b03760ed2049c037011e17e42fa80988123098c01b808f0bf217d404880930133298433840938066074471a8e670b8a3a5a048c27705e1022e0e88287011e003c004800d039e022c10b8299119a251c28e80b7049a180412f408b806e121c0e781d1004e29dc156821507260c0413089a511a6020c15180db0cf9015e0478033001e00342fc81d10bea19b43388b1506ee0cb4390819303122df4670405194c200da027c6150af500de0278057033a00dc0288adf0116024c0f4408b8baa49dc04e4051811601442fa85fb0122015c01b8ad10dde023c0ce85f90cee16cc04982fb03d1024e12380568117015c01b804f16a2091c0b440378116013c02b808f033a17e40e885f502ba057c0f48099050e2c5401b85cf06ea19b415581cc806f013c0e88099162a0a1c0ce808b00ae057c0f4819b01220144081808f0bf617e42fa809d0de619b401b8191026a04dc3618aa90b66024c502907a813302442fd80510bea0674045805702be07a40068099001e02cc0c585c10de6023c2fc8677013e2aa434c811301a62b8c48540b3833a022c02b815f03d202640c8815d022602442fa85f90306173c0828be7013e2aa434c80b301a603b43888101121503b604889a281a7024408189a8816702444d5409f833602440478051009e16cc1354099833a022c02b815f03d2057408185fb026a068c09b86c3013205c42e781050b862aa41504099811e17e42fa809d0cee026204ec033001e00340e8830b0b822a2a04cc1030bf61b0c028819b0122015c2fa86f3155216cc0e2409180a2015c08185fb001e00342fa830301320bb441582e70dd20dc42a78ad1031204d409b80908133027c02b408b80a2015c2fd85f501160c4405940918d861db2045c057033a022c2a481e90a920ccc8bc814b0321022e02b84fd0bf6040c02b83110d7a0bb402881cf0716052c184830d013a024c2d98e99201a02443da405180a2015c007819d0a8607a42e4800d0b7a064c0a5818b0bf630cc8bc84d123ba1482028c00f033a015c2a181e90b9200342de81930296062c1a48a0f011e17d42fc85c7006617b433b805d0bde040c2fd879f18662142027c057011e00cc0ce800f00120034027854303d217242de897b0ad5013e02b808f033a0024027854d03d206dc0b280510116003c8bc8167029602fa027c057020606742fd800f001a0264027819f0a9e07a40c881b7032617040698aa9126e2b42069c009011e15ac2fd85f503321bca027c0570bf617d402780b38dde1ba404fc3032515013e0478009001a027c02781b501cd013e04f836f06ee013a04fc099013a0bb4027c5b3009d0276019800f001a2b845068766809f040c4d4809900ae17ec02789b113be027409c86bd13ae1a74048409d93be17ec35f8212809f026404780090bea0f6402b819d001e00340e7816f03d206440db8165013a4e340c9804f0ada24fc0ea91ac8133040c059809f013220ac4d440b380ae023c0ce8009001a039c0db87dc813f017404783690522291204cc057033a02640db897e81330744019808f0bea17e42fd809910561bbc04f867706d20cb41a3834900ba052c53285b300120f6402b819d001a037c2f6852502de07a48bc81690ada4c2c089821d13be24544c7869f15c5027e047803300122b8455585ed0ad5026602b808f033a00242a781e901da06dc2b58369148a197c41580570bea17ec6274057839e02640cf809f00ae085402ec03303a2034a02bc099033a015c4388099033e1754385809f0132067c0478033033a17ec00485f5020a01742b580ed06d217b4522865f023221a202ec099033e0414004805700ba027c04780b3006e1f440858407051d02ce04c819f020a027c081808f006617e40e8855d01660cb41a386428167002402b805d013e023c1c6836702120ba449f40578132015c05940ed811e00cc004800d0bf217d40db80df0ad60da42f68a450b822e6a059c19d0a9607a40cf808f00121c2c3c383f280af067404c854b03d2027c0cf8103011e17ec0078009001a17e42fa80570e161c3408280ed01660e341b6836706d2311c33b86f30d1216f40a1818a816700cc2fd800d03a20cb4059839506920d1c3618c47075202aa076c099033e06742a581e90e160414386809f0206023c2fd80090bf215ac07b80fb14ca27cc36183a90c8d027e04c819f033a003c006809f0326)))) (q (q (ReplayFast.packedGroup 6 0xaea22ece65237239a222cc60120b110ee77b91b91df5108e3008e7c883b180477b441b8c023a4220bcef7208639f4208c3e916d5101e300907287f307fc3ae43c18c060f021fbceef0bfe3bb21f8c6011e410c2e301830a87df180c7b643ed8c023d6209cc6910c1204e21f5c0c720e10f5e300906e878b180482143c18c02420a1dcc60120c90ede0058a28814749c457d80a30ef10ed628090fe87530c5454743a78a06453408491408743140c93a93110f9644cc8a2916c873b140c3eb43938a0635b21bbc57924e20cac2f087790c7e223c1bb872e8723180480b438d884e49c21c3c0690ef90e1679b85ff1e650d9e1b3931086ff0d4c7ef437b9e5a11a479a43799d9211a476843759fca16347f043739f9611a47e94371a61e3f7a1b6ced100323e221b5c67f1c2600547594367a20e45142808d8886cb3b1c0098e4c86c3004c76a4359841a39521abcec700323dfa1a9c5ff1fc50d4676480191f0102860508238869700747614347884e2e945bc8553087a330a1a2c6011d790d0e16590dc867f18047d9433d8b1a3f0219dc6011f2d0cde8a2910701650cd63008f408667180c785432d8c0640d2059c0b317310c463008e84861b1804815423981de08e2185c6011ed90c263008ede860f180473242ff80360bfa181c6030c02415a180c2db1ce50bfe121917e85f7016c1d642f180f6302431c42eb8c023bb2174d17f03b202f2173c2e703db32c4214884503da436a173c0751962445c42286650ac10b8e301908285bb180484042db803e0042168c6011e990b163008f628573138c22e42ab80ce006c64042a984ee0d0a109c0670036084a153c4f703090a8e3088654854310e40d8429d83ee1fb414dc5f30be244148e1429989ce4772135d33904d61e8a14ac06d052309bc601428f84861832144c439176109c627b821907620f6c20c8c0e84d713ec16242678892447c26a83b684c30564631915a84bf1414611424d8ab63202123c4fb0aa60e820b1c62d02c508c61d784ed229d0886137806d14c50876039819e842b450c85781d926b5084e3c791e28013002458e41d5801211aa0e8c0091a25073e0048888838b00243fa41c380120e420dfc009241106ee00492d883730024426417f801205fa0d3c00924dd05de00481768347002486a419f801228da0cec0092151066e0048a548333002488041918012428a0c4c009217d060e004919482fb0024535417b80121f4a0b9c0090f3905c600486b082df0024435416980120f120b2c00921790046004801082c700242fe415f84862fba0aec50122562164611414b889211fa0a3c0091549050e010839c80bb017404141398012462a09bc1dd21b904d63478832825336943f54119a3f20efa085c62304aa46dc58d410989aa2c8c4184105851218845e6410389aa2c8a080c50301eb10e488140f38dc23802076c4350755038603c823a80ab0b6410c80551179036e28191bc818b18241f480210189034e2818b9e8123140c04840cf8c12001c062c3d706fa146402240b7a5de0b44059d167247d027e28292b7229207d204ed1e922ce2db204cc8a921b9024e10391bc812300540aa8040811f055438d408387fe132c90b852905ba0f6202ec5170a26143427385a10dae07a202dc3f10da5016621e8d5680af0ebc20c83db154d01461ee91bc809f11241378794807b3464542403783ea1fbc3d287c9180e48bc95b403394320162007c5490a8a0162006c303152500260068009001e00dc02884a50952016c253804f007a175c04785f90bea015c1c682a7037625f433888d10066101c4244057806e0144004800f094a12a402c88bf00b50036004800f006e014425284a900b2016c186808f001a073c41380e080a302440284033807a25f426088d1011e25d402780370bae121c019889f013e11b448f840712de16e41184051806e003c028808f0125013e007803d006e175c0478033001200342fc81cf03a217d404c804f094a12a402c805b061a08541c6805d054e25bc070867103761da4203889f1eee0c7c7a1404f809e020c01e85f9039e07445648972809f1064047800f006e024c20c8090801f00dc53087db006e29cc01980370bae17d4047809d0bf219c43368acd0bca17ec00481cf03a2003c8bc816706220e6c1c9814b06120c0c377804f04c21c1425280c5001e00dc2f281670bf61852027c0370bae00cc0ce8423073e13ac3e2400f811e17e42fa809d0ce202cc368800f016e24fa007c00f0bea023c2fc8671006e175c885800d03a219b41bb8033162a0cb40c9819d0bf6042c2528413009e015a05bc08f0bf217d404e866d0ce20ddc0e880b30e4200dc05b84a50c8902ce01b808f001a17e405980cf0826129408580b6819f02cc06980cf039e00f401981ff040e2e2480240d381661be4067806d019e034c01e80330402287c5ee40d3807a00cc06980ce816f023c2fc85f5013a19b401e8033019e02dc069cb891d2502de01b85d700661dfc05b8593134902de01b85d700661dfc30e8593133102ce01b809d015e023c2fc85f50ce2192c243894f119a0a8c05980f30f6e223433e40b3919a253c01b85f9039e074408584a509262b2204ec03714c2073c10b803d011e003c004800d03a2027405982990a3a0a1c06f829110c624fa059c1cf042e00f401b85d7011e) (q (ReplayFast.packedGroup 6 0x5c721458780f200440118603054e415a1f8c047060201e416d86030b0e07fc2be82cb0bc21de4131823f07e207ca2becfa30afa3efa2c3ce731d1e15f609c845b0a310d163008345071a180c838818509aa13dc7d682cb01a50d160238301071a180403c834320850c063008345002e006c180804700ee0b6c0808e1c868b18041a285890602180c2c390351f2e0614165856189aa034a251d0330b1a40da1a2c60106020e3481085611cfa08a403281011ded0c0630080470602011c1c684a30ac215f40d19017068a39ca2bec047071a15f42514587854e40d22bec5891dbe15ce03381368ae3019c76f45618a7a011a251d0212086008c0b28ef700ca180c838818509ee128a2aec02316990cce1318a4e8603005c199806f03460c02199c017003a006c7768e1d1d7a1a1c199454b9dee062473e45439dbe0624732453d80ee0b6a292d145219e022213cc80304f112ae8d9914e842b08543c044538e6e476438d4445889209c221dc23f062a1492044c4490112498a14ec50504c60a721f8d13b03cd06560ca92430fed08a600b82288797140c1d1c3fb17390e76281809c868b01b411443438046004219dc1dd03e90cd6224826f1ad90c2603b8571036e062a166c55307450a9613181ad0ad509d63018e46845307fc5ce40a98e5631843984047871a011c05483ed021a08a40368275003a0fc213ac34307e108a61f882cb0c020aec7a0821d901242ec2f041d780da0d0a054c04703ae02a4236801d021a1f8c19d40a9a5f60e340eb80a900d61f8c23841d7808e04340eb801b003a0d120ebc38d03ae01ac031841c83af4bec05440c78c6246fa054c38d008e043413a84a28137006c00e8eba808f0a9400b804704fa0a9400b8047013600742a5817b00e215f425883ff02020b1204dc047054a006c5194047854a005c1c68309043a08a4038817b018e075c04d81a10152011c73d41d7803a075c7d58fad243a139c8dc8fae818f0e341528309043a08a400e8001088a112c063809b0a7a40ac8dc8271205d031e225801d018e0d3c25540c7803a3ecc23e80c68453007400d8229059a2bd40eb8ef4859b007400d81d71d7108a619a844b04522bd47808edd0bc2098c8dc8cf526ca3c12114cebb069e3ad210ec2a508da0a94184839d02f6005c00e801b043a026c11482cd1cc618c41e54229854a0c241ce801b003a005c0bd821d013614f4114421d8ac20d3c10e439d88da005c00e801b08a60e7457a8e1a873b0e7403e834f033e3baa1cec3910dc63b72184c30908da0a92184c2a5071a157421d844b0ae60a942ae838d08760c240bd8017003a0c1c22580710a863e5c100839c88770c2400e87e320423e4c1008503237246f49b290248613007400d843b08960c242b9c5e104c60e4a21dcedb1dee3ae42f0820104c607cc21d87ed0a0613dc591455d854a15743f1855d003a005c0bd8561034201c402383068ac338ec0108f908abb006c18485e104c607dc3f690e303ca0aea229ceb71d6a158470844458aba0d3c29e8faa866b3b6c1a78ef485a31114229853102d90b3672f834f1ce10a961c682cd05a20a9419a83ec89fb3d8c57a8f20866b15cc2c48586854b0a942c483ec854b0fb42c583350bc21de430082a51ede180c2c684fd1ed9162e280813700ce0fec1008f410fc63aa22c3c6031e7e1ae47a243fb83ea1f5c3f783fb10bd0b4616885870b1301b409b4587871a0b341f642d1859a161c19a82d10c020b3440e8f6e8b0f0b3436383350656178430186010f5e3db2166d2fb059912761368c0285eb36ac8e042cd871a0b3417a4321a0562bd47cb42f584ea0ee41a78470859b13ac174827505990b1e0358c0284eb01ac2ed87ef101e1c3c86e81f5057e07dc16381fb0402098c13a85e10642010c6c3881705e90b361c682cd00c611c430087e31ded0fae81291b920410b3686e82cd0f1a1fbc0fa849d09460fac10081ff0d0e39f22becf1d033e389a2b9c34f0589158603e819e81370684038809a843b0874720455d80e23e4c80f81a1013715dc92e87f701361f122acc39f17061f122a8c1ad25f90d3e1a7925c8a9f199c13f44fd89fa0a2a0cbcce5032502a60d0807104da112c0548553032e1f122a5c07102f6150e0d0804796d610e402380a68a7b0cac2f087c50a7a02fa0cbc18b062a065a29ec571221514b60f187d88a4f188c8d08c39083219e48ed45259ace486c8d0451d80fa0cac2f093050ef1146639f868d0c460cac2f08a2d0e5a13f43b5450f9ace31841d144fd8c461a3439f8c6489e300840bd44eb8a0602e219ec33d1f79051e7d18e4309be3ef2085c439149e095408581470cb6466a270cf6b0b1a3dba26fc6070285134e30392c689a345c40fa44cb8b0a0aea260c44f154112d62ff8f5089633c948dc8f208013181c00444afa266204466c41378f0242bc09b81f489573e5c10091b90fae3e6c253c4fb2671128e30083431f59127606390428933180c83844938c023e8a23fc25508722dac02385d887973a148dc8e8702e60f2c10c421d9f42087475d447d96761fba114d0150eea1a1c81591b9205d075e1368b3b0fde1fec9d681d7045111e62ff90688153112c13680a888e31804810446d83c6077c5fd446b8c023eb2054c0a92556075c41f90af2759119600b801b1c3a46e471041db83b6) (ReplayFast.packedGroup 6 0x87414a8ff6811b1304016808d1ca613c4766421d8006013c2ff845b1ff1013e0018fdd008e08747fb804f1f9e0a841998e5316963cc459d8b4b1e621fbc87c43338892004c3ca83331d990a86001804f1f9e011c1508e5316960b26798806b25810a8622491730f29013e001804f1ca603f47988b3b04de11243f7887f05464d6a10ec0031fba011c164858d1ff60a847e7821d1e62112c0018ffb1a8a3b3400c8f85054e465c7fc421d96960872150c00305423cc4171c47d23810b2600182c91f9e16347fd8afd1e6202e628580b88593000c036858d1ff60a8424e8f308543011c001807705b608769ae8e5281fb14f4023c003071a011c07e8fe9043a3fc4001838d068a482a10ec003071a03f410e81391fb5087607e838d00063fa4023838d0006140c08e920a841b10e45b583b107b613541da40fd821a011c00180fd05c608341648f8902723e3415091dd09aa08740ab42a180060dac2ff82a11f150b2602382e305920d16282811c8593011c07e820d0006006416480c522fa10e476a420d8006134c5c6860709a6000c00a814304190b8e07e804700063e1400a80191ca6104476642c9802a056e1b582a1041903f60ad80fd008e000400182c91f024a3c133c50304cd0b26001811d0a060d4400182a106a5056e07e8047000616340ad4225824a2e620add3510a420894013811d1f023e3489588590996161415f8331016620c43e388810e362d7c36682fd0a76056a08ec11d173e12dc08d8dee844b0bb49a8821716ce081c5178e4f1cb6047489592ca81fb000c0238fdd000203f47fb85250fde07dc131826f0bc21dd207ec003008e3e1400c8ecd002a394c7ee86290b1a3fec29082ed0a161b2408e8ff9184213cc27680fd1e622af422591451ada46fc1368fce81fb001c00580f7229e08940db805a81bb118c8e94047821a011a063c5ff1fdd011e001838d008e3fa47c180c71fb6037472891dd018a050c26a8ff10be2181c9b581571fda441c13791bf1f9903760038207006e027c3048ff0818f000c1c68f8309d6140c0488f2f053a394489e83db075e0c0426a8ecb190e21740329107018e3f32023c10d0006011c06e8f8501fa3e04062814323ba3e3430384d502ae3e2410ec26304de17847bf40fd8a060e7403380f51d650376023800301ba0b2410e80fd05c601ac0368f2b018a47742f08f3909aa098c0ab40fd80063cb403580fc843b0374164804700060874171806d00ce03140a191dd07d217c426a83011daa32147634301800e12aa171c003023e300c13185e1018a050c7eb860705224022164c503053a44f430b83a2853b20c485b87c70a65087600180fd00da019c7e587e31d9103f6001811f18060dd4131826f0bc23f2a06ec00301ba3cc40358c0304c609b42f08fce81bb011c003800b00060374062814323ba45f41f486070b3617fc7fc84ed03360e6407e83d31742143a06ec0031fba0374001806d00ce3f3c3f18ecc81bb1e343c787890fde20d442387c7000e000c0448ff70b1a3fec22981f4808f000c02380dd1e3628bc2ed92a281bb011c06e80030e1e081c0aa8b9d171601ac03687ef0fda3cc43e490e3256e052415f82bb09fe0516164843e808f011c5178003173a01b40338f7f0fc63aca023c04701bb000c72981451cb603747278503073a440c03384391c25051600185ff1cb2047c0368e4d0656178414e804c823f141486e90ed023e47a206ec0030b1a207472b82951c99011e10b8207015e001c005870f02aa2e745c5806d0fde1e943e087c9180e00ec0a6814907b603a40d685b5075e037426a939b267a29ec16482ed10c60dbc21f858d050a0cac39240038c02000c00b801d00360514023821d05c62bd418042e382220876171801d054e3eca096c2d71561000e0a2838d0c0204b4001906520420656088834e8007000c57a812d0c02051481585e104c6300c03387e31e01000e0968601008e065403b921d022213541a78f970596000c0338b190a8506560968601028a3ecc10e902a825b1624300838d028a419457a8601071a16247d682cb028a41940238077243a044400184d500ca2c642a540038f121f1c00187bb243a135492e84fb05960654096433d831238f201dc15500750c0675e81891c85051e3018fbe828b18041a2814709460c04023870f021a051419e82cb01a60aec26a8809163e0eba0a2c4a3015e0514104880903ba0aea251c503089242b43eb81d7906207745b441478c02011c0578301068a04340a385e104c607dc3f690e31a160aec165857c828f1804387852d028e0cf4251801d03ad051e29682090ac207fc03681470b0f007409b452d8b0e14b48fa9017206e280c0628a7c8b0f1584296c06d04de14b410a4561a3ea405c1658a032592477c53e42098a0a194c10484d0882f45141f8d10726cd0d161a283f1043b0b2c10e82ba87e318041c691f306010f2e12a8288868b18041a2801d00360c04003838d1dee05bc7d643458c020c041c69021021a3eb416590dd057601944078ef70f8210e41d884d501a64cf420b42a18c460a82180c601008e0c0403c82db068a006c00b8d451c390d161f883450ac207fc1e54561808e0c0403c82db0ac2180c1538e8e8ac30fc4023830100f20b6c72182cb0c063a3c2b0818487e31804023830100f20b6c2c383f1003a))) (q (ReplayFast.packedGroup 6 0xb4e0338098856f3c2c3018ece8533300c3c482630f8e490c2b5424fa00e17fc7ff4241856e1f620e7d0330bfe40ea004c1cf001108ee03680651df9037601180dc825313c41a7405d8e92163a004c2d3001204a411d8f3d1612017211dc00902523d6411d8f61175217fc4048f5d215e0a645c58e2e847704a40048f590482145a041c01301310026004805d01060ccc127800901060ccc3038143025214cc11d835b0b8a40947308f930ee22e2a1adce8320523ec483e801500d22cca11dc3c71cfa00547d640838012020c094847d06b608ec83d85ff20e50d6e004808302520d6c23ec05d161211f211dc05d17d608ea23ec009025211f43f6888121c6017410e82bb2052408c70084fb022214cc99c84e6801300240ca812900ba090423e90b125a643041d544e79f260b3c812447da1f2470481143c7a0ea4a0481043aba04a17fc810405d85a60eac094805d1fe219ac041405d82520eac7f580c70d8e12cc8f8805c87570b4c00180830252044424c805d80ba139c99c847d0a1a144c1e383ab03d1126630084988b83180483a4565818e3faa29acf590a2f17fc7ae44cfa0ea12c62ff907c870f0c7c1c3447ba1f23fb21f2c0031e5d0f461e880150032387a094c1290d2a044490e857709ba14d41f2936e87a33afc0098e4486d70dac33f8017003a38421d1c5ff1dc50e2e1368a46843b0adc11341298252020e304851701061a4c08883a31c1a133c00285650ada137410e876d07ca0f444e58769240e0e2c38643cf90ee0ade11f92d282530f3c094802105320fa4371814323ba45f42f8860709ba00cc15b8581254d04a61e7812908f6041429984b11c1e005474e44b18032004c71343cf82520f3c1f48b6b053211ec37184b11d3e006478d44b188f6007425843cf825211ec1ea83cf0b7716ec714801d1c4d16ee00b80151e350f561ea80170036383a1eace2900263a7a094c12907aa00841f491dd0dc645f426e80330ac7160496943d585da04a423d83d5020a158c71280190a66392a2b1c013002a00b478c8ec509d217ac30a83af0ac61a3c7878add14821bdc78b43d5825204141ea445d8bfe3e6a1eac12908f611741ea85b58d1e139c088802887ab14cc1ea445d88f61714009801508ba1a3c30a8b091d691176299845c8b2b165471180191c91165600980151d850f560c18019034b38742ff8e208307390c2ff8e468303004c00a845c825311ec1ea80010b6604a4805844f04ee43e43f78181219e0304260802d083245f472e41298b8a060c01081a502520f3c294ce5b002a3e320c1c1110306004403e8528825317140d283cf0b2a00540948e568b2b35147bf43cf89d217ac1cf8463224616520d2c1110a520dac03e84e90bd600442ca83cf034916ce0ef81e516dd117676085ff1d790f5623d833307aa117428845b19dae004c72e445d8666171422e8d450b5b3f542ff8fd088bb1174294cec706ae004c3718e4c88bb0444303807d002200840d2836a87ab0ccc30380170a520f5422e85a39d2646e474d445d802e17146a2845c8a53050c2324511a01e17fc80243d58c0e00841f4852907aa14444e545938c023a4a2a5c7ef0ff64a5223dc47b01324b54584853a8a2b14547b84241a42e139c02e83af24da12941e382408a6714cc0d244c980fa3362127c24f0c0e29a40a1867b03d511ee2a584c9000611ec79a8295032a3caa2c5c06b089e49fa23dc54b099201ac001858b0bb64b0486e8631237e131c57a847b1f11162e60192c10b15164696090088a97002426440cd8a96180406643338d1e181c1ff85290665132626485910b263cec79982991c522e2c95787ef1e561e346a285a180ce3a7a2c9c68f0c020a6430a912f14063c822c8c4c90b220174303860100d62e7496082070532395a2c8c3b30b4216448b0859306e1168602e84c989920dbc30486070b4218042ff9007201e04a480645a18c1216448b090030b274014094c44f04ee04a487c459180d604da12cc25915a916268028fff24263f42264c4c90b120dba264c62109920dbe287836e899301ac86e8b9d1806176c3c081f903ba09b43f791a70b2617fc26485908b2715847e845919cb22e2c800458b84da3f4a2c4c06b2582176c3f791c1026e3f4c2bec6270ac301f42a1454ba01a17fc801454399f63304601453b80ce01ac0368ea086670c3c19943ab885e0eaa299c5f30c2906960a184e90bd6069493686d70ffe1652297c43d0a5d14b62ff8f788a2b17fc7bd450f8bfe180479b44f18bfe18047ea44e58bfe403a269c5ff0c02401a248c80f0ff60c7c63f40a5892202920d2c5dd03490fe60e983f8897b1ccc1d644ab884e1d3a23ec4e70b410d56213835488c70434621441f883e0ec2229cc35165d0fbe2ba86e487471a4c595405580aa4c521bac42719fd02fe08680be869b182428a4283897a0a0a169c2d30699000e0e98002837b127c0de40a58a6202920d8c62303610cce088833286df0fbc79941638c0e058a1a7c32d1fa10cce61585650a690a8616588a6834b04440d284e4843b07a40888565099a167c580408d804618a43038bc50cee00d43aa934a809f011c001804f043a3fdc15082c91e62113c13b8001000643e43f78181219e023406042c980ee0d0a150c003043a3fdc164804f0046000c1508fcf00f2011c00842a18006) (q (ReplayFast.packedGroup 6 0x648dd41a780fe0c1c0d38e56860f01fc183826d1e6a134c04a8c0916f2445c1b6843d1da2019499a41a7834e28f2191c07f14f10c4603f8a3c860f4d343ca4301884e485a172c07f04530bc451e41a987ba2db205fc071086e06a2022c0e7008a02fc114802308360b94035891a85cb005c001878f0c022184423909d05bf13642ad827d89aa0b7a114c0bf008a08a4030841b03fe180407d8a031f8108a611482e4817f000c0738045060209f401182090c0244bc7b880671406156c2688c691d523c840d68315017d09f6180827d03fe280c104860100c2019c036830701f63e5c0648ebc860f3aa40b78f2084fb039c1808045041201b413e8311060e05fc300922d1d190c460018592860301ac10442e5808a106a16fd183076103ce28280f2855f487c5c742a180ce01b475a428589ee264a11dc06b007b00f4640423990c2308a118c06700da3852073c009008a045c72980e71fea2e2c3f78d451d9a08460338bf6841f0c8c0ba818a841316cc09b4117822e005c004804507f2180450186031f66420c27b83b1087215cc78041f180fa03ee086801081cf002402280e71ca603ec76680131f9e01b47fa819b840e2e7207dc00901ce3f3c0228e530336005495780fa833700240738fcf23ca068c79885c501f713c47fe40e7808a039c036822901f5045e02280fb80120c42073c0090619017e0108009008a021c1f483af075a03140a184d50b36181c584805f01ce002c086800f0b8e158c1078301050a082c2a48b350422096c1c482df03de08fc07d8117047641e43fe939f2285045e38f826f02ad03ee8139021246e4092073c045010e00840a18b0900be1e64073801100c2181c054821d1eb5039e0a1860707d20ebc26a80c5204e408c3a6815680bf00841f483ad075e166c0a185f11612181c00480c5203e4194073800b021a171c2ff821d20d23d5c118805e81cf002430390650f323d5c11385c525ee17fc11f906d062a0abc83440cf863e0e2a043c04500120fa40438fe91fd6039c7e680fb075e033c02384d51fe23fcc18f8bf881f700247f483e90042004403b8f2f04da0ebc06284d502ae3fc2073c0091fd20fa4010807d00220ebc067814309aa3fc42f884af10c24daa043c3e9008a002404380e7075e033c26a853307722ea44078601220e4dac83940e7804205ec00880770143107417f83ec810f0fa402280210012039c07d801108e20eb41d781430b8e003c2f886070772028411c808681430c0405040fb80fa11c2073c10d0432004403e83ea816b14143c4810323d102a613780e6808b02a40a1860707d20ebc1d6859b0832135400480c50042011405a821f01f6139c03685c3048209b47b582091ee9039e40681f0816b050c30383e9075e0eb42cd841909aa002406280211612039c05a80fb841e01dc0dc87990b8e0c04142820b18be15241e98b35087a07e40fa87ef219e441c200936b0665039e95c903c816b0fa41d68419075e135406292d30b020b940fc81f50fde433c88384c126d63d1a022c0a90286181c00480b501ce087c0a1860707d20ebc1d6859b083200240628021041e01dc0dc87990b8e0c0414285d3041601142a483d3166a10f40fc840b21d220fa073d2d3047e1f64113826f1ec902d658480090286181c816902b0be20fa41d783ad0b36106406285ff0a1a40bc79f823516d6017a054c0e70336137c10f83e9004202d403b81b900220eb41d780cf0602050c2cd85c709aa003c07d80a9050a033496481570a0a2ab413782a1201502d61f480c5075e45f426a8117019a055c282826d04de02d20cdc4df01ce066c11cc02107d201dc00883af001e03ec0a185f109aa0eb42e3859b03720c04067823906d232140664369804201dc00881430be20fa41d783ad0b8e166c0dc8301019e017a11cc285025102a62f985f10012033c1d783ad0766000c02380a906e240043318f8683370fa40108143075e45f42f8819b00fa171c00785810472021a0cdd17d07d20ebc094811796d600ca073c4df0012039c27883e90042045c03b81b900220eb41d780cf0602050c20c859b0b8e0bb42f8805f019a174c170820b008a1d942a4854707a61c24261843d153e21bc08d89f8822f00241f483af22fa2dac0198419022e3c047fa82ff1ec5045e269850d0a1d039e1f4802101ce181c92984730db22942073c3e900420ebc8be859b028617c400480c505da13c41b4807703721e642e3830100be033409485d304160b8412980450eca15242a38c3d07a61c2426186d5153e045c4fc405f804206e403b83e909da0e3c0cd8399036e03ec1e980e7050a2ddc1299247187a017a1b4c021028617c48be83e9075e08d45b58033025201f4043800f801e066a142c07709da0e3c1cc81b707a6039c5bb828507120da461e818c80670fa4010868709da00cc254810707360acc9248b348b8f1794254819a8b870c7c1e7411f8a0a047408f44e784de0902104c2410a0a139c137889917a208221ecc7351085037e03b800907b2037c0db934a8b7b01ac0338ea68ad7011c7f9453380061702289c5ff20f502a62cd84ed18ba1cfc1c783d30b7a02a2284d3730a124372046c477011914363f484c089e3013c0018ff489cf204495f447d9fd62e2c72843c78bfe3f521adcecf040e384a1a7c23b204e0cce03680671dc9) (ReplayFast.packedGroup 6 0x411e8057089201f40088253048e08d423f8335025e139c27184dd187a07a42b6818b035a162a123c28b06d508f60008057038603241b540f5801a01640ca80f4834f0edc1cb40f5827a08f402c800d01ea044434981a702f611fc14540f5801a016406484490222091c0338569022201f499c84fb0c4e03d2123cbcb048e320211ec13d047a1124044806b06690bde17b8b3c834f0a0c22483f5034e0bde5368c80850701ac2d0423d801a0a0c03c80c901ea150c285823c8507189c006423d80ce3b5209ec059027a04447f584c7018d04f611e813c846702043198232847b00343198059010208ce0888575081104f60fc8ff31fe204f47f8800d0c4e01e42bb41f9801a01643138368827b0ea457541098c6615d443e82331b2a120c58983ee81df18cc12a842d149e03bc5fa40f5889242b411e8d6c80b3042402c8ff701ea3fb4281813d1e6a1314141900a827b016407a8ff702120a0c2818fed201609842ad8c2300ce0fec8ad813d1da207e41ed930b1cad0a4e366829305ed042602c8ff701ea3fb428183311e6a112c2758abd2282047408443318a06003410f80af00f20b6c72b80391012216415f82bb184612ec198900b0aae10fc2f082630bd103d602c85631fed024e19b889680b3016404980f504fe003407a86310a060f748569145237d0f760238c3e81eb003407a8fe90c4e0f747988b3b237d0f7631380c91d9a46fc033852481eb0034281862701ea103408683dc881b4b7c13380671dad0f767c191bf07f2441c5dc40938016016602c80931e62115487c82770fd633d443d86550c1e3fd2049c059001a158c1d491150aa614741d4914d106a44cc049847b1e5d024e96f826700d63cea02ec0131d95016602e800d00b2024c1c4c38d04ff13c47f440938d220bc4049914d222a20bc2a9887b0656178432b827e80b3003403c82db00b2394c1c48fe908923fd41ee83bb106a44cc5c5438980f24c443d28ff5240230247c24059801a01e416d850300b2024c20692df1cba0e24802440d9ca23fac1c4c2070fad024e281807905b611247288feb07ba024a02cc00d00f20164006807916f10a8e1518a52851710e45b58255149e2ba42ec416d80ce004c640412196f2206c1aa875109050356319808107120e541458c0080bb00342c0805d01aa1c3c10f8ffb1fd2142c224920d112a2ef4416882f10620c5488c90e311020aec36786a306621d1c3a58ff90d1a09fc2a98b2d087d03560908ff10892099c88a806100ce01ac2a98ed51e720cac2f0819301aa05ea090c5030c621c3c090844908a2110c1d48d4b1a8e01e4257883510c2226489e8c8709761b3429b816c824320b418a807d02410ea622484551e5d048688a85512325017602e8ffd09a23fea02ec5970b26048403c82ed0b2e140c02e8ff3089244548c9882d0aa606b41d4405d876614843a4805d185e0c542064597a0224b7c7f8459388aa2bac7f9806b04cd16060068377001a18cc04085631ffa3fec2bbc50b1c0212bc44c4563801a14ce31980810a0649d489988112531069e0d385330b423cba0d3c1a717961124797455998aa151e26a812e824304847974533967a018c76544d380c63b521b3c63301020d9a215cc2517da15bc215405d8a1601721b0c26d24bd0cd679d8aeb1e710a3618a92f6834f11545e5400d834e04440d3800d098e093a143c761167d0a0e0238ffe834f00340d38fed1fa601b47fb8283021a140c1ce80f506d90986281855b04c10a0e0068ff71fa6069c7f682830a7a3cd4225826d07250a0e0068e571fee3f4c0d38fed00da140c01c90f3101221643c08f89057e0aec009831505821564768410982123e22135c2830a4617240c5414b906a211c636412182963cea08dcff90bfe3fd2018c3611cb500360d38031001a044408d40898f1e20d44238088823716b47e683ff04d605ec239400d8a6601b42248031034e0ecc088854703860a3402b826b05c20a1c1378baf24262ed419a844909a60484092811b15de2f6c0068a9a8a8f044403680570ac6484c19ac5470669158e036826b09a6005472c83d38ee20f4a2a3c4fb24ba3e3a269c44909a5015e2748057076114ce01884b3034e484c1e98ff323e21fb457a857721c63e0c3d192791fdd14362e28ff28063069c0188fe91f9e112413783d319ea1fbc1ed90cf1b6a102a018c1a700623f34224850304ce453488a806100ce2ef414e85531d8e06b47bf9293264511ce0338ec6806311cc01881a704de140c1ef83d310da42bc79780770bc6007c07d8f82806311cc0d38e5104de140c1ef83d3104603d43f780311d9601943c644e78f5a1eac417883f18d9134e036886f18c649aa268cfe908922baa261c0651d9511ce0368266886f00547c743eb8a02109c88141a9802606a204ec5010139069e1f5843708e63ffc180800b034d11ce21b8473095313dc08a447387d609bc1c68b1108e63e3c8028ed700fe019400c935f16f21e2c85b843d0c2e0eea239d21307d510de1c682b180fe0ac220ed0af0a3d106e213823288031a3c30a43f9a27a140c14e43eb87d63f3c03f83ed96f2016602c8ba487d70c0409443d384de07da005c00b04510ac65d2835508a60ac41ca859706e90d1e3c08789216e44141a3439984f6179a1b4c427242e02041aa875115310cce1318822860f))))) (q (q (q (ReplayFast.packedGroup 6 0xdd46298a2a858f03cc7fb42b381e6402a148c06507390a1e036826084f3006c00e8eb684e7006c00e8ec4847b006c00e8eb484674064110c5ff202d083e301906080b301647ee42058ae240820eac155111507261c88fca838f01b418f8ba9101e202c86790b5115614bc20241b18c0240e20c5d2b70596469c24a415b8c02425a078c50301e1053e03291b4805b00b47f0410985960aea079c64b005900ee03684c2805b0044016800900763f7c00486b906a500b601680f31146017a079c011005a00ec0ea8fdb01e60424796806b0c6201f43f1814586a2150a084cb4b008e3f7a079c01103aa3f6c01d8fcb01e63cb4227827300da00447ef85ff1fc606c42938419047e37da079c011005a00ec07e8fde8147109c0d8402d814600b408480f300d6091c96040f38b763ccc7148b8b0fde1e341458282814700b408480f3007600440a2836b0146069a0a2c14506ee071a051c3c3014505161c683e4805b0514084803b005a39341058f2b1fa2176c13b8684805b00b40368e551c52056c24e402d80da053c00a85bb145e113c139802d15ed053e036878d0f1e1fbc3fd887f108e053c22783390982375c11f84190cf2466a0a7c51f1e650516084803b00220e347978e511f9a069c7f580bd840e02f2084c03b01e60514084863100f204e43f1851906d6150c03385688213053c9898e511f06087c0578108829f0e34042414580ee03cc01d81451caa011c1a1414581e600ec9898023028a082c7e68fd1008e081c0bd8ec700ce2e720a2c0f300764c4c0428139029e01b416481450521053e7c18feb1fe20526103809e828b00540238f86824f0ad41c7814e81e700ec008810701e63cb41c68277024d03ce0088fdd1c9e00ec079821f015e3e04084c70f0bc2098c0aa90ef03ee0f7c3f787ed09fe1f248718149028a0aea079c011020e00ec7e5838d052a3f6a01dc011007600247c080f31e5a044400484c71fc61dc487c40f38076044429e801100760024083810901e600240088f2d04ee02ec093c2c71fb503ce008803b001204247f380090022393c083800900223e040938fdb0316019c079418b822200440048f8121ba055416184a721d9049e03c80090c6608cc1e68fe514961d2498884af0d1e05543e088991fc6455435086ca8213002409e40bb80fa0024084408581ce3fa201dc0bb0076021402f8633001e0fa40e581c9075d021601d80bb00223e047f38fdd010a00041a881271fb6156c1e58f2d089e2cb462a8843024a438c15e83151635049e21489030ace15bc17d40858022049c7ed8011010a3f72093c633002201f42a186391e5a12f403184291d9100ee05d803b024e062c02b836b01ce156c06485bb0fd22cb20c5c03b024e02ec0c581f981920a2a0c5c18b1c26019c2be418b81ce062c2ad8d5b03f20a0c3c68f330fde2e2a0fcc0e70316156c03e80230c4e085c0fc8609056a0d3495a80dd02ce07a41708a99007a10d4320933b00ce1694759835b0e0e2b920fcc56100ce48b476a418b9cba3b5c0338781200a42bc5c54127807602ec0088fdd020e00447f380858ab6356c796807d010a03ce0648ec8810b019c0c5403b8176004401d81a706d6049c083403b810a00ec05d80f31fd23cc4319929700c60e0476640f3810a00ec05d80f31e5e071e98b828b1d9503ce09380f31c52384c0c9c063252d049e319838081e7049c0798609038d03ce0798f3909a61642079c19301e64c5c759419381e63c6a093c63300fa3cec98b924704aa3b5a091c5bf0af503d603e820f0325021601d8085035e3fa2042c03b010a06bc7c18e51035e008c07a8609006e081c7f540f5835e03cc7f84085835e3fca01dc0111fb602ec0088f810022393c7ee80f50aa64a5c0aa931125621e943e087c9220e3f8c95b84b926a2135434591171fbe085c7648207024600ec042812681eb01f45d240bb802203d410281f900ae0dac08380e70ab6082c18f830518d21354294814f017616ea0a7c3af24da34dc15a814e84173dfc00a8e4c840b0fd402f8f811fce3f747e5855b063e0c1426a84d71fc60ec420c8c6921ae0f647f241f981ea07e410580e7040a156c1108d5b1e55082e0fc80f50046039c10282951efe39342c4922d040e3f5c3048036840b3f6472e806d0f02107480241f9802204f207ac01101ea069c0eac639062106561f4814323ba072c0ca413d827a3f9a0d3cfdb1f06017c00a8e50820f3e0400a8e4e81eb03d40fc81a6801f008403f81cb07d207541d783ad001e00cc083820b0566152459a41f9802207e40e5807f103604541c782b083f33f9c7e592811e59069e7e68f2f070e3fca07ac0f51f9a484c7f941958be2072207ac01101ea06bc09ed2131f9503d60d78fe680af10dc72e4011801a01640ca80590222015c09e800d00fa004407a8f8906da005423f8e5681eb015c07a8fed027a069c79a85a700b1069e02c800d1696395c00980151da23e240d084e921ca0a1c231413d80b2044402b813d1e6a003403e805701ea3fb4035800d0317189c2a1413d80ae003403c82db1cae02bc80580f51fda35646ae821f027a019c0648ed0827b300c67d8b9d06320c74101820504f103d602c800d034e07e202bc059001a065407a8059001a04f40c5823d02221a4c0008057048e08d401484e309ba21d40f4418b8222) (q (ReplayFast.packedGroup 6 0x109c7e640bd9fb2397405e9004814f0fd4018802100be029c1db828507ea017c05f40a787ea040a018c02108b600c423480a70c0e050c23e87ef05161012039c4af10c2097a018c0a7004201cc234805f048e18b40ce807308d2017c03588b308320a142d880310a0a0562039c46900be01ac2ed87ef02ae01cc80241578f1e211c43082de816b01ac086878f108e100c2ad80b52021029e3038021037e008404980a708d23f347f9805f2502017414281a6814f029c234805f02ae015c2e2820a82af11a4081c05f09fe176c3c787ef10c2211c081855b1fb23974324900482072e4420140a78042029c234805f050a02fe1b285c50b61029e234802100be13fc45984190bb61e3c3f788470806156c28f807397163972038c16f16d610e40d08071014e096425f402181260dfc0398021071a1592010c073004202fc127806b071a18a4081805f06d61582081c06b071a017c23940bf804201cc1c6814500be02fa010c073004204e4066810d0bc2098c0fb87ed0a0a040c0ab4021804201ac039838d00be04a4293849c804304340bd8021073501ce288807306c102fe2ef8b6b08720ec405f818e810f10d427a83b080e714440b4822d0ab601cc043900704ee0aa4596900d107e03148578e5923fe4002043c093045a05a4039808702db189c1a440878bfe156c0438fff02860aa41b840879ffe0adc72a844f02d901ce1168169078618b403583f5000a021c72c8013002a3b4c7c58073248e4884128910723da0e7a1e1c22d02d218b403583490785001631686070ab600121e1c3f5010e18b4303855b0bfe1494002c03d000a150a0b4c09306fd01d603a842907860eb488b816909aa2dd45c042b188d20ac2202cecb09a60c1c01081f11f0508b6116851106c31714094427181e60edc9408fd2845b08b42b2808104e2020431981cb06ab2a641aa427181263024016422d8aca024c234837e812705141b0809307123ff4008822d1fd22cec3f787fb101e09c47e7862d099109c61368480845b17147e7801103763fec9889145045a0f6c39b422d843232c47c283071d99024e1b08093080a1434138806b08c22cec7eb90030fde1fec1368649045a396c18a82350639110e2a9832b0a9e1782138c06b089611841388f8d0a323b5400c84428a1b0d840498405002218a40ce8360880b112c2a3850d0ba237ec202826d1fb11436035844b0ab24042202c0110c5a18d41d0d145063301f4910409387420d841c684051fe20e3434680110c523fac895880910b20afc18a809306311016008862903390e861d083610a8e14341b08743084e0fac76a84051166125400c8f8c8743004431683610a8e0e847f8807d09890e86008862d0741151e0cc801086c30d840a2838906c20e34008858d0aca1184066451982160042262c4af01650b462819145220e453489e84b705a212ea1b0c14502360d840a28311098a13fe034806b1f99131628c84c50ac90e8604083a086c30f741b044d39d9601748dd441b882e48821a4c07308722c6c12a83b10156191c2cf83490e890d861b0856500d613142884361823605161b0841b0d720c040048401005a3f9c2e28fcb0c5a2fac7ed806b1a8a051220dc36100120dfa1b0c01106c218ac20d447386d612742d6436180220d8431684730aca2fac2008d451d96138c031854289a300642a1447380220714239844b06c218b403e853701990d861b08693032200421b0c4d10d722bd41b08fcd2382439c269436189a21ae422584ff08960d82268c4d10a1b14347e644d188e6151c7ea84d124f22cec40745478b8a144229bc049095e20d2293c5250bfe39640098ed28a4b39540098ece8a3f40142ad8fea880b01a498642218442101228ec55b22b512ae21383b1075a302c5ef84aa85f728ac3a882fa8a37142c61b451980223ff48028ff308c240442ff8199201d130e0088fef0332130c7f844c58896131227fcfd71faa465c7e844e79fd23fbc7f58ff1246e459c44344e39d9600647c144d39fde49e47c144d18b4e3dfa230c44b08c113162818b408987161415f44bd8a061312230c5010a8e447a229c23508a50ae611a82b8872b180415b42b985720e52229c439094d0ae660584270762118415c43958b5e0c0421382fb076216743a284ab072a114a253c07304aa189c54c8644892b1e3c4308835165e189421383db0762135425c8553181a103a1cdc43916d601c40868285034205bc1cd8ad5014d02ce41a8861016511ee18f8f7085ef112c03582f688e704442cc445180c63b6a221c7810f0a42dc88c8c6c887f01ac225824c886f0c7c11542e78be20b9a196c601065910762fb8614873f118c97f839e825b13dc10c839f025a118a206c6030c0216d482b44098802411a115c7fb101e08aa202c40120310fbe00e80171c7908ae15e81e10455059e3b0816680a7014c5be43e98f1a4984407935884fb09f426c439b87362bfc8c043df8a9a0fca1eec08114790f660368ea481d71414700403f80c603ac01f43b781e6146c1d4405d80ba39421d4c0f31f110e5e0368472870f007400b8e4886ef00241c843758c06180484d43698036007475c424f81e6093a1a9c0f31fd90d2e181837e868740ac2ff902e8673007400b8e40866b006c1a5433185423e4a18ec6230d1a061439f8a2d071d0c662808a6685f7) (ReplayFast.packedGroup 6 0x9f418f92eb1cfe082c77c427d9dfe082c741427980da098403682671d2e082c78941238246414c909904e84b3412c90990448247041403682591de639e482f80130529038e547812301c509c623c9064819f033c28b838b0bfe0c7c83e40cfa0ea033c7ac42598ab61244867910704f9025e7b68ea91ee2156c18f84910d52488c867878d012e100a128d0470bfe410a127c239048f0e2c18f8b44847b484460d8f42847312d47a6414380da170a018c031084e22cc1584031820a08e402f80310296050a0e8c02303a1050e11e8343045a017c0a185ff1cd2020c7714143845a017c0a1860702e508f602e85c28287050c8108edf1cca004c0ab4239820a017c018814b047107465e281d1061e0f8434b423984723b9c11680831cd908e602e8515047a08e4258423d9e1e3a4c009935718fa437211cc26d048108b629d84511e79083600985088353156c86b41739e8240847328edf2066004c9544163a11e17fc84340c7a07217fc820405980420bc4010803b00f2031c313816300b23f747fa92210bfe45147fc821903320f6c39b8ffa82c700ec0108163018e189c03c81a90ab605cc10c88b3050a0f6c20c851d1d92019c20190cf244105ce31381730353008403c841b1fb505ce2ad837f02d300440108d2d162d058e010803b1ffa3fcc0638fe70022140c1408a4f1dae019c80281a91bb23972063c0210076008c0f8403b80420bc40b480c704320f6c0b1803b1f9608347e7403b807601647ee819902e63fea01dc285007622cc20c821907b613dc34c822d0ab63f6c18f84c2845b08b48ad8fda845b1214201884326a20c7c39a40c782d2058c08d8129045a156c063851e845b08b43df8fda845b01b4130837e82d33ff480284e502c63f9c008819902d1083628e8fcc8417004c14841d3863e4baa0dec0550061069e03380828337441c248419388ce2cc45a5418f862a146a0b9c21902df0f6c18f851a82d308641ed84f70226404491f850110624a4459141638042052e01181b8806329c498a8031055a2c1a0a2c7ef101e4a7209ec26d029644cc3c881f3221a377209ac0090811003e0ca800e81bf008c06f410b83a60e52081c36909c500fe009803e810b002404240c1870e14a205ec06f249d0236004808c812708f41ab407384f20d4202ec06907b100b6008802c808b074c022403185b222f2015c54503790086010802b1e62017435c803080bb00840158f3100620174795813500e60f347974073804200c40158f3100123cb4008805d1e5618b45f584011e36351474f828309a10176018802100563cc41808f2f004200c40158f311e76100478d92af0032485c21c8e9e805700c401080731e5a0044015868d071a0f9402e863102e60674153810b08863ce478d8e9f050614045f04073804200ac018805d0d1a058c79a82a701e500ae02e8021005603cc79a803100e6024c039803100ba008401580f31e6a18b478d8f3b033a3ce42808c2310b2218485b923f07b62dac05e407380423cec01580f306f63cbc79a8f2d0c0e00c402e862d033a050c79c85bb02ae018403940bd9d3e0a0c50540939e5e06ec1b38f38805700ac0498030816b1404257823881270174008862d004208640ce83db1e720e8491f402b80423cb4018802100ba00ac3438f2f1c523ccc103828505060f545ce405d8042017479680111e56024c1c683e50c5201b4018819d1e72140415381851e3613541da91e907b600645b58e9e8127008402e8f2d002200c40498f2f03760fac79c40938042024c78d80311e563cec02e8f2d002201b42ad81991e7214045428019041a3a7a049c031004222cc049803104320f6c459841900423cec02e8f2d00223cac2ad90d7107e42dc91f81991e71017602e802100620a9c079845b1e6901760108f2b1e760ecc02e80f31e6a0dec3038f2f00da050c2dd815680bb008479d8f2b00621a1c459805d0127109c797405d91661064010806d0ab6100c423828507aa1e3a018c38500430514010809300620b1c7ee8469010900c60a280210712051401080311fd212a40a2802101263f7401882b11fd100c60a280210126039c7ee402b89ee49b405a402181260084015805d00620e347ed806b01823f2c0168f810c5206747f283450f1e218405e40c1871a3f6c0608107046a0a3418e40c184da01ac5e98d1d22fe211c21d40319f0200b47f3803101823f6c98883071d92445c2148740818301ac0ab8d4506a102fe5c384d880bb024c0158021054e017205ec18509aa12e42a9832b1acd017602e8fe1027a02f47f382770ab6113c596883f215e21e41518fde80bb3f9c018805d017b3f6c053c081181101762ad806b0c5a22cc20c8403219e0c62018cfe70b8a3f2a015c03100560e3402e80f31fda01ac7ff805f076e066c72b405d80560a9c010402b8062024c02e802b01e60acc05383b708220db2053c0a70c660e040c98378814f3fb40358156805700ac010803100ba086434383e7016a029c7f640b584d210aa053ce511fd611d43f7828509a500ae1fa80210062017c03588b30832029c05a8277089e1304219883f0f5642bc0608a530c2200ac72a40b59cae004c1428ed0814f0084459841900ba22b405a405d80620084053805d01e60acc7f688a304e101764598687017e02f4213828500b902f694080bc817f))) (q (ReplayFast.packedGroup 6 0x29e1368455072500d618880050006008401a80050b1a408c80f845504ee0e4a02ac4f700aa1e82050d037016e0c8204bc003004213f405b8f6e80b3419405b9072809717fc7b3403596760512018d01f016e409a002c0050bd600c427483af094a13a4087817b08c6012c04b4031800a016427483af07b617ac25284190d3610040878009006a038405080cb07e6025c29f81410e3a0b042a98031014e038c03690d7219e12445a240e380120882053c009208617fc09a4031814e00c439490d680634d0c15d8e6b00623b92053c0a7099e4d0c1a785c2814f3984810935d204d028600281c3006b001427483af0bd612940878009006a0fcc04b853f027e1c74012817680b73dcc2ff8f6a806b001402c84e9075e100408780090142021c02d856d099a13ec01a805d014e170c1238f54814f0ebc1ed92ef077900d600280090802016427483af07b61854050810f0bd6021c584805b0ada133420e85f3083208b41d5822109f600d411e40a18196001202cc059000a1004274810f0012029c30a85eb085e0ebc34983db07be050416080a106fd029e02c8005080213a408780090c2a17ac21783af0d260f7c1ed814105820c0c050d3430199016600281c3000a13a42f584270042100400480590931025e00483df03810166181812f061500d627d8333006900c6108880e800b00145848030800b00c405380a1012e001402c8031077208641ed80e3078a140c89e81d72379038e1eb86870c0241d473e81ff03ea1fb4456888101d641ca050c0971166106410c83db09ee001402c80310142038c34382dd0c0241344c98aa700ce3c02071c0050062016404b80a11166106410c83db05ba045c30080e3154e019c0f8812d1e01038e27b8e7103fe005c4c98b9d00ce3baa050c8b3083208641ed84f701421a1c07d810b0ab6038c30089930d023bb2085c6010946416a07dc10b0ab603ea085d05f212e140c97640a19166106410c83db09ee042c091855b014218040718e7303fe005c4c98b9d0263019c77641238216028425184f71cf207fc00b8993173a019c779410b84320f6c0ad855b014203ee300915b20a9038e22483bb218a0ff2061c1ff122502864568044812f025c050800500b200c4061805f0c02180c84984a30605030e30183750186038c185807901f64b7c73a81ff002e05b45ce80671ddd038e30186012125030e2ad86030c02424c59688472266294c0ef92a881430f0402c400580b200141dc803100b200140618601107213dc839850500fa043459187ed014207d4063c1ff1cf9030e002809789320162002c0590062001404b84f7018604bc300821907b620e48428f63031e2c5a061c21907b6147410c83db1072192c30080c28143086427b81f100960282061cdf9213a14049aa8337247e07ec407889710620aec15f86cf220a0d7c0618920814318b4086825302820b5c1cc827b26e9025e02c83c1000a00c402c86010c0605b4785801b00ce0e72002c059000a025c14286011dda006c2b94097800a00c441c804500b1001602c83c1000a016426f8302800b0164018816d000a168c3008e1d08ca019c0ab4005802e0dd4181810b00ce001201dc34d24e60c3c0f4403185ca00ec0de8031020a025c0638342812f00ec01880a1037a048c04b828b051a133a04bc03b0062048c050810504f2007c04b40a1807606f40508343014200ec0de8031020a031e11983ab0a06031c130855b00ce0fec8ad86171dbd028601d81bd020a02849698163047e170c93d8142819f10f41c940a1807606f408280a1099e0c7c1e780bd80ca3bdc2ff8efa814301b401d80310246025c043810d079e140c31b82410a7a0c54881911925a6098c20c863d0162102c071843d036e06d4393867303221d9a04bc03b0062048c0de810500ba033c01d81bd020a04f404b85ff050e3dea01dc2e5014200ec05e88b3050a10641868131029e180481090171dbe084c819414f80be180481c814b02e504c614288b3083218840ce81310c0240e48109017206e3b7c033850102b104c60228470817b04a4050c2e50076028405e83c1077201b408b8601209a111484040bd8c420f040ce865107720c7c10c83db022e1804826851b2109028601d80a1017a04c40a785c10c02484c837414f80da0764459841903a207644598419010e053c06e8601212e3c3c147905a83b30dd42ad810b04920c7c12184d5055d04c64c9828509aa12641248374817b028401d8621017a04c4459819d083207642e0860110523bda0ecc06d029e07460d490cf086d053e03680450c023c3c82d909d00360272098c0a1017a00ec1ba8829021502f6310808716d6264c21c828509de4cec0e8868307e607bc09880bc814300ec12c88b308320a1405082950352211c3c8860103b2053a14ac6011e1e0bfc7b842498ab60c7c30083050492442212cc03b00e20c2c17f810a849f07fc74041d9908e1e4441f90af04da37740ec81f281bb0ad40118609069a03740f441ef834606241f9414f88f6053c75441eb80c2017407dc02301f5050e0368ef4824704140de824f028608fc0f581ef04b2048a0a1cb45028649ec7744259978e007c91d4123837a093c12c8123003f007c0dc4291a10217fc844428da426419a145c06d0506170c846428380da09f62a58449228a433c362427984f2) (q (ReplayFast.packedGroup 6 0x16542c683d105060e3471f406f88d24c4c054806e8097004c002804b1c76385400c809900c208c40588e6080b314142a0404b8026012c0438e25063e0e2c70785c30462016470c4087800a019405080190111012e0098087015a02847128e1b2502383c0258469178a386427d82310336308a043c087015b000405680190b863892056c001000a02262e18e4a810f028470b8e251c360c7c05b809925d6388c04e8e1f037612aa014c0670111004e04380290026001405680d701c20262056c469000a06bc056806900ca3a7475583d31d5902b623480bc810f00a40098005010e035c05680e5803e0262056c00501ae02640118009066202b41a78609006e081c1024097812e17fc2704087800a021c0c08098810f01b403280e4805300a40098005010e16bc07dc42718162cbc1d8939509f103ae76c8edd016e3b9204bcf730b1a3de2043c0130052001408580970662021c90e80fb01d5025e0028097021700140c080050216026403680651d71042e04c806d00ca027477d921d01f70b3c26a8b1881c73ca409e8fb08053038c03080b10051020e77380631e9100a6071808300260014043811102ce03ac9698331059e055458c84d5076200a4353863f0d260bb455b40f9900a4d82075cee3034e4092071c0050106025a053c55b23f9020e009808300c201b403280a701623bfc0e98ef8814f12ac032806d000a027475c8ee9028a05543e4871b038a0d3a041c005014e0262038c78d0ff61e3c457831f0ab614bc12640138106004c0718071071a002400280ad02720d3a071c00501c60184036806501620396004801f1dea3ae40118ef7040e00dc04f8609069d038e64580bd800a032c04c40138106004c05e807101c3018405840bd80120014038822d015a0d3c1a080dc815b02b415080671dba052476f40ada03e3e4c0a4902080e3001404b4013800a01c423480b100c2026400a801307a2484c762407180e202b403680bc812f035c04c4087800a025c15080671db2021c76e40d7802a004c75a40ab882e0512053c015002602aa04ec00500da01947748eb91dea140c14e83f1028902463ad83c88107029c00286b901c2020c04e8ed91d6a3b740488ede81071ae439f800501063b6475a8edd002a42ac05b88611dbe035c99a8ee105f6112476d40e18d72061426a80e100c201b403280b11dd23bd49cc814481c31ae439f8623000a020c04c80151d6e3aec05b8595033a0bec75f82831d71035e0c284ed09e61ae426a873f0c4606741e48f070eb60b3425c40cb81520f42053c0a701963b6406b8061016208b40a29145220e4d9c76e83ff02f9035e0028eb5002a0262065c0ad00c201b405880bd9dfe0c7c77b820721e102c63128427048902b60028099002a02ae2e18ec4814f01c4041809d80ce16d4030809c8143019404c409d8452025e002901f20263e4c043c5030db60512037d2fb1c6901662ba80d90097484c70f403580d6019c75740318ab601b418f82bd2446203c40590cf216a22ac0d492ab09021c6424482651001007e02e822c800b001457a80050006007c010814b003e00c40028003054e0dfa00fcb09003e052c00f8005006a09a48c24035800a007c02f805b006a007c0f5800500be012c10e8059053e2e2c3f785ff0f1a004c75640599c66020c7544035800a012c00f805f045a00d42ff8f451dc6083473440359e8239941068ede803f021c0708087003e01bc02c401f810e007c04382f1000a012c0188251046601b41fb80350bfe020c739408796120014025803100ab0154119405b8872097436e8c3b233602b410d4055843a08e201ace7501063bba018c035006200141d9810d0a7a068418480550882118c1ef83ae80b3264c21c825d01ca04ec055405580de10c407c4031800a000c01884f70432012c008873f0c52067499f4031806a0014001803100222bf4002800300620e3413f8035000a000c0188011071a043429e858d09ce0e5c1ac80cd013a4d7429240319612043401a853d000a015402c805b0062021c0368099012e004c78285ff1e01025e74385ff1d09021e77a8e7b00e30194041403180623b740d38e6280b70164002803500aa1634969823f06860a44141863b1de90166002803500aa043429e83b3016e0164290834f00b60bb405b80050e1e01c413e86370a060f3c12092d32232440c18b82650c7e02c420c863d185a28fc20584851852160c39d848f21e901c6740820b1df9016e77280831cd5016602c805b00da02f202dc3ab00ce08c42818edf040e0fea02cc0050c4628c42c68691010e016428183cf25a6440c18a863f04ae10bc3968a2d03d211043ac816104b501661d58267039d01560dc8077021a15e43179271230a3654212843d08de035c2af813308822a3c1ed8161062a0ca41d283bb058220ea01ac071000a000c010803500971a3402a4035800a000c0108b09000a000c0108113006a016404b804b016e14b202cc035000a000c010831100b604f402c80a120d641a428582f4814300140018021062204f402c80b70a25016e1888035000a000c0108113014200c4225805b2062465c817405b821a0e9a01ac005000600842c68311006a029c29a828300b5029e18880050b1a08b479e8f4304ce3cfa01ac03505c600d41888271000a163438780a71b8e372c8e082d10fdd) (ReplayFast.packedGroup 6 0x13c06180fb006201043008f0d00ca018c81b81931edd010616584ca8063030c009804f004200c404b850100823fac1c6819301b240140858fd08083025c02780c30a0200c4009802101f644ac08781170bc6216418a8001008212ec58b855301b239447e6853d063e15aa04bc031002600843028b051fe100c602780fb018602d4036803110c2012c3c740318026181402780c301f602d403680fd022e0014018878d101e025c5d49010812f013c06180fb016a01b407e81170026181404880cc8063004c01080c1012e00c40c480472021045e895880910b21e0411282ba81fb02d407d80c30026013c30290030a022ab464690050122400205ac0130042030c02786050be617c407e90031fa22c5c03c8315016a443c221900481fb004c010804f01f6030c30280fd162e0c54087832b140e4042087d12b21d503f600980211fae14040ae912b1fb2202442c85e3008e0aec25b8125008214f472640fb81fa0b9c1c680c3000a013c302810f022e046c1b386f101f5046e30280050236043a08bc117023718047e0411781f608047e188291d79043e00980fd071a030c002804f0c0a00847c68f8f032603642808f7f0217154c54840fd81860014009804f0c0a042c08780211f0e3e0c7c680fb02ba28bc07e8f8e821f000c087846b00da0822087cf9f1f3a3e5c0ae8f928217030c0278605000a004c0858fc10c023e32085c005002617c407d84c50166018403c88110f1e076c01040fb8a0217cc0fa8b6f0fde1fb4160910721c622045cc84bb057e1b3436784d5062a1bd4352871505361b047e440c3800a004c30380c309263e02061c04f0c0e181407d80c308b2181c00182cb0c020aec82d9043101e441c12f40c381f6030c02780130c0e18140108fe51fbe3f6c0858fcb162e2d2c18a80471fce156c634410b80263f6c7f2806d023d03ee00980fb020b0bc401040fb8c0e0b9c1c6860120b63bb4414901703260f72061c04f0c0e181407d80c308b2027c48940fb8c0e004c0278fdf1c9e081c302809f1fc903de031849481230614279873f09da0f240488c30809f001402782e701f6026c07b40fb8026013c582802081ef013c173838d000a18048438fb31e020b2c86e882900c640ac0c98f62809f004c302804f210a18047fd404f800a004c30380fb01ee3f747fa804f1f0a3ff400c8ecd1a8a2dac0b7877481f700142f880fb000618048438fb320ca0b2c86e806700d63c049578f63019240aa07dc01300423fd40278fe91ffa4abc7e780790a86019c0648ecc81ef007419f404f80260e340278fe881df004c7ef800320b503ae0098fcb00064072072c0132002000c84d406fa19e441c03740e3882a31ec20940d784aa10e45b584a7095a1762068c6410c1605c2067ca4f085a2f5c5fa80ef01ee0342065c1cb056202fe40d838f022902f623481951d1902de0048ff48163004c0559008815b004c00282b28157001407940a9867a3c72051c46d05d10286009836e80f701ec1f6409d8026046a04ac427012a0ec202dcf851fd2394c036805b1fe9026672980151f0901260368048812f3e3400c8ed4811b000c00980050b1a00b2044c017003a09d2019d17d23ba065401940538ab6014a043c06d16c101be05f81a880a701ac6494029859e2c62009cb090052004c36e825d0872014c5b5402980260974144802880b700541c1920080ab01a495e404980ca3ba2014c05b0209004e0098005009201bc0438005005201540448edf0222131c1d1408980323e5c08884c708b9021e002802900aa021c0008089011a006476d80eb1dba16341338ee0811b00147ca8f93016e3e742c682671f310226002802900aa021c00080891db63b741308ee6811300140148055010e000400c8f951f2609847cf40879f22006476c405580de039400980290386015404c8145228a441c9b38edd00ce407a02aced905a6404a014c013000a00a4024c009001f003c02f4029805200040438013000a01541e7814525a60c5418d91450f92433c883823f26ce4e7c113826f0112142c024873702a20f6c24581ad036616e41d687df08322c94429818d24a2115a044c005011204440e184c7012d022604480191f7216347da40899e0e16347814055800a00041e78315046a015418e853d07ee00647d185ff25b5015602a92d305aa08d412b82370639021e0378029002600140448087011a027400c80e2813b3bfc09e8eb0811b070c29e808d01563eea046c01900963c22018c0190062156c09284b8811300140438fa900323bca043c0010b8500a6014806f80fe02c2014c013013200a404e404b8a060472014c1c3003d004e0098005009601bc71d8e15003200a435c85af1cd23984167823121b900a670a80051c76006401480871cc24c4c71580630a11021e70a80051c76006404640299cc6001471d80191cbe02dc735858d1cce00a473080a301f501be025801300de1ae40d286b9000a028400c818280df012c00980871c3601bc00080891c2e02b470c84690152387a056c0051c2209041a2826f1c46163470f406f8112385c0468e19262601bc0348e0e811b08c404c4089816e388c2c68e1f04de0a0c70c80cf2309021e00280650142006472080871c7a022471f8469019502260028019010e38f4120826304de09b4722808d1c4d021e00c8005016e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c07d841f09aa1aec1658013042e0074300810b0dda0c4c27d815302561ef43dd90b710ae0efc25d904c8217004c10b82f30dce042c8978b7b144d042e59c8b4f16ba2d545ad8b590a560a5c327875e81c70204319842701c5041e1c680fd8102048207ac24b260603d2054c0a901fa02041f6810a815302a47d1801301fa02041d48003019503f607e80a91f5903f607e80a91f66004c1d480a9020e0444089855b008a045c7d384bd08923c9c15580c91d85045e00983a901520444916811380063f0a083c107022302a47de4107820e044496f810a8223004c1d4860301523e8c4568fbe821703f40548fb2820f004c1d4800301523f0a07ec5b50152004c0a383a88153004c30083a8800f001c05440f5800e065a06ec0070ab9036e00382f68187001c45040bf800e03d205ac00705b502c600381a2815f001c0cf40a7800e062204fc0071695027600381648133004c1ad403388d200ca026c0bf0099016619c8098808f0fbc083403d802603f201dc0af004100de009847c80571894015400f800e14f2005c2c9000f030c04e84b300260014003800f0c02011c2ff802d00423f9c7f18031001606647ed93510ab6071c87e91e11f95003e0618007006e415c007803d013a004c7ef8109101e441c07784b300160664821825f20b100de01e809d0186001c0098fdf0212203c88380ef0966029c0059042801f027401e80c3000e004c7ef801d059643745638e7301de12cc82a9213202e002c22981312085001e01e800f006e027c0018ac71d2600f404e809f0212203c883801d059643745638037001e001c74680592426180c7488e65115a3a3a003c09d000e11a473e804509b2019c01d84d51a6e387204fc037001e00f40028013004202d472a817f08d22f140aa80151fa23fac27d806d21d900de0078005002602742598601008e00840798037040e397472b817f08d22f1472687f11ca100de0028013007a1804079800f013a001c06d8e57013e02c401b40db813a43c4009803d0c0200842598047001e001c018805502fe00dc18f8e4c807b027425980050026030c06d803d24ae2bc401083a9008e01540bf90f1063e3dfa01ec005013a12cc300803d00163eb201ec005013a18040618fa3001e390c00b8013042e000c7e180db000e01142ad8609007a0df411d80671e423af406e8127233a22dc1708b56801f02742598005001d036e04e84b3000a004c0618a2f01b608040078fa281b7001400980c324ae137c1d440c3802602742818005018613541d783db07f2036c1de915b145e20c42bf80270f8e438c0a682bb05f21ab426d40ff8042036401640c3813a001c2818c8722822164430843d234e42bc408815103ee0a9406140e98b1a3f9a06fc5b51f3503360f18876815b004c7ee409d802602748f2860123d5027605680cd013902162348084813b044404e40cd81be02b4088811300260b1c0918ffd0016066406680851ff63f7487893430c2e3fd206fc0ad0226004c08882c717b218640918ffd019a0afc40491a71122002c0cc80851ff63f7487890ef0a16146c0478292819b008418a831f162e3f3a05bc01521e6075467d8b9d0a0e2ad41ae82030e4502b6088800b140607fc30082cb003a43748328e8500da019c0358f6320560f2c78040978026025c7e6408d804200b40c98fca8107078c5b24077819a023403b8013071a001400180f3021602dc01680ad00be020c1db8e5700da03fc5ce40b780ee048c001800500262e541c6801300ee023406681230062000c08b870f016e3f8c02f82ef08ee037c72c83db01ca03a400a86fc816f17fc05b8c8d09f62f141bf40b7816e3f72085c003022e00147ed8f8306a63fc45e2812309f63fbc3648fea819b023403b8013071a0ecc0028003005a048c066810b1f063fbc7f884d7059e14045cf40cd802600141d98003005a01dc0918057011a1c3c03684f1024a1e243c09105172a0334895878301c90496002804b1729023609c808c80ef002408b808d15ea487426e86b324ba04440048077024a148c13583250bae05d40f78b6a824b002490e925d024a1374291412da08618047ed407f80fe280a094c1c300410496088856d036e2a3a091c031037d046e7b680130a1d045e00980030041043600a8b328217004c0018fe8820700740d540fd800a040a07dc3dd01d70ae417840c38026008419d82ba812f004c04b8fd7002206640098128812f004c04b8fcf02520ffc0be8020812f015c0098fd902ba3f4202bc0130006025c00880bf00ae3f3c018858d1fae140400281bf1efe32347ea4057812e015c05fc0030026004457e8020812f025c026c0ad0026000c002802d06fe013435c80c2815b004c0018021001205fc05640b18c1202c2056c0ad008e043405ac0f31ffd02b600980030aba008204bc70f01d6020e0018013010602ac7e940838026000c22d85ac80af000c0098fd10d720f1a02ac01308d200847f9802302fe11dc5e28fd909f601b402f800500ae0a62019c0ad00660dd2027c055010500ce0568601015a2c44019807f212e3c3c0af90390102013a03fc20103fe3a4a027c1cb017d010600e8003002e001472540318c0a013c06180fb006201fc3008041080e000c84e84bd1ede09840368067206e0324786407f809e030c07d8031003a01fc1a3860505ce) (q (ReplayFast.packedGroup 6 0x11e00b8047000216cc08f804c808f005c02380130042014c04a8013004201e4316817f162e150c00683150a020afc08780431fd50136009802100a63e0c054804d02fe2c5c7c7800d062a4b92023c01700a60824030804700be00340598811095e042404c4047802e0824029804703fe2b1c0fa80a90fda438c15f8315162e0154022800d0a020fea02acf1f00c607e475c4047802e014c023842280a7008c1b3800c808f0824022806b001a14040218109057e02a48f08e268087202440790b7220e046201fc007077100ae009800506d5008e2348080803f0374006400b8016008200bc007002e007c0098fce802f00fc00f83b3002600840158373004602747e68055072e055c02b8016807f003400f8013000a025c0108f7f01d603fc726855301e100ae055801f803e003c300802b008e0814023805514fa2e7200fc02b00e2003402f80730c02011c02a801f00a61e1488c8789220a010c53e90211dbe361c7328f41049a13644fe803f089a0292039c003036101c6015804700aa1804038402b80e600ac0068053008e01543008edf01ee3d02039c02b001a01ec029402b8006014c02380550c4a109c0658b2f022a018401584d516c6103a029c0070619011e003860100062c444c984d5008e01cc00680b1204240ac81c80531e8101ce0038b6b07b6264c26a8601223a40aa038c007000640848159039087e3d02023c0050c0200747cb4031820200360098093001a3f9c002802d01220d2a006c0070126004c023809f011a3f2c0068fdd00ca0014039802d006201c2049c047013e000c05b80bb012620a482540bb800e011c04f80b70486000c00280bb20a63e841658086817702dc300806f01dd02de0468390808f023405b8391008d02de0038047000a003403680b7063e01bc0818fa080df0c7c036806f045502de0238003000a003403685871f51011e0038005001a004c0468fcb00423f747c0802d00da029c727804724723f9495780e8801b0034009808d01263f6c7379013000607fc045904a813f004c1758ec8812700340098093013e02dc0028b05005902de30080b7063e03ba05bc913015b07fc878409f802600841c680a31eaa0c7c312832f03da3a8a049c08d00260722006c08d0026024c0e48013013e3f7c077800d01d63d3204fc0130c0203ac0104093802604b2046c08d015a180404682cb158e0aec739880f01f6027c82180931e9902b604680050925023605680050026087c010808d1fb600b47c08b1700ae18b418a8fe70ab602dc0ce82c3092e3f8a05bc013043e00140468fdb015a015c7f3855b005a008458b831518d23f92056c0070cb202b2049c01d0bb501560098005012501262809145220e48fc1df8b99097614c424585ab0afe0f8a01bc1930101006679184691e3d005e00980552015003623692808013008406c800c800f0c8c01b8019009202dc00380030012005c2da820e802f004c95780d0800f000c0048017003a001400385c51f5102de02480130032002401080a7016e001402340b78012004c00c80371fb601b43c692af101e02ec93c80cc8093004c01b80190012012405b878d101e2ea405d92791a1603360028f808177004c00480bb000616d47f140bb801216d483040b7802600240028072806f006400480370026033a00cc0190b6a00dc1968096803302dc2da80130176033403680191cb2004c0944019802602ec01085ff01b6395416790dd014e006415b40cd8026159205dc4990c0602ec036831f019a4aba05dc60101c902de2da80d5002600dc05d809700da02dc08680370176025c05b85ff01b700147c340b780da02ec01d8d651ac200540028f8a802b005405b90dc8177005c0ff8603026e280c03680ba81ab004c2da856503fe180c50180051f5d033e7e5803706ed02ee01b800501bd026631680a8806f00dc00980090b6a0d2a01bc0bb013200dc06d813700ce0264067869322d6035206dc0cf0d2602ec06d8036819f00dc06780670132002407186011a8a3bb2071c0990c02038c04c86030b6a4262071c0cf0132038c3168601006e192c0358061043e142c3019221095e14dc8a287c91132111c38d81510d9a03d439b853906ba06cc17e879b0dfd03d687890ef0b1e07ec1b180f881c700dc067806700d6026406ac0050b6a02a43018a03023607fc00781f91c41033e05d90dd01760264064c1dd173902ee04c801d0036000c00285b50c0605b476040998026008405d80110132027c1408005149e0daa04cc013004202ec0088b17062a0a0403c8037019233ec8788067149e0262064c013016a008205dc0bb0026032401040bb8026008401b80091d92019c03c800500e600b43168542806f00dc1ee80370326033a01bc5b5093202ec0098021002201e458b8315000a16d405a8f831fde0b3c15e8809215e00da068c00901a102ee0098009017603467ed86030b6a411a05dc0bb019f001404040bb8026064c01080090819025606e802c8103004c1c68081012a032c016409581760204319838d16f2117c04a8354817702041c680cb020e02ec040863316f2206c21384830ea2034420f40bb871a03f406a80cf010202ec0c380f502f102ee34588330d3203540408633071a02a418a80e3090e175c6ca8421091a154c612843d093e12843208645049608bc05d8327039a) (ReplayFast.packedGroup 5 0x1c001800b001a001402d8003002a0014005802d001a00241ce806d0b1a004200ac007000a002c0068021001e016402585031f0e38e451780508023000c7288ff30a0600e44048ba8801300240068013001500260098021001e001c001801d0022004c00280151ca6396c71c8501191a39640488e5d155a2a447288553001100560018007000a004c0088023002e01b400a8f8524963fea00ac0030026007c0088023002e01b4002803b0c9600947c68d691ad60052012c00300da1e3444b880f0fde2e7486e8b8b057e140495786cf040634c45e585b70ff1005e0038003000a3fa47f88f830a0232347f780911fe60c7c00b4023802600845828010803f001c009800500b2030428080b3023a1f2c89981f50e3600bc71c40118026004200ec21f0005005e0878fea8007005c00180250052008c006801f0c0201f40028839015200740408043140613ac7ac80b50069000e00b8023001a00a400f800302da189c002850300fa48848a287c9220e44f40a88c11190e0f6c0d6855309aa03b405f4029800e007c1e08029003e005c0028025107202a4165801d01ae001c3008f0100ce4372014c017000a009441c8081007e007a011c007002e001400f80250026008c01480e70c0622b48344029806e00a400b8025003e22b4050806b002e0014011805f008a000c1ba40458112055a01bc017000a008c00f802500be00dc316819d093100de0028023006a280c05440358402031a014c0dd002d007e01280170026008400f8007002e004c0108005006e01e405a80110c5a16340ce80351f0a01647298fe91ff2150c014806709aa264c76640358026011401a8f8f15f2403a022c0170026008401b8f8315f23fba01ac55b002e004c0b44025800a01340238017008a00340298055006a030c23f8024806b0cd401a853309d63d7a01ac035026d015600b8053008a0034023804d002601e401b80b501820154054801300f202d4060803700ae010e09b85030086042202bc50303163a0202ac01700f202d458b831521e2093c09b850300860afa029c045001a01340238017002600840799009006e2bf458b8ff120220c545034045808e005c0098045004203cc0bf9008808b005c0118047008a101a026c047002e001c7dc80131ff601345638e88809b001c0098ffb003a01f405a8f69026e01ac07d906a808f011c0268053000e0cfa029c017009a011c1658ac70c020aec871805300aa001c00b85b301f6017c00682091a8a02e42de8f5680ab001c7188d450936386a029c00700f202d4742404d800e005c023801300420b1c7c28085162e003c00683151ca60afc40491a7011d))) (q (q (ReplayFast.packedGroup 4 0x1b470d8b111cf500460048003000e00040088015000a026c09b806100ca02d475340158012028c00140118006002400080a3001f002400380a70589002e42780088003003c000800b082200c2005c009002a18040088003001201dc051801500162e74009803d01d63ac200ac0090006180c10080a303ba077c86e8065002a484c00c8efb03323be200cc0eb1d5100060048003000200ac300801903fe077486e80651c3900665ce801180260052005c01100150056001807700ca3c3a000c00f000200c2009c08b000500060048003014600540048003063e028c00082cb03ba0784009826f02d64d6a009c00501620062000c00900060c7c0098001057a20244078807215e441c3f2801703e6088c0f340178006002405181ff00ea02c471740138012000c0518015063e0fa40098082802b01dc01980b11ec1003e004800300da01bc0078009008204da007c00300ee0024007806f000a01b406280a7001a028c794804b026d003e0018009002a01b4007831f010e078c1f4400f8006002403b800f00da00141398603042a3c5c0cc8f12802b00240018077001e01b41658013063e00147624013800600240f283e8801f000c036800f0023002400d80c8801f000c036800b8012006c86e400980260084005800f0011002e00381048013) (ReplayFast.packedGroup 3 0xc0048001000a004418f806d01c202b4740400b800a000c004801100ca004c0ff800a800b018405a800300c2001451e805c800b00240018011063e00146c0880f220e202485b806900c202bc0079367001900160018009004e004418f860300d2018400a8005015e003487882bf001e07f40ee88090a0629fc06991a7029a155426d4005800601a403280051d3900460048077002218040028fc28023006400a80108033000c00e807700d201b47b08743009d005603080b48023002403b807e800300240038077000218048438009000600440ff808a802301dc0048003000e00440008e8b063e00147208103065e)) (q (ReplayFast.packedGroup 2 0x4c001800900020014034806500da07fc7078b111c5d00060048007000a0044300801303fe3a1400180090c02004418f800121de09bc00981ff001602f400682bf1022018431285a880170024001800700220c7c00082bf101622ac38b880f220e004c0ff800b000a18040368e7b196a005c024800c8003) (ReplayFast.packedGroup 0 0x2082400440018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41448 : (runProg 6 (evenMask 217) (s41448,get4 s41448 0) p41448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h19 h25 h50 h66 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u19 (R u11 (R u1 Z102 1) 11) 19)
  have u9 := (R u25 (R u11 (R u1 Z420 1) 11) 25)
  have u13 := (R u77 Z618 77)
  have u27 := (R u25 (R u19 (R u11 Z1374 11) 19) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R Z7554 u116 116),(R u1 Z4 1)⟩,⟨(R u19 Z993 19),Z4742,(R u19 Z993 19),(R u19 Z993 19)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5658 u27 27),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6696,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R Z7819 u116 116),(R u65 Z239 65)⟩,⟨Z1190,Z4943,Z1190,Z1190⟩,⟨Z2027,Z5827,Z2027,Z2027⟩,⟨(R Z2866 u54 54),Z6861,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z398,Z4118,Z398,Z398⟩,⟨(R u96 Z1444 96),Z5198,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z6138,Z2203,Z2203⟩,⟨Z3081,(R Z7016 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z657 77),Z4418,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1633 32),Z5378,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z6468,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,Z7206,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R Z7661 u116 116),(R u65 Z118 65)⟩,⟨Z1044,Z4778,Z1044,Z1044⟩,⟨(R u118 Z1953 118),(R Z5687 u27 27),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6728,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z289,Z3862,Z7852,Z289⟩,⟨(R u32 Z1219 32),Z4981,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5918,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2960 50),Z6889,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨(R Z1490 u13 13),(R Z5254 u27 27),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2239 u75 75),Z6180,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3138,(R Z7047 u116 116),Z3138,Z3138⟩⟩,⟨⟨(R u77 Z702 77),(R Z4490 u27 27),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1655 96),Z5422,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6572,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7258,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3665,Z7686,(R Z165 u3 3)⟩,⟨Z1098,(R Z4846 u27 27),Z1098,Z1098⟩,⟨Z1981,Z5710,Z1981,Z1981⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6757,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3884,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1307,Z5030,Z1307,Z1307⟩,⟨Z2113,Z6016,Z2113,Z2113⟩,⟨(R Z2996 u114 114),Z6914,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z509 u66 66),Z4270,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1534 32),Z5334,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z6356,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R Z7112 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4594,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R Z5531 u27 27),Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6604,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,(R Z7281 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3706,Z7795,Z194⟩,⟨Z1142,Z4915,Z1142,Z1142⟩,⟨Z2009,Z5764,Z2009,Z2009⟩,⟨Z2823,Z6821,Z2823,Z2823⟩⟩,⟨⟨Z349,Z4038,Z349,Z349⟩,⟨(R Z1357 u89 89),Z5071,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2166,(R Z6080 u116 116),Z2166,Z2166⟩,⟨Z3041,Z6978,Z3041,Z3041⟩⟩,⟨⟨Z607,Z4338,Z607,Z607⟩,⟨(R u32 Z1580 32),(R Z5353 u27 27),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2326,Z6389,Z2326,Z2326⟩,⟨Z3254,Z7151,Z3254,Z3254⟩⟩,⟨⟨(R u50 Z901 50),Z4686,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1843,Z5562,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6642,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,Z7535,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,Z7562,(R u65 Z26 65)⟩,⟨Z1005,Z4751,Z1005,Z1005⟩,⟨Z1905,(R Z5662 u27 27),Z1905,Z1905⟩,⟨(R u113 Z2615 113),Z6706,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3829,Z7827,Z256⟩,⟨Z1198,Z4947,Z1198,Z1198⟩,⟨(R u48 Z2032 48),Z5832,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u116 116),Z6867,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,⟨(R u96 Z1451 96),Z5214,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u11 Z2208 11),(R Z6146 u116 116),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3101,Z7021,Z3101,Z3101⟩⟩,⟨⟨(R u77 Z665 77),Z4434,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1643 96),Z5393,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z6472 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7211,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z152,Z3619,Z7666,Z152⟩,⟨(R (R Z1065 u17 17) u53 53),Z4793,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u98 Z1957 98),(R Z5694 u27 27),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2718 113),Z6734,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3868,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1235 96),(R Z4993 u27 27),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5962,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2964 50),(R Z6895 u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z481 u9 9),Z4218,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u77 Z1508 77),Z5277,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2243 48),Z6198,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,Z7052,Z3150,Z3150⟩⟩,⟨⟨(R u77 Z706 77),(R Z4506 u27 27),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u98 Z1749 98),Z5466,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2402 48),(R Z6578 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,Z7264,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3672,Z7774,Z175⟩,⟨(R Z1121 u54 54),Z4870,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1989,Z5714,Z1989,Z1989⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6762,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z332,Z3978,Z332,Z332⟩,⟨(R u25 Z1313 25),Z5050,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2122,Z6034,Z2122,Z2122⟩,⟨Z3005,Z6950,Z3005,Z3005⟩⟩,⟨⟨(R (R u11 (R (R Z533 u3 3) u9 9) 11) u27 27),Z4286,(R (R u11 (R (R Z533 u3 3) u9 9) 11) u27 27),(R (R u11 (R (R Z533 u3 3) u9 9) 11) u27 27)⟩,⟨(R u96 Z1548 96),Z5338,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z6370,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,Z7117,Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4610,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,Z5540,Z1800,Z1800⟩,⟨(R u112 Z2434 112),Z6614,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,Z7291,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3735,Z7800,(R u1 Z206 1)⟩,⟨(R u19 Z1154 19),(R Z4925 u27 27),(R u19 Z1154 19),(R u19 Z1154 19)⟩,⟨Z2015,Z5775,Z2015,Z2015⟩,⟨Z2832,Z6826,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,⟨(R (R Z1408 u83 83) u89 89),Z5080,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u98 Z2171 98),Z6092,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3046,Z7001,Z3046,Z3046⟩⟩,⟨⟨(R Z614 u75 75),Z4358,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),(R Z5358 u27 27),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,Z6393,Z2332,Z2332⟩,⟨Z3261,Z7156,Z3261,Z3261⟩⟩,⟨⟨Z920,Z4706,Z920,Z920⟩,⟨(R u98 Z1848 98),Z5573,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2483 112),Z6650,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3500,Z7539,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3561,Z7566,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1029,Z4760,Z1029,Z1029⟩,⟨(R Z1919 u97 97),(R Z5668 u27 27),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2641 50),Z6714,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z262,Z3852,Z7832,Z262⟩,⟨(R u32 Z1203 32),Z4951,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5857,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),(R Z6872 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4158,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1458 96),Z5231,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,Z6156,Z2223,Z2223⟩,⟨Z3108,Z7032,Z3108,Z3108⟩⟩,⟨⟨(R u77 Z669 77),Z4458,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1647 96),Z5404,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6481,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7229,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z156,Z3647,Z7671,Z156⟩,⟨Z1071,(R Z4814 u27 27),Z1071,Z1071⟩,⟨(R u98 Z1963 98),(R Z5698 u27 27),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2725 113),Z6741,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨(R u96 Z1242 96),(R Z4997 u27 27),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z5984,Z2079,Z2079⟩,⟨Z2978,Z6900,Z2978,Z2978⟩⟩,⟨⟨Z492,Z4238,Z492,Z492⟩,⟨(R u32 Z1520 32),Z5289,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),(R Z6209 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,Z7088,Z3156,Z3156⟩⟩,⟨⟨(R u11 Z742 11),Z4530,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z5521 u27 27),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2406 48),Z6588,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3392,Z7271,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z185,Z3682,Z7780,Z185⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨Z1994,Z5728,Z1994,Z1994⟩,⟨Z2797,Z6798,Z2797,Z2797⟩⟩,⟨⟨Z336,Z3994,Z336,Z336⟩,⟨Z1333,Z5060,Z1333,Z1333⟩,⟨(R Z2134 u97 97),Z6054,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3026,Z6955,Z3026,Z3026⟩⟩,⟨⟨(R (R u11 (R (R Z538 u3 3) u9 9) 11) u27 27),Z4302,(R (R u11 (R (R Z538 u3 3) u9 9) 11) u27 27),(R (R u11 (R (R Z538 u3 3) u9 9) 11) u27 27)⟩,⟨(R u96 Z1558 96),Z5344,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,Z6376,Z2292,Z2292⟩,⟨Z3235,Z7142,Z3235,Z3235⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4638,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u97 97),Z5545,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z6622,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R Z7506 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3761,(R Z7805 u116 116),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1162,Z4931,Z1162,Z1162⟩,⟨Z2019,Z5780,Z2019,Z2019⟩,⟨Z2836,Z6849,Z2836,Z2836⟩⟩,⟨⟨Z377,(R Z4074 u27 27),Z377,Z377⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z5128 u27 27),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨Z3050,Z7007,Z3050,Z3050⟩⟩,⟨⟨(R u77 Z647 77),Z4382,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1604 96),Z5363,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2337 77),Z6457,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7162 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R u19 (R Z958 u17 17) 19) u27 27) u51 51),Z4726,(R (R (R u19 (R Z958 u17 17) 19) u27 27) u51 51),(R (R (R u19 (R Z958 u17 17) 19) u27 27) u51 51)⟩,⟨(R u98 Z1859 98),Z5579,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2511 113),(R Z6662 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,Z7544,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3591,Z7657,(R u1 Z40 1)⟩,⟨(R (R Z1039 u83 83) u116 116),Z4771,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1924,(R Z5681 u27 27),Z1924,Z1924⟩,⟨Z2645,Z6723,Z2645,Z2645⟩⟩,⟨⟨Z267,Z3857,(R Z7840 u116 116),Z267⟩,⟨(R u32 Z1212 32),(R Z4967 u27 27),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5869,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6881,Z2946,Z2946⟩⟩,⟨⟨Z472,Z4178,Z472,Z472⟩,⟨(R u25 Z1473 25),(R Z5248 u27 27),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2232,Z6164,Z2232,Z2232⟩,⟨(R (R Z3130 u53 53) u57 57),Z7036,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z693 u13 13),(R Z4474 u27 27),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1651 96),Z5412,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6486,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7234,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3654,(R Z7677 u116 116),Z161⟩,⟨Z1091,Z4822,Z1091,Z1091⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z5703 u27 27),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2774 118),Z6750,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨Z1250,(R Z5001 u27 27),Z1250,Z1250⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6002,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z6909,Z2988,Z2988⟩⟩,⟨⟨Z501,Z4254,Z501,Z501⟩,⟨(R u32 Z1530 32),Z5327,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z6222,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,Z7093,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z766 77),Z4558,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5526 u27 27),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2410 48),Z6596,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,Z7276,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3699,(R Z7785 u116 116),(R Z189 u66 66)⟩,⟨(R u118 Z1137 118),Z4906,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨Z2818,Z6803,Z2818,Z2818⟩⟩,⟨⟨Z345,Z4018,Z345,Z345⟩,⟨Z1353,Z5067,Z1353,Z1353⟩,⟨(R Z2158 u34 34),Z6072,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3032,Z6973,Z3032,Z3032⟩⟩,⟨⟨(R u11 Z569 11),Z4318,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1572,Z5348,Z1572,Z1572⟩,⟨Z2307,Z6385,Z2307,Z2307⟩,⟨Z3250,(R Z7146 u116 116),Z3250,Z3250⟩⟩,⟨⟨(R u50 Z896 50),Z4662,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1817 u97 97),Z5551,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2475 112),(R Z6629 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7511,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3820,Z7813,(R u65 Z232 65)⟩,⟨Z1172,Z4939,Z1172,Z1172⟩,⟨Z2023,Z5786,Z2023,Z2023⟩,⟨Z2840,Z6855,Z2840,Z2840⟩⟩,⟨⟨Z383,Z4094,Z383,Z383⟩,⟨(R u32 Z1430 32),Z5148,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2185,Z6122,Z2185,Z2185⟩,⟨Z3061,Z7012,Z3061,Z3061⟩⟩,⟨⟨(R u77 Z652 77),Z4398,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1608 96),Z5371,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2341 77),Z6462,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7170,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z4736,Z989,Z989⟩,⟨Z1875,(R Z5592 u27 27),Z1875,Z1875⟩,⟨(R u113 Z2517 113),(R Z6669 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3522,Z7549,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3540,(R Z7555 u116 116),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u19 Z995 19),Z4743,(R u19 Z995 19),(R u19 Z995 19)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5659 u27 27),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6700,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z247,Z3826,(R Z7820 u116 116),Z247⟩,⟨(R Z1195 u83 83),Z4944,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2028,Z5828,Z2028,Z2028⟩,⟨(R u118 Z2869 118),Z6862,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5204,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u11 Z2204 11),Z6140,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3082,Z7018,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z660 77),(R Z4422 u27 27),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1636 32),Z5379,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R Z6469 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z7207,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7663,(R u65 Z127 65)⟩,⟨Z1045,Z4779,Z1045,Z1045⟩,⟨Z1954,(R Z5689 u27 27),Z1954,Z1954⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6729,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨(R u32 Z1221 32),Z4986,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5919,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2961 50),Z6892,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z478,(R Z4206 u27 27),Z478,Z478⟩,⟨(R u77 Z1500 77),(R Z5255 u27 27),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2240 u75 75),Z6185,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3141,Z7049,Z3141,Z3141⟩⟩,⟨⟨(R u77 Z703 77),(R Z4494 u27 27),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1656 96),Z5432,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6574,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3355,(R Z7259 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3666,(R Z7770 u116 116),(R Z166 u3 3)⟩,⟨Z1101,(R Z4848 u27 27),Z1101,Z1101⟩,⟨Z1983,Z5711,Z1983,Z1983⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6758 u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z325 u3 3),Z3885,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u25 Z1309 25),Z5031,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2115,Z6018,Z2115,Z2115⟩,⟨(R Z2997 u114 114),Z6915,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z510 u66 66),Z4274,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1535 32),Z5335,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z6366,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3193 118),Z7114,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4598,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z5534,Z1797,Z1797⟩,⟨(R u112 Z2431 112),(R Z6606 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3422,(R Z7282 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3708,Z7796,(R u1 Z195 1)⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨Z2010,Z5765,Z2010,Z2010⟩,⟨Z2829,Z6822,Z2829,Z2829⟩⟩,⟨⟨Z350,Z4046,Z350,Z350⟩,⟨(R Z1358 u89 89),Z5074,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2167 98),Z6086,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3042,Z6979,Z3042,Z3042⟩⟩,⟨⟨Z611,Z4342,Z611,Z611⟩,⟨(R u32 Z1581 32),(R Z5355 u27 27),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2327,Z6390,Z2327,Z2327⟩,⟨Z3256,(R Z7152 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u50 Z902 50),Z4690,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z1844 u34 34),Z5563,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2480 112),Z6644,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3467,Z7536,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,Z7563,(R u65 Z28 65)⟩,⟨Z1008,Z4754,Z1008,Z1008⟩,⟨Z1906,(R Z5665 u27 27),Z1906,Z1906⟩,⟨(R (R Z2626 u83 83) u116 116),Z6708,(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨Z258,Z3830,Z7828,Z258⟩,⟨(R Z1199 u83 83),Z4948,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2035 48),Z5833,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),Z6868,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,(R Z4142 u27 27),Z405,Z405⟩,⟨(R u96 Z1452 96),(R Z5223 u27 27),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u11 Z2209 11),(R Z6148 u116 116),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨(R Z3103 u116 116),(R Z7024 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z666 77),Z4438,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1644 96),Z5394,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6477,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,Z7212,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z153,Z3620,(R Z7667 u116 116),Z153⟩,⟨(R (R Z1067 u17 17) u53 53),Z4799,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u118 Z1958 118),(R Z5695 u27 27),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2719 113),Z6736,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3869,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1236 96),(R Z4994 u27 27),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5974,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z6897,Z2965,Z2965⟩⟩,⟨⟨(R Z483 u9 9),Z4222,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u77 Z1512 77),Z5279,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2247 48),Z6202,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3152,Z7083,Z3152,Z3152⟩⟩,⟨⟨Z723,(R Z4510 u27 27),Z723,Z723⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5467,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2403 48),(R Z6580 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z176,Z3675,Z7775,Z176⟩,⟨(R u118 Z1125 118),Z4880,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1990,Z5715,Z1990,Z1990⟩,⟨Z2787,Z6763,Z2787,Z2787⟩⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,⟨(R u25 Z1315 25),Z5057,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R Z2130 u97 97),Z6036,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R (R Z3021 u27 27) u51 51) u57 57),Z6951,(R (R (R Z3021 u27 27) u51 51) u57 57),(R (R (R Z3021 u27 27) u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4290,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1549 96),Z5339,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z6371,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3228,Z7138,Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4614,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1801,Z5541,Z1801,Z1801⟩,⟨(R u112 Z2435 112),Z6615,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,Z7801,(R u1 Z207 1)⟩,⟨(R u19 Z1159 19),Z4927,(R u19 Z1159 19),(R u19 Z1159 19)⟩,⟨Z2016,Z5777,Z2016,Z2016⟩,⟨Z2833,Z6827,Z2833,Z2833⟩⟩,⟨⟨Z354,Z4062,Z354,Z354⟩,⟨(R (R Z1409 u75 75) u89 89),Z5096,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2172,Z6094,Z2172,Z2172⟩,⟨Z3047,Z7002,Z3047,Z3047⟩⟩,⟨⟨(R Z616 u75 75),Z4370,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1601 96),(R Z5359 u27 27),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z6395,Z2333,Z2333⟩,⟨Z3262,(R Z7159 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4710,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1851,Z5574,Z1851,Z1851⟩,⟨(R u112 Z2484 112),Z6652,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,(R Z7540 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3564,Z7652,(R u1 Z36 1)⟩,⟨(R Z1036 u83 83),Z4762,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1920 u97 97),(R Z5669 u27 27),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u50 Z2642 50),Z6717,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z263,Z3854,(R Z7837 u116 116),Z263⟩,⟨(R u32 Z1206 32),Z4957,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5863,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2933 113),(R Z6873 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,⟨Z1463,(R Z5235 u27 27),Z1463,Z1463⟩,⟨Z2226,Z6158,Z2226,Z2226⟩,⟨Z3109,Z7033,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z670 77),Z4462,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1648 96),Z5405,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6482,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7230,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3649,(R Z7674 u116 116),Z158⟩,⟨Z1076,Z4817,Z1076,Z1076⟩,⟨(R u118 Z1966 118),(R Z5699 u27 27),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2726 113),(R Z6742 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨(R u96 Z1244 96),(R Z4998 u27 27),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨Z2982,Z6903,Z2982,Z2982⟩⟩,⟨⟨Z495,Z4242,Z495,Z495⟩,⟨(R u32 Z1521 32),Z5290,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R Z6210 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7089 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R Z748 u13 13),Z4542,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1765,(R Z5522 u27 27),Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z6590,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,(R Z7272 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z186,Z3684,Z7781,Z186⟩,⟨(R u118 Z1130 118),Z4897,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1995,Z5730,Z1995,Z1995⟩,⟨Z2807,Z6799,Z2807,Z2807⟩⟩,⟨⟨Z342,(R Z4002 u27 27),Z342,Z342⟩,⟨Z1347,(R Z5061 u27 27),Z1347,Z1347⟩,⟨(R Z2135 u97 97),Z6056,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3028,Z6956,Z3028,Z3028⟩⟩,⟨⟨Z565,Z4306,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5345,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R Z6377 u116 116),Z2295,Z2295⟩,⟨Z3236,Z7143,Z3236,Z3236⟩⟩,⟨⟨Z883,Z4642,Z883,Z883⟩,⟨(R Z1813 u97 97),Z5547,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2472 112),Z6624,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7508,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3762,(R Z7806 u116 116),(R u65 Z226 65)⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨Z2020,Z5781,Z2020,Z2020⟩,⟨Z2837,(R Z6850 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z378,Z4078,Z378,Z378⟩,⟨Z1413,(R Z5132 u27 27),Z1413,Z1413⟩,⟨(R u98 Z2179 98),Z6115,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3051,Z7008,Z3051,Z3051⟩⟩,⟨⟨(R u77 Z648 77),Z4386,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1605 96),Z5368,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,Z6458,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7167,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z4733,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,⟨(R Z1869 u116 116),Z5580,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2512 113),(R Z6664 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3515,Z7545,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3595,Z7658,(R u1 Z41 1)⟩,⟨(R (R Z1040 u83 83) u116 116),(R Z4772 u27 27),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1948 u54 54),(R Z5683 u27 27),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2646,Z6724,Z2646,Z2646⟩⟩,⟨⟨Z269,Z3859,(R Z7841 u116 116),Z269⟩,⟨(R u32 Z1215 32),Z4971,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5875,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2957 50),Z6882,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z473,Z4182,Z473,Z473⟩,⟨(R u25 Z1477 25),(R Z5250 u27 27),(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2236,Z6166,Z2236,Z2236⟩,⟨(R (R Z3131 u53 53) u57 57),Z7039,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u13 13),(R Z4478 u27 27),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1652 96),Z5413,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6488,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3656,Z7682,(R Z162 u3 3)⟩,⟨Z1093,(R Z4839 u27 27),Z1093,Z1093⟩,⟨(R u118 Z1970 118),(R Z5704 u27 27),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),Z6752,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57),Z5016,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6006 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z6910,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4258,Z504,Z504⟩,⟨(R u32 Z1531 32),(R Z5328 u27 27),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6224,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3182 u54 54),Z7094,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z775 u75 75),Z4566,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5528 u27 27),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6598,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,Z7277,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3701,(R Z7786 u116 116),(R Z190 u66 66)⟩,⟨(R u118 Z1139 118),(R Z4909 u27 27),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2004,Z5747,Z2004,Z2004⟩,⟨Z2820,Z6804,Z2820,Z2820⟩⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,⟨(R Z1354 u89 89),Z5068,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2162 u34 34),Z6074,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3035,Z6974,Z3035,Z3035⟩⟩,⟨⟨Z591,(R Z4322 u27 27),Z591,Z591⟩,⟨(R u32 Z1574 32),Z5349,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2312,Z6386,Z2312,Z2312⟩,⟨Z3251,Z7148,Z3251,Z3251⟩⟩,⟨⟨Z897,Z4666,Z897,Z897⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6630 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,Z7531,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3821,Z7815,(R u65 Z233 65)⟩,⟨Z1178,(R Z4940 u27 27),Z1178,Z1178⟩,⟨Z2024,Z5787,Z2024,Z2024⟩,⟨(R Z2861 u54 54),Z6856,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z385,Z4098,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5193,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z3075,Z7013,Z3075,Z3075⟩⟩,⟨⟨(R u77 Z653 77),Z4402,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1624,Z5374,Z1624,Z1624⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7171,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u19 Z990 19),Z4737,(R u19 Z990 19),(R u19 Z990 19)⟩,⟨Z1886,(R Z5597 u27 27),Z1886,Z1886⟩,⟨(R u113 Z2519 113),(R Z6672 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3524,Z7550,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7556 u116 116),(R u65 Z24 65)⟩,⟨(R u19 Z997 19),Z4745,(R u19 Z997 19),(R u19 Z997 19)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z5660 u27 27),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6703,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3827,(R Z7821 u116 116),Z249⟩,⟨(R Z1196 u83 83),Z4945,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2029,Z5830,Z2029,Z2029⟩,⟨(R u118 Z2870 118),(R Z6863 u116 116),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,⟨(R u96 Z1446 96),Z5207,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u11 Z2205 11),Z6142,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3094,Z7019,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z663 77),Z4426,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1639 32),Z5386,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),(R Z6470 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z7208,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3617,Z7664,(R (R Z139 u75 75) u83 83)⟩,⟨(R Z1063 u17 17),(R Z4787 u27 27),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u98 Z1955 98),(R Z5692 u27 27),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6730,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z294 u66 66),Z3864,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1229 96),(R Z4991 u27 27),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5954,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z6893,Z2962,Z2962⟩⟩,⟨⟨Z479,Z4210,Z479,Z479⟩,⟨(R u77 Z1502 77),(R Z5256 u27 27),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2241 u75 75),Z6186,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3144,Z7050,Z3144,Z3144⟩⟩,⟨⟨(R u77 Z704 77),(R Z4498 u27 27),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1657 96),(R Z5453 u27 27),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6576,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3668,Z7772,Z173⟩,⟨Z1103,Z4859,Z1103,Z1103⟩,⟨Z1984,Z5712,Z1984,Z1984⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6760,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3886,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1311 25),Z5047,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2116,Z6026,Z2116,Z2116⟩,⟨(R Z2998 u114 114),Z6916,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z511 u66 66),Z4278,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1546 96),Z5336,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z6368,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z7115,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4602,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z5537,Z1798,Z1798⟩,⟨(R u112 Z2432 112),(R Z6608 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3424,Z7288,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3710,(R Z7797 u116 116),(R u1 Z200 1)⟩,⟨(R u19 Z1149 19),Z4921,(R u19 Z1149 19),(R u19 Z1149 19)⟩,⟨Z2013,Z5767,Z2013,Z2013⟩,⟨Z2830,(R Z6823 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z351,Z4050,Z351,Z351⟩,⟨Z1359,Z5075,Z1359,Z1359⟩,⟨Z2169,Z6088,Z2169,Z2169⟩,⟨Z3044,Z6980,Z3044,Z3044⟩⟩,⟨⟨(R Z612 u75 75),Z4346,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1582 32),(R Z5356 u27 27),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2328 77),Z6391,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3258,Z7154,Z3258,Z3258⟩⟩,⟨⟨(R u50 Z903 50),Z4694,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1845 98),Z5564,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2481 112),Z6646,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3488,Z7537,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,Z7564,(R u65 Z29 65)⟩,⟨Z1015,(R Z4756 u27 27),Z1015,Z1015⟩,⟨Z1911,(R Z5666 u27 27),Z1911,Z1911⟩,⟨(R u50 Z2639 50),Z6712,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z260,Z3831,Z7829,Z260⟩,⟨(R Z1200 u83 83),Z4949,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u48 Z2038 48),Z5837,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R Z6870 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4150,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u96 Z1456 96),Z5227,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z6153,Z2217,Z2217⟩,⟨(R Z3104 u116 116),(R Z7025 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z667 77),Z4442,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1645 96),Z5397,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6478,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7213,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z154,Z3644,Z7669,Z154⟩,⟨(R (R Z1068 u17 17) u53 53),Z4805,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u118 Z1960 118),(R Z5696 u27 27),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2720 113),Z6739,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3870,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1238 96),(R Z4995 u27 27),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5981,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2966 50),Z6898,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z484 u9 9),Z4230,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1514 u89 89),Z5286,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2248 48),Z6204,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3153,Z7086,Z3153,Z3153⟩⟩,⟨⟨Z724,Z4522,Z724,Z724⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5470,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2404 48),Z6585,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3385,(R Z7266 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z177,Z3677,(R Z7776 u116 116),Z177⟩,⟨Z1127,Z4881,Z1127,Z1127⟩,⟨Z1992,Z5716,Z1992,Z1992⟩,⟨Z2795,Z6794,Z2795,Z2795⟩⟩,⟨⟨Z334,Z3986,Z334,Z334⟩,⟨(R u25 Z1316 25),Z5058,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R Z2131 u97 97),Z6046,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),Z6952,(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨(R (R u11 (R (R Z536 u3 3) u9 9) 11) u27 27),Z4294,(R (R u11 (R (R Z536 u3 3) u9 9) 11) u27 27),(R (R u11 (R (R Z536 u3 3) u9 9) 11) u27 27)⟩,⟨(R u96 Z1556 96),(R Z5340 u27 27),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z6372,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3232,(R Z7139 u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4618,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5543,Z1808,Z1808⟩,⟨(R u112 Z2436 112),Z6616,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,Z7504,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,Z7802,(R u1 Z213 1)⟩,⟨(R u19 Z1160 19),Z4928,(R u19 Z1160 19),(R u19 Z1160 19)⟩,⟨Z2017,Z5778,Z2017,Z2017⟩,⟨Z2834,Z6828,Z2834,Z2834⟩⟩,⟨⟨Z359,Z4066,Z359,Z359⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5106,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u98 Z2176 98),Z6098,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3048,(R Z7003 u116 116),Z3048,Z3048⟩⟩,⟨⟨Z617,(R Z4374 u27 27),Z617,Z617⟩,⟨(R u96 Z1602 96),(R Z5360 u27 27),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2334 77),Z6398,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3264,(R Z7160 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4718,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1853,Z5576,Z1853,Z1853⟩,⟨(R u112 Z2485 112),(R Z6658 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,Z7542,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3566,Z7653,(R u1 Z37 1)⟩,⟨(R (R Z1037 u83 83) u116 116),Z4768,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R Z1922 u97 97),(R Z5671 u27 27),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2643 50),Z6719,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z265,Z3855,(R Z7838 u116 116),Z265⟩,⟨(R u32 Z1209 32),Z4960,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5864,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z6878,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z470,Z4166,Z470,Z470⟩,⟨Z1466,Z5239,Z1466,Z1466⟩,⟨Z2227,Z6160,Z2227,Z2227⟩,⟨Z3121,Z7034,Z3121,Z3121⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6484,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7231,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R Z7675 u116 116),Z159⟩,⟨Z1077,Z4818,Z1077,Z1077⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z5700 u27 27),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2762 118),Z6744,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨(R u96 Z1245 96),(R Z4999 u27 27),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5997,Z2084,Z2084⟩,⟨Z2984,Z6905,Z2984,Z2984⟩⟩,⟨⟨Z497,Z4246,Z497,Z497⟩,⟨(R u32 Z1522 32),Z5292,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6218,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z7091,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z764 77),Z4550,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1770,(R Z5524 u27 27),Z1770,Z1770⟩,⟨(R u48 Z2408 48),Z6592,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,Z7274,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3688,(R Z7783 u116 116),Z187⟩,⟨(R u118 Z1131 118),Z4904,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1996,Z5731,Z1996,Z1996⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6800 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,⟨Z1348,Z5064,Z1348,Z1348⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨Z3030,Z6957,Z3030,Z3030⟩⟩,⟨⟨(R u11 Z567 11),Z4310,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1560 96),Z5346,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2301,(R Z6378 u116 116),Z2301,Z2301⟩,⟨Z3248,Z7144,Z3248,Z3248⟩⟩,⟨⟨Z894,Z4646,Z894,Z894⟩,⟨(R Z1814 u97 97),Z5548,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2473 112),Z6626,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7509,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,(R Z7807 u116 116),(R u65 Z227 65)⟩,⟨(R u19 Z1165 19),Z4937,(R u19 Z1165 19),(R u19 Z1165 19)⟩,⟨Z2021,Z5782,Z2021,Z2021⟩,⟨Z2838,Z6853,Z2838,Z2838⟩⟩,⟨⟨Z379,Z4082,Z379,Z379⟩,⟨(R u32 Z1424 32),(R Z5133 u27 27),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2180 98),Z6116,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3052,Z7009,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z650 77),Z4390,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1606 96),Z5369,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2339 77),Z6460,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7168,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R u19 (R (R Z960 u3 3) u17 17) 19) u27 27) u51 51),Z4734,(R (R (R u19 (R (R Z960 u3 3) u17 17) 19) u27 27) u51 51),(R (R (R u19 (R (R Z960 u3 3) u17 17) 19) u27 27) u51 51)⟩,⟨Z1871,Z5581,Z1871,Z1871⟩,⟨(R u113 Z2514 113),(R Z6666 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3519,(R Z7546 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3613,Z7659,(R u1 Z43 1)⟩,⟨(R Z1041 u116 116),Z4775,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5684 u27 27),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2647,(R Z6725 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z287,Z3860,(R Z7842 u116 116),Z287⟩,⟨(R u32 Z1216 32),Z4974,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5879,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z6884,Z2958,Z2958⟩⟩,⟨⟨Z474,Z4190,Z474,Z474⟩,⟨(R u25 Z1479 25),(R Z5252 u27 27),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R Z2237 u75 75),Z6168,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3134,Z7044,Z3134,Z3134⟩⟩,⟨⟨(R Z695 u13 13),(R Z4482 u27 27),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1653 96),Z5415,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6492,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7236,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3660,Z7683,(R Z163 u3 3)⟩,⟨Z1094,(R Z4840 u27 27),Z1094,Z1094⟩,⟨Z1977,(R Z5706 u27 27),Z1977,Z1977⟩,⟨(R u118 Z2776 118),Z6755,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z316,Z3880,Z316,Z316⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5018,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2110,(R Z6008 u116 116),Z2110,Z2110⟩,⟨(R Z2993 u114 114),(R Z6911 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z506 u66 66),Z4262,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1532 32),Z5330,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6226,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u54 54),Z7110,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z777,Z4574,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5529 u27 27),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6600,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3413,(R Z7279 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3703,Z7792,(R Z191 u66 66)⟩,⟨(R u118 Z1140 118),Z4911,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2006,Z5748,Z2006,Z2006⟩,⟨Z2821,Z6805,Z2821,Z2821⟩⟩,⟨⟨Z347,Z4030,Z347,Z347⟩,⟨(R Z1355 u89 89),Z5069,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2164 98),Z6076,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3037,Z6975,Z3037,Z3037⟩⟩,⟨⟨Z605,Z4330,Z605,Z605⟩,⟨(R u32 Z1575 32),Z5351,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),Z6387,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3252,Z7149,Z3252,Z3252⟩⟩,⟨⟨(R u50 Z898 50),Z4678,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1828,Z5560,Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R Z6632 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3462,Z7532,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3823,Z7816,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1184,Z4941,Z1184,Z1184⟩,⟨Z2025,Z5824,Z2025,Z2025⟩,⟨(R Z2864 u54 54),(R Z6857 u116 116),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5194,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u11 Z2193 11),Z6134,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3077,Z7014,Z3077,Z3077⟩⟩,⟨⟨(R u77 Z654 77),Z4406,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1631 32),Z5375,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2348,Z6465,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7172,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u19 Z991 19),(R Z4739 u27 27),(R u19 Z991 19),(R u19 Z991 19)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5647,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6692,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3525,Z7551,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3553,Z7561,(R u65 Z25 65)⟩,⟨(R u19 Z999 19),Z4746,(R u19 Z999 19),(R u19 Z999 19)⟩,⟨Z1899,(R Z5661 u27 27),Z1899,Z1899⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3828,(R Z7822 u116 116),Z251⟩,⟨(R Z1197 u83 83),Z4946,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨Z2876,Z6866,Z2876,Z2876⟩⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5213,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u11 Z2207 11),Z6144,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3099 u116 116),Z7020,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z664 77),Z4430,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1642 32),Z5391,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6471 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R Z7209 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7665,Z141⟩,⟨(R (R Z1064 u17 17) u53 53),Z4788,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z5693 u27 27),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6731,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z295 u66 66),Z3866,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1232 96),(R Z4992 u27 27),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5958,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2963 50),Z6894,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R Z480 u9 9),Z4214,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u77 Z1506 77),(R Z5257 u27 27),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨Z3147,Z7051,Z3147,Z3147⟩⟩,⟨⟨(R u77 Z705 77),(R Z4502 u27 27),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1658 96),Z5454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6577 u116 116),Z2401,Z2401⟩,⟨Z3359,Z7263,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z174,Z3670,Z7773,Z174⟩,⟨Z1116,Z4868,Z1116,Z1116⟩,⟨Z1988,Z5713,Z1988,Z1988⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6761,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,⟨(R u25 Z1312 25),Z5048,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2121,Z6030,Z2121,Z2121⟩,⟨Z2999,Z6947,Z2999,Z2999⟩⟩,⟨⟨(R u11 Z519 11),Z4282,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1547 96),Z5337,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6369,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4606,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R u112 Z2433 112),Z6613,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,Z7799,(R u1 Z201 1)⟩,⟨Z1151,Z4923,Z1151,Z1151⟩,⟨Z2014,Z5774,Z2014,Z2014⟩,⟨Z2831,Z6825,Z2831,Z2831⟩⟩,⟨⟨Z352,Z4054,Z352,Z352⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5078,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u98 Z2170 98),Z6090,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3045,Z6981,Z3045,Z3045⟩⟩,⟨⟨(R Z613 u75 75),Z4354,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1599 96),(R Z5357 u27 27),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2330 77),Z6392,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3260,Z7155,Z3260,Z3260⟩⟩,⟨⟨(R Z904 u17 17),Z4702,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1846 98),Z5565,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2482 112),Z6648,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3498,Z7538,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,Z7565,(R u65 Z31 65)⟩,⟨Z1027,Z4758,Z1027,Z1027⟩,⟨(R Z1918 u97 97),(R Z5667 u27 27),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2640 50),Z6713,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z261,Z3832,Z7831,Z261⟩,⟨Z1201,Z4950,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z5855,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R Z6871 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1457 96),Z5229,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,Z6154,Z2218,Z2218⟩,⟨Z3105,(R Z7026 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u77 Z668 77),Z4446,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1646 96),Z5403,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6480,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z7214,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z155,Z3645,Z7670,Z155⟩,⟨Z1070,Z4807,Z1070,Z1070⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z5697 u27 27),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2724 113),Z6740,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z300,Z3872,Z300,Z300⟩,⟨(R u96 Z1241 96),(R Z4996 u27 27),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z5982,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,Z6899,Z2973,Z2973⟩⟩,⟨⟨Z489,Z4234,Z489,Z489⟩,⟨Z1519,Z5288,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z6206,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,Z7087,Z3155,Z3155⟩⟩,⟨⟨(R u11 Z741 11),Z4526,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5513,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2405 48),Z6586,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3388,Z7269,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z184,Z3680,Z7778,Z184⟩,⟨(R u118 Z1128 118),Z4895,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1993,Z5727,Z1993,Z1993⟩,⟨Z2796,Z6797,Z2796,Z2796⟩⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,⟨(R u25 Z1317 25),Z5059,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R Z2133 u97 97),Z6053,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),(R Z6953 u116 116),(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨(R (R u11 (R Z537 u3 3) 11) u27 27),Z4298,(R (R u11 (R Z537 u3 3) 11) u27 27),(R (R u11 (R Z537 u3 3) 11) u27 27)⟩,⟨(R u96 Z1557 96),Z5342,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6374,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z7141,Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4634,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,Z5544,Z1811,Z1811⟩,⟨(R u112 Z2437 112),Z6620,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,Z7505,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,(R Z7804 u116 116),(R u65 Z221 65)⟩,⟨(R u19 Z1161 19),Z4929,(R u19 Z1161 19),(R u19 Z1161 19)⟩,⟨Z2018,Z5779,Z2018,Z2018⟩,⟨Z2835,Z6848,Z2835,Z2835⟩⟩,⟨⟨Z360,Z4070,Z360,Z360⟩,⟨(R (R Z1411 u75 75) u83 83),Z5107,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u98 Z2177 98),Z6102,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3049,Z7006,Z3049,Z3049⟩⟩,⟨⟨(R u77 Z646 77),Z4378,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1603 96),(R Z5362 u27 27),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2336 77),Z6400,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7161 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4722,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1857 98),Z5578,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2487 112),(R Z6660 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,Z7543,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7654 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z1038 u83 83) u116 116),Z4769,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R Z1923 u97 97),(R Z5679 u27 27),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u50 Z2644 50),Z6722,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z266,Z3856,(R Z7839 u116 116),Z266⟩,⟨(R u32 Z1210 32),Z4961,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2942 u89 89),Z6880,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z471,Z4170,Z471,Z471⟩,⟨(R u25 Z1471 25),Z5240,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨Z2229,Z6162,Z2229,Z2229⟩,⟨(R (R Z3127 u53 53) u57 57),Z7035,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z692 u13 13),(R Z4470 u27 27),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1650 96),Z5410,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6485,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7232 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3653,(R Z7676 u116 116),Z160⟩,⟨Z1083,Z4820,Z1083,Z1083⟩,⟨(R u98 Z1968 98),(R Z5702 u27 27),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2770 118),Z6745,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨(R u96 Z1247 96),(R Z5000 u27 27),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5998,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6908,Z2985,Z2985⟩⟩,⟨⟨Z498,Z4250,Z498,Z498⟩,⟨(R u32 Z1523 32),Z5293,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6220,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3179 u54 54),Z7092,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u77 Z765 77),Z4554,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5525 u27 27),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6594,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,Z7275,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3697,(R Z7784 u116 116),(R Z188 u66 66)⟩,⟨(R u118 Z1134 118),Z4905,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨(R (R Z2813 u51 51) u53 53),Z6802,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z344,Z4014,Z344,Z344⟩,⟨Z1349,Z5065,Z1349,Z1349⟩,⟨Z2146,Z6070,Z2146,Z2146⟩,⟨Z3031,Z6958,Z3031,Z3031⟩⟩,⟨⟨(R u11 Z568 11),Z4314,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1561 96),Z5347,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,(R Z6380 u116 116),Z2306,Z2306⟩,⟨Z3249,Z7145,Z3249,Z3249⟩⟩,⟨⟨Z895,Z4650,Z895,Z895⟩,⟨(R Z1815 u97 97),Z5550,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2474 112),Z6628,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,Z7510,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3764,Z7812,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u19 Z1167 19),Z4938,(R u19 Z1167 19),(R u19 Z1167 19)⟩,⟨Z2022,Z5784,Z2022,Z2022⟩,⟨Z2839,Z6854,Z2839,Z2839⟩⟩,⟨⟨Z380,Z4090,Z380,Z380⟩,⟨(R u32 Z1426 32),(R Z5137 u27 27),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u98 Z2182 98),Z6121,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3054,(R Z7010 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u77 Z651 77),Z4394,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1607 96),Z5370,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2340 77),Z6461,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7169,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R u19 (R (R Z962 u3 3) u17 17) 19) u27 27) u51 51),Z4735,(R (R (R u19 (R (R Z962 u3 3) u17 17) 19) u27 27) u51 51),(R (R (R u19 (R (R Z962 u3 3) u17 17) 19) u27 27) u51 51)⟩,⟨Z1873,Z5585,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z6668 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3521,Z7548,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3614,Z7660,(R u65 Z115 65)⟩,⟨Z1042,Z4776,Z1042,Z1042⟩,⟨(R u98 Z1951 98),(R Z5686 u27 27),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2648,Z6727,Z2648,Z2648⟩⟩,⟨⟨Z288,Z3861,Z7849,Z288⟩,⟨(R u32 Z1218 32),(R Z4979 u27 27),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5907,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z6887,Z2959,Z2959⟩⟩,⟨⟨Z475,Z4198,Z475,Z475⟩,⟨(R u25 Z1484 25),(R Z5253 u27 27),(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R Z2238 u75 75),Z6178,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3135,Z7045,Z3135,Z3135⟩⟩,⟨⟨Z697,(R Z4486 u27 27),Z697,Z697⟩,⟨(R u96 Z1654 96),Z5416,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6570,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z7237,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3663,Z7685,(R Z164 u3 3)⟩,⟨Z1095,(R Z4843 u27 27),Z1095,Z1095⟩,⟨Z1978,(R Z5707 u27 27),Z1978,Z1978⟩,⟨(R u118 Z2780 118),Z6756,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57),Z5023,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57)⟩,⟨Z2112,Z6014,Z2112,Z2112⟩,⟨(R Z2994 u114 114),Z6913,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4266 u27 27),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1533 32),Z5332,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z6230,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3189 118),Z7111,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4578,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5530 u27 27),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6602,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,(R Z7280 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3704,Z7793,(R Z193 u66 66)⟩,⟨(R u118 Z1141 118),Z4912,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2007,Z5750,Z2007,Z2007⟩,⟨Z2822,Z6820,Z2822,Z2822⟩⟩,⟨⟨Z348,Z4034,Z348,Z348⟩,⟨(R Z1356 u89 89),Z5070,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2165,(R Z6078 u116 116),Z2165,Z2165⟩,⟨Z3038,(R Z6976 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z606,Z4334,Z606,Z606⟩,⟨(R u32 Z1576 32),(R Z5352 u27 27),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u13 13),Z6388,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3253,Z7150,Z3253,Z3253⟩⟩,⟨⟨(R u50 Z899 50),Z4682,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1839 u34 34),Z5561,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2478 112),Z6640,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,(R Z7533 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3824,Z7817,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1189,Z4942,Z1189,Z1189⟩,⟨Z2026,Z5825,Z2026,Z2026⟩,⟨Z2865,Z6859,Z2865,Z2865⟩⟩,⟨⟨Z389,Z4110,Z389,Z389⟩,⟨(R u96 Z1440 96),(R Z5196 u27 27),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u11 Z2202 11),Z6136,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3078,Z7015,Z3078,Z3078⟩⟩,⟨⟨(R u77 Z656 77),Z4410,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u32 Z1632 32),Z5376,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),Z6466,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,Z7203,Z3317,Z3317⟩⟩,⟨⟨(R u19 Z992 19),Z4740,(R u19 Z992 19),(R u19 Z992 19)⟩,⟨(R Z1893 u33 33),(R Z5657 u27 27),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6694,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3531,(R Z7553 u116 116),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41448 ok41448)
