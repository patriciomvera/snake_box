import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30860 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9372026932528314974224) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 141298653790250) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802504266) (lf 1126029658342506604) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826438094895) (lf 7305658333195195957270) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 7896107275837910876200) (lf 113809185431687) (lf 113809185431687)) (node (lf 100067639189650) (lf 17248993398) (lf 100067639189650) (lf 100067639189650)) (node (lf 119861130453138) (lf 891806194103533610) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445854497302006923448) (lf 1071950180809293866) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507017) (lf 7822320307239519846454) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 1157560355573907498) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 8707754993589701623822) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 8707773021182350671910) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 9298086864632337252424) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 1062927586512699406) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 129753781469226) (lf 2105565) (lf 2105565)) (node (lf 3260743) (lf 9076861044835752968266) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110510650499207) (lf 7896161312436369653788) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524510375) (lf 141298653823018) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330891) (lf 1343628) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507192107185) (lf 8707773012386257649686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090458612408334) (lf 9372080988917983051816) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 31339772796951) (lf 141298251284506) (lf 31339772796951) (lf 31339772796951)) (node (lf 65427317907539) (lf 1126008767890014278) (lf 65427317907539) (lf 65427317907539)) (node (lf 139654890217690) (lf 1062958374717325382) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 102814874558611) (lf 8043744286519220420662) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 1157562556476244038) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191345281055680184474) (lf 93468555034646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 7453376411968333201450) (lf 3490073) (lf 3490073))) (node (node (lf 95668787273862) (lf 9371900864724097204300) (lf 95668787273862) (lf 95668787273862)) (node (lf 2105521) (lf 909809597228335126) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 129755660517446) (lf 66528037642313) (lf 66528037642313)) (lf 3408225))) (node (node (node (lf 10403045515) (lf 7600896314765679738910) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1157552657113350158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 1125982379610947606) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664330421) (lf 1125990077131866138) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 945853788618670227) (lf 9150404811357684154414) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802505322675) (lf 141300533067846) (lf 135802505322675) (lf 135802505322675)) (node (lf 122609976631447) (lf 97866064740366) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243729007) (lf 1108000968060878930) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 7896107285733515526202) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 1157555961956515948) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 127553684439066) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 9002956957358282653738) (lf 3309863) (lf 3309863))) (node (node (lf 128104447385737) (lf 9372081009808703979598) (lf 128104447385737) (lf 128104447385737)) (node (lf 117661570236615) (lf 134151425556596) (lf 117661570236615) (lf 117661570236615)) (node (lf 909421) (lf 137453047332946) (lf 909421) (lf 909421)) (lf 3539313))) (node (node (node (lf 918828891648401546) (lf 7895981175048344272936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686383) (lf 17248370730) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 129753379078252) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371592886) (lf 801732004143317030) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782145171) (lf 9150666020136072118318) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 1157540564095877158) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 1071946880798015502) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 7305676356389798494246) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 9298122885732774887482) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 93467884716074) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 93469628776486) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 9224281861844227407922) (lf 3424567) (lf 3424567))) (node (node (lf 102266125508746) (lf 9298239996915272777818) (lf 102266125508746) (lf 102266125508746)) (node (lf 1044953874766045382) (lf 1062942979675488298) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 68726792233005) (lf 6125012669280108625942) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 9371765728147973521432) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 141303082975340) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 693632417336082446) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084812974) (lf 8781397859094644441110) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 113810124955783) (lf 7896134297435675148328) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387172460931514421) (lf 1157516373765963798) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7852433491) (lf 1071950179198681130) (lf 7852433491) (lf 7852433491)) (node (lf 69827377979483) (lf 891810593760657458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454294) (lf 9298059833138968330294) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 32439015923739) (lf 1157540564901183538) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 7748542316153569624078) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375377) (lf 9224281855247157641254) (lf 3375377) (lf 3375377))) (node (node (lf 12148121765) (lf 9150539933640156676168) (lf 12148121765) (lf 12148121765)) (node (lf 1564857) (lf 11946491954) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 137450362978346) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 8781695129655400267858) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110511187435657) (lf 9372080982320913285148) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221927) (lf 141303217225838) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 13288702022) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818463007429755056) (lf 9076870023447705403414) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 97316510998665) (lf 8043618180232095678508) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258007) (lf 1157533966220705818) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 1071967771384725578) (lf 65427317907527) (lf 65427317907527)) (node (lf 139654822838458) (lf 1126008769500627014) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 120409073885339) (lf 9371909859828724056118) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610971) (lf 1157560357721391178) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956382669815962) (lf 115458787917846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 9002902914162754109482) (lf 3277083) (lf 3277083))) (node (node (lf 57727649128487) (lf 9372081008709192351820) (lf 57727649128487) (lf 57727649128487)) (node (lf 630857) (lf 801725405194502170) (lf 630857) (lf 630857)) (node (lf 1621361844068098120) (lf 137452242026566) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 9371783745845017919518) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1157560353694859278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 801725405462937626) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827109511255) (lf 7305676349792728727578) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 9371783754641110941742) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 141301338374226) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 129751902421006) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578889951) (lf 1099005863434027112) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 121506572230797) (lf 9298059835337991585850) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 1157559260625666158) (lf 4094009373) (lf 4094009373)) (node (lf 9298154428528259072156) (lf 11141414950) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3506473) (lf 8781713122063677227050) (lf 3506473) (lf 3506473))) (node (node (lf 8560118005452542083208) (lf 9298239993616737894484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117661570228358) (lf 891803994811842598) (lf 117661570228358) (lf 117661570228358)) (node (lf 1007727) (lf 135255500439656) (lf 1007727) (lf 1007727)) (lf 3252619))) (node (node (node (lf 1171471) (lf 9150368779262130241576) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 13557309514) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 137449960472698) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1044926384021766182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782145159) (lf 9372080992216517935150) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639513) (lf 1157559255793827878) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 7453232281387094294542) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 7453286337776762372134) (lf 2105585) (lf 2105585))) (node (node (lf 7010483411371519295630) (lf 9298140900131284402234) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228309023) (lf 129751768432748) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 115459861659686) (lf 14966972575) (lf 14966972575)) (node (lf 3375425) (lf 8707809067571555745862) (lf 3375425) (lf 3375425))) (node (node (lf 1351112876781576234) (lf 9298276037806919712880) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1663051) (lf 909824990391124018) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 765702106673135638) (lf 15906480301) (lf 15906480301)) (lf 3473789)))) (node (node (node (node (lf 10134610055) (lf 9372080980121890029592) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 141296774774798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280989769868) (lf 891790800940744718) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 7305676347593705472022) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 9150539916047970631720) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460787) (lf 1157536164975558678) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206611) (lf 909824990659559474) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 1062947379601047602) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 9371864823832450269238) (lf 32437673631771) (lf 32437673631771)) (node (lf 94902964506261946789871642) (lf 1157560356110778418) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 122610245066955) (lf 9002956941965119864846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490065) (lf 8781713119864653971494) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 9150548940839411433544) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548473) (lf 15570370664) (lf 1548473) (lf 1548473)) (node (lf 1941737) (lf 127555295051826) (lf 1941737) (lf 1941737)) (node (lf 3195219) (lf 9003074085033454960744) (lf 3195219) (lf 3195219)))) (node (node (node (lf 900803498022609030) (lf 8855220868584682405918) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403384971431) (lf 1157509776159227918) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439695047) (lf 15838838892) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 801730903960600602) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850312) (lf 9150548925446248644652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957927) (lf 1157552657918656538) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1071984264059142248) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 1071967772995338314) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120409073901723) (lf 9150666024534118629430) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260044443) (lf 1157555960211685458) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 134150485868566) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 8560199070791429079082) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335525) (lf 9298122896727891165262) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 93469495328810) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 130855440597066) (lf 16175145161) (lf 16175145161)) (lf 3309929))) (node (node (node (lf 112709673787531) (lf 7896161313535881281566) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 10805788698) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 1125984578634203162) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 9224173762259030786074) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 9371846805035894243374) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 141303754293366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 6567716508253387145230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 1099008062457282668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615939724) (lf 7896134307331279798330) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 1157562559563251828) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 13557334090) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 9224443987032766529578) (lf 3195187) (lf 3195187))) (node (node (lf 3154485291) (lf 9372081013107238862932) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 1062940780652232742) (lf 7047028807) (lf 7047028807)) (node (lf 1007659) (lf 135255768875116) (lf 1007659) (lf 1007659)) (lf 3375481))) (node (node (node (lf 43433863667727) (lf 9150404808059149271080) (lf 43433863667727) (lf 43433863667727)) (node (lf 168228903354419) (lf 15570575464) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596499) (lf 909818393589792806) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955257345633878072) (lf 1107976778805067814) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7896026205551489900678) (lf 9372080995515052818484) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 1157533967294447658) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 9224119712466432475150) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 7748524314949199642662) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843072142) (lf 9372026955618059157562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 137448349827194) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 134151559610406) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 9076861042636729712710) (lf 3547567) (lf 3547567))) (node (node (lf 97318390292645) (lf 141303082745889) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455051) (lf 1098987169857306694) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523751535) (lf 945846091768283158) (lf 8523751535) (lf 8523751535)) (lf 3441023)))) (node (node (node (node (lf 13355901063) (lf 9150404801462079504412) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 141297580081178) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1098956383800164366) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 8781415873493153955862) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600842271574514024582) (lf 9298239969427482083368) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925874) (lf 1157555956185153558) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134154915848402) (lf 1062958373106712646) (lf 134154915848402) (lf 134154915848402)) (node (lf 8255135803) (lf 1125997774384349234) (lf 8255135803) (lf 8255135803))) (node (node (lf 1270046982769180699) (lf 9371873831031705026614) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001394393267) (lf 1157552660871446598) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 9224480000436622770190) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7453286339975785627690) (lf 3293463) (lf 3293463))) (node (node (lf 96218610196615) (lf 9372026963314640552008) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 16778330234) (lf 1515697) (lf 1515697)) (node (lf 1941669) (lf 135251876560946) (lf 1941669) (lf 1941669)) (node (lf 3342675) (lf 9076897092324469669996) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597722763) (lf 7527091324072197799966) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1157522970298957838) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 16778363002) (lf 122609439694991) (lf 122609439694991)) (node (lf 16712114389) (lf 1062939682348564506) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 9372080991117006307372) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1157562553523453978) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 82472901722126) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 1044950573277577298) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618172539944263826) (lf 9372062982216054931510) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9224227824150619963546) (lf 1157555961688080488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 91269800181786) (lf 16980353243) (lf 16980353243)) (node (lf 3162407) (lf 9076707904856236048426) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335497) (lf 9371927887421373104206) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 115459727884370) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638012073) (lf 129756465823826) (lf 15638012073) (lf 15638012073)) (lf 3441009))) (node (node (node (lf 112711552868493) (lf 9371927861033094037534) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 11141390374) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 108862658150470) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 9224434971037418749978) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118207768879251) (lf 9150512897748741242926) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1157518573862993958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 801730903155294222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881518900173848766) (lf 1126030759733182574) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34636696870927) (lf 9298086856935755857978) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 82472768438294) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 15973253230) (lf 14967070935) (lf 14967070935)) (node (lf 3326259) (lf 7453376416366379712562) (lf 3326259) (lf 3326259))) (node (node (lf 96218878664843) (lf 9372026971011221946454) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 1125991175435534374) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389500973) (lf 135256305746036) (lf 8389500973) (lf 8389500973)) (lf 3473785))) (node (node (node (lf 1216014783430770703) (lf 8855274917277769089064) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 100617462112403) (lf 15973228654) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 1098969577939697702) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641107641) (lf 909820594223661098) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028833030774806) (lf 8855274924974350483510) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416524441) (lf 1157552658992398378) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 8707628892800135020558) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 9002902911963730853926) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 9371864833728054919240) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 765690011105705998) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 108863060230186) (lf 2105567) (lf 2105567)) (node (lf 3293509) (lf 8707809069770579001418) (lf 3293509) (lf 3293509))) (node (node (lf 130303739125925) (lf 141297311612950) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860459298954) (lf 1071967771116290122) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574767) (lf 1098968479099158550) (lf 69826572574767) (lf 69826572574767)) (lf 9371729694952907980816))))) (node (node (node (node (node (lf 1204359) (lf 9372080975723843518480) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 141299190661170) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1108016359344619630) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191861423) (lf 7453232285785140805654) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198713999) (lf 9298059825442386935848) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266662445202) (lf 17249026170) (lf 102266662445202) (lf 102266662445202)) (node (lf 1744981) (lf 909820592613048362) (lf 1744981) (lf 1744981)) (node (lf 9445854496202495295672) (lf 1098971778573565994) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119309428007049) (lf 7896107283534492270646) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064487963) (lf 1157562554597195818) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072629275) (lf 8781541969884674048014) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244303) (lf 8781559997477323096102) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 9371873840927309676616) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1125977981296001038) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 130853293113386) (lf 1810593) (lf 1810593)) (node (lf 3293511) (lf 9224434997425697816650) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92919001325703) (lf 9371927859933582409756) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524510351) (lf 141300532871238) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556239) (lf 11141218342) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191877809) (lf 9076707893861119770646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023082331373585) (lf 7896026213243641315372) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 65424767508503) (lf 1157516374034399258) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 945866981818122314) (lf 65426781003847) (lf 65426781003847)) (node (lf 139654890217658) (lf 1071965573972082758) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 120407060603027) (lf 8855401025763917086774) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 1157540566511796298) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 97866601611286) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 7748524317148222898218) (lf 3522841) (lf 3522841))) (node (node (lf 100066833784966) (lf 9371927886321861476428) (lf 100066833784966) (lf 100066833784966)) (node (lf 2105505) (lf 90170289356826) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 130855172161606) (lf 66528037642281) (lf 66528037642281)) (lf 3440993))) (node (node (node (lf 11476787339) (lf 7896044219945569435678) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1157554856136638478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 90170289389594) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443416757) (lf 6567788572444494970906) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 7600896323561772761134) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 111061681578058) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 111060204470286) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634747998) (lf 1126015366570393682) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10478164998020239958042) (lf 8043681238323460374586) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 1157559260491448428) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 129752707727386) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 9076743933653255077930) (lf 3326247) (lf 3326247))) (node (node (lf 6789194545579406164104) (lf 9150548947436481200212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 135250937184374) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1007725) (lf 129757942218856) (lf 1007725) (lf 1007725)) (lf 3309941))) (node (node (node (lf 7527046286980976582794) (lf 7379481348182792060968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 11946696754) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 130852890706030) (lf 14027432081) (lf 14027432081)) (node (lf 136356019486902) (lf 891803996690890790) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 100615985488007) (lf 9298239972726016966702) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 1157552658723962918) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1098968478562287630) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 7453250308979743342630) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798350) (lf 9371909862027747311674) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 108861047504966) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 97867675353126) (lf 17114587351) (lf 17114587351)) (node (lf 3522871) (lf 8707809056576439468082) (lf 3522871) (lf 3522871))) (node (node (lf 102266259726474) (lf 9372026973210245202010) (lf 102266259726474) (lf 102266259726474)) (node (lf 972891882211819656) (lf 1071950178930245674) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980517101) (lf 8781343815899115896854) (lf 16980517101) (lf 16980517101)) (lf 3375485)))) (node (node (node (node (lf 10134560903) (lf 9371864807339775852568) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 141303217193070) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 90169484083214) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 9076545764274534137878) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113811198697607) (lf 8855364989270316662824) (lf 113811198697607) (lf 113811198697607)) (node (lf 101716973740197) (lf 1157518572789252118) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852466261) (lf 1098971776962953258) (lf 7852466261) (lf 7852466261)) (node (lf 69827377979451) (lf 909824992270172210) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7969822190145161576584) (lf 9371846809433940754486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67623924949035) (lf 1157552659529269298) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 8707773007988211138574) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 8707809049979369701414) (lf 3408145) (lf 3408145))) (node (node (lf 98967590600869) (lf 9298113886230101524552) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 13288669254) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 108863597101106) (lf 2105553) (lf 2105553)) (node (lf 3293515) (lf 9224416987425234813010) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110512261177481) (lf 6862963501421172195358) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221903) (lf 141303619879028) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 13557137482) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 9224443976037650251798) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 9297996777246626889772) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 1157536165243994138) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 1098989369148997706) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732084845) (lf 945866983428735050) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008776339) (lf 9150566945342316298294) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 1157562556744679498) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 127553416003606) (lf 8389369947) (lf 8389369947)) (node (lf 3293467) (lf 9076689890457726533674) (lf 3293467) (lf 3293467))) (node (node (lf 10920940896786848227366) (lf 8043744299713359953998) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 696393) (lf 1062934183582466074) (lf 696393) (lf 696393)) (node (lf 1621357445551554600) (lf 115462277578826) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178857))) (node (node (node (lf 13624500363) (lf 9371864810638310735902) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1157562552718147598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 891797398010511386) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 7748398207562563272730) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 7600959373956556062766) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 141302814769256) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 130851414065166) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204578889919) (lf 1108013062688784488) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 121508719730829) (lf 9371846811632964010042) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107757) (lf 1157560360137310318) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 11409850410) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 9003074050948594499626) (lf 3522857) (lf 3522857))) (node (node (lf 8560118009301034123400) (lf 9372026969911710318676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 909818393321357350) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 137454523727976) (lf 909387) (lf 909387)) (lf 3277175))) (node (node (node (lf 25840603766799) (lf 7379517376979811090472) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 17248632906) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 765703205513674790) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528306077753) (lf 1062940782531280934) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7895918115861830975622) (lf 9371765743541136310324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 1157560355305472038) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 7748380186566983991310) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 8707664934791293583398) (lf 3219847) (lf 3219847))) (node (node (lf 8191075032088930599054) (lf 9371927876426256826426) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341879) (lf 130851280060526) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 127554489745446) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 8781695123058330501190) (lf 3408193) (lf 3408193))) (node (node (lf 11068532865974057410602) (lf 9372063014101892137072) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5302231115) (lf 1125997772505301042) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 801730903692165142) (lf 139104127393965) (lf 139104127393965)) (lf 3506557)))) (node (node (node (node (lf 11208351879) (lf 9371657643955939688476) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 1319052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 1044913188271620110) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856946281) (lf 7453250300183650320406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 9298113868637915480104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573477) (lf 1157540563022135318) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716114) (lf 1125997772773736498) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523833435) (lf 1071954578855804978) (lf 8523833435) (lf 8523833435))) (node (node (lf 50029859676187) (lf 7896134305132256542774) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178115550791936065562) (lf 1157562555134066738) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138003676356819) (lf 8781713106670514438158) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211543) (lf 9003074048749571244070) (lf 3211543) (lf 3211543))) (node (node (lf 161631833489447) (lf 9371909869724328706120) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548465) (lf 15838806124) (lf 1548465) (lf 1548465)) (node (lf 2007273) (lf 129754318340146) (lf 2007273) (lf 2007273)) (node (lf 3227987) (lf 9224435013918372233320) (lf 3227987) (lf 3227987)))) (node (node (node (lf 900812294115631238) (lf 9371729702649489375262) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 105015105904783) (lf 90170759168014) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 15973056622) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 891802896508174362) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252833928) (lf 9298122878036193493036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 1157555956453589018) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 1071986463082397804) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 1098989370759610442) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120409073868947) (lf 9298239977124063477814) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010609527555859234970) (lf 1157560358258262098) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 135249997512726) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 8707773023381373927466) (lf 3490077) (lf 3490077))) (node (node (lf 92919941079177) (lf 9371909873022863589454) (lf 92919941079177) (lf 92919941079177)) (node (lf 179225630408775) (lf 97867541839922) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175145129) (lf 134153975529546) (lf 16175145129) (lf 16175145129)) (lf 3342697))) (node (node (node (lf 112710479093899) (lf 8043735266125826129950) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703085) (lf 17248239642) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 91270472106022) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 8707773014585280905242) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 7896134300734210031662) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 137449960644730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 738675010813771790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 1108015261712040044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282853224588) (lf 8043708259921224646714) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107357) (lf 1157562559697469558) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 14094205010) (lf 6376054815) (lf 6376054815)) (node (lf 3227955) (lf 9076897056040585953322) (lf 3227955) (lf 3227955))) (node (node (lf 3959808043) (lf 9298140915524447191126) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874311) (lf 1071947979906990118) (lf 57729796874311) (lf 57729796874311)) (node (lf 614443) (lf 137454792163436) (lf 614443) (lf 614443)) (lf 3408249))) (node (node (node (lf 1215997190170869775) (lf 9371765736944066543656) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 168229171789875) (lf 17248878696) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 1044926382411153446) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554745) (lf 1125991177314582566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026205551422750854) (lf 7379535399074901999670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622761) (lf 909820594022334506) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 6567806580245934718990) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 9298276008120105762874) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 9530572814) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 135251071254566) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 9224434995226674561094) (lf 3178821) (lf 3178821))) (node (node (lf 97318390292621) (lf 141303619682337) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439435) (lf 1107994369112064070) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 1044925283570614294) (lf 7584211023) (lf 7584211023)) (lf 3473791)))) (node (node (node (node (lf 13356032135) (lf 9371765730346996776988) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 11007000609) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 1125977981564436494) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225898279994892218925104) (lf 9076563778673043652630) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1187857) (lf 9372026945722454507560) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925860) (lf 1157559254720086038) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184283858) (lf 1071965572361470022) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204713140443) (lf 909835987386449990) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1270064574955225115) (lf 7896161326730020814902) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 103916399583387) (lf 1157554859894734918) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 84672461881366) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326231) (lf 7748434245155675324458) (lf 3326231) (lf 3326231))) (node (node (lf 100616656707719) (lf 9298276015816687157320) (lf 100616656707719) (lf 100616656707719)) (node (lf 1515681) (lf 90170020921366) (lf 1515681) (lf 1515681)) (node (lf 2007205) (lf 137450899849266) (lf 2007205) (lf 2007205)) (node (lf 3539287) (lf 9224471044914414518380) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10403029131) (lf 7896026205547059920926) (lf 10403029131) (lf 10403029131)) (node (lf 131404458746023) (lf 1157533965415399438) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 90170020954134) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114357) (lf 1071946881603321882) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 6863008546213539004462) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 141298385584166) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 11007016974) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 1062964971787092050) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539944263818) (lf 9372080996614564446262) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224218816401005428890) (lf 1157559260223012968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853149) (lf 93468823470106) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 9224281857446180896810) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402121) (lf 9150666037728258162766) (lf 128104447402121) (lf 128104447402121)) (node (lf 113812943986823) (lf 127554355789928) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803241) (lf 130855977467986) (lf 136905372803241) (lf 136905372803241)) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 9372026940224896368670) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 11141128230) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 111061681406026) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 9224443978236673507354) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 9371873826633658515502) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1157522971909570598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 891802895702867982) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 1108019659758551156) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 9371873833230728282170) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 84671791693850) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 16375906420) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 8707773027779420438578) (lf 3391797) (lf 3391797))) (node (node (lf 102816082649227) (lf 9298276023513268551766) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107668906183) (lf 801734201287524394) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 137455329034356) (lf 68727060930637) (lf 68727060930637)) (lf 3506553))) (node (node (node (lf 96216999387275) (lf 9150422822457658785832) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816485367955) (lf 17248927854) (lf 102816485367955) (lf 102816485367955)) (node (lf 119861130461395) (lf 1107976777194455078) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812360920) (lf 945849391242690602) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573028833030774806) (lf 9150422830154240180278) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 1157554858015686698) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 9224137726864941989902) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 9076689888258703278118) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 7896134315027861192776) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 801718808124735502) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 111062083518506) (lf 1826977) (lf 1826977)) (node (lf 3162439) (lf 8707908148962381332554) (lf 3162439) (lf 3162439))) (node (node (lf 103915460059277) (lf 11007172744) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860593516682) (lf 1098989368880562250) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129856700463) (lf 1107975678353915926) (lf 62129856700463) (lf 62129856700463)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1204363) (lf 6862900447727854010392) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 141300532838470) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1126034056389017716) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 7748380190965030502422) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198697611) (lf 9371846801737359360040) (lf 113811198697611) (lf 113811198697611)) (node (lf 102266796662930) (lf 1157509776696098838) (lf 102266796662930) (lf 102266796662930)) (node (lf 5973385299) (lf 1044928581434409002) (lf 5973385299) (lf 5973385299)) (node (lf 2056315) (lf 1107978977828323370) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 8855337975369133785142) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576115739) (lf 1157533967831318578) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 9002902898769591320590) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 9002920926362240368678) (lf 3260687) (lf 3260687))) (node (node (lf 11611218085) (lf 7896161336625625464904) (lf 11611218085) (lf 11611218085)) (node (lf 96718788214909369626001440) (lf 1343624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 134151828045866) (lf 1777873) (lf 1777873)) (node (lf 3342663) (lf 9224444004624952574026) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261111943) (lf 9372026939125384740892) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221931) (lf 141302814572648) (lf 131403519221931) (lf 131403519221931)) (node (lf 52232104501263) (lf 11409653802) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107209818288) (lf 9224281846451064619030) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 79724190736521) (lf 9371765739143089799212) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 1157518573057687578) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1044946173620453450) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 1098987171736354886) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102814874558603) (lf 9150548930943806783542) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001528610995) (lf 1157554860163170378) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029609626) (lf 108861718052886) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 8707755008982864412714) (lf 3195163) (lf 3195163))) (node (node (lf 100067236438150) (lf 9372026965513663807564) (lf 100067236438150) (lf 100067236438150)) (node (lf 9445588753034933305504) (lf 747682209665957914) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 134153707094086) (lf 62129453998121) (lf 62129453998121)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 8043618172535514284062) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1157555955648282638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 747682209934393370) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982617780) (lf 9076545766473557393434) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 30238650343447) (lf 7896044228741662457902) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 141300801503306) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 115458251046926) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186097745982) (lf 1062977066414997608) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1279072875734892573) (lf 8855337977568157040698) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4094074909) (lf 1157560360003092588) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 130852219371546) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 8707908131370195288106) (lf 3408169) (lf 3408169))) (node (node (lf 8560118009301034123428) (lf 9298122900026426048596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263121064070) (lf 137449960439930) (lf 113263121064070) (lf 113263121064070)) (node (lf 893003) (lf 130857453863016) (lf 893003) (lf 893003)) (lf 3162487))) (node (node (node (lf 918828892453707914) (lf 7600842277067709333544) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686289) (lf 13288874054) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 134151425589364) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371592886) (lf 909818395200405542) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118208171532423) (lf 9372026949020989390894) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639541) (lf 1157554857747251238) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1125990076326559758) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 8707628905994274553894) (lf 2105597) (lf 2105597))) (node (node (lf 87421577519247) (lf 8855419042361449857082) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 111060070760522) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 8707773038774536716358) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 9298276025712291807322) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1098971776694517802) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177933) (lf 9076491721079005593622) (lf 16175177933) (lf 16175177933)) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 7896161310237346398232) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 141303754063990) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 747675612864626702) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144046262788145326) (lf 9224119716864478986262) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198828687) (lf 9150512894450206359592) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025331) (lf 1157522970835828758) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852499029) (lf 1107978976217710634) (lf 7852499029) (lf 7852499029)) (node (lf 8389615707) (lf 945853789289201714) (lf 8389615707) (lf 8389615707))) (node (node (lf 972878685320454280) (lf 7896125297933001785398) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67623924949019) (lf 1157554858552557618) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 9002920913168100835342) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 9076743931454231822374) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 9371900862525073948744) (lf 1368103) (lf 1368103)) (node (lf 1564833) (lf 13557104714) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 111062620389426) (lf 1712289) (lf 1712289)) (node (lf 3391821) (lf 9076870056433054236754) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110512261243017) (lf 6862972508620426952734) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105904807) (lf 17248141326) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 14094008402) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 747687708432056346) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674566190327676371080) (lf 9371864818334892130348) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 945844442769276954) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1107996568403755082) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 1044946175231066186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194820755) (lf 9298140897932261146678) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001260109995) (lf 1157552661676752978) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 129752439291926) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 9224263843047671382058) (lf 3375389) (lf 3375389))) (node (node (lf 1333122668064800809) (lf 8855401038958056620110) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 696397) (lf 1125984578365767706) (lf 696397) (lf 696397)) (node (lf 1621361843598065704) (lf 127556905664586) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625))) (node (node (node (lf 7453250302387237781643) (lf 8855364983772758523934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 10805755926) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 1071941383105658906) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 8707628899397204787226) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252030385236410391) (lf 8855337970971087274030) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135802505322647) (lf 141303217422446) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 134149948997646) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578824383) (lf 1126027461198299240) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 846764701413228684) (lf 9298077849736501100602) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8389107741) (lf 1157562559160598638) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 11946721330) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 9224434979833511772202) (lf 3244331) (lf 3244331))) (node (node (lf 8560118009301034107016) (lf 9298276022413756923988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436416071) (lf 945847190340386854) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 130857722298476) (lf 909355) (lf 909355)) (lf 3309943))) (node (node (node (lf 43432789811215) (lf 7896026211044618059816) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 14094180434) (lf 1466419) (lf 1466419)) (node (lf 185823237144659) (lf 801732002532704294) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 1071947981786038310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026205551489900690) (lf 9371864822732938641460) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639145) (lf 1157562554328760358) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 8781397854696597929998) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 9224173768856100552742) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 9150666026733141884986) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 134149814943860) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 129753513033766) (lf 761937) (lf 761937)) (node (lf 3440961) (lf 9003056051943247773766) (lf 3440961) (lf 3440961))) (node (node (lf 1351139265865949226) (lf 9372081028500401651824) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1486237360290627659) (lf 909835985507401798) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135039063399170220) (lf 891802896239738902) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359103)))) (node (node (node (node (lf 13355835527) (lf 6862963500321660567580) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 2105484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 1062927586781134862) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111225898279995991999184944) (lf 7748398205363540017174) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7600842271574581174410) (lf 8855401018067335692328) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 846777897163571364) (lf 1157552657650221078) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960776315090) (lf 909835985775837254) (lf 120960776315090) (lf 120960776315090)) (node (lf 8523833403) (lf 1098976176620077106) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738724379) (lf 8855364996966898057270) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 1157536168196784198) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356811) (lf 9224434964440348983310) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227927) (lf 9224434977634488516646) (lf 3227927) (lf 3227927))) (node (node (lf 161631833538599) (lf 9150666034429723279432) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548449) (lf 15973023854) (lf 1548449) (lf 1548449)) (node (lf 1908901) (lf 130853829984306) (lf 1908901) (lf 1908901)) (node (lf 3277139) (lf 9003083094431732973676) (lf 3277139) (lf 3277139)))) (node (node (node (lf 900812294652502150) (lf 6863008537417445982238) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458746027) (lf 1157516373229092878) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 16375709812) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039931916340) (lf 909817295017689114) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10403111059) (lf 9371909854331165917228) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669491) (lf 1157559254988521498) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 1126029658610942060) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180253) (lf 1107996570014367818) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6862900449933387776138) (lf 9372026953419035902006) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029098) (lf 1157562557281550418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 137449020801046) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 8781559999676346351658) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824393) (lf 8855419053356566134862) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167279687) (lf 108862658117702) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712016073) (lf 135253487173706) (lf 16712016073) (lf 16712016073)) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 8043744273325080887326) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 1343649) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 93469495361578) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 8707809043382299934746) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421443301523) (lf 8043708253324154880046) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 141304022728826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 747687707626749966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 1126029660221554796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 8855364999165921312826) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 78074721927182) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 15570600040) (lf 6375989279) (lf 6375989279)) (node (lf 3277107) (lf 9224471008630530801706) (lf 3277107) (lf 3277107))) (node (node (lf 1342104577880981547) (lf 9371927891819419615318) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101532535098593321030) (lf 1098969577671262246) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1941613) (lf 134156391448686) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 1216014782356914191) (lf 7379535391378320605224) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 168229171806259) (lf 15839010924) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211795902611) (lf 1062940780920668198) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775456473) (lf 801734203166572586) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 7896044233139708969014) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1157536166317735978) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 7305676343195658960910) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 8707755006783841157158) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 9372062984415078187066) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 90169484050446) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 137450094542886) (lf 1827033) (lf 1827033)) (node (lf 3195205) (lf 9003083073541012045894) (lf 3195205) (lf 3195205))) (node (node (lf 103915460059301) (lf 1319048) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593524939) (lf 1126008767621578822) (lf 119860593524939) (lf 119860593524939)) (node (lf 7584210991) (lf 1062939682080129046) (lf 7584210991) (lf 7584210991)) (lf 6862900443329807499280)))) (node (node (node (node (lf 7305658333200028598407) (lf 9371783744745506291740) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 11007172748) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 10067476502) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 9224137731262988501014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225005489071464462) (lf 9298275998224501112872) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 1499191) (lf 1157560354231730198) (lf 1499191) (lf 1499191)) (node (lf 134155184308437) (lf 1098987170125742150) (lf 134155184308437) (lf 134155184308437)) (node (lf 139105067032763) (lf 945864784405479494) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064576834289691) (lf 9150539923744552026166) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393259) (lf 1157555959406379078) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 11007082518) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 8781451913285289263146) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 9372062992111659581512) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105529) (lf 747680010642702358) (lf 2105529) (lf 2105529)) (node (lf 134156258181284) (lf 111063962566726) (lf 134156258181284) (lf 134156258181284)) (node (lf 3539291) (lf 9224480052113669275756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11476770955) (lf 9150404802561591132190) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1157536164438687758) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 765694409420652566) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980549845) (lf 1098968479367594010) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 7600878309163263246382) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 141298654019626) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 91268994875406) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872510601273245884) (lf 1071972171041849426) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 7527172404258653405242) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 1157560359734657128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 97866870046746) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8560235099588448108586) (lf 3227943) (lf 3227943))) (node (node (lf 97318121808009) (lf 9372026966613175435342) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 129753379045484) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789159081) (lf 134154512400466) (lf 132506789159081) (lf 132506789159081)) (lf 3482023))) (node (node (node (lf 774704907479523466) (lf 9372062969021915398174) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702697) (lf 17248337958) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 115459727917138) (lf 14027448465) (lf 14027448465)) (node (lf 139654621749462) (lf 9224480007033692536858) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 100615985488019) (lf 9150548926545760272430) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 1157533967026012198) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 909817294212382734) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 1126034058268065908) (lf 1056895) (lf 1056895))) (node (node (lf 34636696838159) (lf 7896161328929044070458) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 11007000712) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 16510124150) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 8781560004074392862770) (lf 3424565) (lf 3424565))) (node (node (lf 102266259734699) (lf 9372062999808240975958) (lf 102266259734699) (lf 102266259734699)) (node (lf 119310502125705) (lf 891806193835098154) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 137455463252086) (lf 68727060930605) (lf 68727060930605)) (lf 3539321))) (node (node (node (lf 87420906365063) (lf 7600959370658021179432) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619585683) (lf 16375881844) (lf 102816619585683) (lf 102816619585683)) (node (lf 117661972979858) (lf 1125991175703969830) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445854497302812360888) (lf 1044928583045021738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261056277933719577) (lf 9297996782744185028662) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622809) (lf 1157555957527330858) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 8781451897892126474254) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 9224263840848648126502) (lf 3383707) (lf 3383707))) (node (node (lf 1319069) (lf 8855365006862502707272) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 891790800672309262) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 115460130095146) (lf 1810649) (lf 1810649)) (node (lf 3211591) (lf 8781713139655863271498) (lf 3211591) (lf 3211591))) (node (node (lf 130304812884139) (lf 17248321672) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 1107996568135319626) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1125990076863430678) (lf 8523735119) (lf 8523735119)) (lf 9371864802941729341456))))) (node (node (node (node (node (lf 9799024774) (lf 6862972505321892069400) (lf 9799024774) (lf 9799024774)) (node (lf 103915460010125) (lf 141302814539880) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629963) (lf 9530605582) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654084813006) (lf 8707610882799672016918) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 96217938911367) (lf 9371864816135868874792) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 141298251251734) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 1062942979943923754) (lf 6241820755) (lf 6241820755)) (node (lf 8523849851) (lf 1125993376337838122) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490711134344) (lf 9150485880549023481910) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 67624193450027) (lf 1157536166854606898) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733439179) (lf 9224263827654508593166) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293455) (lf 9076707902657212792870) (lf 3293455) (lf 3293455))) (node (node (lf 12148088997) (lf 8855392028460266979400) (lf 12148088997) (lf 12148088997)) (node (lf 1564861) (lf 11409621034) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 135251339690026) (lf 2105561) (lf 2105561)) (node (lf 3539273) (lf 9224480033421971603530) (lf 3539273) (lf 3539273)))) (node (node (node (lf 92919001391241) (lf 9372062967922403770396) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524477583) (lf 141303083008108) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 11946524722) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464106941382832) (lf 9224434968838395494422) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015049) (lf 7527109346167288709164) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633258023) (lf 1157522971104264218) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1062960572129968202) (lf 65426781003799) (lf 65426781003799)) (node (lf 138555311210682) (lf 1107994370991112262) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 120407060603019) (lf 9298122883533751631926) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001528610987) (lf 1157555959674814538) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224362949183415074970) (lf 111060741341206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8781541985277836836906) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 9372062994310682837068) (lf 1384489) (lf 1384489)) (node (lf 5704884297) (lf 765696608175472666) (lf 5704884297) (lf 5704884297)) (node (lf 66527500509225) (lf 135253218738246) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))) (node (node (node (lf 11476885643) (lf 9297996769550045495326) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1157559254183215118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 765696608443908122) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 9224119719063502241818) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 8855274920576303972398) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 115459728089170) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 127552879132686) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578889967) (lf 1071984265669754984) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 103914386186381) (lf 9150485882748046737466) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 1157562559026380908) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 134150754304026) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 9224416965435002257450) (lf 3424553) (lf 3424553))) (node (node (lf 8560081976655523119240) (lf 9150666041026793046100) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117661167575174) (lf 801732002264268838) (lf 117661167575174) (lf 117661167575174)) (node (lf 892971) (lf 134155988795496) (lf 892971) (lf 892971)) (lf 3211639))) (node (node (node (lf 918828892453732493) (lf 8855220874082240544808) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 17248600134) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 135250937217142) (lf 14027399313) (lf 14027399313)) (node (lf 139654554370230) (lf 945847192219435046) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 118209782210711) (lf 9372062977818008420398) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 1157555957258895398) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 7305658328797149446158) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 9224137740059081523238) (lf 2105593) (lf 2105593))) (node (node (lf 105014032031887) (lf 9150566947541339553850) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 127552745177192) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 8781560015069509140550) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416811) (lf 9372081016405773746266) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874766045320) (lf 1125993374458789930) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16980484269) (lf 9224065673668950442006) (lf 16980484269) (lf 16980484269)) (lf 3416479)))) (node (node (node (node (lf 13355786375) (lf 9372026936926361485336) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 141304022499450) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298815690) (lf 765690011374141454) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017433774) (lf 6567806584643981230102) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 6420178585566483398790) (lf 9298086847040151207976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 1157533965952270358) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 1125993374727225386) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615675) (lf 1044932981091532850) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 9150503894947532996662) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 1157555958064201778) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 9224281842053018107918) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 9224317884044176670758) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 8855401035659521736776) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105535) (lf 14093975634) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 115460666966066) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162451) (lf 9224480037820018114642) (lf 3162451) (lf 3162451)))) (node (node (node (lf 756688309946753158) (lf 7600842271570151194654) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 96218744414351) (lf 1157507577135939598) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 15570403432) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 765702106941571098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850316) (lf 8855401020266358947884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 1157540563290570778) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1126010966913269834) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 1062960573740580938) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102815008776331) (lf 9371927874227233570870) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001260109979) (lf 1157554860700041298) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 130851950936086) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 7748542331546732412970) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824421) (lf 9150548944137946316878) (lf 97318121824421) (lf 97318121824421)) (node (lf 178126521466952) (lf 91270472073254) (lf 178126521466952) (lf 178126521466952)) (node (lf 16712081641) (lf 129755928952906) (lf 16712081641) (lf 16712081641)) (lf 3260777))) (node (node (node (lf 95117487743115) (lf 9371873817837565493278) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719377) (lf 17248206870) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 1098962980869931034) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 9224137733462011756570) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 9150485876150976970798) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135801968320663) (lf 141303620075636) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 738672811790483470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310388959) (lf 1071986464693010540) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990895282853224602) (lf 9371864826031473524794) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107381) (lf 1157560360539963508) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 13288898630) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 9003083058147849257002) (lf 3391789) (lf 3391789))) (node (node (lf 1400875) (lf 9372062998708729348180) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1044926382142717990) (lf 5973286983) (lf 5973286983)) (node (lf 1007691) (lf 134156257230956) (lf 1007691) (lf 1007691)) (lf 3342711))) (node (node (node (lf 43433863553039) (lf 8855256902879259574312) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 17248698450) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505580115) (lf 891803995080278054) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 1098969579550310438) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026202252887867526) (lf 9372026952319524274228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1157522972178006058) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 9002758783581515202574) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104910) (lf 9298239979323086733370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 135249326571638) (lf 8523341855) (lf 8523341855)) (node (lf 729169) (lf 130853024677926) (lf 729169) (lf 729169)) (node (lf 3473729) (lf 8781713137456840015942) (lf 3473729) (lf 3473729))) (node (node (lf 1351139265865973805) (lf 9372081032898448162936) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 120410416455883) (lf 1062958372838277190) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 909817294749253654) (lf 1957999) (lf 1957999)) (lf 3383707)))) (node (node (node (node (lf 11208417415) (lf 7896026204447548293148) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 141297311645718) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815628) (lf 1071934786035892238) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 111225898279995991998988336) (lf 8707628897198181531670) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7600842271574581174406) (lf 9150548923247225389096) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424759972) (lf 1157554856673509398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854716114) (lf 1044943974597197894) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 1107983375874834482) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738740763) (lf 9150512902146787754038) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1157540566243360838) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 9224443971639603740686) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277079) (lf 9224443984833743274022) (lf 3277079) (lf 3277079))) (node (node (lf 100617059377319) (lf 9298239987019668127816) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 16375677044) (lf 2105533) (lf 2105533)) (node (lf 2007277) (lf 134152364916786) (lf 2007277) (lf 2007277)) (node (lf 3293523) (lf 9224444023316650246252) (lf 3293523) (lf 3293523)))) (node (node (node (lf 900812294652559497) (lf 7379517371482252951582) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403384971407) (lf 1157518572252381198) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 16509927542) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980582645) (lf 945846092036718618) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 9372026947921477763116) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1157560354500165658) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1108016359613055086) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180221) (lf 1126010968523882570) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043492070650799079562) (lf 9298276005921082507318) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 1157554862176436328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 11007115290) (lf 14832853197) (lf 14832853197)) (node (lf 3522847) (lf 9002920928561263624234) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289447) (lf 9298140911126400680014) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167328839) (lf 111061681373258) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712016041) (lf 137452510462026) (lf 16712016041) (lf 16712016041)) (lf 3408241))) (node (node (node (lf 112710479126669) (lf 9298122870339612098590) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 2105508) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 97867541872690) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 8781713113267584204826) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 8855364992568851546158) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 765703206922960934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 765702106136264718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 1099009161968910446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 17044242358287) (lf 9150512904345811009594) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1147016) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 15839035500) (lf 8523603999) (lf 8523603999)) (node (lf 3309875) (lf 9224480015829785559082) (lf 3309875) (lf 3309875))) (node (node (lf 102816082665643) (lf 9150666042126304673878) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035271) (lf 1107976776926019622) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 137454926381166) (lf 7584194637) (lf 7584194637)) (lf 3449251))) (node (node (node (lf 1216014783430656015) (lf 7600896320263237877800) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 102816619602099) (lf 17248911468) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410819158163) (lf 1071947980175425574) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775456441) (lf 891806195714146346) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261038684137005078) (lf 8043618185729653817398) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622837) (lf 1157540564364312618) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 7453250295785603809294) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023))) (node (node (lf 270361) (lf 9372080998813587701818) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 747675612596191246) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 97867943788586) (lf 1827025) (lf 1827025)) (node (lf 3260741) (lf 9224444002425929318470) (lf 3260741) (lf 3260741))) (node (node (lf 95119232770189) (lf 2105480) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263389532298) (lf 1062960571861532746) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574799) (lf 1071946881334886422) (lf 69826572574799) (lf 69826572574799)) (lf 8855220860888101011472)))) (node (node (node (node (lf 92918464454791) (lf 9371864809538799108124) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049777679) (lf 17248321676) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 10335911962) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107217) (lf 8707754997987748134934) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225023081257508878) (lf 9372062974519473537064) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 31339772796967) (lf 1157562553255018518) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1107994369380499526) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 1044943976207810630) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421711769747) (lf 9371900852629469298742) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393243) (lf 1157560357452955718) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 91269531746326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 9224173771055123808298) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446375) (lf 9372081006510169096264) (lf 100067236446375) (lf 100067236446375)) (node (lf 1450145) (lf 765694409152217110) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 115462009143366) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 9371765731446508404766) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1157540562485264398) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 909809597496770582) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980549813) (lf 1107975678622351386) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161436819) (lf 7896026214343152943150) (lf 14161436819) (lf 14161436819)) (node (lf 105015642841239) (lf 141299190890546) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068499) (lf 93468018163726) (lf 135804653068499) (lf 135804653068499)) (node (lf 2089087) (lf 1098993768806121554) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 7600959380553625829434) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 1157562558757945448) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 111061009776666) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 8781596028473365381162) (lf 3260711) (lf 3260711))) (node (node (lf 101716168319113) (lf 9372062995410194464846) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211393151111) (lf 130852890673262) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621220008) (lf 135254024044626) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506545))) (node (node (node (lf 918820095555379338) (lf 9372080983420424912926) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702673) (lf 11409825834) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 127554355822696) (lf 14027432137) (lf 14027432137)) (node (lf 139654621749430) (lf 765703207124287526) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 118208171532435) (lf 9371909855430677545006) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 1157536166049300518) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 1062939681543258126) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 1126035157779693686) (lf 1056889) (lf 1056889))) (node (node (lf 52231030431767) (lf 8043744288718243676218) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091053) (lf 91268861460518) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 16778559610) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 9076707909254282559538) (lf 3359031) (lf 3359031))) (node (node (lf 95669055742090) (lf 9372081014206750490710) (lf 95669055742090) (lf 95669055742090)) (node (lf 128106595147913) (lf 909820592344612906) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 738675011350642710) (lf 62129722466349) (lf 62129722466349)) (lf 3187075))) (node (node (node (lf 96216999387271) (lf 7822320299542938452008) (lf 96216999387271) (lf 96216999387271)) (node (lf 102266796671155) (lf 17248977012) (lf 102266796671155) (lf 102266796671155)) (node (lf 119860996235410) (lf 801734201555959850) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445854497302812229816) (lf 1062942981554536490) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462601) (lf 9371783759039157452854) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150418326558640242840) (lf 1157559256062263338) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 9224173755661961019406) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 8560199068592405823526) (lf 3162383) (lf 3162383))) (node (node (lf 1319065) (lf 9150512912042392404040) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 909805199181824014) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 127554758180906) (lf 1810641) (lf 1810641)) (node (lf 3227975) (lf 9003074068540780544074) (lf 3227975) (lf 3227975))) (node (node (lf 130303739125901) (lf 141298385354790) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315497035) (lf 1071986462813962348) (lf 7315497035) (lf 7315497035)) (node (lf 8523735087) (lf 6272640665065582018582) (lf 8523735087) (lf 8523735087)) (lf 9371873810140984098832))))))
set_option maxRecDepth 524288 in
private def p30860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe741cb80bf0502166414d509983060a6a84bc5970dc61b9c49c86e51276161c2c08493123e18b453f50958df61c8a849ca810cd229ca815d02b0fa542462c383a3073a0424005810ca11f16041d1839702a5423605e8006a1170e5c1c785f5066d41de1979076a1132c8420e8b4ca10f010409f5085865e04d23a1c6e50dc61a8428d85f48ddb1d0c37683b4a1070a947ef508187420e3c00b8011048141fe26283c8a0fb02f43d0c041000d152e37185670b1d04be1ba812f02dd14b6296854b0f420512833c5790dc6419a497c64d0c92206c47f8115125d41ee1c7857902dd04960928121000d41e60be814ea0ef02ec1425075800a0782839c6e30dd218224a0c17d06a60dc41d240cb91e6032c4a0507188fa148209dc25b042504e609d8005027118a637484650c5131b615482ab18d941be2bc857b074941b63748628a0d7295c52a83a4a0d30fbc22243bb8776001a833c6090891419601d805ca0c7197416a47a18ae21cbc3f387a0a0c305f42a2805b02a1417e2ba84448fdb1fbc3f6505d8e4a1c4e3f08712a0b73b0c27f8eb6a0b31f9c3ad47c9823a1e4c393c7c90e4d415e23480c0a0ab08b40f15053864a0af413f5051864a0af41424ad3943e28741d2475d95a62b541d24731828a0a2439887d70eb9413e1ab826307492b662cc840e820b05fc082416982f605a252ec41f0765296652c8a5d0749150e2a186bc8d9b1b343044ad795ae2b641d2504d86e20cca825c01b000d400e8018712a09306140d050478ba641162e28d8094c3297c53083a4a08714f424e504182fe042a81fc5c71d5d40f60bd837502d140ee03c90398e061dfa81bc4a52017402c1da503580f21cf639e87038f921c0a819c4c3090140c605f8d52a05f0cb40f1502d8d8e199a815c7e70e5d40a63708619070a1eec3de876e8f6f1f9c3db5027807a07dc02e502580020f224bbc0bf185921ee39f88798f6a1c5a43ac5810af202fc05d85228d331404807468d8dca1b8c346868f0d2a1a644f346eb8dd21b9c43d88750b4221e2346c6e50dc61bac4b5868d12ed1bae349868712d117d60c686e90dca1b8c2c0857907420e3c2fa86eb0d421a8c19686070c120904042808b08761484811c0bf000d405e80b83b2a0431e7c3c146f18e8611c43788798a03f0024048501d800e00240e550138dd21b9c809501b8de21d0a808c7431fd30edc376c6f10f091bae2fa818d0dd21b9c37286e30b0215e437686a10d463f84303865d0cbe13e418085210832127c14e84331fd209d47f98751162e1bac3be83b69fd32c248068b048ddb17d40c686e90dca1b8c2c0857907460e741cb838f05a6181c30486a10d46106410b84f906020ccc11b816f0dda3f745538a392022148480c8a8d0eab055c08e80790e4a1c063f087008ddb0e3c2fa86e30dd218241cb86e50d460ccc11b818d073a0b4c58885f50dca1b8c35183010dd2182410b8fdf1fd229242bc838f074605bc2fa86e50dc61a8c18086a109f21ba430482170c0e10642c090190a422ccc2198755163e1bb4382873f0f0201dc0c883b30136069c1e58a0d001600ca80cc58b0af2145c05c8445098a00640794fdf9fbe06527eec2a71fba3f6280bc7830f3e1d02498c6e90dce16942d38930a023106427c8517086640445845015a0120eda809c5a50b4e275a808cb05201f128c806c3b7201711c4804c77d20071f843c847898f921e222fac6e50dc617d43504fa7892e247a2fac6e50dc617d43519003065a3e9c57e90079f9240162e38b40a0072c3c2e08b0d157f166455f49158c0217e448a4b4f8dce1b8c14e82a70cc22d3a800c4a31fe53ffe00580069ffb168459c4ffb8c5e18b41398fef08dd3fe63cf87968f2b1ed43ca4ff78dd21b9c3718939126217dc48b4fe78f2e11ba2facfe70b0215e429084f90dce1b9437186a3060217d414e82a70cbe2d2c2e08b451feb166456847558dce1b943aa879504e611bc14384830c8a3faa7f9c47104ea3fbe3cb879f0ead17d62fa86e70dc609d43ab86ef0f2e3fcc2388fef093e19727f9cb3115931704597859915913fbe13a87570dde1e5c3a886eb0e7611bc2388a7b093e17047f684a31fde2c6c00c83c9086a290c7f8c21f03293fbe2cb859909122b3a7f6cb450b2e3fae2448b4e8beb09b40c686e90dce1b8c1ce838f05a2197c7f482750ea21d5c37586ef0e761e5c7f5846f08e23fb425381950bea2d2a7f6ca990b822a5c2cb848915353fae37486e3166206542fac5ff0bea24d27f3c5171fcd3fa61538fda9fcf3f9c59385c1164a2b162cc8ac49fcf17142e58fe59f922d027f1c5cb160d3f8637386e3073a0e3c32e865f098e0b427efc73b0dd61d4413a4fdd832a3ebc3a84fdb854a2a727ecc2a704e93f5e3da87549fab02940048fd38072024a7e8c64f11cd3f3e32689be9f9b00e47e7478b8f3e1e2a7d3cfcd1f4d3f3e00a80069f9b16647e5c5cd15793f262cc8acc9f8f1f7c3b94fc58dce1b8c261865c9f870c2413a4fc1817e0a127dfc0b71f7b00440034fbb80723ee600480069f6f00e40034fb58fc21df23a6c7c90e9926d64dc85f913693ece32e82c709a13ec626284809f5f1f8439d4fad883a0eda7d5ca9904362a2a7d4c6e90dc608c43044fa78b82173457d4fa5858a197a7d1c3a1073a3e860cb81c49f3f162c2c383b907c1) (ReplayFast.packedGroup 6 0x25e422885a103060614456418384a617741a581ef0c361edc3a740558dc61b944d486e9134a015401587fd02f2096422a80a30e161bcc3a786f711da060c45685dd069607ba37bc6e300aa00b4405802b0ffa1b9c4d386e5135218bc37b4055860e1b8c37389a70dca26a437489a500aa18bc47681830f49054e2c583a30742019c0328039016101560a986e70dc6269c37289a90b160e8c1d0875b0ffa02c401c8055103e0194299834d030623b417281750e6101560a983070dc61b944d486e9134a01543d2c8ad0bba28223adc1530b020e8c1cb809b0eb6060c03380610ed700ec0a7475b8dc6161c1d1839d11da1fec37bc6e70dc6269c27182e50dca26a41a386e9134a115412c81790db615e41d1838f05121d6c379870b0e3a1dac05080f9070a01a4061815d02e2212a0a9c3070dce1b8c4d386e513521ba44d283a1073a0e5c37b859f0b42168c4bc88870f4a1ff40a981790fb2084c0c188ed068e1fa40e58fa914f6184c53b47e985ca00b440584e301fa0a2482c871c8fb31b8c37489a5060e1b944d488ad0bba289a0a9c6e30dce269c37489a50dee16844bc85a3110e1e9418386e5135216041d183970c5e23b40c188ad0282054a3d2c58b07460e8401580b282a7054c40f476f8dca1b8c1538b530e971a8c19885f48e1f1f6433846f78b2a2892358c2a700450c1e2cb83070dca1ba437186e7134e26a44d2858b0b0e160437b862d13421ac42c88493144a19a42d0897907c23f1456846b18dca1ac437481890bd91bde1838a2a8d630c1c37286e30dce269c4d488ed0b2e18bc51543078dca1ba42f685d50dc61b9c4d389a9134a1b6c2c083a3072e082c0ff87a50fce16443a588ed068e0b942cb8aff167627cc2d085a312f2221c01580250ffa096422a80a30e161c3c37986f70fca1dbc35886ad070a14cc183881f029e04944a7474b8b2e1b9437485ed04161d2a3f3c6e70dc6269c37289a9073a0e5c315862f053623b23dcc72f0fce1c723d2c6e70dc6269c37289a90f7218bc3d288ec8f731b9437485ed04161b8c1d0839d0b22073444386e50dd217b42ea86e70dc6269c4d489a50db60b9c12b85a30f72015440f8533069a4264358856f0fd2186c404c6f70f751ee637386e3134e1ba44d285a304ae0b9c2ea86db0b0e0e8c1ce87fd08aa186c3dc86f50faa19c427187fb821a202a3d2c6e5073a1ba42f6820b072e18ac14d478d8d0a1b8c37289a90b0215e41cb838f067214944a7869113451d2e1ce8397053518561d08397042a00f41084141828207942ee8067144d12ae50283d1140d0a5e009800683d70e841ce901c80a71bec3a5402380a6008c2c385810939014e2c9862b0dc61ba449a86e71272014c48585a109c20a5c372893b0b16160459b85dd0bb62294488841700b2016c3fd881b03d60b9c172887311d6060c5654401816e3ffa1d3c0b51ffd008e37286e312761b9c49c891f0c5a1ba449a80531216168414b858b0b020e741cb83a71222105c011859316861774452805900b61fec40d840105ce0b9484b8872804716042c582970dc61b9449d86e9126a014c48583a71222105c207803f0dce24e42d0858707460e841ce8397166e1774452805900b61fec40d840105ce0ba41728873101223ac0c181cd0046001c08480b70529112e2c983e6884302d400341eb8dca1b8c49d834d0a661ba449a845504b205e437389390db60e8c0f544018dca1b8c49d834d0a661ba449a845504b205e437389390db60e8c31684dd03d719c43e987d50de61bd4397870d0f46050c0508571021e056c034907b107d014e2c585870896167c1f386e30dd224d437389390896168c439859f052e1b9449d86db213e4284016802b10121fec0bb84e308aa014c48885310bb6028c385870d0e1e1c4437986f50dee1be43c6871f0f4a1efc20080fb0ae2185c21089191f3e24a433084ab1689014e37186e9126a1b9c49c844b0b4621cc01587fb005a202401290a1213e0a5c2c5858100a6105a0afc049000d014e37186e9126a1154373893909c605dc14b86e512761b6c2c083a3072e028c385870d0e1e1bcc37a86f70e5e1d3c3f2871f0ede1e9407d815f1036016c029814f114a001c05e80bb024217741a581eb1f4e2c3447f830b0d59057e06186e50dc624ec36d857907460e3c299834d0ae2050c1c2815f021e05b441f444b852e1b8c37489350dca24ec2c58581089617742ed88a51222105c02c805b0ff6206c0bc82590a660d3430a870b0de61cbc0a2461580b21fec0bc909a88970a5c37186e712721ba449a86e512761b6c5048b3707be427c22587b90dea1f548508615123e18b426e86708c2b1b8c3738939052e28248508b3707be1ba449a909f08961ee437a87470c2a138c404802d035a21ca850c2e705d221cc01688088c2b0a5c5048b3707be1b8c3748935213e112c3dc86f50faa1b9c49c86db0b0e1604338862b0939112e14b86e30dd224d436d858b0b0215e430d8615089e112c22a85ef122224643fd8417014a112284fc25704b221cc01587faa13b161c1d1839d0219426e22a80a29647140c5914fa78dc61b9c49c86e51276161c2c0862b0c5a3e9a84cc34d0a6619c435887d30fce1f923bcc79f0ef1425e84c88ea852f165c84b86e30dce24e4372893b073a0e5c2cc829711d618bc5675097a12e)) (q (ReplayFast.packedGroup 6 0x8437186e70dd227ac06b880f05d2138c0bb86e513da1b6c2c38581073a0e5c01e80fb000e1c8437c87db0102167c338862b0c5a18bc4e588ef092e027605f829881031b8c37386e913d6035c40782e909c605dc4fc80fb0e3e1bd43d1871d0de61d3c3978579071e0e8c03e817110b628bc5478a89152a2a1c0e786e30dce1ba44f580d7101e138c0bb86e513da1b6c0fb88b7069607a40f6825103520504400889b00aa00ac02b8999104a0f4c299814302b615c203eca89151e01f410b89f900d2008437186e70dd227ac06b880f05d2138c0bb80a501f6200401780310e3e069c1e586f503221c343a0809f0dde11343c183b280fb1b8c37488e513f201a437186e70dd227ac06b880f05d2138c0bb80a501f6200438f824f0dea1c3404e40218dc61ba406b880f0002066401080150022004c03f808111ca26f4306807d151e2a2454c8fab083a2a440ef805907ed01f637186e90332035c407802100fa216c04089bd0aaa01fc472836d002a002400982df0b3e004403486e713d60ba427181770dca27b436d858107460e5c15686470cde1f443e986fd0de61cd43978163021e053c412815d8a660512010c6e30dce1ba44f582e909c61b6c2c5857907460e841ce838f0162002c007800d0042007c0b8875b0b7e216c54a8a4115c60ab4062815d02ae191c0118ab10cde0b443e886fd0eca0c441208af908a70864472431184da1b9437186e913da073c195897106860c421ddc6e90dc6162c833860c84ab16540e141998dc61ba4400800300021b9c4f580d7101e0ba427181770db6162c2c3819909b6113422989bd13320eec07e89f70e42002c00686f9149e1f6c15686fb07c1066637186e70dd227ac06b880f05d2138c0bb86db07420e741c7824f04aa0944472889b116e066407e89f70e420024005800f0df2090452787db03ee0ab40e286fb8c8e167c33744db8dc61ba440086e713d6035c40782e909c60da60bb80fd01461c7c3eb870c85bf162c2c383a1073a072c1f285e0855b1ba437185870af20e741c784d705b22764064802281af424441f82ad01861ba437186e513da1b9c4f586db01aa212c06c80d7016e02e405a885b104a2764011866109b6193416f8369156e2ccc588811302223fec4b8866d21161f7415786fb0ec50ab641f80c30dd21b8c2c0857907460e841ce8397071e001c01e8039007600fc3b5907b104a216c43982ad0046036c4ec85530e5a044c08889e312e2149419985f50586090451a8ad711ca182410e8ae68e5b1b9437186e913da0d3429981750db60e5c1c781430e5a1ccc37e86f90e6a1fac0b086af06ca1a1419c8970855b1b9437186e913da0d3429981750db616042bc8369055a050c39687330dfa1be439a87eb02c21abc2a786850a4a278a156c3690dc61b9c37489eb05be1b944f6834d0a661b6c2c08579072e0e3c089811113c625c429283330d0a17d413686af055a1f8c3f7875e82b31b9437186e913da0d3429983a320f6216c06186e713d61b6c2c08579072e0e3c55a8a47022604440ac89e312e2149419986850bea09b43578ae90fc60b0c37e80230ebe0b7c15648738dc61ba41d1907b10b61b944f686e713d6161c2c08579073a0e5c315862d0c5e272c4778497053221cc0798481058609dc29289710bea044455148738dc61ba41d1907b10b6162c2bc8473098a278c2228113137a28c4555841f1551212e2c083a3072e20fc05a814e8ed716041d183970ed520fe1d1839d0b0e042240fc2e90cda206e07e87db10171e9c39047fd808a0a5a3fdc5a5140d1fa637486e3047a18223c6c2cf0cbd05161a681448eb71ba4371875b0b421e323adc6e90dc61d6c4cc47e78b46281a3cec6fb0f391f6607e87b902891f5632b87510f8f1f843e347a58dce1b8c3d247b7807641ea30ac615000d1e96266865c8def2c6c59784a31689050637486e50dc6050437b89ec8f1b169c44d475b8b462212398c4d10cb91c2e32689d88e131b9c37286e313de19344ef46f78bbe22e2356c6e50dc61ba44f683a1072e085445c85df144d186e16c828082831ba437181408bc31ba437385bf0dc627ac44d89990b4e281a189cb111fb62baa0a0c5db0bc222da02ac1410b260152183c0c50c9a2a72137c39d072e0e3c16a8197016a094e19b81e280ab015437186e513521b9c4d3839d072e0a6c47681838c5e29fa0a0c6e70dc6269c37489a50282221c2d180551595050602a86e70dc6269c37489a502820e841ce81cd038a00340c1897903df16845654183860e0e5c1d08055042a185437180070fce08440e786e7134e1b944d486e9134a1b6c2c083a3073a0e3c015802d0ffa017c405817904b2115405184e305d21c2438686fd0dea1d9438f87d501f619b40618647029e043c05d812502460a5416a894f134623b4011834304de1a44189414180aa0c1c37186e7134e1b944d486e9134a0e841ce88ad0bba2cdc2d085a312f2221c0e6802b0282207c84786e90dc626943fe8455060e1b944d488ad0bba27c41a5825300aa1b6c03087e7014600f401f803b0e161e3437987e50d59015618386e30dce269c37289a90dd2269402a88870b46060c45685dd0b2a2cda0c1c1890dce1b8c4d386e9134a015444385a30dca26a4476862f0b36165459d40558dc61b9c4d386e513521ba44d286db00aa) (ReplayFast.packedGroup 6 0xdb62c986e50dc61b9c4f780210b16161c2c0849513a229cc2d085a3133e22841f3802d0056204440182590042115437286e30dce27bc17484dd06d10d1e01d83468287050c49d436580421b94371858b0b0e0e841ce81cd07ca22843fd899e869b1b9437186e713de00841d0839d0036003c0e287e711410d1e05d800682871b9437187090286277a0f6cb111fe62cca0a1c0c91539015637486e503da01542c58581028509461288823103a045c409425184a22124089896a860f1b9437186a285bf10d41fd42ad81723ec213cc279055a0c341878aee855b2c0c1848b1284f32a9455c830b154d050637486e500ab050402a41ed8b3607b2128c115022221620f6c3a1072e165c10a415d8dd21b8c303415995c62cf41538b0a828317b40a04021804228520a2c6e50dc61a820a1c597082d05060a08a2681af002403e40818096001a03ec043000d008637286e30dd227b437389eb01ae203c0bb84e305d201f40a2807d0dc61ba4040885b0042035c40781770b020e8c1cb814f021e00ec0928143000e25c43f1812306ca1bf44f187350a9e05820a1c6e50dc61ba44f686e713d60564477862f068e008436d803b024a001c4b8812313c614ac34886ae80fb1b9437186e913da1b9c4f5815911de18bc040885b0042035c40782e909c61b6c1ce838f01860314011807d05aa191c33687d30de61cbc0ae882503da00ec00380bd028505760bb815c83db16041d18397029d01f637486e301ae203c040885b018e2764061807d0042161c2bc83d309a602fc00380390076294c0ab8a2c82b31b8c374807d00421b9c4f580d7101e0ba427186e513da16041d1839705be0f4c0ac859b03da001c01d814f104a14cc1a6831083db02dc05f8279055a0944011415985be1b8c374808110b6008406b880f060e056400380b704f207b454d41598dc61ba4040885b0b020e8c1cb803d007200ec01f8a47029e2ad40ab882502b22a6a183c07d05be0f4c1b686e30dd2020442d802101ae203c37289ed0dce27ac2c3858107460e5c31689cb092e02fc0038fb7007600fc0a7882510e6112c088811312e2278c13b847300460c1c4ec444b956219a455b43ffa12629fa1e9c6e70dc63e921b6c39d072e0d8e2ca834b8b260a6a188c1770fb10b7e1ce8397052a166c14c42518dc61b9c37489eb0b0e15e454e84d30e1507a605a81998076001a070c0e1000d058e3eb871e823f162c1d183a1010602c2040c18300420204003857907460e3c05b80bb02d902060c18021073a0e3c040811f05aa0374003411f8306008408f800682871b9c37285870b02058c24a8644823f1b8c374838f0af20e8c040807d059e05b408786470dce27ac06b880f05d2138c0bb86e513da1b6c08f882502c614cc1a6862b028640ac33640818dc61b9c32f808082c71b9437186e913da1b9c4f5839d072e058a040c023030600840408006828b209429981450f7203e2040c6e30dce1ba44f585870af20e8c1c780810c9a276406f84d3017a05b20c1c3a300721eda040c6e30dd2035c40785870af2020405a80bd153a134c16f40818af20e8c1c7808102d9047e2c083a3072e047c0a74081818601f40c686e30dce1ba44f580d7101e0ba427186e513da1b6c2c083a3072e0e3c0c1814f0c5620943368533069a1f443e986fd0de61d7c3f282af0d5e0d8c342833712e101f601086e90dc61b9c4f5807d0102001c05b80b50332216c06e80df00462764330864d156e2bac58885f521162d4c186897083331b8c374807d01ae203c06186e713d60ba4271817703321bcc38e80fa83331b9437186e913da0e5c03e80210102001c05a85810746053c412834d0a66035c40781830c5602e40bb86db0af21cbc3f281430d5e044c342852313c5020637486e50dc60e8c1d0838f007a00e401d8199048241ec472885b00d62004028804f00aa17b40a08afb01022b920c1c6e50dc61ba44f686e713d60e741cb80b702c70a640f4407d80421b8c37480d7101e15e41d1839d072e0e3c03e81630332001c18881830b36094414c41838dd21b8c477859b0dca1b8c37489ed0dce060c4f543118dc61ba406b880f00fa058c0cc8021000e1b944f686e713d60ab4477862f14fe035c03e86e30dd2203c0b181990042001c15683110dce27ac37285870b020e8c1d0839d072e0e3c3228593038a12540178477017a11d405f8fe1014a1a840a7833713b20b44518892f14910c4637286e30dd227b437389eb11de18bc2c5858707420e740e185e108962b3a16fc0c913b10ab637486e30af20e8c1ce8397071e0a54128c2790176008c0b680c510b507b6062802283d3060c47741998dca1b8c37489ed0b0215e41cb838f007a00e401d803f146a17d419c8525149625c434889e282c701f401086e30dd2035c407857907460e741c7806902e2216c062815700460b440b18007007a00ec55280811545058e05d8a5280fb01f40b186e90dc61b9c4f580d7101e0ba4271817701f61c74379874f150e073c37486e30dca27b40fb88b7069617640f6416395121ba43718a8b010228bc0b188e51f561104306416395122a2c0408a2f0dc61ba41d0838f04861104303409f95222a5c2c58581081e0ffc02a40818dd21b8c1d0838f00d2086412088e480fb2a2437486e307420e3c03e8a2f010209042298a8a8103))) (q (q (ReplayFast.packedGroup 6 0xb4c5228a35149228e4336c6c10d61198605a816501e518be5a98b210dd2161c2bc84d7153e12b415489228c5b02d40b2813e8c3302d47de45fb869a1ba437189550bf2256a2f0c68f0d2a00922a9c6e90dce154c49889050b46241a2eccb5316262cd415384a30de206522b7c313054e0aac546456d96a63f74589455595c605647ef8b0a8aa71ba4373886f10e21684435454f87420e74299c401039514be51d8a490dd21b9c2c38579145e135c15584ad124a248c2d185a103dd14ae491886d0b462492282cb29162a1b8c2c38579091a2a4426b84ad11bd1386445888d0b4221f226ec6e70dc61d6c44f44db9642161c2bc84d7153e12b41548912852b1b9c371829489531ba437388d911ae16844654497936617e44d64295852a125c3258649117d125e37186e7052a008c32688de891b00440b2809888ef40440ca44758b42225a229c2a7161111464e9868b13a9113e4f488990b4e265a226cae5168a0a9c586444b8dca008c47b868911f9109634b869100490ffe1ea89b90d1626da1eac6e50dc6254c4ad868912b10db6355866912e50d962fb87f700da20c21a6c6010bf600821a4cab3061e2d32188c6e90dc6213c42685f9105d0ba646589830bf225f2172c55d0db10a564608fd111b9096609f84810aca05c2107c45720d105e622f85370b1d058637086188217119c05740f983ae04ea051c0bf0901027e06d82ef004d02760b085050f3a1cda013c4eb02110096013809d0012009204ec6e50dc61b9c4f783a30b160e8404e80b3100605e405180c3213a204417484e3013e1f5c38f80f881471b8c372858b07420e8c04e80b3100605e437389ef0b0e0e74085881105d2138c04f87d70e3e03f2012c0a30086009204fc6e30dca162c1d083a3013a02cc401802102f2009c034870d013d028e051809d804e00e404e89f6814716042c5820f0822009c02280a3013b0024012c0070dca1b8c01285870b0212744e886e713de0e741cb8a7f0c621224478809d14dd083e1d08397041d028e1d083970146083e0a082130b32083a051c58b004e161c2c08411082e028c00a8435078a16441f340a38b32028a0f7c6ed0325079611781e2830700f40034027804e295a0a1ca47148219a452440c785ce06b2013c0270b2a1b9437186e713de00942c38581093a274453f83ff09123f1453740a38b161b94371858106ca164420b86ad1351028601f805e804f27dc37286e30dce27bc010858b0b0e009c2cf85a107c2267a014c0bd0331009e01380c703061b8c3728029100605e405087a70e22028a050c6e30dca00a440180270286060c06386e713de008436d87490f7e18642f780a1031a06ec45081ab85ce06aa014c027018e1b9437186e713de00ac01488a110220b9c0bb84e301fa1c843d3874903590706297831083071b9437186e713de00841d1858b074215bc2b68455089e200c4d480af005600a402c80571142204445c882905ce0d241884143804e03ee2c5858707c1031e01086e50dc6095c12c88a10056200a013ca730dc61b9406388110dce27bc4cf84e10042114401286e90db60e741cb85bf03760704013829b100623c412c82e5014217bc30c87bb0f7a060c38740a18b1615e41d0838f0141031e06380c30dca1b8c37389ef133e138437486db02ee0ba407d87210f4e1f6c33881430b7e07040c1c0250dca1b8c37389ef0b0e16041ce839705361274478863113a1050e37286e30dce27bc36d82e9133e138406380c302ee03ec39087a70fb619bc323802108a21c8c3b8878707aa1ea41d1858b0af20e3c52081430ae2060c21284a910be27044ef80df02de11140248ffe8307290437286e30b16161c2bc85550aa6153c0ad89c113be279c55884450a32133a0a1c6e50dc6267c37389ef09c2030c0bb82e901f61b6c39087a70fb619c401285870b0212340a140c78dca1b8c4cf83a30af20e3c0b8885f107e20440c180c71529060e37486e70b7e070437186e5107e20442bc838f074605c442f899f150e031e0b986e50dc61b9c4f784e10042168436d85870af20ba406389df09ae191c40d866e828712744e840a18892092437286e31382008447485fb0dca1b8c4e086e911d218340378a44813f096422a80a080ab1b9c371865c804b1b9437186e70746161c1ce838f0b36165c2c9836d013e015445c80250c2a02fc05c84750212197440882d50285009637286e30dce27bc010858b0b0e29cc2d085a3133e228401283e682a714641fc40558dc61b942cd859300aa0db437389ef0746162c2c3858107420e741cb81e502a6053c01d80bd000e003c00683e1038a060a0f2c6e50dc61b9c4f7858b0b0e0e841ce81cd07ce060e3ad8aca82a701542cd859303ca165c2c5858102a6103c01f805d0dca1b8c37389ef00420a540c1409f83de027a14ac59b0b261b9437186e713de008401588a10b462b2a0a9c1e50dca1b8c37389ef004226a40a980670bbe2cdc2d085a3133e00ac45041ef8b26166c1a686e50dc61b9c4f785930042162c2c383e1133e1684539409f86da0e5c1ce859b0dca1b9c3228295017e164c37189ef0042162c2c38007013e0f840c1c1ef133d027e1b686e50dc60e5c1ce859b0dce191414a80bf08fa11fc2cb83a30b0e16042bc8055098a00fc0c1803b0212027c42f85251022031435182771275) (ReplayFast.packedGroup 6 0x213c59087d903c2062456047d98dd21b940eb85ed0fb1213e10b86e90dca11dc14e828503ae17b42008a830b8628223fdc6e30dd2182430387d3042e106437282830502075c14e85ed08ee2c843ecc5c316351e5e05f8579041e12043cb847e8f7f0f443bd87a79f8e0eba3cbc7970ff60a023cbc5870b021d6e321849c8a5f1b8c37486070af2182411b8255017e1f4c7d486e50b0e0e741cb838f09ae0b64240847d05020a14107864303ae17b429787238b2a0a6a349c4ad076d14be32183a320f614bc07d86990d262d4c2e18b448d2715e42c384d710621a4a34cc3a1073a061c0e246938dca2c6459f8ab1152a2cec59b8157095a1aac42b452f873a0e3c16c8a350a5e290212ac6e70dc6161c2bc825507cb3ecc32f42558b161b8c37486070af2182411b844500961f4c1d1907b042e10647d483a1073a1a643ad83e5016e14cc20082548a671ba4373858b0b0e16fc7ff83e287cb3ea437186e90c0e10643048217074608dc83d87d30d321d6c2c58579088a012c3ec83e5080228321f2c2170eb6161c2bc84cf07ca14cc3918adc8a670a742bc85810a46085c1d0839d032a1e9c3a0879f0f061e5c42d87bb0a661b9c37280fb09ba1a1c349864913c90f962c5858707420e74079800b03960f943d385538aa613723adc5870af2133c2c085230d5a1efc5998b53153a2adc0ab875a8d3328ec5188a3f14961a6452447d38dca1b8c3e947bf8d5a0e741c782d90b0e15e426887bf0fa21c8e3918aec8f7f2aa454787bf02ae20ea3e8c4770fa21ee23ecc0b70d5a3ea437186e90c0e10643048217109e069c3ec85f503221d043cf87830f2e216e1db8b1716422aa442cc50108e1213e05b86ad0b0e15e42688fa90dca1b8c42786a30a570e741c782d90b0215e4291845116a62cfc3dc852a909f02dc3568fa90dc61ba430384190b0e15e4268832d01f6213c23a8b3c909f20c43d3484d871e0e7416986e70b0e15e418984d7004623d432488fa90972bc41e88af88fff003c003406b909e01ac3ff483f8dce1b8c41f8fcf004520fe324864f122d20ce23c80068e23003400345558e221552412c82508ed169e334865489c31ba427088330b4e168c4be48338dd21b9c4dd85a512fd20c626e85870af20e741c784d705b2154e2a98474905f14641fd4829917a1b9c37188db0c962362412c649122d208e2c58581103b16640fb84169037006400348138dca1b8c408c5170d41203e1db88038caa1e043e5c7b50f9520062e18ae48aa7193c2a947fb81d2001a3fcc6e90dce219446c85a311ad1fde28e85f48eb7140442a46138de2184c375406d8ff201b441946af8d5e13742fb875a8ddf1bbc4d947ef802e108234bc69716951c2e37386e50dc626cc4d789b1092e2d2c5878b31169a192c38547eb8bf22d2a3f1c4970fc62d323f3cfff14151a3e373868e89c31ba437384e08fcb01a41c783a1049215e42c584490b0e133c384870d084e125a3c3c787160114ae37486e70a551f7628e86a08eb71abc37386e50eb61a2c43b85a312ad1eee59087bb16a51ea63ee8aea8edf1dbc589469196322cf42518b2c8847108c3d48b1c8d1f1a3c34888690b42218a3f1c6e50dc616042bc89b313621cdc3458523065625423eecadd09462b823c3caf709462bc223ac6e708ea1e1a3edd00f15c11f661d0839d072e0e3c52c44238846109c58a47d3865a1a8a3e8c2ab15261a6454247bf95ba0aac54747bd81c6001a3ddc4a316691ee657682ab153d1ede2bc858b00d211245a68b1d164e1a5c20f87368d2f2c742518b3088eb1b9c34b901308e91ea620f8b268f4f2c6459f8ab10d322cb23cecb4b163a2c3c8008b308f0f1a5c4c885a311011dae3608ae7161e2cc459382a70ed51dc63b88b23155d1dc628084fd15551cbe5988b4b15ce161c2bc839d071e0b64269872f153119be3378a4a8897112c21286e50046112c345892c8ed7008c37386e509fa24b4495868b0c923fca3b2c6e90dca00844f0868b12c91d8e228875f89f211c23adc88f0b4a26023a7c5f90bee11da174c6e90dc60ba239bc6e50dc626c44d9868913551cd680b819488a31b943718451084a258c34489608e6713fc4d5472f8556129c490408b8116001a396cb310d322aca38fc6e90dc62d2c5948b33083a13f438f47218e424224595472395c21a64551472196a62cd455c8b2b09fe403a38fc9b511a9114637286e308a2257a347c6e90dce1a3a38ecfe90eb11c461868ab08e1f0044330470d871e0e7416986e5169a2b9c5a58b0f16620a9c2518023124e1a2c385c6891fe51c261c7839d05a62c745908b1f15ba19b458246b196a62bac58886b1156d1b6e15386b1861a3f7a356c6ad0db62c7a356c6b10d591be637486f88dfb26fc46c86fb8bf226ea24bc6e90dc6125c46946f99fbe1bd648a80228de7085c7ef46f18dce1b8c01089dd0b42264a377c9130c9626ba375c6e90dce275c32589228db72c5c2538a8e8d63128c2568a928d2f1ba434b456f858603ca189c56f15120c4c1548ada82b32c2c58c8b3d02b2400459646af89ba1ba4373844f0d161bac4b685a71289113e37486e70dca113a356cb33094a2a7234bc8952026263a26ec6e70dc600843ad84dd0b4a267234ac7e10f2211c2348c5a30b4a233a347c8e110ce169c46646718a321202337c38f073a)) (q (ReplayFast.packedGroup 6 0x564385834d084e0a543378b110e1e0c4c37c470b831a1c242c38579099e1c3434a838f073a0b4c1d0870b0d5a1234079866f0016087c0e587f88d2b06341c7839d05a6161c2bc84cf0dd2162c20c90670e1e0c4c35686db0bf3008c2fc89228a6706342c38579099e1c24386838f073a0b4c2c5844308a62c4c5a982a70df1114e2c085790a3e0634386838f073a0b4c38f876b052a008c1a684530e1511362e185c91681095600581e8829f3ea437186e90c1208dc2c586070af211140a78255089a012c1d1838f1fc202f428c832b050a0b1c12c444d8a661132332c6e50dc61f72226cfa915ba1b8c3748609046e2b843328adb029e095422680b50b16181c2bc844500961064373871d0cbe197424f80e7076e1a5409f471d8dce1b8c180865f0cba0a7424f871d04e91d8e7da87508a67053c7d482550cca113405a858b0dc61ba430385790c1208dc222804b0a663ffc502466584aa053c37386e30b0e15e419580bb1f660a12299c6e30dd2181c304881904a9113637386e30b0e15e41ce838f05a213443324255829e162c37186e90c0e15e43048237088a012c7d48255089a02f428c85328ce3055403c45338b0e15e42ca8532889b09547d4867115ba1b8c374814f0c0e10643728ae10f520edc3be87e10ea21e443b1847109f2113419886a4889b2b6c576842504ea170c2c8844c8ec71b8c374860708323ea43388add0f520edc3be87e10f222b842c38579099e053c3e9832b0ec62bb212ac6e30dd2182411b8fa90ce22b74575814f0b16181c2bc844500961064571825515b618cc05e851907f20ff43b9869315123ffc4ff47738ef61f7c3b98ae308fe120c1e883ae8c672bac56e86e50dc6161c2bc84cf15c21ea41db877d0fc21d443c8847108da13e43198273060210943528aec8c67120c37386e5050e191457486690c66276a34ac77d09f21a52338c14f0b161b8c37486070af2182411b84450096085c20c8fa904aa209c3388797074f161c2bc8595074e02f428c8533890214cc26b43a78b2a070c1d386da8ce3162c37186e90c0e15e43048237088a053c4138255042e19c43cbcb1f16422c1415381950e761f843a885e11fb119c62c586e30dd2181c2bc8609046e11140a7882704aa1e5c24f87fb017a19c23cbc6e30dd2182410b8607083211dc3cb87d90edd1fee2c586e30dd2181c2bc8609046e11140a782550096085c20c8fa90db602d43fd858b0dc61ba430385790c1208dc222814f104e095410b84190f2e1a4422983d10e69209e37286e306621fdc35247fb9ffe2832229c4a308a51b6e18986ad08ed1ac61ce83970b2a164c14d828284ab162c37186e90c0e15e43048237088a012c0a7832b03c23ea405d839d071e0a1416c80bb0506062420089fc829f162c37186e90c0e15e43048237088a012c7d48255029e038637386e3073a0e3c32f865d05a203a4070455592ce3fec4b4414f8aaa3ea40a785951575053e12a86e30dd2182410b814f0bea1b6a0a7cfa90dc61ba43038609046e17d41c78255073a0b4c1d1907b042e10642c08397104e11dc358814f0ff5209e7d485550b161b8c37486070af2182411b84450b2a070c025825521160e5c2fa838f073a0b4c1d1907b0b0e1604189800b000e02e42678523029e1dbc22887fb1501155612a86e31f521b9c37285551fc2209c56d8ae1109e197c32e86a10d460a7424f84f906023fca427cfe115b62b845518ae30dce16042bc8397071e0cdc5768523061a14043b289670b4203ec4a1482784aa3ea42aa8fe10b0215e42fa908b0a46209c3468b20904f1b8c37486090aaa181c40cc2170832200637386e30cbe197414e849f08ed155612a858b0dc61ba430385790c1208dc22284191f520e741c782d30aaa2bac56e86e50dc6200435084f90a2e1f6a400caa315b62b8c56e86e70dc6162c2c38397071e0cdc576830d07c20f44479894b0c96251a2aac2550dc61ba430482170bea155436dcb1f16422c1436d8aa88ff7422c2fa86e70dca1934011864911f620f449b88190d16044455c464da1161b9c37182a70c9e1934553882712ea044442e45559f521b8c3748609042e09542fa855516a61ac43eccfa90b863fd422645558b161b8c37486070af2182411b84451f52085c12a85f50aaa012c84581e1071e0e7416985870f2e127c3fd81850fb11fee2c5858707420e740e287d987c2154a2aacb3f0aaa2c2a3cbc6e30dd2182410b860708323ea423b82a71626170c55f844c84ab1b8c37486070c1208dc10b84191f521b9c12a865f0cba0a74163849f0f2e28d456e8a8915460edc0ab903a8f2f11dc51d8aa9151e055c383d035032914be3cf870684ab162c37186e90c0e15e43048237088a0954025852f1f52165420081c38dd21b9c2c5858707420e740e183e30b7d14ce1d0839d0a663ffc0e142558a5e162c37186e90c0e15e43048237088a095405f87d300963ea43cb87d915da1fec0eb828303122aea3fdc6e90dca17b440047d98b0e16043fd875b0dc61ba430482370b16181c2bc8445009609542978797017e1f4c141884f0fb22c82427c6e30dd2182411b821704aa02fc140829d032a1d043cf87830c0e162c2bc8445009614bc20c83b3080212aa3fdc6e30dd2182411b858b0c0e15e4222804b04aa14bc3cb80bf0fa6106423e849f0ff6) (ReplayFast.packedGroup 6 0xf9214bc6e50dc618bc254881109520a5c317804b0db604540a7858b0af20e841ce8397071e2bb42a7833703c60784117844907ee208c3ae44a98c5e012c0a7863307f613e4316870909522cf45968a41084e403a254c14f0c5e012c31983fb09f218b438485870af2133c2548427147e292425186f08953053c317804b0c660fec27c85330e1215e42c384cf150203ec254470996722cc434b84710e121e4238ec427149518b631982970c5a14ce2c38579099e04540a78ae715c61ea429986f181f617f43784633829e18bc14b85790b16112420c853309ba0a74025822f03c60c04137863303be004c0d086e50dc60e841ce86a109f206140e6873b0e3a2c2c3488ff316591cee5888b3304ea1d5c2e0879f1fda3f9a38ec007073a0e3c16a85870af2133c06e808f00561c742518a6e8e3b1ba437885f107a2263a319c6e50dc61e7427c86a08a670a5c08a8ae30c662b6a14bc62f00961b6c08a814f0b16161c2bc87d316a62d3459f8aed0e3a02fc14b84491496109c07d84a909ae0b0c29982848e3b045436d87d315da053c5a6862f0b1615e438e84491496109c39d471d80961bee11784dd03c609f414b462f8e3a172c5354533802e14ca254c6ef0dd21b9c270862f032e125c25486490df51d9619886a28e970b540ce84208e77161c2bc84cf0dd21b9c5a98b3f0f761bbc4d78497135a168c0cb88888e67162c2bc8443165642242bc85810a42161c2678b2b166a1eec3998ab88e3b053c59385c51fc91c5e0a78ae70b962b7a377c83f0dce1b8c377462f8dce1b8c01089bf0b42260a316c39d071e010c117801309ba176414b80dd05a9184e0ff81e08bff29242568a2e8aa7108c20e8a3c8a9f012c0a7858b0af220bc1378448891b0e741c784dd091a0b52299c1a503b6001a137c22f002613740d0826f000d1236023822f091914162c5814f0af2110c3428397071e1cdc2288423069a107419b8a3d1652011c11786c10a0914ae2c085790d0a147c2c384cf0f522b7c20e873689bb08bc00981a484a3161c2bc84cf029e0e8c2c5844304a21ab400b82c3016e0694079822f20f60cac14242518b0215e4342851f0dc61cdc228841d06562ca43b886c113a907ae1958522822b1b9437186db022a1d2c59041158a56012c36d81150c5a1b9c371865d0cbe0a7424f814f169a1c743f087510f2209440c68fe1017e2cfc2998801084e292c07d81eb0bfa1372299c52b00961b6c08a862d0dce1b8c32e865f053a127c0a78b4d0e3a1f843a8879104a2131c54f818d1fc202fc2c58587069a087c1db8a4b0f0207ac3da871701a203d4507800907c200d2295c115031a1b6c31686e70dc6197c14e865d093e053c5a6871d0fc21d443c882511fc202fc59f858b0b0e15e42218b2b2112200410f8a4b008607ac1f084e084a3053c5a686e70dc6197424f865f053a161c2bc84d1058e2c4c59a827508e20c0427c85cb0b822cac5a3804b07f217a40f041158db606340a7839d071e14ac16981150e862d4c5a68b130ede008c0ac8251017214cc24f85fd0bfe11da299c04b0db61d0c59f818d07420e74240851901f6422c2a981e1030a0712128c02316a62a7c31784ad0e9d05660118b4d0dd21b9c2c5857908862cac48a9089104904562998115104e17d208ac14f0a56153c12885870af2133c0c6838f073a0b4c36d86f50e1e056408a42518b0e15e4267818d071e0e7416986e906261ab42fc82508a67153c2c38579099e06341c7839d0a560b4c36d814f0b16110c309861b0a661c3c37a8721808e0cc40f146f58f761f94337461b8bea1c82309c18d071e0e7416986e906261bd4128454f8a561b6c0a786e50dc62d340ac86a28a57063429580bf0db61f4c5a986130096153c59f80fb10621004507454f873a0e3c34c854f0c35184e36d87d3029e2d342b6c5cb165514ae36d87d316a606340a785870af20e841ce838f099e1eec2b6804b0c26078c124852b1f7e0b62295c28504fe02dc05d86990a55184e02586db0fa62cfc0a78b4d031a162c2c0857907420e74195852307f6112407d8475038a07ac2cc827d0c262d1a2b6c14f0b0215e428f856d0e411c763be873b076e0d340ca46db8b92053c36d470b80960fec1fc847f08320ff424187bf076d1c263f0877d0df30f441da46db9f92113234ac5c90b9e2c9a0acd08b029e14cc0ac468d829e1a34522462d8bea1096198830687ff16042bc86850a3e162c0a7844307aa108c20e8b07147a010c31685810af21a1428f86e30ee22aac3b2830d0bee25aa1eac3d5084a1b9437183fe8d1b010c7de45d9808602622b6c047073a0e3c19580bb050a04fc3de82d88a6706341c7839d05a6161c2bc84cf0742085c124870f04a3063418981950e821e7c3c1838f073a0b4c2c38579099e1b9c35689250dd2248c01186db076a17dc7fe4115831a0e3c1ce82d30b0e15e4267814f0b020e841cb85f50a461c2412882170492010c0f0853316261c8455c8b530ada1eec2ec83f9054e045483088168a6715e42c085f50a461a32045c04701150a5605d9087010e001a128c5790b02148c2c384cf029e1b8c1d1858b072e078c021804b007a112483d872102a21c7c228869709461b041288aae82b306340a7908b0662161c2bc84cf0e121c34023838f073a0b4c18085330d2a0fec27c81310266)))) (q (q (q (ReplayFast.packedGroup 6 0xf4309409f82fe027a211c35d20c1108602583fa883b01545784385870a1db43eb874687ff195c23886bf09f21aa21eac76907090e9e32b86bf0d510c462208295802a0f22128c039014a0182125c0b502ca421a122c5cf0ba2170c79941ed8b9a17047a641eb894618b2045c2450716092a02ac08b00aa1b8c37286a10a2e18ba0a7c19d000d015602a8595029e0e841ce8397071e2b342e4875c82b3172407dc397073a0e841c7875c81c3085c0f1408b8dce1b9437185870b0215e404587d301f60c1c350865d0cbe0cc42688521059e012c07040fb94ce07ac01081ed0116012c2bc858b029e094422483fb09f201542c881eb0fa603ec0ac85c1165e1bdc14e86e50dc63fcc137c3010d450566588900f161103ee1288579071e0e8c0f6808b0096162c0a7844907f614740b784f901f6161c26780550dde2ccc80686ad002e05640dd81a284a307ac04587d300aa03ec117801309ba07940d0829d060206ec0a284f90e762b242518ff3140507b62bc808b0dca1b8c2c081ed0eca14820f6c145011505661d18587073a043407840fb8b0e15e4267808b0fa6053c2c5839d071e0b4c07d8b1d160a2c7c56e82a70bea008c41384430dde3fdc2fb86490dd503ee04587d3071e0e7416985870af2133c0a7858b01f6012c0ac844907f61fdc5738aeb146a109c377415982b2022c3e9838f073a0b4c2c38579099e053c38785f515ce2bac0a284f900421f6a0acc0fb01161f4c1c7839d05a6161c2bc84cf029e1ba435683130046248c0ac84f90fee2b9c5758ae10bee403a0acc6e50dc61a9419885f50be22b9a07dc08b0d0a053c37286e30e2e1d9430d408b80aa022c2ca8ac081171b9c04586e301f61e342bc808b0dce1b8c2c3873081f7022c0a786db169a2bb407d8a4b084e05620f5c14f14f5056610f880081f7022c1f2804301c1022e0a7858b0b0215e41ce838f0116112407d81eb02b2012c1fd85230fde0b5436d8b4d16262d4c525842709b505662bc858b029e11242c384cf073a0e3c0ac855303da2d4c3dd87330dde125c023874a83db053c0ac85530b0215e428f858b0892161c2678397071e14141ea86ad066e005c023842083d7015407d85950af2162c0a7808b08920e8c2c083a1072e0e3c0f5804b07ee0fec2918875065607842c8821500b604d4003801702e107ae2bc858b029e11242c384cf074616041c7851f02b209442a98b530e661bbc023832b01760b0c0b8813e82b316042bc851f0b0e133c5a587b7148903ee2bc858b029e022c2248587099e01541d08397071e092407d870d0dea19bc0ac87e5084e0ffc3d48301066e087c2298047074d03ee045814f071e0e8412485790b1611242c080fb00960fec0f581e281f7022c0a7838f074209242bc858b0892161c26780fb169a1eec2a9849681f716042bc851f0116053c1c783a10492162c2248587099e172438f87b70621022e021808b002613740f2826f04fa001a045c5870af2133c0a786e9073a0e3c045870d05a603ec5768b1316a61eec15380230e9e248a07dc38f073a022c169814f0b0e15e4267870d01f6010c02a8581072e056400886610a460cdc1fc83ff03c2114483087a907f6112c22880110cc21b9c372808d0c9a2ccc5888ab70b2614041868555169d05661c7839d05a6161c2bc84cf0dca0c4c3568023124e1b04345868903d9022e07d80430af201542c0808b07f6148c43a832b0d61022e02185870af2133c20c815901160a543dd8fbf15da2d4c374839d071e0b643dc85f90fa1022e021832b0176022c0f142958b92056602a814f169a2d2c396832b01761ac207dc14f0b1615e41cb838f0886056426e81e5022a03ec246833681f70e8c2bc838f01f505662c085790a3e162c0a784430b0e133c1ce838f052a1c34169841d15da2c4c5a982a702b110761c7839d05a614ac211841d165219b458344238b0e15e4267873707aa1ab4387908a852b16042bc851f0b16053c221804300d2161c26783110b921eec595873321120cac14a87e2862316042bc851f029e2d345988b2709fa1cbc05b868c852f12a432f40218bfa17cc010405580aa299a07dc32b058605b202ac055052e1b9c371865d098e127c32f829d029e1b941d1858b0af20e3c07d87d3060e1a847f08301066213e428b816d088604541888553076e1df43f0875104ea3f8a188ca99156629142118157076e04743be87e10e490456021822f0026026207dc31101f6172459f40fb8af2162c0a78055052e04547f0854f08920c4437386e30cbe0e5c1c7856d009620bc19b80fb03c6065c357871d09c115b62e4856c8a9f0e5c1c7804300260794846833686230a5c02a81151fc21b9c371865d093e053c2c5857916722d3418881e508921a5402581e107ee17a422641e580860792188cb4d072e0e3c19b80bd0d2a1464385411580aa0a5c37386e30cba131c08a814f0746162c2bc83a1071e0f4c05f8ae71512153c2248249146a05c4213831102ae2a8c319c0470656078a2a7c11500863ee44ff4055852e045437386e50dc6161c2bc83e500aa0c1c350865f0cba0c0427c829d093e13441678adb1fe62b8202ac2970dce1b8c2c385790a9e18cc02a82968c671e34268462d89fa40322a7c14f022a2b9c2e48aec87ff0ffc299c04b03c512a6167873087cb1b9c37185870af2) (ReplayFast.packedGroup 6 0x20fc0a284110a420cc42254551800616041cb812520f10dae01085cf15890abe53580218dce1b94371858b0b0e20c43fd80550b220f842f080210d0a219c2e88af9160219a44cd8687133900862f085870b161fec2c883e1106218ac2c085790c9e008459f88130926133c348881f1309008641887fb0b2217843278863004210642c3858b07c2015441282170baa1ba437386e3055e204c5a98b0310d219a42e6843b132a267452583b30ef61dfc30d87030b5a01e403b825706de155c22a866f0fe6185a157c64f0bc220943fd805510ca06342c3858b0b220f84418862b0dd21b9c37185810af2124c2678819130a26344c489870d5a1544334866b0be2168c061866d10fe1fc40cb862d12020dac1574819903220c2431c5870b160f8431586e70b022c8458c8b1f102619a42498863162d193e2f088250ff601544328591106218ac37486e70dc6161c2c0857909561fe44098493099e21ac58c8b17163e122433489c7139e270c2d2864f112224740d98fa290d720c43fd85910bc200843fc88130c5610641e88691165a207c340c6f5076d00862c3858b07c2057401086810b9a217e59c83d1163900860ae80550c56161c2c0857910d2204c24984cf00422cc434b885e804315e42c384cf0b9a008433e897a90d32c0c2e68b4c8bc320943fd805510ca16441e983070bc2219e34085d10ff1178641287fb00aa21941e98397071e0c1c19a85870b1616441f086e50dc6219c2f0894b0d0e2522433c8250ff6015443283d3060e0d32432c6e90dc60e841c78243048210ec303486389122622183c397071e0c1a42fc48913090c1e18386650665216e0d984aa8ca319a432847fb8b32216c3fd86e90dca07fc20585ec90bb055c03c485b8b32209442b83a1071e091c21a87e50ff5215e37486e30866181a427c2d50345212e1d0838f002a006c124483f904a1ba437286e30bda075c35148318b2e166456748258b3220948398fcb15991d76351875c905f12242354825904a209e0ff803d03bd20962cc87fa81b3036401347fb87420e741cb838f15a50d362cc8ad481bb03740b6406d802a41f2035c06b146a29241558a2e80d71b8c035806d11b501ae371834d00d51e8605d87a08dfb1fec37486e70dc61bf240fcb2d09122cea40cc48914dd204646186e90dc623242fb88c69013087410d8a348fe720243f9480183661f8a3fdc34d0dd21b9c37188e10bee239a3fccb2107a22cfa3f7c5870b160f841748a2507a2288a3f2c03f08160fda3f1c00d03410ba637486e305d20d3446685f711a11f863028554815b000405780ad04d200d23efc57d0aea13c427590708fbb14d429247db808a001a3ecc2610bf11f5e00d81a48fa30dfc0b7402d805a0be408647bf89da13941e047bd8a3602f423f47bb84be02ca3dcc4a3076d1ede3b182708f6b0bac16a47ad86f20b523d5d07d0052305a3d4c2a703251e8e24f879f8a3602f4240479d87260e6414c4797855209d23c6c16d01311e1e1ab825b07491d1e35486a30a721d1a3c1caaf155a0e92366c23b0d991df633485ac8c831904353477388c241b23b8c5830b1a05f40c0840f00bd1dbe2448d708edb0a3c378473f8f961cfa3b5d06d0c151ca625387288ed3128c1da476788b60f123b2d0311d191d861e88d548eb311fc23e84b10e5d0b9635386a306fa0b923a7c6a90d420d542f9474b837600d23a3c35b0be5153e178854e87af10b41eb83c485b702fc14142d785b60e2416b473b86123f6239bc05f04b60d7410846d5842e1b52358c6690d611cce15582a719a11cc622c83e109da139c23d472f8a12144c2c7472d85f20712395c6a70be60e1c2aa47298556034a392c3cb075d1c7e0058b748e3b086438dc2ab03291c6638980d28d1b1a343e6471784320652387cff908da0eac1da470d8d861a8a385c1b3031518d633486348e130ed437ad00908d91bc618c82828ddf06940d081670dd70bb416a4329863e0ca236fc46301610ca619483a48db708a436cc1af03411b5e1bd81708da7116c36946d58d7e183a369c26b20d91b4600d83c887ff128c1ff46af893e1aba362c23d03411b0e1af85f28d7b122423646bb85261a9235cc59b1df11ac632885a90d7e184430346af88320f22352c32f0d2b02ec141468d9ff211b230cc0410c311a2e05b82848d0702a4017460189fe11c2296c41f076d096605e8258813b05cc04e417582ea14b21b2c60106c9137e36f881e8383137c0e0468180aa212a33fc049105d19f602a87868cf70bcc827466f8dba1b12336c6dd0d8503f60bb80fc81ef05dc07b46178dc2185a330c7670eb119363b3871a8c931e7c395462f8f3e1c62316c7d70ec1189e3da87288c4b1f843d6461b8fbe1eaa2b8c7a30ae107b62e481ec841f156c10742e58dc60b92085c1810215009e0bf802681f30d4407c4613803241fa097c17b025d150e37285428167060405940ad830202b2058c181016102be0c080ae829b05f40a6415182fa05420b8c17b02e105b60bd816c8bfb1ba431345f98dd21892086c17f0219041e0bf8106821305fc08445f38dca1af22b6c6e70d05155637186d88aa71b9c340454f8dce19fa295c6e70cf91416373867a82d705ec0b5416f82f605ba270c6e30dad136e37186d489531b8c36944978dc61b42246c6e50d75114e37286b88897)) (q (ReplayFast.packedGroup 6 0x2fc7e082d9000e067400d9066824b008c06d83f309f201ac0648419013a204c1cb838f024a01a40a98339145210cc1dd821710ca056413c80bf029e3f020acca170eaa28620a9c8130042015442b8b410b862d32092c023024a054602a8857086a2912092c06b0192008c409812502a210ec5084151872e0e3c19c8b4d15fa2d2c1a48312824b1ba4371815110ca04920a8c6e30dd203ec092c609145103ee37386e30cbe036c32e847900460fcc0a740db80d6204c1fc803f0096054451040c98092054a035c02307de0fc403580bd019201a421d80db01121eaa06dc137027e04940048a0a8193162c01183ef017a12041f8809d0dd21b9c37183a30b0e15e41c7817104b204dc09283bf00aa135c833865f033a2192035c02307de027440986e50dc615e41cb838f02da01ac02a83390192050406d815116062a94545815701f5054601085d10b8e2d1a0a0c6e90dc609e41e988650c120d2457e40db902601ac06580550046008421d8a370b8e290a065c38f072e015419c80db16990326409838f072e01ac02a8339013a15e40b6802307e20fbc010858b0b0e16041d0839d09ae120423d80bf05aa09e40849079093a105c2c9859b0e62084402e814102a2032406584ab0ff2029422885ff1475054654c843b145d05062c3857909ae0e3c0b68a87071e0e5c02a83390192032c0ab87f915522adc25684508193210c41a80c9100901ae04e8579071e05b401183f107de204c1cb8857086a2a645598a4502ae01ac0a08339066e077c05f815082832d3437286e302262bf41a480fb908a211c344884880d7215c0118813169a11a42d283ef00420e841cb806b01f6084457e8349028103ee4118acc80d700841cb838f06720cdc41180bf09020efc30a4023813a204c1cb838f02ba19fc07d8339066e015402580bf1f8a0fdc0ac81d710462b3437e8579071e05b401086e907420e741cb821500b2025430a801b05b2008c568864b0d82245452583651051008e1ce838f05b201ac011415980aa02fc0ae81df02a3212c00341138096078207dc15d102603ec089815100a9044e2a68afc81f7044c04e838f0cfe057440983a1073a073c13c80bf05b63f040ac8fc505b2006c1e2819b0fb6091c40080fa833705742c5858707420e3c1f385b903421f6c1234159902619fc0e78279017e05741a4809d07420e3c0ac836306da066c25582e9033a090a0cdc6e90dce16540e1819b0b7d0db61b1815d0692073c1d0838f00120034123880905d203ec2ca81870ff21a3c1878ab086c7162c2c383e10b2a03ee07d830f154105662c58587073a0e5c0ac836307c105660ac813b0042162c2c083a1082e0fdc02280af0066061c50f4159871e0574010858b0b0e16041d0839d208204ec20b83f7008a091c30b8a1e827700fc0034113813a15e41c7867f02da057440980210dd21b8c2c585870b020e841b6813b0a62073c12182470026011404883fb07ee105c052800708f20f241f18113095616540ac453186da04ec04e8579071e19fc0b6815d0042162c2c083a10a62015412182470026011404883f7082e0294500411382262512298c15d06da04ec42583c9102614c42a6c5c9160514c6025883308410db60ae881308d22d3406d834b8b4a0c4e0a08acc82a3012c21085331096001c23c83c8828300845a086e70dca166c2ca8b4906da2ce206dcacd00422d04372858b0b0e166c2ca8b4907c2217c3558948813b204c1d08397071e02e404e815d0cfe184c02a833901b609e40748247027628a401f87e6827717ec4084113927e17dc4a540db813a184c02a80b901b603a60228fbc813b02e4061881308d2008437486e50b1616042bc8397071e0d2c26284c700aa0c4c0748335000e0124022803f07e20fcc13c906702de04ec0a88141013a015450f859504f20e5c1c783350dd21b942ef896f12ca3e7c2ed86890ff1027645388ab102a22a441585310a9a1a24089836f0139177e02a8279072e0e3c19a80210dca287c2ef8595166e2c6c7cf83d10bb5177e2ef85dd1299176e02a8279072e0e3c19a80210dd21b944a28949127a176c57d85d1168d0d2e05c86e70dc6197424083f3000e0c4e374858b00320c4c00b805510ca419a074c5f101720d2c32180e88be3131402a80b910260e5c1c782db02be0ce21a5c0b90b0e160424e80e9800e0fcc23f40db8172204c1d0839d072e0e3c0ae867f0c2603a4123833905b63f042f882c301b6185c1a5862c8c9f00bc2dc80308c5b0e841c7815d048e1a642c3858b07c205740038035007e1fbc505461782ba162c2c38595030e0f8401a84ab05d2282a2f8c0b90b0e16042f840e990260e3c1cb867f06723f0416d80b90b0e160407485f18eb611f22f0c21100b90c4e001881300aa1ba437185870af20e741cb838f0026004443282d909ae1824240851906723f041898279109a008c47c87eb117516965a58fc51661168600d83c68aaf00340d980348a3f00541e24425854e11da1b5c3cb0dce1b9422785a50b4222721a6c79508dd0abe37486e7131221fc2d18986828b01547e285810af2147c212852080430d340a284690042155c157434d86d60d320a2c36b15060abc0a285d300422bda0a2c2af0e8605142abc5d30b322af2208ca8b058640620a2c5990b962b347d48aba804300842c585810af2) (ReplayFast.packedGroup 6 0x1fb43374055814a00c2029c33103c1008e7fc846e804300840118053164a1b8c37280c90d460152064c0210046014c59280cb0192171c57a40cb8042008c0298b2500ab170c595405380a601542e786e30dca0e841ce8397071e1d72029c0230042162c2c0840f00a503260e783310195015606480fb007a008c2c5858115b207dc0f08053819203ec01e80550dd21b8c02986090c0e075c04e8065023e15443ff40fb8ba600842e28afa81931b8c37280c90d46174c06583311441032e37186e50d460c0435084f90dd2014c30482170c0e106401185810af20e841ce8397071e17d429080cb154a0ccc56b87e902de28dc3aa84108197160437186e50d42008c2bc85210bea1a8c18084f90dd2014c30482170c0e10641ce838f1f5208dc3e98145154628d40b782d30eaa406454440c98042173c2e28b46813b00f4030406b89fe11ba012c01b0341008e065806b00aa215c566802500d6015442b80cb01922d340108b4101f6008c2c385810b3616542498140804b01ac02a88570196027401240c980d6015442b802501961b9437186a10d461fdc0eb8ae70036068404ec185159901ae01280fb0196008c01086e50dc6161c2c083a1072e0e3c108859b0b2a0614249814f00d6050c3518665013a0ccc06485c715f9032637486e30b16161c2bc838f10ae181c304843b07c2133c432816f024a11d43569081019104962e38af880d7032c07d8025072e0e8401082110b3616540c285810b0e008c249814f04261ba4371858b0af21a1409281410a4613e442b86070c120f8420c886500d6133c0a886ad08ea403458c4151a10207a20a7c0210b16161c5a08b43166e215c24483e116360f4415741438b16161c5a68b51167e215c24483e10ff20aba0a0c6e90dce1b945a48b3909121aac4e489cd0b46224a092c5c700421b8c37286a102822bea012c0210dca1b8c012805310ae015457d812509f21a840a0c5c316050496012805310ae107437186e90c0e106402a80230c122194035867d201a03ea04ec6e50dc602743504053819629ea012c02510ae032c8034025804a00842e38b1a804b032c01086e90dc600943049004804b00940e780fb00460084374858b0b0e1604432806b00a6049437b84a30bba2b442cd859507c2124c7f5869107a2261a092c0fb0196008437486e50dc6171c5a0860708320edc3c087950ba22d1c3af86a080a7032c01090050af2161c01181cf10ca01ac26780250042014c2e386f680a71b8c3748607083210ec0e788650196171c37388b10dc622d437488af042e00844f88a43168a192c1db88a30efe065c381874d10c201dc03c81d505ce168c12b845506de0d0c8144025839e032c01180210dd21b9437185870af20094029860910ca01ac2e384cf0dee22ca029c1cf0dca0e5c1c7805307ca0c1c5878335169a0c2c45540538dca161c2bc84cf0d2e22ca012c1cf0196008c01086e90dce1b94371858b0b0e160401281250b3616541f0849316722cdc40f898b0c12079c4e689c9079a12ac4328161036606343e0889300a606aa092c0cb0dd21b8c5658593024a182456641258b02161c0118493039e03ec01086e50af221942e38b43091201ac26786f7138901ae37386e30b0e15e414b4025839e1ba4371859f024a050c304886500d6167c2c5858707c20f4401286e70dca1b8c4cd85a31106065c32f8141121101ae0e788650b3e03ec01180210dca162c2c385810b36124c1f0814f1316171c035414f8b3e216c1b5414381f6032c01186e50b16161c2c08acd0b36124c1f08b4910be12244c541258dd21b9409281d111c504962cf81cf0b16161c43281250286065c1f0844e82871b9437386e913d20094371865f126605063258ad0824b167c37486e50b16161c1f0899710b6113a07dc02301962cc442b8021165e01542e38af681b7012c0ef40cb8b82032a04ec6e70dc6197c14e865d093e13e401186e50b0e15e41c786a30fee1994180809d09a205b406d87d307a621945518a8901f628d421a8045002a026206dc579071e05b414e83a1073a0e5c18382d101b604940a08ff3147e03ec3c14141954e03ec51c4125886a045207dc157023a417406940db95263fcc546409d8f4a027402a83068197008453b40c9816e15ba04ec6e70dc60b1c32f406b89122d0a011c0231026008403585c1168d01ae01185ef00421132011c023013a0544011809d00d6032440986e90dc6036c3048afd148a0d2421a80ca81b7049401180db07e601ac064802107420e5c43280fb028208440ae4141804601ac0648813028210d421d8b4d15662bf418780ca828316542cd8813071e01ac06483970672027401086e70dca290c5258141148e050c3558972813b049401180db07e601ac064809d102611a4010858b0b0e0e841cb838f00d2053c0a9833902b22194123843302ba08442ca8189030a0f8416d819b001a12ac2ed419b8dce1b8c1ce838f000e068c23c906282bb16041cb907900c905661c78397067201a437486e30b161824833834b1699054e0a781250046036c1f984f900d6032420c809d00aa215c54c8ab30eaa085c0ef81f71599053e034812500d6032440980210602050402a81130a66215c0fb884b169a2acc1868b0f017e18520a0c3010046036c1f9806b0192027440986e90b160e741c782790282))) (q (q (ReplayFast.packedGroup 6 0x3fca431c40902b90fc61f883fa90c321842e885c71a29217e01f885e90c333ec2e18cf890bf145c194885b8e46215e204874e909b10cc3f2484b8fca1672424c4330ded1fb62448ccc8f5f07cc11281de8aaf06cc2ab457983ee15e2337c1b30cdd168e02585a280c700f403143bb87761f5a26fc17709bd1b9e17686e6895700143d741c980261fb20e3c1c90732071a1c7c4ab0b0105ee021838e825f05ec09748298462183a412c01710511fa605b882489c30ddc270472f80861fa22b5c0450e5d0e0e1c1856a81e30bf407842e789d20b9a029c04700a5211e05f847c84f30bf413c484589121da63b484a30de9210e1d983eb075d185e0d181a5036206bc30b483f85f2042241dc427043e11da419c38b07320b42418c315044514a605b82808a4f14a42b98526905712b41da4829859e0692412c2c70501208e1c883931f41138634f855d09c1207e0fc81dc903300fc1fc481588760fea391c03f08160fe22dbc3fd07f115360c0817d0a99109625184248a9b00fc02e40d9858a1b1c816865f102a13a439190530502000c05f80b7034a068c11482fb0b6e056483780d910320604268859b0b2e153434b80310772181a391c2c50d8e205432f902d05ee13a431d87230ad9206616286c70cbe40b427485b70ad9205618c86fd06b609fa409c2eb05b11dde00180050a2e0ca423d853d0d8a05720a1c3af0eea1ddc7da87950766050c23745e1873e0e540be81810bc1204612d8214901314ec83c48058dd234723fdc4891ab50ba629d82e88ff302dc05d856902da0e1c1c4837b06ea0a6c13f47f7862a41d414147f382ee05cc25280ce8fe30bd43f7c4f102191fb611781a08fd715940b6426584ca02ca3f4c23703c51f9e16785808fc30f1c22c83c88fa713ac278847a8f87216428087c88f830fe422b83fa8d671acc35342238466088c0ac47b181760a0c17582848f5f0484032434388ae079c240834308fd1eae19282c11f8114c6025902f065a044c12d84210f4a1aa40ac8531056a0a3413f47a5864e184c3544787817642121a6c3b3069a1e02235c3b7201211aa3c1c18102fa017a3b3c49f20191d7636386068eb70c0413947598462182a3a6c4a71fe51d0e18090828e6306040bd901e8e5f06040bd8015086a0242387c40b007e17b434e83f88dfb0c64351409785e60bac0d14095812a000404b46f787be003c1e246e99976055c69b46e787320e44175818b0b32084a26cc035005e139c233815c89ab13642ba84d48dcb0bb412e819703951b8e810870e8ad715ac0b844c1801603ca073c0bf01ce0a1481e837502de130437140e7817e0dec073816f0dc7157c24046d38a0211ba362c4ed09ca0f1a356c6670cbe12dc2b642098ae615fc22342038412080c0ac42078402081c0ac46ab86fa158c32d85548d33011421a83f68d2f18a43b3906c8d23006c2c583c909ce0f9a347c0130d891a2621d83f68d0f13a4282467d802e0b240d2467b894a11b22a3c54720f119be00685570cdb0bbc0d1466b807a19960fb81e08aaf00bc08585568cb3162c1e484e709a5192e22985f30ae614e42aa86a88c6b0e0c2b5816e8197003438582eb019518b6256834a8c2f08b40ac461588b60db40ef81f103f241b2309c38106ee14ca2ffc37906e214ca2fec3810a6117ee2b385f786fa136a2fac6070be3183c2efc26120d9177620a84210bb70f141e483f18ab20fc22d5c21703bd1696198813c8b47044c0ef837304ba056207dc46f01f618d22c7c4e509ad162e00d83c48b0f13cc2b64581802608f40d2441580960fda209c4150afe104a2bcd02700ca062c23181b3016115be32f866709d215b22a8c56709c1153e1a9805c8a9b0bec2db81cc8a63159c3f0402d89ea00b2267c55b0ac21202255c043045e0f3600983cd03c911d628b848088a3078c1a881de889f08841358267089b068400081de883b08c40ef441183761f8a1f9c7cb0f5d0fc6273817887cb08c439043bb80360eea1f1c2f10b2e15b21e9c31d03c10eee0d083bb03c5018e0ff844b00c604a61a9812920f10f360d083bb83be0dc4176839c874b078c1ce81de81cf0dec07383a18aca05c2097c23107460e841ba812f02e2077c00b81a503420adc1ce43a184620e8c1b281e306f60e821d1c5690ad6183a1d0c04702dd0e76131835102b10e5e0c0817f001a06cc017438f830205ec117808e86df1294806436d88b6180c13085fc86d70f442d583b320421ec21b2c23103c600040d243638aca05aa1a5c0d3076e0d2632687848687139419ec56102b90cee363865c866b182430786d303410ca628b83f886270dd42af813102d90c1e01c80a504a2017c174c35d20f10b9e32c854e85a702e4263847c852f158c14b42af812e024c2b280e706f601040b6429786fa196c26d427989ee042212cc019099a0f22078c4f70ad903b6076800301e1095e1188826848700f40ef837303c107a630e860a83cf14dc29e847e83ab019402f826501610746380871300f21abc069402180421e1a0e1c0210eb106ae010872e833b00841944179804205e20cdc0210cf50586010894082bb00842c7415980420e920a9c33b070e0cf20a8c359053202ec83c414f8022040402a414582ae0aa441d414389f2050620c83fa824b13e4210411f843e3f7a07dcff90f85032e0d981a28193) (ReplayFast.packedGroup 6 0xc00280a51faa0154048840d06fe157c06a816c904705ec1e6c22f079a13723fccdd50b82373a327c46b197601743278b848e6337a42e38df48d370f445dd464f88d2053c322c40b09eb13d46ac414f814a164c20284090816000c002843b07f61cc47ea8939081a177c11e822b10c6193c2918607029e040434d84ed09e600bc32282f303891f563978237062602623e9c1a1034a0bb40e6405d80ba2e1239bc7370b82172476a47379d9e170c76c472d8b8235b227ac5c11aad11ae65d8b85014a0c1a0eac2a90fa9015e002881907ee0c1c22e80b103aa0e4c0918056860f0014183806100be0d7427a405d800a017405e80b519760294183840d07f610646a78d530ff6246468e440d800600141f7812d01210c1e00288190246017a02ec05d19760014052830708d6248c060840d02fe193c1fd84390fa6218a327c3ef126111ae0018005014a0c1c491840d02fe035408080910872218a206c0030c9d0c1e0528005103224d4183405d99762e1423580bb016e151402e85930b2e1032083c4eb020d151648985730aee15d4183823f07c21644207423f814a000c11f4251865a078202ec7f908d602ec05b805d04a1110e25284ff201910360018005014a09fc206808f0ad205b41c3838b04222412206c0a500061cdc22b840f0afa110c1f0823d04560154396803284ff0014479856902da0dd404681e284a323cc2a2859c847f0154102c83f006501762c8846b017602dc0018005014a023c10285e9081a241402e839106b2235413f882312750816052800304a20c1c2be857f0b06110c1f0823f00aa00cc17c82048a8b000c00280a5011e1cdc22b840f0afa110c2a2822b00ba08441c881090c9d1cde05280050e6e0942479c003000a02940478237088623cc18344438ae615fc221493b820a00ba49cc003000a157c2ae80990bbe181a498c003000a24c249bcf890b923e2a499c9331f1d24d629d805e926717247c645438a861a9a498c0a51226157c048492f84be0562496c5c10b8e3c9a489c003000a244a495c2171fa9249e2cb85930be31b1c2f8875c924b12941db476b8b2e164c11b87af0ed5248e205859c923f12246d24883894a220a48ec23703bd246625290150cf511ae818846b1a9d244e0528fd5122a0242235c46b0b2e164c489491586fe05b2489c0b7000a34746aa8d57094a0f4448487810f2a11c427c85c107f610ec6ac491187fa050a235cd4f016e24442ce87fb08163474252846a92231fec2c8890b094a19ec3c88b851f6a355c1db85c70b8210646a58d59046e3f52485c0b71a39242625283b4920f08c40d244f5a0f2016c27a4057a0f2015c27ac53b10310416082810909ea00ca31bc6370d451256272849483f707ec3fb490580ba01842a290789203156c3ee460380361bdc0dd87e303460b9c30148fd807e218c0ae842907ed23e624f887491ef34342448d0891e7115c20748f186420a141bc81e286af0c541ab81e091df0fec1fb85590a6e148a476ccef091233aa475c43110c51b7e02e86df00c923a617b856c914b102c45287e491cf05f40c0805c91cb139424e48e3858a067a452c55b04ae22942bf844891c30d5c1a78112911b14ec032488b9116171444648df9fde11b2427c379004106de1c58399036e213a46ec1e111ba2354207806491bb078446a806508c6017246dc003000a1f7c11887af034a078c1b8815890c7101443148d1834a1bac0d04479807e11e425983f90812234246cc3d90061235e1b883730fad23561a99078891b1a7424645478bda01941aa854691a712c4362847c891b0d5424648d1807e0cf61fd87c10679233e11d81a506fa183a466c159057222fa465c5730aea1272464c57f0b0a1272463c6c70d41230e00681a2917f06e40d148bd8c0e178c35048b999ea174468348b78abe05aa45ac6070bc61a8a367c5910aea1b3c459c66707c61972458c00d005122be1778108915b11f44568480914f10b430f860a8c070ee445383b90b7e116c30185f8915b14d424e48ab807e2272454c03d07a5229e13085be82c30d840b086a28fbf08c4228420d8fbe0422102c20d040a0562452c55b04ae018c451c45d0891222623783fd111119de363867691431b1c32f489f846206823ecc87507be1bdc0dd84290fc6068c3ec82e70b7d227621983fb0bb60fda294c2c30a51226e36388569133097c1244897817e0a0244ac03f10be145c1fd87c10ace1122449c32d089522461fd86c98f82215c3648448911f14d429e83f8911b174c67c488b9a16171c67b47ed91161fb4688488b89123312444c4f91031221e01f842b080a0fda442c0b91971220e27c900c91030edc3afc4190ebe0fea43fc0b91ffd21f619682da88d700fc40c83f709f21064235484587a221121a1c51706520d0c1fd48778a6a057243ac00f07be0f1a439c71301a11a5619586948937133400c83c68933126c2be849881c3038413a4871853a21aa437c86f0b9e170c685486f9a1e171468a486d9a0e170c68040e1832a0c04070486b8c0e16bc32f475b8eb60782434c6c710bd219e2448ce290af1c8c42b470d88961f9441381ff0c061c3a33bc03f07a6167442b84f90a1a11bc386879906020c9c330827502b20a7433b865e90af00fc42b83f8824b1064092470d8226112c38643d383f60f4a432c30d0a02)) (q (ReplayFast.packedGroup 6 0xfea0a7c14f0b36165c27a448f80aa354a183c3b1000a20641fb846b060e144403488a2829f166c002848f197611ac21d83fb0b5e1e0c0a747d58b8e174476a414f80aa166c0a78bb88b5f01542cd848f197600142d78597017a39ec2e38eba8f0702e44988b848ed7393c2e18e4c891f123c2cb859b1a961d7e2e38d568e4b127c23d448f8e4a01a42cb859b00aa00146a68a551aae354c20280b91a92347440282a50b86357c194851707f6106421b834b10c6127c247847a84a7001420282310fbe0e34129472580aa1c923a1c51d07f616ae28e85aa8e4b02f438cc59b1aa501d6492815700e9193e0028409111a206230bc003000a208a2dbc43b0e5e08dc1fd869f0c1d16be443843b0ed514c600281f711ce000c05d827d062a241430b889888930a9413a440d9a5a171c69044058006236c11882cd834a0bb40d042698faa0fea0f7c2690fa5015e152805682c31c643a840d5924a034c038819480ef0c343e1405781a621e438987810f22220202ac00501aa0fdc202840907fa0fec02b81ef00ee166c2ca805507a2058202ac00507ee0ff41fd84f91b8e331c244846f0f1e2e447e3872500a9035620c805700ee0b341e8840d09120352206c59b0b321d0c66642cd80ae01dc2ca85991b86331c21d82cc80af07bc03b859b0b2a001402b80b71a5634c41e8848901aa106448883f681ab00141d9878102861e544444057800a015c1fb840508120ff41fd80d507a207bc03b816182c212240a141618b3616640028531021e1fe42cd85991b9e165423485f50aba148c34f86650b8e361202bc46900ee16642cd81ef01aa0f4420c83b3081a03043c087950ef63f1c02b87f9091222241d7405787a210641d987810f2a1dec7e3806900ee166c2cc8005089213e41f7846f201a1e0c02b8489093e128c6e78dd90b8605846ed44498b3616641fc83fd075e12246e785c70b8636143278dda881b1dec7e38005021e02d42988489075e10342db40d583de01dc2ca859908d2001406a8dc3021e11241fd83f7081210142e085c71b8a17d42ae85230d3e19946bf444980ee16542cd81ef1b8e122420c86810946127c06a85991b86170c0878469018229c46e58b911b920584166c5c11b8905862cd80050d8e40b442b82bb059a0fbc286820700c20194054816120f107be03b859b000a030c2528449017607bc1e889090f021e542d7875f07f613e44178ccd12622e5a3afc5af03de0f4403b859b0b3224243c08795094a11a423684890fda1d0e6e7843b0dc717046ea45af83de0f4448487810f2a112425280770b361664002875f12121e043ca877f0e0602ec252800508da12246e78d4710b2055c6ed8079042e171c8178d8483df01dc2cd84690892126405d84a5018616540028dc7091211b43c88fb503de331c2d783fb12622e422d7c419124907be2ca84a508da1e446a080c30b3211a41d8800500d2055c0f78419084e0fec1fb8dc5116e10142fa885109aa1b1c477444988920f4448487810f2a129406180770b361664234846d091216bc0604677842e1d0a224c0770b3616542cc84690892030c0604449800a11242d783fb0912106448c464f83ee215c30281de8b5f373c2e385c31b0a376c0fb8052889314746e185c31b9507be7da892480ef16bc485800503de0fdc20c83b10c9e206427c900f00d2353403b87fb08de1e447da83b307a235542c88819000a0fdc2ad8057060e29546ab8d5d08ba02a42e185c70892357c33b8d4a80ef07bc1d8864f0b26165c6aa83d1000a0fdc20c83b30efe1c0c40c84f9201e13d4443800507ee10640348057060e355c6ae809b0152170c03b906d1abe085c2d94075a07201d22d9c6c70c11103669685c3081916be00281ef07ee1064441881883df0ec4327806907fa102c0f789230b5e02dc05d87fb0006355c68e8805094a19ec3c8878f1f6a1c4c7e380cf075e03d41e58b8511e600d42e087290b66356449285c31aba10643ae8d5e8b5f07bc491840b1aae170c6af86e3093e128c6ae85af126b17046ac46e383de248c49a87fb07fa00140a183cb1a3a102c6ab85c31abe2e1452a8d4d000611b437185c10f221d042e38d591f6a352c1db87af083219dc1fd8d5d0a2a218c080874b006a35240d387a88b5f0cec36385af10ae0fbc303493d9a3a24e605a8d36926b030c0f7840b08d200146ad8489123210641fd80c11aae14742e18d5e91e7000c6a48b850376068c3a5829d01ea0342107c6c7041e215a298cd31016a351a0f7c1ef016e34742c981ef1aaa0f4448487810f2a129405d8d3710b2357c52a840b1aae001481b85c709f2352c1e985308f4b000c46d82310ec30ae40d246798186415a16ec0cf01a60b7407e46458f0a1e6444041ef8b261d846a68645081611a400281ef018640dc27c83fb1aae03042e385c31a96357c2d5c7210662181435441ef8762193c32284050812102c03488f30832083c21b83b30efe1c0c2058003000a2e1468e8d5714aa171c2e188631a96357c08087af07a61e948358679126a12ec6ae81ef005e026c02c85ab00ed07be0d381b91a920a9c0f744bb89760cea49ac49f09460cec6ae48f38b2611a400283fb09f217d42ae89350d0a23cc251900a926b148c05a8d1c91e735744938d5e907f350c05a8d2c881b346c28e8d3481ab34ac05a8d4080ab) (q (ReplayFast.packedGroup 6 0x20146ad84891aaa0f4438286ff0f221e3c7da8fc710851c160a085990e090ed61e88908828320141da875f0e4a355c2ca8dc307a20504425cdb9017234b20a0c0551b5e030c087800518622e4c6c081f70282077c6648217083e055c04d472589121c9437f87910f1e3ed47e38d570b2a370c1e8884290630f441ae475f876a1d7a392c0550e4a3aba402c3b50ff220142cc85911aaa0f4449e834d1a6e208e05e8d52900b355c2ca8dc307a220fc1a688039b7202f46a147f98ebe16642cb8d5a8ebf373c2cd8d568e871d0c2cc85971d051d0e73f859b1e951cf639e85950b363e4239eced10b263b1239cc73d0b321ce239ecf7b0b2a3aba39cc5911d591c9602a85991b5d1c6669f80b51a4d0ed62e283b48e1f39f42c98e828dff122403543b580aa35ec02a8c2b076a1c1408786ff00aa1c3618386f48e0b01546a846ff800a07dc0ef82170cca0c042ca85d500aa0ec46b388dd1fbe15cc2bf85c10b860a9c2ef8db11b6e36d43ae823708891bd62e08db0828301541d88140876b0ed42e280551a7d0ed61da85c500aa30aa1dac1430b8a01541da44ab800a07dc2558664876b35ec0fb805304ff170c6db42738b8a36ca0a1c0550b8a35420a0c27f0a8901560a180bf00aa309c0a180b900aa0ed42cc8595183a30c45ab8c2f07a205042e38c24828301540a1800504e60a9413d85c3204230e41d98517028109ce02a8143017a307c6118273060e20040ab8c33042e109c04d427d82ae09f20a1c055028630b2324c8031055189e38c8dbc8c0b34a405b8d8e82db15a40b645798d8e1aa2291c0051b3635dc3a18d9489eb166c610448f891219ea245cc27016e30721aec909201219ea0a1c1430b2a0ed20a6c14d06a60d740f0448382ae034a23cc3d1069b129424486f51211050e1da859b00aa001418d8c2f07a2050c1fe83f907ee13e420c834c860f000c002830688d7166c2cc851d00a60cc41fc81f50a85083e0018005041d0ed602a8c20868b0a9413dc7410eae09ea133c26720d90c6e2448c34860f08c417dd04903bd09ee00280e084e7301c30b8c2284c712246c2420f84621f7c0ef81a104c608520bac217013501ce08e86490ead017633484ad0552203a02ac055017e01740398d771a9a16640a7c5c71b25015603980551aa635f42cc8118813740ec1d9405d80e601742cc814f013602f405c820f0b9a171c6e68cc902ea2e4a107c005197e36042e185c11b12360c28b881482eb10ec002893107f5053e02e859900e6053c04d80bd0172083c139840d000a055c2e685c70ba237346e9851710d20fec0ba8dd084e7171c6a1420f813602e405e806900ba16640398d811a4234ec0ab820f04a7170c6c4420f80e602e4690814f0762001444a851711360fec6c38175883204ce25682a90695026e02e859900e6026c02a81198b8e36e204dc0551af901760a783b100ba01cc24780bd01722e146a58d1d1a6e0c2404d80831a91026e0398d4b017a34dc1848069017220140a7809b0eae192408e84f90e461d7a04dc0b91a3a295400182750f2e0a746ae81a3034a11e40dd86671096248c3028306810708648414073826602fc05c80bd029e0014107859503ee19940ef864f0602235410b902700ca026c1fe80830232364469e8d2319820f440ab80730dfe1c143818fc70c4e1dfc1d7811d076a120c27c8724823307dc32780bd000a199446a81df048602fc041829904a601941fe90270136085c1808547023232f484188848233165405c80bd04f604647ef82a5054e34b469985c310d234d208ccd6b1a72347c52d83d102ae01cc37f87050e063f1c3138fd70efe0ebc08c811d04e60ecc1da848b068a106c0ba427b9ae2351c6988157054a01cc39e8194810700140fb81df0c9e02f433288d5204e097c1218595017e185c052808307f6145c19b839111c2072e0e5818a841f04cc0a7820f017a151c27a420f817e35341078069017a151c05c800504f6355c68e8805054a170c6af88690a2e35741fd84ad08320d2a13ec4ad01a509ee1298d48841f001465d820f1239094e05f80b9017a000c202823104a60e341cd81a510d20b52107c003197611ac21d823700b23f4a0c8c59108161f9439181ff0896209c255855b06da193c387852282670154107848f0b2a053c09981f70c9e36f400281df042e199412188e711aa409c18d853104a209f413d88310c2e029404188ef03160bec0d38663179a064449b89330e720f44334861b0b590c6e002848f03ee04cc327866511aa409c0ef820f029e01541218299014a2e3a14cd02704be07dc00282490dbe15e406588e1053104ce1078005091e07dc33288e703be090c099831b02420fec3e090270106097c058824901960562107c7f9041e1f94391870d03fe10dc3278522841f053c3fc80050f5e123c0fb866511ce077c121864f046e083c18a827b11aa05640c581bf0dbd083e00281f703be08dc10b88e7080a1994180864f000a235403280551b1e16544438055076236e46b48fdf0b860a9c6e08dbf041e17c23fcc0551aa6001405d87af00aa000c0fb866511ce077c121830102660c6c090823702b20fec36f81bf0832062c14382f5006a0f2c1d987811fae09cc6c74547800a164420587e503fe112c413836d0a8d053e2cd814f017e123a3f6cd590f0717346a545af8a3a) (ReplayFast.packedGroup 6 0x1546a7896909121ba44b280c300062e146a68cbb18421a346ae894f047e0f2c4bc87791ff20ebc23683fd093e19e41e44979868a25d62e98d4a8dd30abc2cc896500d225a42448975017630843748d3709fe1f242e983010896352a4bac2af0b2216646aa897912d212244b882af0b3225940018b851a9235343468d5d129e25f47fc846f12ea25fe2e58d5892fb0a943a083450e2e352a33bc44b0cee209a45ac5910b3239f41808469061a3a1c3468e850d8e1aa445a86a30ab625ee29c852092f30abc2cc84aa80e701cc13a4971855e16644b28971184125d62cc8a5509f213f435a8d5e92e3172c2e98d5904ae352a33cc003000a29546aa8cbb170a308434680a5085e10fc6ae805f129e05240ae42af855e411c4b242af92ca0abc00289710cf230c40fb825112e919e6157896512e219e461881f700a625d62e78dd292e30abc6ab496d8b96174c7a444c9899210f41e44965855e25b42cc8daf12ca050c2cc82af000630c453a88ab1b9a25c429885cd1b0125c6157859912ca29d40018c31115637342e6897092cb16644b249718b320abc23480c3018225c46c049738a3a0fe24b8c1430b3616640908c3092db12ac4b68d508d6b1b1c45e86a1087a10b435a815c919b0884466496d92da25c2426c003000a213450e889c92e3000c0028a551a9625be44e85cd1ab125b61578d5708d225ae0c88c2092d30abc3fc4967854a3bd24b2c2af00aa3682466c22d1199258e31f86a288d70d7c35142af88d60abc489c5c5128d0abe2358913055e17544a84143800600140a1446b88d2030c23582af1226148c08780c10baa00142e285c10b86258c6db825103ee30aa4b1c4690186043c06080030bba24f46198531800a07dc33281df048614c2291c523017625865288003000a17142e08d3f113a3512291c52312a7171c6bb45239a7a073c2e285c10b86148c6c6491380aa251402a82af122600142e18da904a207dc614491380aa11ac6c542af8b8a0aba47ec31108821324489457b853a22822a2c8eb0a2a143447e42af895617542a2859f0b3a11a406182af1aa215ec49a42af88d60aba2a2c5c50a89180e3018874855f02ec6a641ef8622110411e85810d1e00ac0f782ae80570c44220823d0b021a3c157802b078911ae2e2846a8257000c3978237088204ac2ec44ab80aa353a235c46b0dea11ac2558946926f11047ea44ab926e1224488846b12a609b423480c30006257c6b382a504f61de47fc846d093e0f1c1e583af07fa03042558c2a92bf01540028c951dde256e0fb89598cca0a944abc1df0de70c04379495583a21d424a9c307128f171c6bd468d894e0aa434685a68f9b3fe43e648858b8e2212235c9110baa11ac4a389518c522532475c3fb11d60fe24a7c4b707ba0f1a4a6c5c70d8717046c146298b2a000c0028433113a0e5c1e2838d073e15ac31482410c150d8636185f306c201924a5c1570f91252627c850111363bf23e4c7c908dd251e2358055128b171c6bc49438b8630e2235c5d5122211ac49e89370c56030c00185dd04da11a40608121128317046194121800a07dc33282430242077a235c91108d209b40618055000a030423585c31b5124fe2e08da2926f24442cd89371b6504860908298926f166c49b893f0dc5050e34c84350ad6050a49fc003000a29f444e405d8ad601721cbc003000a10cc44e858d072e1a422eec4350ad6177249ec003000a10cc44e83f70b0616340be8181204e105a49bc59b00aa3692485c003000a10cc44e86f713f51516485854492670a947f849278612020a2c4c2191fbd15ee0018005086622741e4858d0af61624477892709a503863a0875701c11fae001800508821cbc188823701320dd43f5493184363f7a492ce9f0b263a922f0c003000a10cc44e83f70b0616342f0841692473dac2c98f7484d3000c002843b04d124466a8890b80aa000c0028d4f11e7295444e89348aa3198c1be85508bb70f6c25b83c684e717fc30986668287176c1fd405d8d3210d42c583f10da1015602e80b704e6050c2cc805511b7349c2e28d2c80bb050c2cc805d00aa36342e28d928c0b13e4199427384e6050c2cc805d0c0a20c66c980bf1b7118162e2827300ba015423ccd8d017e36aa139c1430b3616542cc82731b8611e46e742738286166c02a827308f217142a241438286242c46d4143828640c446d41438286355c2cb85910ff620c46aa43558c0a02fc1aa48e7884e3ac246dc05d1a990bc6178856c86ab181405c8d2286671b1c35486a106aa17cc199904d0afa0e242b688a091471d742f886230c51226669080b91af9225669080b51a7522360b082749113129430048858b823cd2441c26d20ad21662e08f02900b22dc81e83830d511016069811704e9083e202820e8ebf20142cc859b1efd01763af805d00aa21642cc85d31b5d216602e80551087174c6a848059d5e165c75947a58f4a16642ca8dc28f4b35542c88d568e7b1cf42cc85970b223b223afc5c700b91c162cd8d368a8b35442ca8dac828336ac05c8d2680bb05042cc870500ba0ece68e80b91aa5017606181410b3216446aa83d10b2e356c02a8d51100a043c6a58b851842112c180805d00aa0ec420c841f0a8a32ea02eca5500ba0ecc6ae85cb0f0235647eb87a504ea1c961528d488e0b05042c885970b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c692427b924a166c2ca8f6c83230964016808d1049050e13d8121028606442cc8523107d09ee0a181210322166c2cc8003000a043c13d80b71b26298c2e287791b1a01a44a9889d02a2122a13dc121028606442cc8d2d028604840c885990006001446d8a4d113a09ea0c8cd1d016e35320a1c143032224e40c880b50242050c2cc8961107d064609081431a3a166441f81910b8e22520c8c1211a3a064413dc5c11a5d064609085d5028624f42e287188287050c0c885d30766411a0c8c143032218ac17d85c50dfe3fe415787a50b3e172c13d84ab0b32356461082571a9112ae2ce8d6d060e373213dc5cb04f60a7415385cf0bb216646ac8d5f095635722eccdd31b9a3744255c4cd20590ece2cc8d4a85f704841d98143024216642e2884a81bf000c06f4191828617143fc41438bb2050c2cc81910b9a21346ac41918286166417d85d908d225ac6a541438bb206440a181cf1aae18a46e685cd028706446ab84ab0bb2050c3158191021e09b46c0893d02a230c22ecc1910a6336bc2cc8d50895706443fc4479856e22fa17dc1910242212c2cc83b2832317540c882fb12a217542f0893485f706444a342af821e220a016c2cf099a00b424d419183221754157862b05f6170423c893d1216167223ccdc50b2a356217dc2af0c5606440a185d5021e09b42cf859d127a05444a042af83221754157859b127a1b8a157c003000a23ca0c8cd5103221c346b34191824235442ea810f000a170c2e08db11a4e29a45c68c2b1b6e07dc33287af07a623740ef8243060215cc10b82370fa205647ef80ff053a0a9c07684cd1b69037e22082370622037c2ec4151800a07dc33286f503bd00b60d1802d01d9048623c8599024201546d085c50242064402a8d7902420abc02a82fb08f2166409080551b4206440a8818d08f2048415780550b8617044af8d9f0b3601540028da91b4630a428b81f710be21a421085fd03bd11e62558121832211e46a581910242054423c80051a9229541dd823112fd048623c81911a9614c423c8121017e35346ab8677184114c62e2891108f306442cc84790a6205446b68d81060e172c6e6453188f2166409080bf032200146c98d81054a1b0c6184479832211e42e2815088f3171409080bd12c20abc0c88121017e11e429882a5000a18bc61586c383ee255c332462f855e064409080bf08f214c41528599028624f413d85c30b8218bc6658dd714f2055c3ec83448a63000c0028a5f1af622744a644798b3211e46bb893d0d8504860c882af024214c415287651cf6200c6ab8c5d0de7209c379844a90070abc3b285c5158e000c0028d51113a170475e4765855e16646dc85c50ec91fae4aa82748fb3127c06947658eca17041578dab0b3224f46dd47658b3206441578f2f0c52170479f4531855e1d942cc88310a62171423c4531855e363c0c882af02861d9400189771afa29b44558530832301540c88d4f00aa185e2cc861685f7367c05f8d8a832306441578003000a1f6417d882314aa34dc18490830436174c6ac889d1aa10bee0c887d9054a0abc2cc85c710060c247ef82190ba60bea3ecc2af0fb240c46a647d9855e16642e388308323174c0c847778c06167214cc5cd1ef906460c880550b320a6430bc5c71b410a662cc8299072f171c6b642998b2a166414c83970b8e151e2e68dcc853316640e7820f922636ba0c8c4ab000600146a88a5512dd05460a88191041e16646b6420f841e17540c881511ac2359c49e85c11add083e0a880551ac906466a481518322054410785470b320a6417dcdaf0286332214cc0690b3616542cc80bf017a00146d78d81072e0bec11682991861151e0a88191017a35446ab8d4b0a8e3082107c15100aa12ac2cc8da082a306443ec820f02a2185a17dc003000a0bea14cc1f70532199230bc7770c2e0c1c2e08cca8deb090c14cc64f11aa0a62361c5c11b2905462ca81511af60e5c361415180d2166c18386f50b8202fc0028a7918662e541dd81f70486193c065870b02a20a62107c5d51a96295410789348fb312ac02a8d79060e24fa313c5f50be2158c26941918242174c09088590322189c2cc82af1b720abc2e08dba8c4f06442cc81cf055e18a42e38f7883230abc0018005158e3aac44e85cd1d7904860908190825704ac3f54191855e35a2090c121055e35f2090c12110b20abc0c885990b8a36e20c8c2af000a2b1c1dd82310b963af2090c2af024235a41368191055e35f41578617060e14c44bb4191855e1d92090c859055e189c6b4862b055e030c0c88d7d0c2e0c1c0608c2d024236aa0c8c003000a2b1c73d8eab18ba2ee444e81910fb1189e157862690b30abc02a8d9e8fb31f642ce47799982050c6c64777997e050c6bd46e98b8a221233cc5c510b110fe21f842f02b90d1600183c90fc210c43bb42af8186259415785990dd20d1405d84ab1976172c6ac85d30fd6352a1a2c96909121ba44b882af0b2216644b283e90186015433c810f0dfe1e647fc86610ef2172c2e983451d12336473a87eb1d250d160878599054a0d1413a88b51d011de608780c300aa39847318cd51cd2314c5d7868d0b9639c447e8e6c8cf325a424486e9055e16442cc8965018601546a78d550cf238c465d8c4317461a3471f88fd0b9638ea33cc2af0b2216646aa89711a92) (ReplayFast.packedGroup 6 0xe166b982a51b0e0c242e682750eae3fe43a9846d11f2300a08bc4890b3e03fc2118493094e0aa41f8846d06020c1418187910f321c4c7d787c70cc2034c06880cd04e2055c17180c70b2a045a063c6570caa1c6c0c986dd049a0e1406344938b2a3572211c04b0bba001c00783d3094e0aa41f8846d06021e4429987131f5e085c06981570e362dda1e9c5951785045e66a8e650e5e172c736411184de1224136805d01860b5c088827b07e20c242ca8e76822311a406184d5021e09ec25382a907e211b448d83010f221c4c06981170222248440b8535092615d427685211206044c1d48423121909ee2ca8ea684df03fc13d83d304de165425bceb30ba63a0a137c5951782212413743d387a6001c025803d096e32aa1e9c00f0b2a2f0213dc59f04f5017602e83d301fe16542c885c518c22ef43ff803d0ba639fa25bc59f0b8a1cf21e9c05d0b2a164411cc5c51d41017602e823907a6167c07f85950e72316c5db87ff007a171c73c43d380ba08e42ca8e9a879b010c1e642d1839208bc0b983a4847308e42ca85930b220b443bb801b0bb6151401f8b5c85a308e42c88595018609b416883d30002003c2a243d387a616542d885bf007e31542e68c6285a3161425b83db0cea198c32e833b10661b2c16845b188661d742d883c487a703fc025904b0b22030c13683d30b2a2424007804b0a8b2d744fd85448b7f03fc00343d38b0a12dc1ed86750cc60cec41985ff05a30b442fc82ed0b7d09be74185cd1dad08e62c980ff0b2a16e42c8859504721b1c369848904de196c01f8c5884df122402585b719b6055c62c83d310ae13e428687c90be609ba369c5951d49196e7318e77054a0c2413a8c590eae3fe423784f910b60fe211cc5950b2208e22dccc59176a112601f8710852b3a8c2e68e7680bb017414a85951d6e164c2ca8ea908661bdc224801b0da2162c2dc85b10346196c30344498892122460244498866043c22487530f321b4c3c7c30917cd1d4e219846f08da13e424f902507f51b4e3308275054a2f62224c4690096108420a88ef09f20ff41e0846f07961e9c3c7429580ba16542c982951d361d4c22442958b22164c2ca859f0da610cc14a858b0da2006c2dc849f03460a7443246d3861a216442686d3091209ea3a9c93100360c3436989110f32198413a829d0b02241c2e88cf6889311242448eb288930c3436987990cc209d41528e64852b11a40878295061a1404434886702ae01dc08e849f0e4e23f43a9844890d30c3436989110f32198413a82a519a9216642c8869091217447944869861a1b4c48887990cc209d414e858119b5213606187990cc209d42e1886880bb01746eb805d0b2a3adc2c885930b2a213475481ed00362422426c84d11e50a56022843511de0a52426cea911be1e6442684891db92136236849f10ea2f1202ec5950b923ac42c885930b2a167c489884d00360174484892309122492491c91119c1213642684891245244e48984890b863e52498c4891b65242607f808090b3043c13680ff0096216448484891222336a1d9c045086a00541d949258ba23d3a426c30d0da624443cc8d030cc209d414e84dd1099244e18686d30f32198413a82a51dee244467684350dee2f4a488c30d0a02252a485c5cd19f524263888bf091fb122477c887517a90a5621a829491e7173474348dfa0363aa42ee8e73126633922eec0150bb92166021885880bb011402e482192ba208408888508ed30f443b448dd89121c22439cd4b03a70a940ca81d304e903f607e887291b73a8c2e58e9a91ab3cac2e38f70917f3c842e28f248757129415483ab110a40dc48487570f021e5c43c811701a505860b087969097212c5f848b58de608e675185c11d4105de272866282e70b2c11c81a4819b05cc0bb80cc914b39bc2cc8f12912b3b642e58eb6910b40847fc8909075619ea441c5c11e2d21a64b38e1e90b308bc228885890bf2294391474d85521d3242cc1e509ba0dc419b484d909a3ddc2e68f2c909b17442e48f26909706ec0e4483f9d2620c62e48e9890473adc2e48eb09007055c3e147f98ac6125a3ecd00308d91e962208311047a00ac1e284e7114e0f9a3bcc5cd0ba238aa3b2c5d30b9e387238cc95703c11c3622588270602085c7ee41ef83de187409546f586121bd21eec3dd07851bd6153858885330a6479946e382ae074234ccf7b0ba63d12346cf150b923c42327cbc50b922efa317c1f9083918a675585cf1d8517f60ab811c8bc317442e68f968bb33cec2e48f348ad7148c1228f4c8aa315442e785cb1f2d15467c185c91ef9148e2e885d31f05138e27184de816b0a941858930805b000c05a802c89b3155435044cb8b823e120a1c2a902850ece1e283b3079112ae2a8865c8917122434643f1894e237c3cb43b38ad610d41f88698860f09d410b83010a650bee22086f6855f0c2c723419186ee1552095c441047a182a06fc0df025500b60168825032209642b487d082a3223c23d41439bca0a94722412186120c3474340ff80aa050c07f8da10b32353a07fc0550286353c02a8143128a01540908143016a166c2e28d9d016e362c5328003000a30a45c5866503ee0c04121864f03be235410b902704be02940a883071aca170c7ef8da9053a0a9c1e98da702b240b407f81bf09961362090c0550242)) (q (ReplayFast.packedGroup 6 0x166419985c517250cce0fb803d12b22f2a14ac261052a17142cc8c30852b0344615426181a2051407f8261007a001c0078bb7175e0a942e286f317790986068814500ba043c07f846918b628745ae8c5f18a613fc00780d7054a302c2e281570b9631842e7807318c6357c180859718ca122c6ae894f09921b1c1e786b481a3051402e80ff0096001c0078015036e09840fb866503be0c042cd8599042e0a548418b7717aa2f44244848b12222f5c6ba80d10b822f4a14ac05d21062f3a130c00f16ce16645b485c30b822dc45b5859b16da122c0688b6e836f012c0b0c007001e2e120a2c14502c209840db85990ba622fa0dbcf210b3206da130c161028a07ca0b0c161028a0a5407f8333007a0982199cc9516c600340d985cb113e326a14ac16101fe31645da803d0e2109ee26e81c903ca0b441b886ea8473174c0dbc5c71ec905860a28161036e3bbc2e98ee0836f05140b081f301fe08e42cc88bf036e249c7dd8422847332542e98c8083e73a6c2e98e7682c305840a28c29007a07dc33281df0602166410b90831dde171477a41b797da17145f74161828a3a6c7318c59054a1bcc11c414581fe07cc0a285b902c200fc64085990b8e32620b0c0ff028a16e43fe81f3000e00345be8bdd16c6055c18481b717ea09ec5f984a70552058213dc59b17e212243e484f9113622420dbc9110912166c5f8414583e6043c061826d01fe11a40db827b1dc231bc7318bc906123eec6738157052a135416b8efb094e0aa40a2903d11e90a56184803f0b363be424487c909f22524448427b83e609ec022803f0846249c640427b81fe07cc08780c304da11a413d82950846249c2cc8f250666135416b8f2b094e0514496816b116e10dc1fd4333836e03fc02e81f304f6108c4938295190216647928157021e09b42cd8f2909121144180892d110e1b1c19985f10d4614341f7836088a3043c13687c90c0a24b2211ccf508da171c680429599b6249c73b427b84f6001c0048bdd0b32171c5f7427b9cee31645da8295061210ec4959082836f07cc07f81b7008a09ea0dbc1b719ce398c77e891109121ae20dbc2731172249c0db8f2c84f7001c0048bdd0ba22fd2139ce770ba23aa20f9c05d018609b407f804b000e09ec2288009084607cc16b848f04e6151415284930221151677d848b0a89124e249848b1d4e07dc64f44938bb6166c24945db88d2030c26a810f1d4e129c4028144891f07cc07f827b049a1404186874d1b4d07ce07f81f304f7012c130c007001a2e2a0f9c0ff0096001c02e845100120984247842302ae07cc31584890b3a09ec637866506021f2427c89490d92108213dc04b054a044413d81f50d8e16c40eb86a90d4614342f945b18c1e185430441f3891e1514152811104f61b1c2d8859b18b207cc443906d0be2182420c82170e0d16c62ce849383ee3272211cc1119b6108c673448f8b32398c33b8c5884e73bcc1398492844b08940ac426181fe012c00384510012123c43682610912244412642618a8a0a9413045458d72398a126cefd049a124e1528110891f165c2368da9122212242cc8ea488db166466d445197922ed45b18423854a0fc60fb8110879b006c2e9810f08d2172c1e683d38d8e132435483cf92f61a8a1e6c5991d010e1600d812b0d1e1e94182c26b0d2d0c0e14b833485c70a946b342d1802608bc0bd876105a109ee13d859903ee0a2664d85c1193109ee45a8c5884e73a7c0fb8c9684c30444025810f04da093418688651fbe127c10b853308a209cc19b424d9d5207dc65041b78b86166479241118096255c08940fd876610cc363875d0c1e0984120838906f20dcc3568637114103d62e08cf881a310cc36384150eba183c23085e50bbd033621983c880bb0174066824d01fa093402e80c301ea0334252826d01fe16540dd800d0fc604440db8379053a0b54177802f0e9609ec06888890cf60eac75a427b8392060c08540f5819a017412680f501fb03f42ca8bb70ba62ec207ec595094a2edc5ae88890f223ed47d685c5177e095c5de40f5849a033402e84a50b2a06ec0068111053a09ec06888891cf20c2407e827481a31e443cc87130cc2034c068827501ea0c240178c55014a055c66b427b894a21943f18217039208c444a827b02ae034c38a87130e061e4403c888911cd09ee0068a33181622a4466426f8b8e3002126c0ff00ba1294066824d0b2a2e12126c7fd0b2a00340888007053a012c01f8c5518160c240ab888c835b004c0bd83cc822f031c6a440fd910a1d5a066c05d0b3e031c2ca8d48818f129415288850e821d5c0ca819304ea09c4126830305c206b43a4874510164164144848f069a1e441e780fc80bb03fc02e80c7019a006c003811707a609ec137803f0b260b8a13dc03d04df16545ae41178b2609ba066c0c700ba09ec2c980cd0b2a3a9408b8e76819b129c15480cd02ae034c3898791123e11b2171c2e309120fc41848b8685c72f942e98bfa84df1644301411789120c241f841118376230a066c0cd09120fc418081e50b2a336a066c84b1a09031e2c9805d0b3e09bc2448111022e0e1425382a907e211b4182830306121e443cc87131f5e1f1c33080d1019a09c417180c71ac10e16244838508461e643308493054a1654738449384ea0c246c3442389121bfc23688f917f9) (ReplayFast.packedGroup 6 0x3c088859903ee2dac2e08b6882c3045c0db83ab02c21294322901b0cc221ca0b0c11701fe353c0b083ab807e012462141b7854a06dc1c7c885060d06de07f81b71a9d0da621983688113022409f4369854a04441838421082a07e40fb8ff909f214dc2388417093e117c1e043078e821d5c183819486bb00245c34345801a155a171c34508e90a6601f88ea82f705ec14c42dd809616da168c00f11b10a861cc866e852b010c168424f801611e2123c5c70a4507462e385e082f717144b64163807a1eba07ec04912e5034602485ae818f0e3c009817a80ef00543ed40758b86390202ec077094a045c06880c700ba0f441da835d069a40dc3bd877f0f02121c24283ab09f613fc30d870310f23f5c20282a100ea03f4006801316fd03f607f8469000e03f401c859b11ed03f62cd8caa80bb034408b805d01fa05142e285d30b323d120a2c2951e6103f6063811700ee017407f80fd000e01f401e8cc7194a107c22140fd801a2e4203ec01300f9031e08b8077094a031c1e883b5206e22143c084ff0eae21e4171840481a3045c03b84a501a20f441da835d069a40dc3bd877f0f02121c24283ab09f613fc30d870310f23f5c202829d054203f462d807519ba00e42c081451d62173473c414585a236d2068c11700ee129402e80d118be3ab444487911f6a3eb42e28ec71d8a095c2e98e7c822f01dc25280ff00f2045c1e883b506ba0d3481b877b0efe1e042438485075613e427d861b0e0621e47eb840505421ff40a28075180e00fc3918007001a0fbc5bc40758fe612940ab8075019e0b7420d84df02c616a43708570828b0ed43c088790efe1c0c3bd861b07a203fc21080810832003403a8b72822f01e402e80ff022e0034003803f185d045e02e8b9080f301dc25280fd018e0f441da835d206e0d343c083ab09f221e47eb840505420a9403c85c70b36229203cc3b50f0221e43bf87030ef6186c24283d101fe11a408b800107f6106403a846d0012051203ac4a502ae01d403c80cf049e137c1b484550b5105162cd88ec822f0204003803f18d5031e03b805d018e35aa07ec077094a03441e883b5206e1e0443c8fd70e4a1012068c11700ef01dc07e8145003601740e883090ba6091c2e680d1021e03fc00383cd1f9a0f3c0ab8b8d003606cc40081a3042e0a743f543cf8b32222a1e6c04d070a32a214ac5c70e71091e03b81d10ba640fc03b814501fa006c0e885d300ba3ab42e68eb118b603fc5db8fbb19ba055c56183090b2e3acc244848b12221f2475a8eb709f2253c35a407783a2051407f80fd0036001c02e80c308d21ff401f82470b9a0a545aa8b6b02ae10cc066858b0d22127c273857708ca01dc269875d16e10a56184801b036620040d18599042e0a7413a85c70ea21b8c60a4247828a03fc07e801b000e00fc3fe81d100ba030c2348c0b16ba055c2e68c63086603342c5849f09ce0f6403b8c690c4e051402e8c5f03a217346318a1d0612165c632848909161f2463384f90d6907460688b8701a203f40a2801b052a017407f8007048e0f347e683cf0846055c0d988010346085c14e81d10f22171437f8742884716642e28cf8879f01740a280d101fa091c14a80ff0036001c1e683cf1f9a2f7c67b8af3036620040ab81a30b36085c14e83791e6e074424587511e7209c415c8287040e1c2a1e7cf310b32171434c43cd821e320c02685cb070a322214ac247028a03f4068805d01fe39e473e8c5509fe3f3466b81570b8a173c73f8e870b2e3a0c244848b0f923a1418083cc848f051407f80fd0036001c06887fd007e31545b08c0f036620040ab81a30b36085c14e83791916074424487510f2209c43a98287048e096c38540fd8846174c07e83cf1acd03f62118309079e03f414a814501fe00fc003800f002a2ddc0ab85cd17a610cc1fd84f90f921224236c59b17a9108e1e780d11ac10f3e07e829501a203fc2cc83cf0846249c2e985c711163eec5fb4423852a1664068904501a235ec1e7c0fd052a16640a280ff007e001c0078015079e249c1f7c5c717010f3e0a280ff01fa00fc003800f01a22e1a07ec0d1028a03f4007801516c22d7c4938b5481fb0a5406880fd079e31ac2e98c70879f043c0a280ff000e034402682a5079e0c4424f83ef0612174c13a87570b363fe435e8caa87df034464185c507dd0f3e06883cf0b9a174c65443cf99060cce2e58c8881fb01740a280d101fe0a540038333008a0f3c6358c0d02ae173463b80cd093e01dc63e859b18f2122c07e8c7a879f051407f8295000e011406882a5079e033424f842302ae249c06987130b361e44645845189121d4a211cc0f0612166c13a8c190eae12247fc8752879f0f3c4938c890b820fbe2cc8c86879f303c2e68c16866731cc64282a50612173413a8cb10ea21c4c2e98ca5019a011424f848318250a560688145052a2ec45d7892716ea174c1d98bb6852b0514068829501fe003c09d897506650d8600780a500720c4422080911faa159448a43339cca39e415285cd124e0c247ef8eb119ba085c49b429598aa314c4938c0b0ba60ecc62d40d1828a030c13680ff01a2006c003803d052a2d5c01e8043003606cc40081a3045a0884337855705aa253c0844295828a03fc068801b000e098601e8c2081a3051407f80d104c20a5401e8007001e))) (q (q (ReplayFast.packedGroup 6 0x66e1e487e10335189e28b847e8c3b09dc4b14617814604441d54615816e04c407380ec8c0b02ec14187b10041180e023907704a21a52135c26b05da04722fcc639022d17a619286a906fa0a12057c25f015d111e2ad8446866f0cdc0a9837303bd16361c084da8abf311c2c68c5086eb0dc4177416f8abe05ba0b8c37502e1118e29e845f02b1016623180588bcb0d3c1b9811c8bc3187430345df83e20e740c544f38a3a0cc435341d583aa1e5a22cc4f308b205622eec69b1769176e186878e8b730a941538d328b6f380470584a31c0916be2168158889b11340b745a38b1a324c1848c508b1b0c3c1858c488b171b443f0855b02b1013e027802e8b071c6c2b8c1572069043607580f309e20432098c0ed098e060409880a28acb157c2b280a28adb065443d80d2837306d40dc811c8ad711f44808480848b091c122856b0b8a3cea2abc5c51d75153620f86808a97221c2868158824f0a1414088d7069e0472050c0a1024d0896050822488a3028422841118142044219ec0a106790946050825084070284101443f814210fa171c0a105c50a660508298868702841a145458142218a29bc0a111550eee050889c840f028410342238142088a1d2c0a107490e7605085a285df02841ce426581420eea010c0a10041070e05081c2835702840d5419d814206720bcc0a102f1066e050854a82bb02840cd41598142057208ec0a102b101e673e85911cfe01e42e28e7880f314dc74384f91cfa03fc2c88e7f0b261c3c28b851d1cf638bc177848917620024005826508de170466b8de91cbe01e43c887931d02055c73a87130e4e1ca408e8e8506021b1c2a0c747050514de73e85910983170c73f43a781420f242ad87e108fa234c43b43958c7213bc078856d057603ba177c007007e3152132c00d1761082e83b832f053a0e9a0c0c2c7050905fe022881480b30164132417d816e0b1c260410d85de04320bdc6e902f502860be80a1041616342c183950a9a105a0bec58d0b0602841ca840e81430284509818102fa019c02f803d02fd02860c0817d0142284a120c58b048114be02286888a471b044944505883219fa27ec0ff01ad13ee244868089d70a9438c44e5865a0a1226fc32d1f81124e2528644873f17142a8439b8dda06521c6c7810f96169a109c1db04620b920c2c017010105fe52a818102fe084c0c2800107190e562cc8a54871b00bc4fa421394aa0e541cf85990ee2084a105c20b0b1a160c40e8a548423002c040420b94260844105849307360e541cf838d14c1124e2e38a748423124c1ca839f0422102c56144938b1a160c1f485e9081d124600487da891f0ddc19c448b83620a2c0d180030501121e236810888a7114c2f985090a7e0eaa04cc04501311216277847c8907069400681cc84bb068c12e81a4844f06d411387e288f3006c11481a104d6182a17ac2f5112d11b627584f108f9115627488e888a3139429f815c889b0dec077816a888709dc3da442380aa001a093c379125d048e0938123000d106e248847e86af004c11386d884a30bac128884f205d07ee01e835703f5101611d867c87e30b3c00b81a281bf010c06f80068407080c07c4225846a08921f7c3ef1c8238dc27e8e3487df416c28185011d550f56025832120a90f3e05f848111ca0eae05f847e8223223c088436985160ad444b40ed817e03b21aec2c70ccd03b616984c7058e1fa426087f101d90cfe162866685c33f0440982da8513338c6fc81571c7909363b78d6884030014817416d83ea07820b0c1af02c1023e047816d012506de19f81b683a7150483c41b785c20f520c9c321065a136a0b0c1f10442113208bc4f30a090446272833c81eb12246be40b581ea058405a81d30c2d02d60b08111016a221c15283f10b3203d46bc88850e821d5c0c9819504e2069c10b82870b3616540c5820120da182c20c82631231044607a82a502222d8c44281d3060e2d82088c0f5054a045c07f811103a6312c0248fb9036d074e44287410eae074a0dbcc1104321c5c7ef874106020c2c2978ca10a3a0eac0684111984a03d405a8161054a045c06180ff031a012c183859901ae221464c8c4b0b86093419881e30a3a034411a813f086e05c207ac0b502c20a9408b80ff08660ecc1b480f5007e166400383fb001e2e1c088851d0b8e2eaa088c11104323f7c185826e822317445c140f5816a05841b483b308660a9408b80f516c22d545ad821901a23f7c1858b7081eb03fc00780070092311c60487170e82166c7fc8451189d02d60b082a501fe044401f8599000e0fc405a800901ea173407f816102220a941f8803f000e0d7405a40f5879e2f8a05ac2a502c203fc08b80b502220fc42cc81b70b9a0a24252883b01e90a264968f24836f0a940b080ff022e02d408883f10b3200fc6c181b7094a191480d866103a506de2e38f6e822303fc0b08117016a04440db828916ad06de02481b718990a260b080ff022e02d408882a5000e002414485cd1936305c252864520361c5a144cc811912303c252883a82230a941838599110a0a2205ac3b3022202d401f8599000e003c1e6c3cd0b9a0f3e2e38bfe879b2f8c2e08be0816b0a9461981b70092001c0078b6116aa02d410d871716e23f7c3a0851d01a20c0429783ab827e106433841b78b9a311a088c2a50102) (ReplayFast.packedGroup 6 0x1c6c39f865686370c6c1fec00f01610c6e29b84f5086614dc18d86f716ad0ebe0ac84170ab20fd218dc433078a033427387630636189c8218458863710cc1e2876f0b32228c066849f0a6e0ff41e283cb186e30b418d83af0eea30d461785158f8e189435843fd88660f1406684e70a6e0ff41fa85150a1a05641ec8b568edf14dc3a2859c8ec7001400183ba8ec32f6c5bd8219178d1d4e5ce8bcd00ba2e921edc3db02b11d1e15383068adb055c10c856c8aa315447e04725864a3f0416d837d0aa318743a344cb894614b21cfc39f0aa2170c26545f79ca638847ad805d1ef1133e07f84ce842b08540ee419381fe17dc0c982848df31824305856709b5157e007870e874307c41d041978102316a082c5c30e9102be07f87fe80f7003403d81a1036a157c15e81b908221d242ea80f901fe16741468283062a31542e3874880f71a64006855f0562065c07f8711021622bc082858500f602ba07cc00d0abe0ac434c80ff0e7a20040d9872501f20a3c050810481f31c2c07c828285ef198c1a782f688ab115432f4535803614d21c6c2ab095a0e3437c43f387e616b23a6c0ff05060a1417082eb070e0a6a3a5c6b70df9185e025861685ef0bdc14d46bd8d7a1f342d3474998621d162cc8c208e7b03fc3884725900206cc085471780021c3a1a4c82b05560d2413e47158b9a321a387c0ff0d591c1e14686908217000401a802f00f6097c08545fb817e0e1c1c983190c61114e05f845306b61bc214bc2970bf50bce11880ff058a238c4838281050a0bcc0008321074917ee2fd83c883d7107c0f546c5894619122b8c21f0ae1187e17386c70eba12cc45e861f03551a6600b82c30abd0cae07f804711e20caa2f5c7e9058e17e22afc0ff0627157c140425d86be17ac408409585da0bcc44b4059809605fc297843b0e5e08dc18981df00b202520dcc1b90fc5049e16280978036097407f8127012e0a022fcc6c7205a17e432f46918de20a04158811c8c630a14353828306b60bac08e41e582ae18c208ac11503ca106418086908cdb0a941548e708b0f0d8c0b5856907910be617c866c8ae315c449942bb899a126c816833b0576161a33bc5991a91045621081150626079231dc33703c1168e28381588abf069414240dd86f6037229dc5a30abe31fc1868c8e825314ec094454b84b6097c48245358a6a1b142a545f98c7611522efc0170ced1536244854c810f146c04344b5886612d20d7c2ed035d162e0fa869887330e642ef40df802a037a13dc04304f5050e061814282a310cc0a8454b8036162a221c5150a95080e1b9820283df004c0f740ef801603ba098c5b50bf102de05b8130873f0fa41cf437186e2110a0b6c31502d900ae009802a8a3f110428f4655817a1952376c0b90c6d118e2768462891b14e42464181816e0602375c00f129d04be063812e8dd3003c04044d98bd213621bac4e902b1078e0018005120e08c420e81a1059a0dd40f146e38116097c12182488ac715842b1860e8dbb116c30746898d8e15ba340c4e708ce05622dbc5b70d023bec2528f0c8d03129c2568ef08323158c0c846418d4e1574351460589860f02270c0bf058e060426384e10ccd16be2ac84d70afa14922a9c4df04a221f2195c047065618cc30281e085970b2c15c811c851b0a34148811c89ef146c3de86a5065e190222cc51707e9054602584c305c612ac214850702a110a626184310852056422c84ef078e000c3444483823a081c1d0c1bd03150296193811c811f08dc02181df00b2024a004c009007202940474367865a40bc002828285fb12b4155883a8123024448a8092810f011c1988721000e04fc043837f0741071624181c484c713dc17e8552836f39ec2448e8281eb03d41318f4081931b741b380c9036d0d0e05c801705860d0c14042e78676165c173902c890b109c48c43e3912e0d0e0d28fc085cf1644173848507c5069612e81a5012e1792174c0450685017e02f82e900c112d606680010782118c1fb40ef817212d408080ee887b10f42d74631894e1f64394453d8a7a05621dbc4a3101e0edc34086310f6d1b862d380d30c9a1f3a36cc6d90dbf2f7c2e38bf68db3174c2e28be08da72edc2e58bbe82e7004c0b9433584760cd41be81a48da306c415c819e8c9319a425682a90c911b2e07f847c80ff07dc01e81df01fe01fc00346c9972617045ca40b1970a2d5c07f86c9170e07dc01e859903be001c5c9807f0b862e6203fc03d00a622a4482807f04be1b7c058857f20f11b265c285c70b322e4a0d7c2d9035e047235cc59902f5122e158848a8d6b161482f42df808a0b7a356c4c3074d156e1e487e10ab614d436281588d37130c456469983e204741bb838103c51a5e01f834282ef13bc0bb44f1890e13c445782f48d2b03fc7e64693865a0086141802105091a4634987630f2d1a2623f847d0a0e12cc0ac45ff82ae12943e1402185d614cc08985ff004119fe13b82e48cfb0ae416582068cf71b1c3ae85f50c461dca33bc2cf104a1f44079417180960d0a09ec035005e119c1f04137826e05c409e46718c161634303466f898e198a332c5cf1ea90396072813e8cb7179c35145a5809214742d2436b88320daa32ac5190caa120231bc4c50c6d0e9e1d38480860708c418189068cab1464024811108fd18de2408019074d)) (q (ReplayFast.packedGroup 6 0x41dc19786d7027d030628e9077065e001c071813e80f30974279405788d2015c03c83fd1709023e21d808f0a5d026e2e68ece80f311a402b810f00f209b404d8b5d0182124204dc09b08d2015c02280110845026e234818e80af063c03c8c21007e12ec02b809b061213742c4827d053a173419e80ff09c50cf601f902d114213a4221881908120cf204dc4bb01360dd225dc0ff00ba04ec38f8cce86eb00fc02b827d09ae03fc14488a9089e138c4438163097617c483683750b3a10642d983d1042e089439a86730af512ee2c9889b088619d425d8d1c89c737dc1818bbe89af03fc144844f0b820ed65de83031be909f66fd80ff06062f0a04dc03f054e1b1404d864d19ae09f407f82888137012c04d8746831f308403c80ff00ba04ec0c78bb500322e6a1a4ce7706363a020c7c00f001637b204dcff92042128c440407981fe01e404d8fbb1709026e07f807909222d7203cccbb00f2156c61084d71d1a3a3c07f83d117660c0c6f584a502ae0ed41a683490ef61e0474b861b10f2034c06784e30b5216b4308818f01361064213875d1d25135e03c855b184214342198e7b0432143475c83d1007e173475e8bb9080237c40ab834901363b0420c84d68a1b0ec407f86931a96173428683030bba2efc2f58bc3094623742e38bc10b2e2ef2286c0ff0d26352c01f85cd043214342528157080e15b414e82810a520f441da809b0f0a106480d87e507ee171c767867b0ab114a676385f91d95143607f86931a96173410c8df71be60f4439887230fca13e420c900f0e6a14a46fd43759be60c0c5dd42899bd20c0c5d840799976156c61080791d1a0a242c88e90851303fc01f8bb3060637ac25281570a863a5c2c98e950b8219142448e930c9a246436380d3083221c203ccd5300aa01e414483030b22171c5de42898b9a00fc02a85930b221594144848906ea129444289190ada1d0420c829d0b8e0fec14285590d3e21aa1bac6930e610a26443803f021e37e414484a50a8615b476d829d0d8e226c816865f0a1a0dd22b2c5c71d9d01e62cf80550d2600fc5d884011bd2055c2a18e850b2601e40db889b090a3a022adcc2101fe353c1d280b08ab337d438e8ed28a871b14326872889bb1b14330873a89af221c3f285f0897314bc21d867a892f03fc0b84057894a055c02b4101801e12e4080844c889f1c8c20587e50896209c0ff869d06d910ce07f869287fb03fc7dd43878aaa0e1c1bb854287c3125c26b83e0806300c45ab43a5801e04ea182c0ff0dd10a6631384750a2e0a62181c00b02750a6614c9033086614fc35383fd0d410b46021891c8593003c0c142b7807a3ffa13dc44f0df107260e4827b09ba08bc02182b705920e92128c03d015d068619684e520a20a0c12882b100020682167c31d037104ae00d851f02560c14347402d859e00b214bc2c509c9088600d8303113e241c11885a1060a0a5c304421381560b420d0c213034205760ae81dc8427088410986b7023914f6229887d0cfe137a29bc25109c914d623e8639067514a614e85f905010c2e26190330ad611f42ad87dd001e0c2a22ac7e9058e11541ae44f58bc6116c0d586a089df03fc30f40ed898e03b224dc4cd093616d419d43c7807a100211ac6ed05ae0cb4376823505c20b941bc85e703b908d62a98001065a03fc37688d305c208d42f488a703550946196825105050f1600a83c5078d03ce196872505c1021607f84e4805b1f5c00d802d04b213340798007010a15a42ef44e1a0a21c1a232c2c5062503b6051884709c20b1c076902d08c913b60fe81dc887f1db408e43c5887e0f12273c0bf0c6d12d646587dc887b142420d43d9801e056421e83d9078912ae363833b09de0bc224bc4570a790816054800d036a00ba018c205006111ee15382a51c450dd62ac8374887f12c421f44798ace125a157c309055d113622680ea822311fc0888480834b0b1400b8529034a1a2a239c3d902b111962b287dc85e31974178866681e71334079436d86da17b2231c39304910db62c8836c843b03fc7db421b8436087c10e8ee2843733a410d8cf6885b03fc1d343db817e0f6a185c577061510ae27684e7108d10a61fb83f9085611621f0c1ab08f50ebe05f8020873b10a425542ef88be0f820cfc231033d025604a8020853315cc2bb85750ab2158414c83ae812b025418a832105de0e721f9c6510cd20fca1ebc42d01fe1c941208fc105b60b8423c82eb003604741eb876d0b390906216869f065a181c30784650c46147c12044338e9e064439543fd819a0ff2059c09101661eec1c5878c880f0aac2b642f588a21a9a084c8af05ea04221fec4c303210f6e23e853509010eee3f083db078d0c6e3b1831b07fa020218dc433080e14dc00787e507760c6c230cbe70b862f82203cc2507770eec1fe853687770c6c2e88c38819b03341dd803f18590c162de830487cf0a141a7828087770eec00780cd171d0c2e2ba855907ce0f02066c30b08661efc066800107f6144423984b486170c6c21984070aee11841e2860500020c2c1fb44618aee0c6c219845f08ca0fdc3058607204a130c2c64407880e1d8c23f44598a22168a203c7630a22141c22c43f5880e0fd222cc159096211f21fac40302b1033621983c5019a12f4239846307e90c2e230867081070c2c04144178556) (q (ReplayFast.packedGroup 6 0xd404385c71dc5043602786ed0c8e0d52012c029004a04346b38029009e006c24583e3057a0a4c039410d8dda009401483c11e061724784407380e617642e68f848203166471040258052191c17c81010436359c02780bf0eda006c24583db07c641442cc811d0d5606bc012825b03160dc41fe4101898a02e43cf81010219086e01483c11c060be432380291e063bfc16b8ee91e0a0aa43348035010e1e7c045821b0d0e230201ac0291dfe3c143348647009e34fc0ab8bcb001e161c41e8263022e14ac0df80348783191c1ccc04f06ab127405842f98b36013a14bce590b82396a102cc5b007a0812120c32d07f9084e18d86ed1bdd08163ff8bb6809f00a4027831b1aa105660f38158809f013c082c1051ab105462e48ce4820b17246af40f3898640cc0a8847d0a2210541e087bf02f101ce2e885d8809f3084014805b1aa1009e17c8026805300a402781051871013e03984e7009e166401483e908122d5c00780f9204603cc02641ab8afe232429283aa809f3084014c0b10052003c03980bf03060fa402780e78b320912065c5c51ad9028605184b5108d00be00780bf07b60c4c24581b310020af404f8207031600bc14780a0809f003c03980bf030625d2014c00f005201cc05f86ad03061ffc0d582050b361db407380cb0b3209043928399009e0a2c0c386830239013e14081af009e062a065c00f005201cc05f86ad030606ac10280e70b36032c1d580a311ca2324465841b09b1081603980bf001e34dc6a48cbb1a9608143768d1c840b1ab46ae845b080d032e007807307d2032c2c284b10856111c1e140cb8212032a0d5c0bf001e0f6c189869920a212c415888af040a04742fd80cb842606aa039c2ad00e611a4058800f052e35346cc8c270abe032c0148d771ac634f42b483551a46166c08045699982086420386af0b050a5e1ba80b1052e003c2af8599208d159e41c83a9106d032e37680ca852f02c400780730ace1bb407f80af085a0a5c24f84bd0afe14240e184510d4e1a8418086bf1aba075468e4567816209443f64481916e12022afc03d0b7d14d601e86c286f300f44ad407380e60ab62af80b080e71bb41bc807305591276065849c86f301cc65d40cb801e032a039c07301620de42cc800f07d203fc0c1824486f3173c2cc85c51969032e0d98801015e068c1bc82d501960be4027449d801e06cc15088010f5a068a039c0730939140e0c18c3a893b173c6fe4073887e01cc6a68559054a308437984f080e735342e9807284af02c44588c2080e7095c6128bb11cbe3a1c74288b1055234dc0ab81210a0601ca12bc4f11a92095c24dc5cf18d111b6262879f01cd0ab61f4859910dd03ae2ca849a81cf039c05f84c500320ab407588470a12166c236849c85b302fc43e84e5065a0a2c16c8379103d085610a853c893703fc2618535093515962e78f468ab7174c2e585cf1ea115662e985cf1d0d13c62e285cf1da910fe2e585cf1db10eee2be857509620eea1ebc2b1057a13c408e835b0cfd0a4e0b0811d051e0c5416d42918db610fa114c11d045206e211ac23501e5085605f887d09ca0cb42a9829305220b8401e838b06f2085211ac0bf046a1392120c4e7017e0eac0e1824107ae16643a6440982de166420445518dce0b622a5c5d30b9e3b9a255c01b0e1d08862cc8220893712ac36544098d76146c19784530d4d0e7618d839c872b03fc1ca4297800a10220d0c29703410aee24d82ba84830c9412045438b2222ca29cc5e90c6114be1c9854a883715cc20d40f98b3203e2278d0510d210e6605f84f0856f0e4c1cc40ed81fe0ada066c469019902de05b80ec812b02fc04a452981fe234a285c0ff11e1022607f8ffe80930224024441b8a7211441d54149817a142c20d4137807602f42b981490a1604da235cc5708d631521a5c1570695021e05e80868a3b00e47df4513866234da286cf671f9a32a227bc5cb0b8a2ffa279c0411f71064617d86f707be0642217cc911f9a3d620c8c42f078a130c0e185090a7e1a840c886a689c72fe42e08bf6814f029c01744dd973e3eec61e446b808614da226cc2516ae011c3ff40878662011c28d80870f3d0a6e363846b060d0396251854c810f021c072800682df146c27b86a520ee0cbc35382eb05361adc229410d80320ab4262851308fa113408687ef071205ba080c2ad098a144c08088ac81e7154c38b80f289af130c819869b08fa161422387be89771b1c36e85b288b7127c1d34409801e10221a5c4ad05560d2a211c4ad05561b82204c8d3001e0e9c25e83d887fb154416d413382ae04ca1c3c45b08890dbe20f836e86eb17143a443078d8e15e413ec6a30a7217ca12ec0a9120903f611281dc80af015c02d8c20819b03342c9859101fe0a6202bc0571aa5014e28e80fd01a2014c03c408d81fe0ba202dc0ff0d2d015e610805700b6022430c80ff1f762ecc05a8b9a80b7016c04680b51a39023602b80491a99016e610805704aa02c2029c3310e42014c046805b0271035607e85a500b6014a02bc0571a6d023e25282a50c8a0c1c326901b2042035202cc2a508ed004602c8011011d038e15383b6818312941a54089817614740688045065e02243d040498092147406880bb0182038a0c7c3870e9d01e607e872100f2014a071c0bb065e038c2b386a881c7) (ReplayFast.packedGroup 6 0x19a447d8fb70a7503ce2ac8e7881d7199479b40b38a963b8a056c31b0b2e0912045c01901fe022c05684dd01fe006400a80eb01663edc64640eb803200547db8c8481670a9400c851f022e03fc00a84410622127c1e5831b1a9616647db84130166169c33487c5122e243c30d83eb0b52175c79940b39e6e17143a140ad86363b8c2e28ee50b32397a045c0ff0032005418884bd0a3e110421e8681012200e46124027804e013c6c185d31b61020e2e98f02804f006400a907d0b9a020c0138019086a011400a81ed07ee0b7c3f284030a22116405984b107b9020e04580830d7239e2041c0b10032020c199408b8032011421a851707f5017e00c801500bd020e01c80ae80df0b540b3813e80bf017c1d3406d80da006202fc4bd0962006423983c4809f0ecc00c40278bde172c039400781fe006400a804f1f6e0e9c0138b57100206cc0858006809f03fc014c0191f9a308200cc04f00be006405f831b00521ba45ca402980be006418d8b9500320c6c027802900be02fc1d28c390ba2360a02fc0b1003200a402780bf074a172461c404f8dda006402f831b1996017c027801901e602b42e4890a809f017c00c831b009e33f403785c919fd01be02f8019063633f404185cd19e5013e02f80190636013c037808b00320c6c02d8c1680df172402f806f009e03ac6788d190e66173467d8535183503ae02f801900b6301a045cd170b861664689405f8032017c02581410116006402f80830636013c0ad80eb021a07e407b8e570b86396a07bc05f0032022c075808301e603dc2e48e5c81ef017c04580eb010603dc2e48de681ef017c04580eb010603dc2e48e5081ef017c045815b05521724041801900960c6c02780f70e32047c0f881f9060214cc124837f052e146405e813e82b7006402f80f30731022e00c805f01e6012c04581418172206a079c0ff01e5022e02f804f00320c6c041810f00de04340fc81f701160c6c2e485c31965043602580db02260dcc2318336811701bc02f80831b36020c6ee8083009e022c70682a70a6a3102045c083009e0aa404580f7810635d2045c5351871020e24b801880df013c255835480bf006418d802900be01bc376808280df006418d806f00be00a4087815302821bb40b586ed021e130c086864700320c6c0458469076205e4184819304323f7c462882d053a0a7c0ad8663095e1e6c84a80f704f2201a0c9c5cd1c1105e644c8b9f074a30f20a0c6ed0052043c0a98019063601bc02f82d7028205ae3bc8e0e8283022c0a0816b0b9a38a20b5c6f51a3d05066ff8e1b1c323874153821f061a22ea041c0eb1bce17246f1406f8956013c03780b906a901be255801b00be0064027813b0dda12745ac405f8052006407580830956017c07f816a80bf030c07580830986043400c831b005212ac045815302ae03fc81986ad08fa141c2888001073a18143df817908b2119c037805f0a7501be416884100de1fd2086c63502d20dec3334083805204340a08d991ae6361c0418ddc828303fc00c8029021a03ac0a0816b83560e945d28bad174e020c5d4414182ae064c00c831b0052043406180eb05ae022c0a9814102d6003c09d8c930ba231fa0b5cbeb178e1d845ed82ab061e22ea0a0c0c305ae03ac0a982a902d612040a0416b803200fc1d285db106a05ac45b843107f5064e00c8029021a030c07582d7096212f41b181af0002003c1de83bf03260fdc2a281aa8327055c0c985450ace0aac1548bc6835f00a400c80c301d60d8c08682d70276064c0d5cc45189231440418c468327055c0a0c1530a7631b441a40eb8caa0062056c4c305c500a617c80190636013c23480ff0b320a6200cc0290032330a012cee30ba23c2200cc04f0b2a0ab400c8029028202b400c802901d6009405f832b061636d2012c029009e009400c80eb055a030c0d740eb838602b600c804f005202b40c981aa815b00a40568019004a063402780c3035603ac11a81af9ebe11ec29a8cac835700a400c8db5009e03fc2cd84d6832703ac0a0c6ed1c4502b600c804f0052086c07585991e7200c62e38f808033013c32380190282139c2cc81af0b36091419580a1096212f40d581930bea0efc1dc8109204600f40568030835f00a40a08025031a191c273804f0b3208d41074141805205043768d26828306bc012804f005208541108f610b860502110c04f055614d40148599195e170c6534215835e070e073804e835f00a43768d27005203fc0d780b1059230aa0d7c029009e006407f8599004a1b7c007842d0a52127c25e83d90afe14240e184510d421a9c35f8301082e075410c8f18828316647ad40198032013c2cc839e80330094323818d009e00a400c81af028200be0178d7a835f11b4027414185b2085200cc1af043600a4234814104420064128c55f185508865d082c9187d086e35c804e835f00a40d78f5d0b9a3c64648825117d106be012804f0d72013c01481af06f22d920d7c0ff0052003c0c18ca90b821d22017c5cd1b6100960148025005e009401484ab1b6900be78380ff0d5a003c5e54025805200946b3804f016200bc07c403589160a42012c025006a06bc0148d66835f06bc323804f044200a43768e250ba2384a0d7c647021b013c0618354806b191c02780290b361664376810d05ae3ba47808e030552))))) (q (q (q (ReplayFast.packedGroup 6 0x4061d5858f014503ee2e48c68813735645c285cd0b9639e407d8e5f00ae026a07dc00d0276309207cc00d08c903de6ef8e31016a38b2075c5c9178903360098028819303fc3fe404d9a9e01346a840ad807a316a026c04d1a91024e34b8c52809b01346a640838126112a026c0571abe02b404180c90b2e170c2e880cd06563aec7628e3901fe0f442808021206e0c8418a8c61009a058c146811d05660a02066c5971cfd03262e180830192167407f802101261d22064c5d11cf639f474181b707a21c241a6849f094637a474287e9058e0bdc0c040838192020c2e185971aad032604180b301920ebc30b848d18421f94413840b03fe0db2065c3f5085103262e88d4a8167170c6ab40ad9a92015c08240a786062f1204dc09b11e63b6204dc5d10b923a02049c7e50816209c39181ff091a0db2048c2690921022e0ab84228107015c6af40779f763082037c13b18c501466728edf05fa37f2026c5971be900be020824b00dd008e0f7812a803303fc01180191a7e003c0cc8c2a805b006461080ff0059008e2e98022805b003c0cc8d368047008c07f800f03321132011c019183e003c07f81831a75006601180191b19008e07f8023001e060c00c8c2a804700640078023005618ac07f810f000e020c2cc80e702f600b42e385f7194e0aec7db8f810dea222a015c75f0b8e00aa016c0191af500ae73c859b1e6d008e07f8019001e008c73285991e02171c771818318e1008e00c8077005e0144007801900ba00b41278405045200ac08780830e7a166c0d980e7009a068c103829d0e160a1c1ad834f04e21a9c498875709f2008a041c0191aa100b60158019021e37bc24e802d0e7900be00c802f00ef003c1284051800e006407f800f1d5616647bc85c71e5e060c6514019803203fc2e28fcd0e9100b6375800f09920f640038801036600b436d859b0462068c165804d057219f40a5870b0bca0d6c1e984991276149c0288548803300642cc85c5001e411c2af8c3080330064039c5cf1abd013e0f181828033013c00c80730d8e3534375805d00ee13342a185c51aad01de07f800f0b8a174c6f481830e9101ce00c804f0dd6003c03985910b96171476740738b8a01cc26682590412066c17885970b963b3a039c07300ba172c6fb406d864e08c4167404f801e013c2e285d30b2203fc03b404f809e006403680830d0a171404585971a9a003c2e985ef01fe13fc6a5818318ca122437f87910f32314c50d8c5f18ce3ebc3e386610cd203ec15387a90b4e194c7ec81a909420322045c0ff001e39ac7488cdf1da61bd403bc0771cfd020e00785c50ba6352c07f805f00ef060c630406d81fe003c03640738b963a4a036c5cb0ba63a040c18c6280bf08c420281b9063a13b2027c0191a9a174c02e80ff001e140c6f440199aa6001e3768006802b3f345ae400780320054387800680533edc5ae4007800e022c058804f031a006400380bf0052017c03b80e6809f001c04580290b2a001c049809100da013c0418bca809f00641c2804f00e501b600c806d0123024c00c8015000e02fc0148fb701222d7a049c019002a001c05f80291f6e03e403b8c2b0b32032a02fc0070032005405f8fb70eda166c06b83a700be1664258850908a6042435383250aa20a04145811d037a029a048c76d091641441ab811c8117006400a80432045020e05f8077003101b62a583850ab500a600380bf005100e678085cb1e21009e21f8822804b1a342e18882800f001c00c8043002a16fa003c025004e00640038311088212f401c804f0489001e003804f010601b42e98083800e3c740038025004e172478f406d8b9a3d7201cc1e90b1a1782003c025000e006417d80b0800f001c6c385cd00321a5465b4007800e00940278019076200e42e680ff0a1900e62c885950b8a026a003c083004a013c00382d700da0a9c00c8015004e00e40a980911e6a3cec69f86c101150246013855a81070094003808318f62f5c00c801507760f7c11f8fcc8107001c68f8019002a41f400c8015004a001c048808300720aa402782d7055e054c47f85d31e061b047844083819a17340414091800e3582045c30d11fd00e63fc84790791009e00c801501fe0e9c0c880b0804b009c012803901fe006418d83b10ba610ba01ccd77004b009c0458039004a0c6c2e985d11c49009600c801520fa00e40458027063600942e985d11f0d0096012808b0032024c01340258072022c01380070636174c0124039811600640138007002a00e483e8091015a0c6c2e985c70202084a056c0190636024c2e985c71d6a16647c040938622127c18d8441015a0c242e98d3e8123006400a809320fa0242049c31b0ba6380a048c0ff003200540488fb718f5024618d8311093e147c1e584410122174c77f40918636174c7828d3f0a2a0c243a887968073009c07f8019002a0c4425e851f0882001c16b859b087a017c3408093012200e45ae40938032147c3de81310125022e00c801520fa022a056c2a503aa1b547ef40938f7a146c05e801900820c4425e851f088200542cd81490c7a190c02f8681020e1a9c0e3809305fe08ac0ce408b804e0c6c00382d7011602b43b28e12815b001c013831b00320b5c04580ad0166147c08b801501d63d5c2e78f3881d703ac2b28f3081d70a940a980ff01d6) (ReplayFast.packedGroup 6 0x1a402a8697184101a603580691aa202342e98063016200340dd889f0b22043a084c5d31bd101a607f83e9016201a422481410b22171c630406b811a026c031806b07ca02c44ba810918b501ae6aa808d013602c4006806300d63aac62e85d3009e39ea035c08d07a234dc6a8841f09fe29743bf87810f121e541f683ad00d5025e031814b012e171473f804f18c1025e0318c5b009e025a04dc09b0161050607f844918a904d68368758824f052c0a940d589e2035475b41238faa1304743410981fe042208fd00f1ab902b60568c870b86323a056c5d10b8e32d204dc0ad184101de01f844307f20fec21b854480db01b465985c7191101b62e0871480bf003444f8231120e017c03681b500ee026c0ee411985de00ca083c1191af903ae7b185c71e3503763b585c70ba23962066c5c70ba23e6a064cf530b8e3e6205cc8c70a7e1d3a056c0ff089102060f18080811b353c07f808d015a00b42e98bb6815b02b418d8110813707f4165408d81fe023473b810d015e0d22046cd4f0036023404cc31b022d0236016818316b901f60438d3680ef001c46886cd119e133c1c3405381fe01dc066401381fe01f40094023800e04c2009c013019a3eec2e98c548027032474580130012164406485d5000e3a6c75a80531d5a031c2c0868f1cf20a740d3875f07a21df432487b31bde198430c810704e9004e0468013018e008c04bc14b1cf1023600480130046001c02940238c56002400380450052008c28b82e906520fec3e080b90119008e01481c90045023621c83e10afa063a029c0531d35004e009808d0012001c74d8063018e00aa046c08d0011004e00980c7048a00a604c87fc804707b407540138012001c02981308013037400480230026026c093809701fe00a41eb409b80120ecc00c8013013504460578bbe808313dc271400981ba00241178043205e0722004c0dd00120104091811f047a160434780d90b221a6415e8111034e165c35f81351e463d0c79e8e151e820f4425683f2826b010407f87fd0ba63aaa091c04101fe1ff42ab8eaa823f010408f4029844e00a2088c6090e9609aa018c5d30061010602080ff1cee1ff4028c5d31d35010606e800900c608f42c080d9053a01543fe80411cf23a14251810f0b2e3a0c35e8bb1082239f2020c0550221002607f8d5300121ff473a85d31d1500be2e28e9080131ff40f987fd01ba014411e868f034e056c2c880091cfa00bc2d986c70c220dac307402f8b22037402880091cfa39e42c0829d1d0a128c0178d370c021e443e385970b4e3a0a017c05101ba164400484f3176100262c0868f047a004c01781730fce16cc363826b0c421adc3e986a3063e00240a8402f8b020a740b2802f1a6e0c2413a87510f8e165c2e98eb51d5a3acc25185a6805f089c009823d059a1604020819d005e05040918134828308f4009814082cb160414e8013047a0b3434781cd0c42182c2cb84190ba63ad41db8eb282b71ff40888153821e39e20a8c5d318b5052e2e9903e829325342a38d80828305943774131815e3a8a096c0af1d79043600c8b8481bb03fc0864099802608f42c0817f0876026409683a301b9047e0288e9c821b043408f812b80861bea08fc1c90219045e0578d5882231ff4421410d8ffa03ee2ac8d5081d707447a481d10b863d42074c91f08dd035e0e983aa815f172c6a885ef0f0601e402580af170902f60038d4e815b0e94610409b843a2d7203ccd4f00c735642e5805100a602fc04d80630a6e1a4c056406380a2014c136809b076201e402680bd00c63adc2c880d58b863aba031c06300a2014c04d8617075e0cac27c83010b9233946fe8e731c82109c10f8754817b026c02985c918d20f1c5e24079817e01a2031c09b00a2014c05f80d71709014e6ac85cb00a2014c04d805502e23542029c5cb00aa353404d805100c601a42e48c691d6e33947398bc50606109c6fe80530ae23902034c0b1001a060c0cb406380aa026c06b864e80a7011c05e8519022101466ac80ff00a2014c04d80630a6e00f42e58c5a80c70144013405d8b260132028c05300ba014404d869307d209b41d887370b2203e4026405180d2026c34983b100c6172439b805101d1018e04d869300961004075405d80a6017404d869302a1017604d80530d2603ac7dd80fa80a7026c029805d0b963aaa02ec04b00ba015c7338711177101762e48ec280a7014c04d806301aa012c02b805d1cc21c445d9405d80f2043402e8cd3090a12243828e3c821b1704086844f0769045618180b0821b015c0258b5d0e22314a031c83f00c6009a07bc0ed176d018e029809b0762018c05a85c90e6e03a607b8e7280c7026c02980e90b921cdc63481ff0e46018c287810c81d303a404d40f790be31a2074c1851a39018e39181ff0816209c371806280a7354c02980d58b963542029c09b00a6045c418405381d2026c02e80b501aa0a5471680530b9239ca06ac0e900ba030c04d83b109aa035403c80f7022a38fa06ac0c30136010c06a81150b923b7a08bc1cf0b823a44227846a81d3026c07480d717350356061826d05ae19b404d84a50c8a406c3308275060214cc10b8233032a12a473885231ce501e606a80788137015404d406f801a01ba087c5c51cfd03e607c80b0821300340cc4107861234da082c7a31a6d)) (q (ReplayFast.packedGroup 6 0x1a61818d1c80bf012c047402180e6354200dc3b1002e008407d83e900360132028cec30ba239ea010c02300a2354c06a806906560154010830100be024c03a85ff1abd014600b807107620142038c017004601c403d841f0b9e3a6476e84890a9a0cac48c849f1bfa0d745e2863502f901ee1d8807d0c5101c60388123002e0ec403d807d87d20142038c017076201ec1f4804d00461644043807d00e2023673985c31cd501f676f85c31da501c625180ff00fa02343a084fb0832108427c882f0f221c4c04980750e3601c4394409398c2170c634408d894640847fc87b9024a20ba043cec30b863aea03dc0d5004618a404380170762008c03d80e500a1021e75a85cf1dbd01ee03d8eb280fb3b742e18ed080f73afc0f58edc80f310dc2104023800e353c00b80790046016602b8d488047354403c806300f6008c03e841f0b8a01646ab800709de133c222845708ba1d140ff809c80b3018c02a86c7000e005c72f812709de0b9c35a84f5093e131c2d98de9042e016203ec0630d8e001c00b807d010e39e203ec0630d8e1714046807d04823a4203ec06300fa107c02a86c7000e005c27782e701261ad427a849f098e16cc29682170efe11dc381829d10ba02146f5408d883e018c3638007024e39d427785910c2a05bc35a84f51cfa37a469b85b307a2055c0ba40879d160134196859107f901ee046801700f201ec0438d37012a354420f85c51da604cc6fa8c6101da2ef204acd4918421c346ae408d811a008c6a58d51012a01e42e2802f0aa600f4630409580f201f400380170b22013420f8093012a3a5c5d98c570696060c0058dea812b224c61040939cc2224c629408d817e353203cc0790166357a040c03f10fd01ee0118d4a80f3165c2ea80231a9601e400b80231a96175403d80810e9200f40ff84eb011a173c07b8dee811b37f40768bc4810339cc2e78e6480f7005c2c8800700e6013203cc0830e9101d606a83b50b8601be0538dfc80d33a642e18e9080bf01d471c40518b220132013c0171a91008e0038079017a005c011802700a201540a585170c4e01a431e88c680a3073c00b81230047001c028802701fe1644003805f05ce1b1c277849f098e12cc20c84f50c12085c2e9804d0046015c23b82a51bdd017e0138591039e001c6a482190ba601342e88eb70caa390409089271fbe37f414e84c705a619bc3678177072a00040654027800e009c028ce63009f1744754805700a1009e013804f00be015c0a5405f9cd6171473280550125013e3ea8027800e009c2c8804f0432015c2e9804d1d5a3ad41e882a70dea04141cd404f8ba6399428b872318a5009e2c885d3039e001c02685d101f639cc76f8ecd04320a9c37a83d11c82141439a40238126399200dc5910245005e65d80171aa602f400d8017009e008c6a980630686009c02f8de9011a025202fc3430ba6017c6f7402780c605bc0a0865501f5008e00d804f004e008a02fc05f0161009e01380b11aa2017e05f807a804f095c20f8d3702ae02c400683e3053a18b46ae4023802e354a00dc01b002e009c011812c804f006c00b804f05e6009c73d80071ced009e027801700be03642e88ec28037013c00b801b00be018c1d89031004d006e00d804e80bf02fc07c401b817603e200bc04f0036005a013c2c507ce0a1417980d9034a123c19c865f067e0e241c5823b09d2238c26881c50ac216ec306401b81fe03e200bccbb1aba11a404d8027009e006c02f84a30762005c06184d500de023409385d50b2e12dc1a6854d07a21ce2037cd3702ae11a41f7852706de215475b812f0ba203ca00bc0170d320234037405f80be41dc14e832f0f621a9405d90510282020406088431cf1020634c814100df04246f7401b88d2026c013804f0146006c02fc14101f5006e23480a30136009c027801b002f03ec00b823100de099401e8c3a8037026c69b80a30a4e0fbc01380c3094e055c23887910f261c04389872701a6033c2fe811b053a0a8c180834106ca017c00d85870fae215410b885d083202040e08573092a214a051c027009e1a6407f9051014641dc15880b10452051c61040a3809e009c07f90510d32026c69b81690162003418982b104520e4c18c86f109c214e41ad835909321fec32085210afa134c41084a71a3901be6f68dfd03d637ba02fce331cee02e4754402780c604c4088804f015e03fc0378eb1004e174c02f8e8080df03fc0374095812a023405141398ba6171c71040a3868602fc0038231014616bc423856b0fba157441440a3800e028c2b18100812b025409c819e828f00ec352814706b61e1c1c186fc80bf006c23284e5065a023414182e50c7e017a09fc61d050504e6118804b0fbe0f54158827b023902e618780b88183107c1b780c109f2055409c813f06b200ec1148b5c828308c4319410f821e17442e38e26821f38742e18e168173129c401407b889201ea04bc0ff0a6d005e00b82c3120d023607f8537000203fc8288231065a227c0ae83668103006c32c405f80be03fc0d0405f865a021417280ff057a192c1ad8282809f32ec02f804f01f602c40278141001a017c07f813b0ba231a2027c0b1001a017c04680630102013c24d8c5a80d7171463040698d8e02e423f405f80d635444ba8069011a018c03580b1001a017c04b406b811a) (ReplayFast.packedGroup 6 0xc6bb808f0062020c07f8114806316646c0805b04a500ae2cc801d0062023c01f8033020e02d4015840c806703fc00e808f0d2e00da018c003029d00762cc8054800f309c001c5990066000c219859b029200cc0018049000e17bc18d8595003a03fc01d80f5016212446be80311b0e1da46bf403191aa39246408cf5007e02240f28030807700742ca8003063600ec2e38da11ba2373c4228dc28077001c083401d80661654001831b031a1b1c2f584b901fe15043b6806100760a0415a805f003a04ec5ab40659c96171c72a40038b3600cc02a8065065a01ac0338071000615543258640800700cc02a832d00ca01ac03380030cd6060407f808505060ad40c38189023a077412f893b16ad01c6032832d01fe0a0c145818901f9019e1be838104021392032c28f03ea1fda001c001000614da030c32505820a1202fc11d090606f40c5820300e100ee145830704ee1a22019c5990076002c0194053865603fc0fb803d03f619ac02f890503be0a2c05485e4801707dc01e816d01fe0cac28581df00be14bc005403b807616646c485c31b0100ee2cc80378ba2171c6e9402b811202c2005c28b0239001e00580070b3630d2005c02b000e02fc315800b006e1db43498553065a137c43e828b0b32021c1be811d03e206f40ee810b044a121c05b853c806f001c2cc80339872170c618402b800e3094003808c80172d5c003c0070656166c003800b0162095401980530a32039a005c32f0f7a146c3cf88c911960bd2003c0bf031a002c01f800700be0ebc0fb80db11c20a2c1908223044a14bc1244007817e002c003802b01620c0c2ca80371af200ac2cd80668017166c05f80b10016017c1e381f7007a0a3c2a98905012a028404980ab00ca12cc25f8158801716640588061031a091405b80bf0eda165401d8095014e02bc00540618b3200ac2cd800700c2165445f80679b0e3614690838d1afd018605f80b106d2121c04d8244807702fc15f8325050900ae0158655005602fc00385990d2e073c2cd80b11f760c0c2ca8037039e01ec2e885c7019a218406e80751ee6022c7c94037807e0da401b8fc105b60b04147820704ba047201bc3690b2a00fc05f86970b3600ec01b82070a9e0ce201dc3690b2a02fc09d86970b36007c01b820706720a3c0c5403785820ddc2b7402b8b3202c401580bf0b3609547dd8137079e146c12340338b36095405f8fbb026e0f3c01d800706d2121c01982070b2a019c16d828f023a061c0548061013200da033c317025204740549064806702fc160809080571664058809d048e165405f876d012a06342e980a3001600ac1458277023a019c05381870152079c207848708be00da015c1cf0055002e05f8fc105b60b84159800b023a019c0c380a903ce103c22f8032815f0acc13b8482814f002c05f876d000e0a04077828b023a019c0c380a90231019e103811d0152019a051c725048d027605880bf06d202dc243809b0b32091a04dc369017e001c3b687ab090604742ca81870152026c21580368137081c241811d030e02a409e80011209026621582ee812b202406b409380a6001c2d780a080a70eac465805281230c8c142408f984a02362cc85c71861020e6be80b51a4101f61c98351039501ee2cc810e80eb16647ce4073850e06243ad405f83ee00f40fd85950316090c0ef828105da120c37240319c220c6c70c402b800e166402f88970b2a00ac0a286d909060da4159807300620e3409c40739c260e3479c40718b6612ec133406b84fa1aa2034cf230b8e3da202fc239117d0176152838e802302440084055a08e083a029c007020101461a28016805f0a8400b402780c63a8a011c053002d004e00980168013002400b401b9976005c6a4801b1a9e045c01180ff170a0b246104023863600bc00d8d4f0046015c6a8802300ae25d4013810c805b1b1c32d829a804f098404b40238046006c2e78ea90ab231a407f803d0ffe2f12011c02301f6006c04c82728047006c0118e9b01fe0812011c01b1842020c04c8ea90b863a82010c02d176d006e0118d53002e352400d802100e6009c02a841f0b8a014425184cb201e1e0427c84ff0f9634dc2cb820b1d2101462cb805080ab01541f4802e80ab107c08f84f909fe34dc19887210d66085c21280518b8a3b4a017c597024d009e01389750041009e031801b004201cc20f8075004e1d9c07f86c7205a00bc196813e805f165c017402780c601d420f900d093e40b403d803d0b2e01aa010c06f003600842cb81228043006c1d8801700ba354402f8c2100aa01a45c2401b8046354c013801b12ea01c200dc0710036008403e85d500a2023a03ec07d0b8a0232028c07100420142047c0710036008403e808d1d2e224c633408d9da60394768407d80c61b1c03a805506de01f42c8802f010f0cb42a0407d80c61b1c2ce8d4d08aa224c61d402180e2107c0108071083e006c0318075201a127c816807b007a0dd203dc29d083e0384810878b14ba0ea41f6407589f213fc289857880e3006c037c0571aa1014600d84a309961e043ca86011a6e180c6a640219ab6038c6ae401b8046008402880171a92008407d801b004201c403a80ff016a01ba03ac5d101fe02d4144407198d2174461240218046354c01080171842020c0468c210042006c02f8b8501fe))) (q (q (ReplayFast.packedGroup 5 0x6c0218237205e35442e280151d21008600d82d103fe3082007c0230006009c02b81270b22008c013800300ae00d4007826d0052174c010804e801f00d401180270006015c00d803b1cf23a6c5db8e8b0b9a3ac40078c5a807700d401180030036174c2e58bb11d0239d473b800f184900d60118035031a0ec4001804d0ba600ea01ac023004e00a42e9800300dd00a60018057002a39e2013c0270076008a013c023000617446af4023804e01540118029006a03fc22480ac806b00a401184610ba209ba014c0b100aa009c0148017007e166c18d8023001a06cc2ca88010db6068c19a80ff0e7a0a7409d803502be00bc085811d01e2027c23a833b00be1c2c1af83510d4e13e4022806500c230a2032c0eb1afa3f0c0324061986a30bc4228c3680bf0a1c1a7835b0d4e13e40228271184d01163ab8ff9008a03a403440458eae3fe43a887c7185a0ffc2378489019100fe013802300aa0f3439e803f00d900a60118055004e00a41e680450e79015602a8023804e166401140279ac2009c2e98d66804f35841cb801d816203fc24885990035005613683e90006007400a805f00322ec200ac0030b9617140308003003609b41f48067004e03fc00c801480cf000c00d80df05a207fc62c406180363a8406f8ece803b171400e80031aad007601d800300c6006c16881ff0039013e001804e80bf000c73b405d9e16170c787405b8006308a024c72d1add00ee0018d4a801f003c1a3851d06c100ce07f801b18423eec0584007800e000c00d400781fe001c00ec0031841001e7dd8b850007166c001818d003a001c019831b007607dc121804901b500ee00e800700660c145ab40338006001c00c80b0800f0074001818d000e07dc01d8d8b00b636740898037006603fc6cf80b51a4a0c0c5c5405b800e00ec2cc85c51b4100ee00e803d03ee166402d80ff00ba13ac01d81151a5900ee00e81f700b6036c10b811306020174001818d1fbe0a7401e84eb01fe090c2e180b1060600ec69a833d0b710176001801d00b607dc089818d006e00cc2ca80ff1b2e36441e88d8f069a348c1818b88806f16540fb8113003e00da02dc01d007a07dc2cc800300b6364c2758d2d01da2e4a02dc01d00ba016c076801d007a07dc27585c51a4d016e00e807f00b5017600185c51b19001e614805f00c203fc00e800700ba2d5c1088c1c80c31d2402f8c2d003a03fc0b8894280bf0dd4615405b8b8a09fa024c3b304921e7415b403b9f7609243ce83a0806f0e44470807c806703fc025865502e20cda00fc0ff027619ac0fb88e106a6062c00f9026806316ac068402b8a2201e200ec02b003a) (ReplayFast.packedGroup 4 0x14012800d8e7a1b22002c5990065000e00b82950256004a000c00f00060004025873d0161000e0008003000a00340018048801b0054000800f001a012c24b859b00521cbc0188097063619ac025814d000600844028499049a0b5c2db84d51042246c72181431bc100360008003001e00c40258097002a008407f85950b3605c40068753178d0036001824d093200c416e903d0096025c18d802305ae16dc26a805b1236214468f816300ee031400681031019008e18e86c70032075c11281bf03160bac2fc402181fe08440584019809616c200ac0590001000e0018056800b003c0008599089e314a000c001002a000c6b385990b8a000c6b640018002003c00a8019000a008420e81f716ad008600a800f003200140104001801e005400c80050002008c0d88599113e0102011c00f002a16540008019000a0584006802303ba207c0fa8041066a0472011c00f046200862cc8040801b0c74052400582c206cc006889f0e7a001401e8047005e014440081a3045a07640ed811d0e160d6c17286a707e2083200cc00f035a003c00a800300320b440fc84fd179617145e84019800616640104015802a003c00d80230086025c00c86d2802b003c00a800f004e3522014c02d03c1009e06380168047018c46d40218cf200e200ac021039e)) (q (ReplayFast.packedGroup 3 0x1c00e800f0012009406180110016017432a804b0c7607dc00d400b8002001c00e80250636004c0048017001e012c01981f7006e036c07682251a3e06fc249818b001619840398014803338342e18e068013006400480070ced006600380090002006463a40159dda170c77540139dfa170c77a40098026003c0258001001205842cc873d0d9200542bb84370b2a04d2009c00f0096004c01080230c5e009a011c0210b32001c6294021800e003c00080130056005463a8001001e004c0158015000e00662e18d74802f00045e885c317b100560258027083a08c42ca80190c26162c36884da8027001c007804b0002) (q (ReplayFast.packedGroup 2 0x140048530800b000400280030b9e17140038f148007003c0018599001e000c0048001073e08c440080b08013003c02580090016000c2cc81f7083a0032005c009000e000400e801700160174008808100310046003801d0012005c007801100a600ca008c007003a003c00480170022007c01940118002) (ReplayFast.packedGroup 0 0x6000400480050016170c0038f088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30860 : (runProg 6 (evenMask 217) (s30860,get4 s30860 0) p30860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s30860 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4900,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,(R Z5984 u4 4),Z1133,Z1133⟩,⟨(R Z1948 u6 6),(R Z6877 u4 4),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2807,Z7323,Z2807,Z2807⟩⟩,⟨⟨Z333,Z5376,Z333,Z333⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6228 u10 10) u74 74),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6973 u6 6),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3103,(R Z7508 u18 18),Z3103,Z3103⟩⟩,⟨⟨Z600,Z5665,Z600,Z600⟩,⟨Z1466,Z6488,Z1466,Z1466⟩,⟨Z2314,Z7140,Z2314,Z2314⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5766,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6743 u4 4),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R (R Z7233 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3647,Z7810,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z174,Z5172,Z174,Z174⟩,⟨Z1175,(R Z6056 u6 6),Z1175,Z1175⟩,⟨Z1991,(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),Z1991,Z1991⟩,⟨Z2870,Z7372,Z2870,Z2870⟩⟩,⟨⟨(R Z377 u6 6),Z5417,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1363,(R Z6296 u18 18),Z1363,Z1363⟩,⟨Z2201,(R Z7008 u6 6),Z2201,Z2201⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7534 u18 18),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z650,Z5693,Z650,Z650⟩,⟨Z1503,Z6600,Z1503,Z1503⟩,⟨Z2343,(R (R Z7176 u10 10) u74 74),Z2343,Z2343⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5801,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1656 96),(R Z6771 u4 4),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,(R (R Z7260 u10 10) u74 74),Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5260,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1195,Z6148,Z1195,Z1195⟩,⟨Z2022,(R Z6931 u6 6),Z2022,Z2022⟩,⟨Z2991,(R Z7410 u18 18),Z2991,Z2991⟩⟩,⟨⟨(R Z455 u74 74),Z5529,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1399,(R Z6368 u18 18),Z1399,Z1399⟩,⟨Z2228,(R (R Z7042 u10 10) u74 74),Z2228,Z2228⟩,⟨Z3222,(R Z7550 u18 18),Z3222,Z3222⟩⟩,⟨⟨Z671,Z5711,Z671,Z671⟩,⟨(R u32 Z1522 32),Z6676,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R Z7196 u10 10) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3505,Z7670,Z3505,Z3505⟩⟩,⟨⟨Z1031,Z5837,Z1031,Z1031⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6803 u4 4) u18 18),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z7277 u10 10) u74 74),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z3832⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5321,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),(R (R Z6188 u10 10) u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R (R Z6954 u6 6) u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3048 u121 121),(R Z7490 u18 18),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z554,Z5581,Z554,Z554⟩,⟨(R u32 Z1424 32),Z6424,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),(R Z7091 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7569,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z5741,Z747,Z747⟩,⟨(R u96 Z1561 96),(R (R Z6719 u4 4) u6 6),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R (R Z7215 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3575,Z7711,Z3575,Z3575⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5864,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1865 u98 98),(R Z6824 u4 4),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2754,Z7294,Z2754,Z2754⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5001,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R Z6012 u4 4),Z1139,Z1139⟩,⟨Z1959,(R Z6886 u6 6),Z1959,Z1959⟩,⟨(R (R Z2835 u115 115) u117 117),Z7328,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z344,Z5391,Z344,Z344⟩,⟨(R (R Z1333 u10 10) u18 18),Z6244,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u34 Z2144 34),(R Z6978 u6 6),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3108,(R Z7513 u18 18),Z3108,Z3108⟩⟩,⟨⟨(R Z614 u74 74),Z5670,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1483,Z6508,Z1483,Z1483⟩,⟨Z2327,Z7145,Z2327,Z2327⟩,⟨Z3392,Z7611,Z3392,Z3392⟩⟩,⟨⟨(R u114 Z927 114),Z5771,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1644 96),(R (R (R Z6753 u4 4) u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R (R Z7237 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3665,Z7819,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z185,Z5192,Z185,Z185⟩,⟨Z1181,(R Z6088 u6 6),Z1181,Z1181⟩,⟨Z2004,(R (R (R Z6908 u6 6) u10 10) u74 74),Z2004,Z2004⟩,⟨Z2892,Z7393,Z2892,Z2892⟩⟩,⟨⟨Z391,Z5459,Z391,Z391⟩,⟨Z1376,Z6316,Z1376,Z1376⟩,⟨Z2206,(R Z7012 u6 6),Z2206,Z2206⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7538 u18 18),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z654,Z5697,Z654,Z654⟩,⟨Z1508,Z6624,Z1508,Z1508⟩,⟨Z2347,(R (R Z7181 u10 10) u74 74),Z2347,Z2347⟩,⟨Z3446,Z7657,Z3446,Z3446⟩⟩,⟨⟨Z996,Z5816,Z996,Z996⟩,⟨(R u34 (R u2 Z1725 2) 34),(R Z6782 u4 4),(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7264 u10 10) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5267,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,Z6164,Z1199,Z1199⟩,⟨Z2028,(R Z6935 u6 6),Z2028,Z2028⟩,⟨Z3005,Z7425,Z3005,Z3005⟩⟩,⟨⟨Z522,Z5541,Z522,Z522⟩,⟨Z1403,(R Z6376 u18 18),Z1403,Z1403⟩,⟨Z2232,(R (R Z7048 u10 10) u74 74),Z2232,Z2232⟩,⟨Z3249,(R Z7554 u18 18),Z3249,Z3249⟩⟩,⟨⟨Z706,Z5715,Z706,Z706⟩,⟨(R u32 Z1533 32),Z6692,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2399,(R (R (R Z7202 u10 10) u18 18) u74 74),Z2399,Z2399⟩,⟨Z3514,Z7678,Z3514,Z3514⟩⟩,⟨⟨Z1039,Z5848,Z1039,Z1039⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6809 u4 4),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R Z7281 u10 10) u74 74),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3854⟩⟩,⟨⟨⟨Z300,Z5337,Z300,Z300⟩,⟨(R u96 Z1244 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R (R Z6958 u6 6) u18 18),Z2083,Z2083⟩,⟨Z3054,(R Z7495 u18 18),Z3054,Z3054⟩⟩,⟨⟨Z558,Z5586,Z558,Z558⟩,⟨(R u32 Z1432 32),Z6440,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),Z7099,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7580,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z771,Z5745,Z771,Z771⟩,⟨(R u32 Z1578 32),(R (R Z6726 u4 4) u6 6),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),(R (R Z7220 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3614,Z7777,Z3614,Z3614⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z5869,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨Z1871,(R Z6831 u4 4),Z1871,Z1871⟩,⟨(R u114 Z2779 114),(R Z7308 u18 18),(R u114 Z2779 114),(R u114 Z2779 114)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5056,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,(R Z6032 u6 6),Z1143,Z1143⟩,⟨(R Z1972 u98 98),(R Z6892 u6 6),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2840,Z7334,Z2840,Z2840⟩⟩,⟨⟨Z348,Z5400,Z348,Z348⟩,⟨Z1340,Z6264,Z1340,Z1340⟩,⟨Z2168,(R Z6984 u6 6),Z2168,Z2168⟩,⟨Z3115,(R Z7517 u18 18),Z3115,Z3115⟩⟩,⟨⟨Z621,Z5679,Z621,Z621⟩,⟨Z1487,Z6528,Z1487,Z1487⟩,⟨Z2332,Z7155,Z2332,Z2332⟩,⟨Z3397,Z7623,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5776,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),(R (R (R Z6758 u4 4) u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R (R Z7242 u10 10) u74 74),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3699,Z7834,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5231,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1187,Z6112,Z1187,Z1187⟩,⟨Z2014,(R (R (R Z6912 u6 6) u10 10) u74 74),Z2014,Z2014⟩,⟨Z2962,(R Z7400 u18 18),Z2962,Z2962⟩⟩,⟨⟨Z404,Z5496,Z404,Z404⟩,⟨Z1388,Z6328,Z1388,Z1388⟩,⟨Z2217,(R Z7023 u6 6),Z2217,Z2217⟩,⟨Z3184,(R Z7542 u18 18),Z3184,Z3184⟩⟩,⟨⟨Z660,Z5702,Z660,Z660⟩,⟨Z1512,Z6640,Z1512,Z1512⟩,⟨(R u48 Z2362 48),(R (R Z7185 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,Z7661,Z3454,Z3454⟩⟩,⟨⟨Z1017,Z5826,Z1017,Z1017⟩,⟨Z1765,(R (R Z6794 u4 4) u18 18),Z1765,Z1765⟩,⟨(R u114 Z2666 114),(R (R Z7268 u10 10) u74 74),(R u114 Z2666 114),(R u114 Z2666 114)⟩,Z3799⟩⟩,⟨⟨⟨Z277,Z5292,Z277,Z277⟩,⟨(R u32 Z1215 32),(R (R Z6174 u10 10) u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R Z6945 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7443,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5550,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,(R Z6396 u18 18),Z1407,Z1407⟩,⟨Z2237,Z7057,Z2237,Z2237⟩,⟨Z3258,(R Z7558 u18 18),Z3258,Z3258⟩⟩,⟨⟨Z721,Z5726,Z721,Z721⟩,⟨(R u96 Z1547 96),Z6708,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7207 u10 10) u18 18) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,Z7684,Z3555,Z3555⟩⟩,⟨⟨(R u53 Z1046 53),Z5852,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨(R u34 Z1821 34),(R Z6813 u4 4),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R (R Z7285 u10 10) u74 74),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z3858⟩⟩,⟨⟨⟨Z320,Z5360,Z320,Z320⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6210 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6963 u6 6),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R Z7499 u18 18),Z3078,Z3078⟩⟩,⟨⟨Z563,Z5652,Z563,Z563⟩,⟨(R u96 Z1446 96),Z6460,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),Z7106,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩,⟨⟨Z775,Z5749,Z775,Z775⟩,⟨(R u96 Z1599 96),(R (R Z6730 u4 4) u6 6),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R (R Z7224 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3620,Z7789,Z3620,Z3620⟩⟩,⟨⟨Z1122,Z5934,Z1122,Z1122⟩,⟨Z1901,(R Z6853 u4 4),Z1901,Z1901⟩,⟨(R u53 Z2789 53),(R Z7313 u18 18),(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z5135,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z6044 u6 6),Z1160,Z1160⟩,⟨Z1977,(R Z6898 u6 6),Z1977,Z1977⟩,⟨Z2865,Z7339,Z2865,Z2865⟩⟩,⟨⟨Z352,Z5413,Z352,Z352⟩,⟨(R Z1356 u74 74),Z6280,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7004 u6 6),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u53 Z3125 53),(R Z7521 u18 18),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5686,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1499,Z6580,Z1499,Z1499⟩,⟨Z2339,Z7172,Z2339,Z2339⟩,⟨Z3428,Z7635,Z3428,Z3428⟩⟩,⟨⟨Z968,Z5785,Z968,Z968⟩,⟨(R u96 Z1652 96),(R (R (R Z6763 u4 4) u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z7246 u10 10) u74 74),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3706,Z7846,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5249,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z6128,Z1191,Z1191⟩,⟨Z2018,(R (R (R Z6916 u6 6) u10 10) u74 74),Z2018,Z2018⟩,⟨(R u114 Z2986 114),(R Z7406 u18 18),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R u65 Z447 65),Z5508,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z6348,Z1395,Z1395⟩,⟨Z2224,(R (R Z7037 u10 10) u74 74),Z2224,Z2224⟩,⟨Z3206,(R Z7546 u18 18),Z3206,Z3206⟩⟩,⟨⟨Z667,Z5706,Z667,Z667⟩,⟨Z1516,Z6660,Z1516,Z1516⟩,⟨(R u112 Z2377 112),(R (R Z7189 u10 10) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3498,Z7665,Z3498,Z3498⟩⟩,⟨⟨Z1023,Z5831,Z1023,Z1023⟩,⟨Z1796,(R (R Z6799 u4 4) u18 18),Z1796,Z1796⟩,⟨(R u114 Z2670 114),(R (R Z7273 u10 10) u74 74),(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3828⟩⟩,⟨⟨⟨Z289,Z5306,Z289,Z289⟩,⟨(R u32 Z1221 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R (R Z6950 u6 6) u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,Z7482,Z3035,Z3035⟩⟩,⟨⟨Z542,Z5563,Z542,Z542⟩,⟨Z1411,Z6404,Z1411,Z1411⟩,⟨Z2241,(R Z7084 u18 18),Z2241,Z2241⟩,⟨Z3262,(R Z7563 u18 18),Z3262,Z3262⟩⟩,⟨⟨Z738,Z5730,Z738,Z738⟩,⟨(R u96 Z1557 96),(R (R Z6715 u4 4) u6 6),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7211 u10 10) u18 18) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3561,Z7697,Z3561,Z3561⟩⟩,⟨⟨Z1071,Z5859,Z1071,Z1071⟩,⟨Z1851,(R Z6817 u4 4),Z1851,Z1851⟩,⟨(R u53 Z2743 53),(R (R Z7290 u10 10) u74 74),(R u53 Z2743 53),(R u53 Z2743 53)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5369,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1283,(R (R Z6218 u10 10) u74 74),Z1283,Z1283⟩,⟨Z2122,(R Z6968 u6 6),Z2122,Z2122⟩,⟨Z3094,(R Z7504 u18 18),Z3094,Z3094⟩⟩,⟨⟨(R Z588 u10 10),Z5659,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1456 96),Z6472,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z7113,Z2295,Z2295⟩,⟨Z3337,Z7602,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5760,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),(R Z6736 u4 4),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R (R Z7229 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3639,Z7798,Z3639,Z3639⟩⟩,⟨⟨Z1128,(R Z5968 u4 4),Z1128,Z1128⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6859 u4 4),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2796,(R Z7317 u18 18),Z2796,Z2796⟩,Z4825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z5988 u4 4),Z1134,Z1134⟩,⟨Z1953,(R Z6879 u4 4),Z1953,Z1953⟩,⟨Z2823,Z7324,Z2823,Z2823⟩⟩,⟨⟨Z336,Z5380,Z336,Z336⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6232 u10 10) u74 74),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2136,(R Z6974 u6 6),Z2136,Z2136⟩,⟨Z3104,(R Z7509 u18 18),Z3104,Z3104⟩⟩,⟨⟨Z611,Z5666,Z611,Z611⟩,⟨Z1472,Z6492,Z1472,Z1472⟩,⟨Z2315,Z7141,Z2315,Z2315⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩,⟨⟨Z920,Z5767,Z920,Z920⟩,⟨(R u96 Z1608 96),(R Z6747 u4 4),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R (R Z7234 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3649,Z7811,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z175,Z5186,Z175,Z175⟩,⟨Z1177,(R Z6068 u6 6),Z1177,Z1177⟩,⟨Z1993,(R (R (R Z6904 u6 6) u10 10) u74 74),Z1993,Z1993⟩,⟨Z2876,Z7375,Z2876,Z2876⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z5448,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1370,Z6300,Z1370,Z1370⟩,⟨Z2203,(R Z7009 u6 6),Z2203,Z2203⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7535 u18 18),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z651,Z5694,Z651,Z651⟩,⟨Z1504,Z6604,Z1504,Z1504⟩,⟨Z2344,(R (R Z7177 u10 10) u74 74),Z2344,Z2344⟩,⟨Z3439,Z7653,Z3439,Z3439⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5810,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1657 96),(R (R Z6779 u4 4) u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R (R Z7261 u10 10) u74 74),Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,Z6152,Z1196,Z1196⟩,⟨Z2024,(R (R Z6932 u6 6) u18 18),Z2024,Z2024⟩,⟨(R u114 Z2992 114),Z7412,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨Z512,Z5534,Z512,Z512⟩,⟨Z1400,(R Z6370 u18 18),Z1400,Z1400⟩,⟨Z2229,(R (R Z7045 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3232,(R Z7551 u18 18),Z3232,Z3232⟩⟩,⟨⟨(R Z695 u6 6),Z5712,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1523 32),Z6680,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R (R Z7197 u10 10) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3506,Z7671,Z3506,Z3506⟩⟩,⟨⟨Z1036,Z5840,Z1036,Z1036⟩,⟨(R Z1813 u97 97),(R (R Z6804 u4 4) u18 18),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u53 (R u49 Z2686 49) 53),(R (R Z7278 u10 10) u74 74),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z3848⟩⟩,⟨⟨⟨Z297,Z5330,Z297,Z297⟩,⟨(R u96 Z1238 96),(R (R Z6190 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R (R Z6955 u6 6) u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7492 u18 18),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z555,Z5582,Z555,Z555⟩,⟨(R u32 Z1425 32),Z6428,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z7092 u18 18),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7570,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z748,Z5742,Z748,Z748⟩,⟨(R u32 Z1573 32),(R (R Z6722 u4 4) u6 6),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z7216 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3579,Z7713,Z3579,Z3579⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5865,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1866 u98 98),(R Z6825 u4 4),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u114 Z2771 114),Z7303,(R u114 Z2771 114),(R u114 Z2771 114)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z6016 u4 4),Z1140,Z1140⟩,⟨Z1960,(R (R Z6887 u6 6) u18 18),Z1960,Z1960⟩,⟨(R (R Z2836 u115 115) u117 117),Z7330,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z345,Z5393,Z345,Z345⟩,⟨Z1335,Z6248,Z1335,Z1335⟩,⟨(R u34 Z2150 34),(R Z6979 u6 6),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3109,(R Z7514 u18 18),Z3109,Z3109⟩⟩,⟨⟨Z616,Z5671,Z616,Z616⟩,⟨Z1484,Z6512,Z1484,Z1484⟩,⟨Z2328,Z7147,Z2328,Z2328⟩,⟨Z3393,Z7613,Z3393,Z3393⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5772,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),(R (R (R Z6755 u4 4) u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R (R Z7239 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3668,Z7822,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z186,Z5211,Z186,Z186⟩,⟨Z1184,(R Z6092 u6 6),Z1184,Z1184⟩,⟨Z2006,(R (R (R Z6909 u6 6) u10 10) u74 74),Z2006,Z2006⟩,⟨Z2946,Z7394,Z2946,Z2946⟩⟩,⟨⟨Z392,Z5462,Z392,Z392⟩,⟨Z1380,Z6320,Z1380,Z1380⟩,⟨Z2208,(R Z7013 u6 6),Z2208,Z2208⟩,⟨Z3163,(R Z7539 u18 18),Z3163,Z3163⟩⟩,⟨⟨Z656,Z5699,Z656,Z656⟩,⟨Z1509,Z6628,Z1509,Z1509⟩,⟨(R u48 Z2351 48),(R (R Z7182 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3447,Z7658,Z3447,Z3447⟩⟩,⟨⟨(R Z1014 u4 4),Z5823,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u34 (R u2 Z1727 2) 34),(R Z6788 u4 4),(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7265 u10 10) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5284,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,Z6168,Z1200,Z1200⟩,⟨(R u48 Z2038 48),(R Z6937 u6 6),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,Z7427,Z3006,Z3006⟩⟩,⟨⟨Z531,Z5543,Z531,Z531⟩,⟨Z1404,(R Z6380 u18 18),Z1404,Z1404⟩,⟨Z2234,(R (R Z7049 u10 10) u74 74),Z2234,Z2234⟩,⟨Z3250,(R Z7555 u18 18),Z3250,Z3250⟩⟩,⟨⟨Z717,Z5716,Z717,Z717⟩,⟨(R u32 Z1534 32),Z6696,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7203 u10 10) u18 18) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,Z7679,Z3515,Z3515⟩⟩,⟨⟨Z1040,Z5849,Z1040,Z1040⟩,⟨Z1818,(R Z6810 u4 4),Z1818,Z1818⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R Z7282 u10 10) u74 74),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3855⟩⟩,⟨⟨⟨Z308,Z5353,Z308,Z308⟩,⟨(R u96 Z1245 96),(R (R Z6204 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6959 u6 6),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3067,(R Z7496 u18 18),Z3067,Z3067⟩⟩,⟨⟨Z560,Z5597,Z560,Z560⟩,⟨(R u96 Z1440 96),Z6444,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z7100,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3320,Z7583,Z3320,Z3320⟩⟩,⟨⟨Z772,Z5746,Z772,Z772⟩,⟨(R u32 Z1579 32),(R (R Z6727 u4 4) u6 6),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R (R Z7221 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3615,Z7783,Z3615,Z3615⟩⟩,⟨⟨(R Z1119 u6 6),Z5870,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u53 Z1874 53),(R Z6838 u4 4),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2780,(R Z7309 u18 18),Z2780,Z2780⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,(R (R (R Z6034 u6 6) u10 10) u74 74),Z1145,Z1145⟩,⟨(R Z1973 u98 98),(R Z6895 u6 6),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2841,Z7335,Z2841,Z2841⟩⟩,⟨⟨Z349,Z5401,Z349,Z349⟩,⟨Z1342,Z6268,Z1342,Z1342⟩,⟨(R Z2183 u98 98),(R Z6991 u6 6),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u53 Z3119 53),(R Z7518 u18 18),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z622,Z5681,Z622,Z622⟩,⟨Z1491,Z6532,Z1491,Z1491⟩,⟨Z2333,Z7163,Z2333,Z2333⟩,⟨Z3424,Z7624,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5778,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),(R (R (R Z6759 u4 4) u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7243 u10 10) u74 74),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3701,Z7836,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5234,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1188,(R Z6114 u18 18),Z1188,Z1188⟩,⟨Z2015,(R (R (R Z6913 u6 6) u10 10) u74 74),Z2015,Z2015⟩,⟨Z2965,(R Z7402 u18 18),Z2965,Z2965⟩⟩,⟨⟨Z405,Z5497,Z405,Z405⟩,⟨Z1389,Z6336,Z1389,Z1389⟩,⟨Z2218,(R Z7027 u6 6),Z2218,Z2218⟩,⟨Z3189,(R Z7543 u18 18),Z3189,Z3189⟩⟩,⟨⟨Z663,Z5703,Z663,Z663⟩,⟨Z1513,Z6648,Z1513,Z1513⟩,⟨(R u48 Z2364 48),(R (R Z7186 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7662,Z3456,Z3456⟩⟩,⟨⟨Z1018,Z5827,Z1018,Z1018⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6795 u4 4) u18 18),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u114 Z2667 114),(R (R Z7269 u10 10) u74 74),(R u114 Z2667 114),(R u114 Z2667 114)⟩,Z3800⟩⟩,⟨⟨⟨Z282,Z5293,Z282,Z282⟩,⟨(R u32 Z1216 32),(R (R Z6176 u10 10) u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R (R Z6946 u6 6) u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7463,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5560,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,(R Z6398 u18 18),Z1408,Z1408⟩,⟨Z2238,(R Z7068 u18 18),Z2238,Z2238⟩,⟨Z3259,(R Z7559 u18 18),Z3259,Z3259⟩⟩,⟨⟨(R Z723 u74 74),Z5727,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1548 96),Z6712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7208 u10 10) u18 18) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3557,Z7685,Z3557,Z3557⟩⟩,⟨⟨(R u53 Z1057 53),Z5855,(R u53 Z1057 53),(R u53 Z1057 53)⟩,⟨Z1824,(R Z6814 u4 4),Z1824,Z1824⟩,⟨(R u53 (R u49 Z2700 49) 53),(R (R Z7286 u10 10) u74 74),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5362,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6212 u10 10) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z6965 u6 6),Z2110,Z2110⟩,⟨Z3082,(R Z7500 u18 18),Z3082,Z3082⟩⟩,⟨⟨Z564,Z5653,Z564,Z564⟩,⟨(R u96 Z1450 96),Z6462,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),Z7107,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5750,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),(R (R (R Z6731 u4 4) u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R (R Z7225 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3632,Z7790,Z3632,Z3632⟩⟩,⟨⟨Z1124,Z5942,Z1124,Z1124⟩,⟨Z1912,(R Z6854 u4 4),Z1912,Z1912⟩,⟨(R u53 Z2790 53),(R Z7314 u18 18),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5137,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R (R Z6045 u6 6) u18 18),Z1161,Z1161⟩,⟨Z1984,(R Z6900 u6 6),Z1984,Z1984⟩,⟨Z2866,Z7341,Z2866,Z2866⟩⟩,⟨⟨Z353,Z5414,Z353,Z353⟩,⟨(R Z1359 u74 74),Z6284,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7005 u6 6),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3134,(R Z7531 u18 18),Z3134,Z3134⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5687,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1500,Z6584,Z1500,Z1500⟩,⟨Z2340,(R (R Z7173 u10 10) u74 74),Z2340,Z2340⟩,⟨Z3430,Z7636,Z3430,Z3430⟩⟩,⟨⟨Z970,Z5786,Z970,Z970⟩,⟨(R u96 Z1653 96),(R (R Z6765 u4 4) u18 18),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R (R Z7247 u10 10) u74 74),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3724,Z7847,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5252,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,Z6136,Z1192,Z1192⟩,⟨Z2019,(R (R Z6918 u6 6) u18 18),Z2019,Z2019⟩,⟨(R u114 Z2987 114),(R Z7407 u18 18),(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R u65 Z449 65),Z5521,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,(R Z6352 u18 18),Z1396,Z1396⟩,⟨Z2225,(R (R (R Z7039 u10 10) u18 18) u74 74),Z2225,Z2225⟩,⟨Z3207,(R Z7547 u18 18),Z3207,Z3207⟩⟩,⟨⟨Z668,Z5707,Z668,Z668⟩,⟨Z1517,Z6664,Z1517,Z1517⟩,⟨(R u112 Z2378 112),(R (R Z7190 u10 10) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,Z7666,Z3500,Z3500⟩⟩,⟨⟨Z1025,Z5832,Z1025,Z1025⟩,⟨Z1798,(R (R Z6800 u4 4) u18 18),Z1798,Z1798⟩,⟨Z2672,(R (R Z7274 u10 10) u74 74),Z2672,Z2672⟩,Z3829⟩⟩,⟨⟨⟨Z293,Z5309,Z293,Z293⟩,⟨(R u96 Z1229 96),(R (R Z6183 u10 10) u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R (R Z6951 u6 6) u18 18),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,Z7485,Z3044,Z3044⟩⟩,⟨⟨Z548,Z5565,Z548,Z548⟩,⟨Z1412,Z6408,Z1412,Z1412⟩,⟨(R u48 Z2248 48),(R Z7086 u18 18),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R Z7564 u18 18),Z3264,Z3264⟩⟩,⟨⟨Z739,Z5731,Z739,Z739⟩,⟨(R u96 Z1558 96),(R (R Z6716 u4 4) u6 6),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,Z7707,Z3564,Z3564⟩⟩,⟨⟨Z1082,Z5860,Z1082,Z1082⟩,⟨Z1852,(R Z6818 u4 4),Z1852,Z1852⟩,⟨Z2748,(R (R Z7291 u10 10) u74 74),Z2748,Z2748⟩,Z3863⟩⟩,⟨⟨⟨Z329,Z5370,Z329,Z329⟩,⟨Z1286,(R (R Z6220 u10 10) u74 74),Z1286,Z1286⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6969 u6 6),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3099,(R Z7505 u18 18),Z3099,Z3099⟩⟩,⟨⟨(R Z590 u4 4),Z5660,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1457 96),Z6476,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z7117,Z2308,Z2308⟩,⟨Z3339,Z7603,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5762,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),(R Z6737 u4 4),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R (R Z7230 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩,⟨⟨Z1129,(R (R Z5974 u4 4) u18 18),Z1129,Z1129⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6860 u4 4),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2797,(R Z7318 u18 18),Z2797,Z2797⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4926,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R Z5996 u4 4),Z1137,Z1137⟩,⟨Z1954,(R Z6882 u4 4),Z1954,Z1954⟩,⟨Z2833,Z7325,Z2833,Z2833⟩⟩,⟨⟨Z342,Z5381,Z342,Z342⟩,⟨(R (R Z1306 u81 81) u121 121),Z6236,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u34 Z2138 34),(R Z6976 u6 6),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3105,(R Z7510 u18 18),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u74 74),Z5668,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1478,Z6500,Z1478,Z1478⟩,⟨Z2318,Z7142,Z2318,Z2318⟩,⟨Z3386,Z7609,Z3386,Z3386⟩⟩,⟨⟨(R u114 Z922 114),Z5768,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1642 32),(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R (R Z7235 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3651,Z7814,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z177,Z5189,Z177,Z177⟩,⟨Z1178,(R Z6080 u6 6),Z1178,Z1178⟩,⟨Z1995,(R (R (R Z6905 u6 6) u10 10) u74 74),Z1995,Z1995⟩,⟨Z2890,Z7376,Z2890,Z2890⟩⟩,⟨⟨Z380,Z5453,Z380,Z380⟩,⟨Z1374,Z6304,Z1374,Z1374⟩,⟨Z2204,(R Z7010 u6 6),Z2204,Z2204⟩,⟨(R Z3155 u117 117),(R Z7536 u18 18),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z652,Z5695,Z652,Z652⟩,⟨Z1505,Z6612,Z1505,Z1505⟩,⟨Z2345,(R (R Z7179 u10 10) u74 74),Z2345,Z2345⟩,⟨Z3443,Z7655,Z3443,Z3443⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5813,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),(R Z6780 u4 4),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R (R Z7262 u10 10) u74 74),Z2647,Z2647⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5263,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1197,Z6156,Z1197,Z1197⟩,⟨Z2025,(R Z6933 u6 6),Z2025,Z2025⟩,⟨(R Z2995 u121 121),Z7421,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z518,Z5536,Z518,Z518⟩,⟨Z1401,(R Z6372 u18 18),Z1401,Z1401⟩,⟨Z2230,(R (R Z7046 u10 10) u74 74),Z2230,Z2230⟩,⟨Z3235,(R Z7552 u18 18),Z3235,Z3235⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5713,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1531 32),Z6684,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R (R Z7198 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3509,Z7673,Z3509,Z3509⟩⟩,⟨⟨Z1037,Z5841,Z1037,Z1037⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6805 u4 4) u18 18),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2687 49) 53),(R (R Z7279 u10 10) u74 74),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z3850⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5332,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1241 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R (R Z6956 u6 6) u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3050 u115 115),(R Z7493 u18 18),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z556,Z5583,Z556,Z556⟩,⟨(R u32 Z1426 32),Z6432,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z7094 u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7573,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z761,Z5743,Z761,Z761⟩,⟨(R u32 Z1575 32),(R (R Z6723 u4 4) u6 6),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R (R Z7218 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩,⟨⟨Z1095,Z5866,Z1095,Z1095⟩,⟨Z1869,(R Z6826 u4 4),Z1869,Z1869⟩,⟨(R u114 Z2772 114),Z7305,(R u114 Z2772 114),(R u114 Z2772 114)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z6024 u4 4),Z1141,Z1141⟩,⟨Z1970,(R Z6888 u6 6),Z1970,Z1970⟩,⟨(R Z2838 u115 115),Z7331,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z346,Z5394,Z346,Z346⟩,⟨Z1337,Z6252,Z1337,Z1337⟩,⟨(R u34 Z2153 34),(R Z6980 u6 6),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u53 Z3113 53),(R Z7515 u18 18),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨(R Z617 u74 74),Z5674,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1485,Z6516,Z1485,Z1485⟩,⟨Z2329,Z7149,Z2329,Z2329⟩,⟨Z3394,Z7616,Z3394,Z3394⟩⟩,⟨⟨Z936,Z5773,Z936,Z936⟩,⟨(R u96 Z1646 96),(R (R (R Z6756 u4 4) u10 10) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R (R Z7240 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3672,Z7828,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z187,Z5224,Z187,Z187⟩,⟨Z1185,(R (R Z6104 u10 10) u74 74),Z1185,Z1185⟩,⟨Z2009,(R (R (R Z6910 u6 6) u10 10) u74 74),Z2009,Z2009⟩,⟨Z2958,(R Z7398 u18 18),Z2958,Z2958⟩⟩,⟨⟨Z401,Z5480,Z401,Z401⟩,⟨Z1381,Z6322,Z1381,Z1381⟩,⟨Z2209,(R Z7014 u6 6),Z2209,Z2209⟩,⟨Z3180,(R Z7540 u18 18),Z3180,Z3180⟩⟩,⟨⟨Z657,Z5700,Z657,Z657⟩,⟨Z1510,Z6632,Z1510,Z1510⟩,⟨(R u48 Z2352 48),(R (R Z7183 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,Z7659,Z3451,Z3451⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5824,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u34 (R u2 Z1730 2) 34),(R Z6792 u4 4),(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7266 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩⟩,⟨⟨⟨Z244,Z5288,Z244,Z244⟩,⟨(R u32 Z1206 32),(R (R Z6170 u10 10) u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R Z6942 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,Z7429,Z3009,Z3009⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5547,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1405,(R Z6388 u18 18),Z1405,Z1405⟩,⟨Z2235,(R (R Z7050 u10 10) u74 74),Z2235,Z2235⟩,⟨Z3252,(R Z7556 u18 18),Z3252,Z3252⟩⟩,⟨⟨(R Z718 u74 74),Z5723,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1535 32),Z6700,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7204 u10 10) u18 18) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,Z7681,Z3521,Z3521⟩⟩,⟨⟨Z1041,Z5850,Z1041,Z1041⟩,⟨(R u34 Z1819 34),(R Z6811 u4 4),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R (R Z7283 u10 10) u74 74),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z3856⟩⟩,⟨⟨⟨Z309,Z5357,Z309,Z309⟩,⟨Z1254,(R (R Z6206 u10 10) u74 74),Z1254,Z1254⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6960 u6 6),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R Z7497 u18 18),Z3075,Z3075⟩⟩,⟨⟨Z561,Z5624,Z561,Z561⟩,⟨(R u96 Z1444 96),Z6448,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z7103,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,Z7587,Z3324,Z3324⟩⟩,⟨⟨Z773,Z5747,Z773,Z773⟩,⟨(R u32 Z1580 32),(R (R Z6728 u4 4) u6 6),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),(R (R Z7222 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3616,Z7784,Z3616,Z3616⟩⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z5871,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6848 u4 4),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2784 u117 117),(R Z7311 u18 18),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5091,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,(R (R (R Z6036 u6 6) u10 10) u74 74),Z1147,Z1147⟩,⟨(R Z1975 u98 98),(R Z6896 u6 6),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2862,Z7336,Z2862,Z2862⟩⟩,⟨⟨Z350,Z5404,Z350,Z350⟩,⟨(R Z1354 u74 74),Z6272,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7001 u6 6),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u53 Z3120 53),(R Z7519 u18 18),(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z628,Z5683,Z628,Z628⟩,⟨Z1497,Z6572,Z1497,Z1497⟩,⟨Z2335,Z7166,Z2335,Z2335⟩,⟨Z3425,Z7626,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5783,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),(R (R (R Z6760 u4 4) u10 10) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u114 (R u113 Z2552 113) 114),(R (R Z7244 u10 10) u74 74),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3703,Z7843,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5247,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1189,Z6120,Z1189,Z1189⟩,⟨Z2016,(R (R (R Z6914 u6 6) u10 10) u74 74),Z2016,Z2016⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7403 u18 18),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5498,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1390,Z6340,Z1390,Z1390⟩,⟨Z2219,(R Z7030 u6 6),Z2219,Z2219⟩,⟨Z3192,(R Z7544 u18 18),Z3192,Z3192⟩⟩,⟨⟨Z665,Z5704,Z665,Z665⟩,⟨Z1514,Z6652,Z1514,Z1514⟩,⟨(R u112 Z2375 112),(R (R Z7187 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7663,Z3460,Z3460⟩⟩,⟨⟨Z1021,Z5828,Z1021,Z1021⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6797 u4 4) u18 18),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u114 Z2668 114),(R (R Z7270 u10 10) u74 74),(R u114 Z2668 114),(R u114 Z2668 114)⟩,Z3823⟩⟩,⟨⟨⟨Z287,Z5298,Z287,Z287⟩,⟨(R u32 Z1218 32),(R (R (R Z6178 u10 10) u18 18) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R (R Z6947 u6 6) u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7469,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z539,Z5561,Z539,Z539⟩,⟨Z1409,(R Z6400 u18 18),Z1409,Z1409⟩,⟨Z2239,(R Z7082 u18 18),Z2239,Z2239⟩,⟨Z3260,(R Z7560 u18 18),Z3260,Z3260⟩⟩,⟨⟨Z724,Z5728,Z724,Z724⟩,⟨(R u96 Z1549 96),(R (R Z6713 u4 4) u6 6),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7209 u10 10) u18 18) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3559,Z7686,Z3559,Z3559⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5856,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1843 u4 4),(R Z6815 u4 4),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2734,(R (R Z7287 u10 10) u74 74),Z2734,Z2734⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5363,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6214 u10 10) u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R Z6966 u6 6),Z2113,Z2113⟩,⟨Z3086,(R Z7501 u18 18),Z3086,Z3086⟩⟩,⟨⟨Z565,Z5657,Z565,Z565⟩,⟨(R u96 Z1451 96),Z6464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z7109,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,Z7600,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),(R (R Z6734 u4 4) u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R (R Z7226 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3633,Z7791,Z3633,Z3633⟩⟩,⟨⟨Z1126,(R (R (R Z5962 u4 4) u10 10) u74 74),Z1126,Z1126⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6855 u4 4),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u53 Z2791 53),(R Z7315 u18 18),(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨Z139,Z5147,Z139,Z139⟩,⟨Z1164,(R (R Z6046 u6 6) u18 18),Z1164,Z1164⟩,⟨Z1989,(R (R (R Z6901 u6 6) u10 10) u74 74),Z1989,Z1989⟩,⟨Z2867,Z7342,Z2867,Z2867⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z5415,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨Z1360,Z6288,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7006 u6 6),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3141,(R Z7532 u18 18),Z3141,Z3141⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5690,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1501,Z6588,Z1501,Z1501⟩,⟨Z2341,(R (R (R Z7174 u10 10) u18 18) u74 74),Z2341,Z2341⟩,⟨Z3433,Z7639,Z3433,Z3433⟩⟩,⟨⟨Z979,Z5787,Z979,Z979⟩,⟨(R u96 Z1654 96),(R Z6766 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u114 (R Z2574 u98 98) 114),(R (R Z7257 u10 10) u74 74),(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩,⟨Z3741,Z7848,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5255,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z6140,Z1193,Z1193⟩,⟨Z2020,(R Z6920 u6 6),Z2020,Z2020⟩,⟨(R u114 Z2989 114),(R Z7408 u18 18),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R u65 Z450 65),Z5524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R Z6356 u18 18),Z1397,Z1397⟩,⟨Z2226,(R (R Z7040 u10 10) u74 74),Z2226,Z2226⟩,⟨Z3210,(R Z7548 u18 18),Z3210,Z3210⟩⟩,⟨⟨Z669,Z5708,Z669,Z669⟩,⟨Z1518,Z6668,Z1518,Z1518⟩,⟨(R u112 Z2385 112),(R (R Z7191 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,Z7667,Z3501,Z3501⟩⟩,⟨⟨Z1027,Z5834,Z1027,Z1027⟩,⟨Z1800,(R (R Z6801 u4 4) u18 18),Z1800,Z1800⟩,⟨Z2673,(R (R Z7275 u10 10) u74 74),Z2673,Z2673⟩,Z3830⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5311,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),(R (R Z6184 u10 10) u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R (R Z6952 u6 6) u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7488,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z550,Z5574,Z550,Z550⟩,⟨(R u32 Z1419 32),Z6416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z7087 u18 18),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7565 u18 18),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z741,Z5732,Z741,Z741⟩,⟨(R u96 Z1559 96),(R (R (R Z6717 u4 4) u6 6) u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5861,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1853,(R Z6820 u4 4),Z1853,Z1853⟩,⟨Z2749,(R (R Z7292 u10 10) u74 74),Z2749,Z2749⟩,Z3864⟩⟩,⟨⟨⟨Z331,Z5374,Z331,Z331⟩,⟨Z1292,(R (R Z6222 u10 10) u74 74),Z1292,Z1292⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6970 u6 6),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3100,(R Z7506 u18 18),Z3100,Z3100⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5661,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1458 96),Z6480,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,Z7124,Z2312,Z2312⟩,⟨Z3341,Z7604,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5764,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),(R Z6739 u4 4),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R (R Z7231 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩,⟨⟨Z1130,(R (R Z5976 u4 4) u18 18),Z1130,Z1130⟩,⟨Z1924,(R Z6861 u4 4),Z1924,Z1924⟩,⟨(R u53 Z2801 53),(R Z7319 u18 18),(R u53 Z2801 53),(R u53 Z2801 53)⟩,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4968,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1138,(R Z6008 u4 4),Z1138,Z1138⟩,⟨Z1958,(R (R (R Z6884 u6 6) u10 10) u74 74),Z1958,Z1958⟩,⟨(R (R Z2834 u115 115) u117 117),Z7327,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z343,Z5389,Z343,Z343⟩,⟨Z1307,(R Z6240 u18 18),Z1307,Z1307⟩,⟨(R u34 Z2141 34),(R Z6977 u6 6),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u53 Z3107 53),(R Z7511 u18 18),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨(R Z613 u74 74),Z5669,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1481,Z6504,Z1481,Z1481⟩,⟨Z2326,Z7144,Z2326,Z2326⟩,⟨Z3388,Z7610,Z3388,Z3388⟩⟩,⟨⟨(R u114 Z924 114),Z5770,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u96 Z1643 96),(R (R (R Z6752 u4 4) u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R (R Z7236 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3660,Z7817,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z184,Z5191,Z184,Z184⟩,⟨Z1180,(R Z6084 u6 6),Z1180,Z1180⟩,⟨Z1996,(R (R (R Z6906 u6 6) u10 10) u74 74),Z1996,Z1996⟩,⟨Z2891,Z7391,Z2891,Z2891⟩⟩,⟨⟨Z385,Z5455,Z385,Z385⟩,⟨Z1375,Z6308,Z1375,Z1375⟩,⟨Z2205,(R Z7011 u6 6),Z2205,Z2205⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7537 u18 18),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z653,Z5696,Z653,Z653⟩,⟨Z1507,Z6616,Z1507,Z1507⟩,⟨Z2346,(R (R Z7180 u10 10) u74 74),Z2346,Z2346⟩,⟨Z3445,Z7656,Z3445,Z3445⟩⟩,⟨⟨Z989,Z5815,Z989,Z989⟩,⟨(R u34 Z1723 34),(R Z6781 u4 4),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2648,(R (R Z7263 u10 10) u74 74),Z2648,Z2648⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5266,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1198,Z6160,Z1198,Z1198⟩,⟨Z2027,(R Z6934 u6 6),Z2027,Z2027⟩,⟨Z2999,Z7422,Z2999,Z2999⟩⟩,⟨⟨Z519,Z5538,Z519,Z519⟩,⟨Z1402,(R Z6374 u18 18),Z1402,Z1402⟩,⟨Z2231,(R (R Z7047 u10 10) u74 74),Z2231,Z2231⟩,⟨Z3248,(R Z7553 u18 18),Z3248,Z3248⟩⟩,⟨⟨Z705,Z5714,Z705,Z705⟩,⟨(R u32 Z1532 32),Z6688,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R (R Z7199 u10 10) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3510,Z7677,Z3510,Z3510⟩⟩,⟨⟨Z1038,Z5847,Z1038,Z1038⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6807 u4 4),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2688 49) 53),(R (R Z7280 u10 10) u74 74),(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩,Z3852⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5336,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),(R (R Z6957 u6 6) u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7494 u18 18),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z557,Z5585,Z557,Z557⟩,⟨(R u32 Z1431 32),Z6436,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z7098,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7577,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z764,Z5744,Z764,Z764⟩,⟨(R u32 Z1576 32),(R (R Z6725 u4 4) u6 6),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z7219 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3613,Z7772,Z3613,Z3613⟩⟩,⟨⟨Z1099,Z5868,Z1099,Z1099⟩,⟨(R Z1870 u98 98),(R Z6828 u4 4),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u114 Z2778 114),Z7306,(R u114 Z2778 114),(R u114 Z2778 114)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5053,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R Z6028 u4 4),Z1142,Z1142⟩,⟨(R Z1971 u98 98),(R Z6889 u6 6),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7332,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z347,Z5395,Z347,Z347⟩,⟨Z1338,Z6260,Z1338,Z1338⟩,⟨Z2165,(R Z6981 u6 6),Z2165,Z2165⟩,⟨(R u53 Z3114 53),(R Z7516 u18 18),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z618,Z5677,Z618,Z618⟩,⟨Z1486,Z6520,Z1486,Z1486⟩,⟨Z2330,Z7151,Z2330,Z2330⟩,⟨Z3395,Z7617,Z3395,Z3395⟩⟩,⟨⟨Z941,Z5775,Z941,Z941⟩,⟨(R u96 Z1647 96),(R (R (R Z6757 u4 4) u10 10) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R (R Z7241 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3697,Z7832,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5227,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1186,Z6108,Z1186,Z1186⟩,⟨Z2010,(R (R (R Z6911 u6 6) u10 10) u74 74),Z2010,Z2010⟩,⟨Z2959,(R Z7399 u18 18),Z2959,Z2959⟩⟩,⟨⟨Z403,Z5495,Z403,Z403⟩,⟨Z1385,Z6324,Z1385,Z1385⟩,⟨Z2215,(R Z7015 u6 6),Z2215,Z2215⟩,⟨Z3181,(R Z7541 u18 18),Z3181,Z3181⟩⟩,⟨⟨Z658,Z5701,Z658,Z658⟩,⟨Z1511,Z6636,Z1511,Z1511⟩,⟨(R u48 Z2361 48),(R (R Z7184 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,Z7660,Z3452,Z3452⟩⟩,⟨⟨Z1016,Z5825,Z1016,Z1016⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z6793 u4 4) u18 18),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u114 Z2665 114),(R (R Z7267 u10 10) u74 74),(R u114 Z2665 114),(R u114 Z2665 114)⟩,Z3797⟩⟩,⟨⟨⟨Z276,Z5291,Z276,Z276⟩,⟨(R u32 Z1209 32),(R (R Z6172 u10 10) u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R Z6943 u6 6),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7433,Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5548,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1406,(R Z6392 u18 18),Z1406,Z1406⟩,⟨Z2236,(R Z7054 u18 18),Z2236,Z2236⟩,⟨Z3254,(R Z7557 u18 18),Z3254,Z3254⟩⟩,⟨⟨(R Z720 u74 74),Z5724,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1546 96),Z6704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7206 u10 10) u18 18) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,Z7682,Z3528,Z3528⟩⟩,⟨⟨Z1042,Z5851,Z1042,Z1042⟩,⟨(R u34 Z1820 34),(R Z6812 u4 4),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z7284 u10 10) u74 74),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3857⟩⟩,⟨⟨⟨Z310,Z5359,Z310,Z310⟩,⟨Z1255,(R (R Z6208 u10 10) u74 74),Z1255,Z1255⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6962 u6 6),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R Z7498 u18 18),Z3077,Z3077⟩⟩,⟨⟨Z562,Z5649,Z562,Z562⟩,⟨(R u96 Z1445 96),Z6452,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),Z7104,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7597,Z3326,Z3326⟩⟩,⟨⟨Z774,Z5748,Z774,Z774⟩,⟨(R u32 Z1582 32),(R (R Z6729 u4 4) u6 6),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2465 48),(R (R Z7223 u10 10) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3617,Z7787,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5872,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z1899,(R Z6851 u4 4),Z1899,Z1899⟩,⟨Z2787,(R Z7312 u18 18),Z2787,Z2787⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z5132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R Z6040 u6 6),Z1148,Z1148⟩,⟨(R Z1976 u98 98),(R Z6897 u6 6),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2864,Z7338,Z2864,Z2864⟩⟩,⟨⟨Z351,Z5405,Z351,Z351⟩,⟨Z1355,Z6276,Z1355,Z1355⟩,⟨(R Z2185 u74 74),(R Z7003 u6 6),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3121,(R Z7520 u18 18),Z3121,Z3121⟩⟩,⟨⟨Z634,Z5684,Z634,Z634⟩,⟨Z1498,Z6576,Z1498,Z1498⟩,⟨Z2338,Z7169,Z2338,Z2338⟩,⟨Z3427,Z7629,Z3427,Z3427⟩⟩,⟨⟨Z967,Z5784,Z967,Z967⟩,⟨(R u96 Z1651 96),(R (R (R Z6761 u4 4) u10 10) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u114 (R u113 Z2553 113) 114),(R (R Z7245 u10 10) u74 74),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3704,Z7845,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5248,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1190,Z6124,Z1190,Z1190⟩,⟨Z2017,(R (R (R Z6915 u6 6) u10 10) u74 74),Z2017,Z2017⟩,⟨(R u114 Z2983 114),(R Z7404 u18 18),(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨(R u65 Z446 65),Z5505,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6344,Z1394,Z1394⟩,⟨Z2223,(R Z7032 u6 6),Z2223,Z2223⟩,⟨Z3193,(R Z7545 u18 18),Z3193,Z3193⟩⟩,⟨⟨Z666,Z5705,Z666,Z666⟩,⟨Z1515,Z6656,Z1515,Z1515⟩,⟨(R u112 Z2376 112),(R (R (R Z7188 u10 10) u18 18) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3467,Z7664,Z3467,Z3467⟩⟩,⟨⟨Z1022,Z5830,Z1022,Z1022⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6798 u4 4) u18 18),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u114 Z2669 114),(R (R Z7271 u10 10) u74 74),(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3827⟩⟩,⟨⟨⟨Z288,Z5301,Z288,Z288⟩,⟨(R u32 Z1219 32),(R (R (R Z6180 u10 10) u18 18) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R (R Z6948 u6 6) u18 18),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7479,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z5562,Z541,Z541⟩,⟨Z1410,Z6402,Z1410,Z1410⟩,⟨Z2240,(R Z7083 u18 18),Z2240,Z2240⟩,⟨Z3261,(R Z7561 u18 18),Z3261,Z3261⟩⟩,⟨⟨Z735,Z5729,Z735,Z735⟩,⟨(R u96 Z1556 96),(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7210 u10 10) u18 18) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3560,Z7687,Z3560,Z3560⟩⟩,⟨⟨Z1070,Z5857,Z1070,Z1070⟩,⟨Z1850,(R Z6816 u4 4),Z1850,Z1850⟩,⟨(R u53 Z2737 53),(R (R Z7289 u10 10) u74 74),(R u53 Z2737 53),(R u53 Z2737 53)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5365,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1281,(R (R Z6216 u10 10) u74 74),Z1281,Z1281⟩,⟨Z2116,(R Z6967 u6 6),Z2116,Z2116⟩,⟨Z3087,(R Z7503 u18 18),Z3087,Z3087⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5658,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1452 96),Z6468,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z7110,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5752,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6735 u4 4),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R (R Z7227 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3637,Z7793,Z3637,Z3637⟩⟩,⟨⟨Z1127,(R (R (R Z5964 u4 4) u10 10) u74 74),Z1127,Z1127⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6858 u4 4),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2795,(R Z7316 u18 18),Z2795,Z2795⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨Z173,Z5164,Z173,Z173⟩,⟨Z1167,(R (R Z6048 u6 6) u18 18),Z1167,Z1167⟩,⟨Z1990,(R (R (R Z6902 u6 6) u10 10) u74 74),Z1990,Z1990⟩,⟨Z2869,Z7365,Z2869,Z2869⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z5416,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨Z1362,Z6292,Z1362,Z1362⟩,⟨Z2189,(R Z7007 u6 6),Z2189,Z2189⟩,⟨Z3147,(R Z7533 u18 18),Z3147,Z3147⟩⟩,⟨⟨Z645,Z5692,Z645,Z645⟩,⟨Z1502,Z6596,Z1502,Z1502⟩,⟨Z2342,(R (R Z7175 u10 10) u74 74),Z2342,Z2342⟩,⟨Z3434,Z7642,Z3434,Z3434⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5788,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1655 96),(R Z6767 u4 4),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,(R (R Z7258 u10 10) u74 74),Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5257,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,Z6144,Z1194,Z1194⟩,⟨Z2021,(R Z6924 u6 6),Z2021,Z2021⟩,⟨(R u114 Z2990 114),(R Z7409 u18 18),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R u65 Z452 65),Z5526,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z6360 u18 18),Z1398,Z1398⟩,⟨Z2227,(R (R Z7041 u10 10) u74 74),Z2227,Z2227⟩,⟨Z3211,(R Z7549 u18 18),Z3211,Z3211⟩⟩,⟨⟨Z670,Z5709,Z670,Z670⟩,⟨(R u32 Z1520 32),Z6672,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z7194 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3503,Z7669,Z3503,Z3503⟩⟩,⟨⟨Z1029,Z5836,Z1029,Z1029⟩,⟨Z1809,(R (R Z6802 u4 4) u18 18),Z1809,Z1809⟩,⟨(R Z2679 u115 115),(R (R Z7276 u10 10) u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3831⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5312,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),(R (R Z6186 u10 10) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R (R Z6953 u6 6) u18 18),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7489 u18 18),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z551,Z5576,Z551,Z551⟩,⟨(R u32 Z1420 32),Z6420,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R Z7090 u18 18),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7566 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z743,Z5738,Z743,Z743⟩,⟨(R u96 Z1560 96),(R (R Z6718 u4 4) u6 6),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7214 u10 10) u18 18) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3572,Z7710,Z3572,Z3572⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5862,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1854,(R Z6821 u4 4),Z1854,Z1854⟩,⟨Z2750,(R Z7293 u18 18),Z2750,Z2750⟩,Z3866⟩⟩,⟨⟨⟨Z332,Z5375,Z332,Z332⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6224 u10 10) u74 74),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6971 u6 6),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3101,(R Z7507 u18 18),Z3101,Z3101⟩⟩,⟨⟨Z599,Z5662,Z599,Z599⟩,⟨Z1463,Z6484,Z1463,Z1463⟩,⟨Z2313,Z7127,Z2313,Z2313⟩,⟨Z3382,Z7606,Z3382,Z3382⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5765,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6740 u4 4),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R (R Z7232 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3645,Z7809,Z3645,Z3645⟩⟩,⟨⟨Z1131,(R Z5980 u4 4),Z1131,Z1131⟩,⟨(R u34 Z1930 34),(R Z6874 u4 4),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u53 Z2802 53),Z7320,(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z4882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30860 ok30860)
