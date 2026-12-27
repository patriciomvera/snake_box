import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28229 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539327) (lf 2113540) (lf 2113540)) (node (lf 11342749833) (lf 945844441561317384) (lf 11342749833) (lf 11342749833)) (node (lf 129207314768011) (lf 1098962981003411470) (lf 129207314768011) (lf 129207314768011)) (lf 131407143362735)) (node (node (lf 112711552868493) (lf 7379409277394614468624) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 891801247240732698) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 137455329034260) (lf 185823505596499) (lf 185823505596499)) (lf 2056315)) (node (node (lf 118209782161559) (lf 7379472334386467536924) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 9076428662987640897544) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 945847192219435046) (lf 67626072694811) (lf 67626072694811)) (lf 3178761)) (node (node (lf 87421577519247) (lf 9297996769550045495326) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1099009160089813000) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 16375922726) (lf 1810649) (lf 1810649)) (lf 3227975))) (node (node (node (lf 1122313) (lf 927848736225869854) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 1157540562351046668) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120960239378634) (lf 108861181181966) (lf 120960239378634) (lf 120960239378634)) (lf 16443662547)) (node (node (lf 1216014783430770703) (lf 7527172381168909221904) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686353) (lf 2105508) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 7305658333195195957270) (lf 1761367) (lf 1761367)) (lf 9372081034555501002938)) (node (node (lf 84628054252200188107194376) (lf 8043600157037493141532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 7305586267904576503816) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 13288898630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079)) (node (node (lf 270361) (lf 7822320299542938452008) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1125976880844013580) (lf 1515681) (lf 1515681)) (node (lf 1892551) (lf 135251339690026) (lf 1892551) (lf 1892551)) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 927853686511222860) (lf 110512261243017) (lf 110512261243017)) (node (lf 792728653582860428) (lf 1071945231530573838) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405532717255) (lf 111061680865300) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540)) (node (node (lf 82209907429036952849072140) (lf 7895918115857467949080) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 11409825834) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1126034057328541718) (lf 135804116164759) (lf 135804116164759)) (lf 140204578889967)) (node (node (lf 1270064576834273307) (lf 7896134290838605381660) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074925) (lf 134151425556488) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 15973253230) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 1324087980348211239) (lf 9150512897748741242926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 134151425589260) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549855912) (lf 9076870052035007725642) (lf 136355549855912) (lf 136355549855912)) (lf 3408241))) (node (node (node (lf 1155085) (lf 7526956208386795044880) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 16374833172) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465169) (lf 1071950177184858132) (lf 5436465169) (lf 5436465169)) (lf 140204310192311)) (node (node (lf 46732801155093) (lf 6641539521041959993372) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577388711) (lf 1107996569813041226) (lf 16577388711) (lf 16577388711)) (node (lf 14564384969) (lf 9224119719063502241818) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 51129237069837) (lf 7379481342685233922078) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 9224137723566407106568) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 7453376409769309945894) (lf 17114587351) (lf 17114587351)) (lf 3522863)) (node (node (lf 1333091880732508168) (lf 9371873840927309676616) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912455614601) (lf 1098989369148653580) (lf 114912455614601) (lf 114912455614601)) (lf 1648386740367253582) (lf 3539321)))) (node (node (node (node (lf 13020250244) (lf 878297595049787416) (lf 13020250244) (lf 13020250244)) (node (lf 1342104577880981547) (lf 1125988426656464904) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058123378647646346) (lf 909817294212382734) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8855513644349823500462)) (node (node (lf 6346382602072256233604) (lf 6420241635954756255760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 10805788698) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639938) (lf 1098962981540282390) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 69827243499579)) (node (node (lf 117659959230615) (lf 7379481341585722294300) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416524441) (lf 675614712372822024) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439131) (lf 1107976778805067814) (lf 121510733439131) (lf 121510733439131)) (lf 3244301)) (node (node (lf 122608365592731) (lf 7600977379558972555294) (lf 122608365592731) (lf 122608365592731)) (node (lf 516145) (lf 738668413609689100) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 9224443984833743274022) (lf 1777825) (lf 1777825)) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 954870334661230632) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 1107974028415385612) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1099009160492466190) (lf 1695823) (lf 1695823)) (lf 2023667)) (node (node (lf 113811198713999) (lf 8043708236831480463376) (lf 113811198713999) (lf 113811198713999)) (node (lf 12483739828) (lf 765703206922960934) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003799) (lf 8781397859094644441110) (lf 65426781003799) (lf 65426781003799)) (lf 2072701)) (node (node (lf 828750302635278472) (lf 7896044218846057807900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 738675010411118600) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 1126008769500627014) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 1319065) (lf 7527172396562072010796) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 738675010679554060) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8781560015069509140550) (lf 16040911015) (lf 16040911015)) (lf 3408225))) (node (node (node (lf 900812294652502148) (lf 963883583041880142) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 88520752545812) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 16375906324) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511223)) (node (node (lf 97316511015053) (lf 7600842268271616311320) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508503) (lf 909835987185123398) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 909817295017689114) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310257855)) (node (node (lf 120409073885339) (lf 8043744272225569259548) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 7305658325498614562824) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 1108016361223667822) (lf 8523604059) (lf 8523604059)) (lf 3326247)) (node (node (lf 100617059377319) (lf 7822320306140008218676) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 91268860657676) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846282987) (lf 135255903092846) (lf 16846282987) (lf 16846282987)) (lf 3539313))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746027) (lf 90170759233558) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 13288128532) (lf 14027448521) (lf 14027448521)) (lf 9150697582724241866934)) (node (node (lf 10182981046451145187332) (lf 7526983236581629083676) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968320663) (lf 1999009) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1098971777901871130) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 121508719730843) (lf 9371729702649489375262) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228309023) (lf 1098987169856929800) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 9076689888258703278118) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 101716168335525) (lf 91270270689318) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819656) (lf 16375709708) (lf 972891882211819656) (lf 972891882211819656)) (lf 140203907735787) (lf 3277179)))) (node (node (node (node (lf 73733) (lf 981891931351760920) (lf 73733) (lf 73733)) (node (lf 163831125229611) (lf 725164211797442572) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535388921869) (lf 134151425605646) (lf 44535388921869) (lf 44535388921869)) (lf 1974385)) (node (node (lf 7527046286980976582788) (lf 7527055287578597376016) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702697) (lf 1125988427864424474) (lf 11879702697) (lf 11879702697)) (node (lf 5704933397) (lf 909817294749253654) (lf 5704933397) (lf 5704933397)) (lf 139105067163835)) (node (node (lf 13745439023113) (lf 8043564128240474112028) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232283) (lf 891787497707831304) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245001371) (lf 945849391242690602) (lf 122610245001371) (lf 122610245001371)) (lf 3375377)) (node (node (lf 7010483411371519295630) (lf 8043744273325080887326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 747674506507747340) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 1098987172138631210) (lf 1990887) (lf 1990887)) (lf 3293515))) (node (node (node (lf 9740205152083657170948) (lf 963877534318641198) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318390292621) (lf 725164211931660302) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197556239) (lf 134150485098516) (lf 61028197556239) (lf 61028197556239)) (lf 136905641320629)) (node (node (lf 927828394321764490) (lf 6862891440528599253016) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16241868982) (lf 945847192018108454) (lf 16241868982) (lf 16241868982)) (node (lf 119311441748119) (lf 93468555034646) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606779068)) (node (node (lf 972878685320454280) (lf 9297996768450533867548) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856939) (lf 1098962980600758280) (lf 16845856939) (lf 16845856939)) (node (lf 6241755165) (lf 134153975922762) (lf 6241755165) (lf 6241755165)) (lf 3277083)) (node (node (lf 99517145063557) (lf 9371765740242601426990) (lf 99517145063557) (lf 99517145063557)) (node (lf 5167980549) (lf 1098962980869193740) (lf 5167980549) (lf 5167980549)) (node (lf 16175128777) (lf 130855172161606) (lf 16175128777) (lf 16175128777)) (lf 3514795))) (node (node (node (lf 11476770955) (lf 963886881576763476) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 91270269943828) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 11140382740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1684415537855774774)) (node (node (lf 97316510998665) (lf 8043618169236979400728) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639143) (lf 134153706717217) (lf 12416639143) (lf 12416639143)) (node (lf 9076798002144061472918) (lf 134151425703962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881518900173848766)) (node (node (lf 981871590655615114) (lf 9371927859933582409756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091067) (lf 1098969577670623240) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 1126035157779693686) (lf 8523604047) (lf 8523604047)) (lf 3506473)) (node (node (lf 1035927981531660455) (lf 7896161328929044070458) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 7453250294686092181516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 1126034063234121838) (lf 16846250155) (lf 16846250155)) (lf 3309943))) (node (node (node (lf 9887797121270329483268) (lf 6862891436130552741904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403384938639) (lf 945844442500841494) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 1071967769371164692) (lf 16174948557) (lf 16174948557)) (lf 13872528070710259286072)) (node (node (lf 30238650343447) (lf 8043492070646436053020) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 1126035157578367094) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 111061009776666) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 17044242358287) (lf 7379535385880762466334) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 1098989368880218120) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 1098989370893484070) (lf 1056857) (lf 1056857)) (lf 3506497)) (node (node (lf 11879653543) (lf 88519813005320) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 1108019658147938316) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203907735759) (lf 3416479)))) (node (node (node (node (lf 9463472261) (lf 954870333855924252) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498123) (lf 765700456734605324) (lf 129204227498123) (lf 129204227498123)) (node (lf 5436448781) (lf 7748380186566983991310) (lf 5436448781) (lf 5436448781)) (lf 16175194289)) (node (node (lf 43433863553039) (lf 9371729694952907980816) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 111061681578058) (lf 11879686289) (lf 11879686289)) (node (lf 120960776315090) (lf 134151425671190) (lf 120960776315090) (lf 120960776315090)) (lf 138005018534075)) (node (node (lf 31337759285257) (lf 6863008536317934354460) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924883483) (lf 134149545558024) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407790235) (lf 1107978977828323370) (lf 138003407790235) (lf 138003407790235)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 9395404812) (lf 1548473) (lf 1548473)) (node (lf 1990851) (lf 9076707904856236048426) (lf 1990851) (lf 1990851)) (lf 3227987))) (node (node (node (lf 92919001325701) (lf 963877534855512118) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 891801246435426318) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 1071941381091704852) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028021)) (node (node (lf 1187857) (lf 8043483061248158040088) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 1125991177113255974) (lf 16443187381) (lf 16443187381)) (node (lf 135804653068499) (lf 1098989369819742230) (lf 135804653068499) (lf 135804653068499)) (lf 69826975227999)) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 909817293809729544) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 1071972171041849426) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 98967322140804) (lf 7600959373956556062766) (lf 98967322140804) (lf 98967322140804)) (node (lf 630789) (lf 909817294078165004) (lf 630789) (lf 630789)) (node (lf 16712081577) (lf 1108019662040252486) (lf 16712081577) (lf 16712081577)) (lf 3260783))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 111061479538708) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1125991174495322132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775308983)) (node (node (lf 7674638256168252833928) (lf 7896134288639582126104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 945866983227408458) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 7748380193164053757978) (lf 5973385241) (lf 5973385241)) (lf 1056881)) (node (node (lf 15944730714125) (lf 6862963501421172195358) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 7453250292487068925960) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 93469628776486) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 1384489) (lf 9150566947541339553850) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 9224137725765430362124) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 86321394720901) (lf 8043483056850111528976) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781442908838841073806) (lf 1125988427595989014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 1998868) (lf 16174948497) (lf 16174948497)) (lf 16712130745)) (node (node (lf 1252047977422454807) (lf 9371657643955939688476) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 6124949611188743929864) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 9224480007033692536858) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 52228882915343) (lf 7896044219945569435678) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 9224317867551502254088) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 1098993768940060710) (lf 1827033) (lf 1827033)) (lf 3293509)) (node (node (lf 97318121808009) (lf 747686057956655112) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206509478091) (lf 738672811790483470) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485231) (lf 3359103))))) (node (node (node (node (node (lf 1138821) (lf 927848735286345744) (lf 1138821) (lf 1138821)) (node (lf 11879653513) (lf 10805641224) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 747687707626749966) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140203773255855)) (node (node (lf 95118293049477) (lf 7526983229984559317008) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719401) (lf 909815645750247450) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 1126035154961088532) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 118209782210711) (lf 8043555121041219354652) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 9224002615577585745928) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 11141414950) (lf 67626072629275) (lf 67626072629275)) (lf 3211529)) (node (node (lf 105014032031895) (lf 9371783745845017919518) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 9076870015751124008968) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 135251071254566) (lf 1810641) (lf 1810641)) (lf 3260743))) (node (node (node (lf 13745036271621) (lf 963877533244899358) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578930204810) (lf 10805673996) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990906280989769868) (lf 111060204470286) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007283)) (node (node (lf 96216999387275) (lf 7600959357463881646096) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550856885) (lf 130852890878062) (lf 12550856885) (lf 12550856885)) (node (lf 65426915254343) (lf 7453232285785140805654) (lf 65426915254343) (lf 65426915254343)) (lf 9372081034554964132026)) (node (node (lf 101715094462601) (lf 7527109337371195686940) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393259) (lf 7748308125674411048968) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224362949183415074970) (lf 1071965573972082758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326231)) (node (node (lf 270353) (lf 7896161319033439420456) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 738672811656265740) (lf 1450145) (lf 1450145)) (node (lf 1892519) (lf 137450362978346) (lf 1892519) (lf 1892519)) (lf 3424599))) (node (node (node (lf 756688309946753156) (lf 954875284275494988) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 846773498580123788) (lf 134151224279054) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 113813078204559) (lf 115459727441940) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004367540)) (node (node (lf 82209907429036952849072136) (lf 8043492068447412797464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 1071950180607967274) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 747687708432056346) (lf 122609976533143) (lf 122609976533143)) (lf 140204578889919)) (node (node (lf 1270064576834289691) (lf 8043708243428550230044) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074909) (lf 1107975677414391816) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1999012) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 161631296618535) (lf 9371873826633658515502) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 1107975677682827276) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 131956832010408) (lf 130855977467986) (lf 131956832010408) (lf 131956832010408)) (lf 3457393))) (node (node (node (lf 15944059559941) (lf 7822104113566684741648) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 135250735710228) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 134151827439636) (lf 5436416017) (lf 5436416017)) (lf 135805189939383)) (node (node (lf 46731190509573) (lf 6715326497336932417564) (lf 46731190509573) (lf 46731190509573)) (node (lf 16577388695) (lf 14094180434) (lf 16577388695) (lf 16577388695)) (node (lf 16711885015) (lf 7305676349792728727578) (lf 16711885015) (lf 16711885015)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 7600842271570151194654) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 7453376393276635529224) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 7748524314949199642662) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 10920724719606218145800) (lf 9372026963314640552008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 9076707888363561631756) (lf 14564270279) (lf 14564270279)) (lf 1648386740367253550) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 927848735823216664) (lf 1089541) (lf 1089541)) (node (lf 1342104577880981547) (lf 725157614727577612) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478159274122) (lf 945846091231412238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372026984762365821102)) (node (node (lf 7526974222789667537028) (lf 7379472327789397770256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670225) (lf 1071945232335880218) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970819895490) (lf 747687708163620886) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1702428837122097210)) (node (node (lf 963870386419859607) (lf 7527055294175667142684) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622825) (lf 90169080446984) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 1125991177314582566) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 105014031999119) (lf 8043708244528061857822) (lf 105014031999119) (lf 105014031999119)) (node (lf 499761) (lf 78074720927756) (lf 499761) (lf 499761)) (node (lf 1712289) (lf 1126034058402283558) (lf 1712289) (lf 1712289)) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 878301994572759086) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898317) (lf 1125988426924900364) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232104534087) (lf 1126034056791670798) (lf 52232104534087) (lf 52232104534087)) (lf 16846315731)) (node (node (lf 113811198697611) (lf 7896161305839299887120) (lf 113811198697611) (lf 113811198697611)) (node (lf 133053390700724) (lf 1157518573862993958) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426780905495) (lf 1098969578610147350) (lf 65426780905495) (lf 65426780905495)) (lf 14020102025499227422780)) (node (node (lf 972865490711134344) (lf 8043618171436002656284) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911211163) (lf 6125012661583527231496) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 945866983428735050) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 1319057) (lf 7600977387255553949740) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 6125012663782550487052) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1098989373040967750) (lf 16577781959) (lf 16577781959)) (lf 3440993))) (node (node (node (lf 900812294652559497) (lf 981897981551394894) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637770743847) (lf 88521021014036) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439662223) (lf 135250937036820) (lf 122609439662223) (lf 122609439662223)) (lf 69826975031351)) (node (node (lf 114908697059469) (lf 9371729699350954491928) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 945864784204152902) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 945846092036718618) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881521099734106334)) (node (node (lf 120409073901723) (lf 8855419025868775440412) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 7748380183268449107976) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 1126030759733182574) (lf 6376087583) (lf 6376087583)) (lf 3375401)) (node (node (lf 127005875314855) (lf 8043618185729653817398) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167328839) (lf 1098969577939058700) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040943819) (lf 137454926381166) (lf 16040943819) (lf 16040943819)) (lf 3211639))) (node (node (node (lf 42334217805837) (lf 6198808649475800924176) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 765700457405693974) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 1071965570347876372) (lf 16174948559) (lf 16174948559)) (lf 9372058511608756486326)) (node (node (lf 10182981059645284720644) (lf 7600770212876601507868) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 2105588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 9076563780872066908186) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 990895282853224602) (lf 8043591150937750011934) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 9076689871766028861448) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 7748542329347709157414) (lf 778329) (lf 778329)) (lf 3408193)) (node (node (lf 92919941079177) (lf 137449759055994) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 135249326424076) (lf 1663051) (lf 1663051)) (lf 132507192090831) (lf 3309947)))) (node (node (node (node (lf 1409392645) (lf 878288799225069596) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 90170759151628) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241755211) (lf 1107975677817045006) (lf 6241755211) (lf 6241755211)) (lf 13577380161132323012656)) (node (node (lf 1171471) (lf 7600842263873569800208) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 91270472278054) (lf 11879702673) (lf 11879702673)) (node (lf 12544200349672429731860) (lf 945846091768283158) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 139105067032763)) (node (node (lf 31337759301653) (lf 6862999529118679597084) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638576050203) (lf 909801896485748744) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407855819) (lf 11409850410) (lf 138003407855819) (lf 138003407855819)) (lf 3440913)) (node (node (lf 8191075032088930599054) (lf 8855419026968287068190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564857) (lf 765688905285664780) (lf 1564857) (lf 1564857)) (node (lf 1892547) (lf 9224263843047671382058) (lf 1892547) (lf 1892547)) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 981891932828155950) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059301) (lf 90170759168014) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 1125982378402168852) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576213)) (node (node (lf 927837190414786698) (lf 7379400274593406222360) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1482805) (lf 11141390374) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8781415873493153955862) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884)) (node (node (lf 1269787) (lf 9371783744745506291740) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 747687707224096776) (lf 16845856923) (lf 16845856923)) (node (lf 8389369885) (lf 1107996570014367818) (lf 8389369885) (lf 8389369885)) (lf 3293467)) (node (node (lf 99517413499013) (lf 8043618181331607306286) (lf 99517413499013) (lf 99517413499013)) (node (lf 696393) (lf 747687707492532236) (lf 696393) (lf 696393)) (node (lf 16711999657) (lf 16376184902) (lf 16711999657) (lf 16711999657)) (lf 3539297))) (node (node (node (lf 13624254603) (lf 981901280086278228) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 93469293232148) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1071947978161569812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672243)) (node (node (lf 114908697043081) (lf 7822320290746845429784) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639127) (lf 134153707200582) (lf 12416639127) (lf 12416639127)) (node (lf 9076798001593970114710) (lf 1107975678622351386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056895)) (node (node (lf 981886983952629915) (lf 6862945487022662680606) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058221) (lf 9076545756577952743432) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 7305676356389798494246) (lf 6375989279) (lf 6375989279)) (lf 3195179)) (node (node (lf 126455515512999) (lf 8043735281518988918842) (lf 126455515512999) (lf 126455515512999)) (node (lf 963883583378350274) (lf 93467883945996) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15772246187) (lf 9224480053213180903534) (lf 15772246187) (lf 15772246187)) (lf 3342711))) (node (node (node (lf 9887797121271134789636) (lf 7379400270195359711248) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 131404458745999) (lf 10805755926) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 134153975185428) (lf 14027432081) (lf 14027432081)) (lf 1693423836756377656)) (node (node (lf 47830836387863) (lf 8855148809891132719132) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 630578715964833800) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 16375824410) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 34636696870935) (lf 7527109338470707314718) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 9076707886164538376200) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 9224281855247157641254) (lf 729121) (lf 729121)) (lf 3522881)) (node (node (lf 101716168335497) (lf 725162012505718792) (lf 101716168335497) (lf 101716168335497)) (node (lf 181424653697099) (lf 1126034056657453068) (lf 181424653697099) (lf 181424653697099)) (lf 140203907735727) (lf 3473789)))) (node (node (node (node (lf 11074084997) (lf 981891931620196380) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 891801246301208588) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241755149) (lf 91268994875406) (lf 6241755149) (lf 6241755149)) (lf 1153054011731607728)) (node (node (lf 43433863667727) (lf 7379508356586416799760) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686381) (lf 115459728089170) (lf 16174686381) (lf 16174686381)) (node (lf 134154915848402) (lf 1107975678353915926) (lf 134154915848402) (lf 134154915848402)) (lf 138004481663163)) (node (node (lf 48929945329673) (lf 7379517370382741323804) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107371) (lf 1107960283042840584) (lf 12685107371) (lf 12685107371)) (node (lf 9224371956933029675210) (lf 1125993376337838122) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 1318945) (lf 7600842277067709333544) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 1071933684510261260) (lf 1548465) (lf 1548465)) (node (lf 133056612319426) (lf 115460130095146) (lf 133056612319426) (lf 133056612319426)) (lf 3277139))) (node (node (node (lf 110511187370117) (lf 981891933633462330) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 909815644944941070) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 91270471270420) (lf 114912858267791) (lf 114912858267791)) (lf 136905641074869)) (node (node (lf 9346855575561) (lf 6420178589958019465240) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 891806195512819754) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631447) (lf 16375791638) (lf 122609976631447) (lf 122609976631447)) (lf 115457138711704186634616894)) (node (node (lf 50031738740763) (lf 7600977378459460927516) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 945846090828759048) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 134154512793682) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 98967590576260) (lf 8855337970971087274030) (lf 98967590576260) (lf 98967590576260)) (node (lf 696325) (lf 945846091097194508) (lf 696325) (lf 696325)) (node (lf 16174882985) (lf 1126034060549767238) (lf 16174882985) (lf 16174882985)) (lf 3285391))) (node (node (node (lf 11476885643) (lf 5829855753602429288464) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221931) (lf 115459526115348) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092016033906830) (lf 891806189405683732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204310421719)) (node (node (lf 15944596496389) (lf 7896161310237346398232) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292311) (lf 13557309514) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 91269800181786) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 33537051025429) (lf 7527046288075924013086) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 93467615510536) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 8781415882289246978086) (lf 17114587355) (lf 17114587355)) (lf 3326251)) (node (node (lf 26940786663433) (lf 9298140900131284402234) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 108861046964236) (lf 1646665) (lf 1646665)) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 9371648630159615164432) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 90170759266330) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 134156391399444) (lf 1728595) (lf 1728595)) (lf 16712114393)) (node (node (lf 1252047979033067543) (lf 6862945485923151052828) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 7305541231908302716936) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 765703207124287526) (lf 67626341195803) (lf 67626341195803)) (lf 3482023)) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 130851011411976) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 9076743931454231822374) (lf 1827025) (lf 1827025)) (lf 3342661)) (node (node (lf 11879653541) (lf 765700456466169864) (lf 11879653541) (lf 11879653541)) (node (lf 120410282221707) (lf 82472901722126) (lf 120410282221707) (lf 120410282221707)) (lf 131407411798191) (lf 3383707))))) (node (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 1071945231127920648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 765702106136264718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372026984762366017742)) (node (node (lf 112710479093893) (lf 7895918111459421437968) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 945844442769276954) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056162730178) (lf 738675011350642710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 69827377979451)) (node (node (lf 100066162573463) (lf 6715398554930970476572) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622745) (lf 738668413341253640) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 1071947981786038310) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 105014032031887) (lf 7600959365160463040542) (lf 105014032031887) (lf 105014032031887)) (node (lf 9371806279240076607646) (lf 1108019657879502856) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810593) (lf 137450094542886) (lf 1810593) (lf 1810593)) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 981891931754414110) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944579064422538) (lf 1071945231396356108) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 990906280989769868) (lf 130851414065166) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846348531)) (node (node (lf 113809185431691) (lf 7822320286348798918672) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308953269) (lf 16375906465) (lf 16308953269) (lf 16308953269)) (node (lf 65426781003847) (lf 7748380190965030502422) (lf 65426781003847) (lf 65426781003847)) (lf 9298289549712696230074)) (node (node (lf 119307280507017) (lf 7600896313666168111132) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325099) (lf 82472499068936) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956382669815962) (lf 134153707487302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375385)) (node (node (lf 1319071) (lf 7527055302971760164908) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 8781325796003048243212) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577847527) (lf 9224443987032766529578) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 900803498022609028) (lf 963882483530252364) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846771849111306380) (lf 1107974028549603342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122609439694991) (lf 1343508) (lf 122609439694991) (lf 122609439694991)) (lf 1135041812513849524)) (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 1107978977626996778) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068439) (lf 765702106941571098) (lf 135804653068439) (lf 135804653068439)) (lf 140204578824383)) (node (node (lf 102815008792731) (lf 7896161312436369653788) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 1125990075923906568) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 16510124150) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 161631833489447) (lf 9371900848231422787630) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 1125990076192342028) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136354878521512) (lf 16376283218) (lf 136354878521512) (lf 136354878521512)) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 137449758998548) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 1125993373518610452) (lf 7583965201) (lf 7583965201)) (lf 9372063017957968363734)) (node (node (lf 46732801187861) (lf 6862900449926877265948) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 134154512769106) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 93468823470106) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 103914386186381) (lf 8043564129339985739806) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 7748524298456525225992) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 108862791794726) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 1333096279248805896) (lf 88520216551438) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 13490512009) (lf 9224281840953506480140) (lf 13490512009) (lf 13490512009)) (lf 1648379043718479918) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 954870333587488792) (lf 872488965) (lf 872488965)) (node (lf 163830319906859) (lf 88520081440780) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 11007016974) (lf 1679437) (lf 1679437)) (lf 9372026984762097385646)) (node (node (lf 7527046280383705464964) (lf 7600833256674315042832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 134151224377370) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954113218) (lf 765702106673135638) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1702429936633724986)) (node (node (lf 117659959279767) (lf 7600842270470639566876) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622809) (lf 747672307484491784) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 891806195714146346) (lf 138003676356819) (lf 138003676356819)) (lf 3244303)) (node (node (lf 122606218043535) (lf 7896161313535881281566) (lf 122606218043535) (lf 122606218043535)) (node (lf 466993) (lf 1098956383799328780) (lf 466993) (lf 466993)) (node (lf 9445732885817342951584) (lf 7453376411968333201450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244363))) (node (node (node (lf 9740061028098951421956) (lf 927848737299611694) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1351112876781576204) (lf 88520215658510) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556295) (lf 90170019987476) (lf 61028197556295) (lf 61028197556295)) (lf 2056435)) (node (node (lf 113811198828687) (lf 5829873772398985314328) (lf 113811198828687) (lf 113811198828687)) (node (lf 16241836212) (lf 891803996489564198) (lf 16241836212) (lf 16241836212)) (node (lf 103367511432038939215151126) (lf 9076545764274534137878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664395965)) (node (node (lf 972878685320454294) (lf 8855274910680699322396) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001528610987) (lf 6272586614173472079880) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869853) (lf 13557334090) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 99517413531813) (lf 9298140892434703007788) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704884297) (lf 6272586616372495335436) (lf 5704884297) (lf 5704884297)) (node (lf 16577781927) (lf 9076707920249398837318) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 1117005970372755534) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 11007172628) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 137449960325140) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537923154006)) (node (node (lf 97316511015049) (lf 7379508360984463310872) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544570728470) (lf 13288874054) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061571222) (lf 11007115290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099733975230)) (node (node (lf 120409073868939) (lf 9150566931048665137180) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107373) (lf 91268592222216) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 135256306122870) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 127005875364007) (lf 8043681238323460374586) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 9224119711366920847372) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 16510779510) (lf 16040943787) (lf 16040943787)) (lf 3252619))) (node (node (node (lf 9887652997286160605188) (lf 6420169578360718196752) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015105872015) (lf 891801246972297238) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 134153706717204) (lf 14027448465) (lf 14027448465)) (lf 2039929)) (node (node (lf 10182981059645553156100) (lf 7822131141761518780444) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 16510099574) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 8781541976481743814682) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 990895282853224588) (lf 6863008537417445982238) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 9224263824355973709832) (lf 8523341871) (lf 8523341871)) (node (lf 778321) (lf 111061815083046) (lf 778321) (lf 778321)) (lf 3440961)) (node (node (lf 11342766245) (lf 725156514947497992) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 1099009160358248460) (lf 50033081294923) (lf 50033081294923)) (lf 132507192090799) (lf 3342715)))) (node (node (node (node (lf 106501) (lf 878304192388087836) (lf 106501) (lf 106501)) (node (lf 102815948431499) (lf 141298251169804) (lf 102815948431499) (lf 102815948431499)) (node (lf 5167996941) (lf 1125990076326559758) (lf 5167996941) (lf 5167996941)) (lf 1657395039200477232)) (node (node (lf 25840603766799) (lf 8043564121643404345360) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 93469495533610) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771155) (lf 11007082518) (lf 134704738771155) (lf 134704738771155)) (lf 140204578791611)) (node (node (lf 48929945346069) (lf 7379508363183486566428) (lf 48929945346069) (lf 48929945346069)) (node (lf 67624193450027) (lf 9126969352) (lf 67624193450027) (lf 67624193450027)) (node (lf 120410684874907) (lf 1071950180809293866) (lf 120410684874907) (lf 120410684874907)) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 9150566932148176764958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564849) (lf 891789696731086860) (lf 1564849) (lf 1564849)) (node (lf 1990891) (lf 111062083518506) (lf 1990891) (lf 1990891)) (lf 3162451))) (node (node (node (lf 92918464454789) (lf 927848737836482614) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 747686058359308302) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 90170288455700) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576181)) (node (node (lf 927837191354318991) (lf 7526974227183351070744) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 169328817668149) (lf 1071947981584711718) (lf 169328817668149) (lf 169328817668149)) (node (lf 119311441649815) (lf 1098971777633435670) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 32437673631771) (lf 7527172387765978988572) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001260044443) (lf 765702105733611528) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853205) (lf 1126010968523882570) (lf 14832853205) (lf 14832853205)) (lf 3326235)) (node (node (lf 98967590600869) (lf 9297996778346138517550) (lf 98967590600869) (lf 98967590600869)) (node (lf 598021) (lf 765702106002046988) (lf 598021) (lf 598021)) (node (lf 15503794345) (lf 137452242026566) (lf 15503794345) (lf 15503794345)) (lf 3211631))) (node (node (node (lf 10403045515) (lf 1117009268907638868) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 141298653020180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 134151558971412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204444672215)) (node (node (lf 7674566190327676371080) (lf 7896107267041817853976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16577405111) (lf 1107994370789785670) (lf 16577405111) (lf 16577405111)) (node (lf 1777753) (lf 1125990077131866138) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 981886983818403978) (lf 7379454321087469649950) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685058205) (lf 9224119709167897591816) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 7453250308979743342630) (lf 8523603999) (lf 8523603999)) (lf 3244331)) (node (node (lf 126456052383911) (lf 8043744288718243676218) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035941177416278210) (lf 8781415867995595816972) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1126030764498567338) (lf 1126035163148402806) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375481))) (node (node (node (lf 95117487743115) (lf 7600761199080276983824) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 134151224344598) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948553) (lf 1107996566926999572) (lf 16174948553) (lf 16174948553)) (lf 16712130805)) (node (node (lf 47832447000599) (lf 9150296715071022415900) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 5682227753418909384712) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 1099009161297772570) (lf 67626206978075) (lf 67626206978075)) (lf 3350935)) (node (node (lf 52228882915351) (lf 7600896314765679738910) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 8781596009781667708936) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 115459861659686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 12416524455) (lf 725164211529007112) (lf 12416524455) (lf 12416524455)) (node (lf 181425459003467) (lf 90169483100174) (lf 181425459003467) (lf 181425459003467)) (lf 132507191861423) (lf 3506557)))) (node (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 909815644810723340) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082829) (lf 7453250295785603809294) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691)) (node (node (lf 1215997190170869775) (lf 7379517363785671557136) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879653521) (lf 1343521) (lf 11879653521) (lf 11879653521)) (node (lf 134155184283858) (lf 1125990076863430678) (lf 134155184283858) (lf 134155184283858)) (lf 9372081034555501134042)) (node (node (lf 84628054252200188107210772) (lf 7527091322972686172188) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 1125974681820758024) (lf 12685107355) (lf 12685107355)) (node (lf 8191345281055680184474) (lf 909835987386449990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277077)) (node (node (lf 270367) (lf 7379517376979811090472) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 134149813993484) (lf 1548449) (lf 1548449)) (node (lf 1958119) (lf 130853293113386) (lf 1958119) (lf 1958119)) (lf 3293523))) (node (node (node (lf 92919001391241) (lf 927851487487967304) (lf 92919001391241) (lf 92919001391241)) (node (lf 6936768500368374268044) (lf 945844441963970574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 93469494558740) (lf 131405666967695) (lf 131405666967695)) (lf 139104664330421)) (node (node (lf 82208726765350394861289480) (lf 6862900447727854010392) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443220149) (lf 909820594022334506) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164807) (lf 1099009161029337110) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186097745982)) (node (node (lf 1270046982769180699) (lf 7822338307344378200092) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124061) (lf 11006967816) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 1108000968060878930) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 1368103) (lf 9371846805035894243374) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270788) (lf 11007000588) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16711753897) (lf 16376217674) (lf 16711753897) (lf 16711753897)) (lf 3309935))) (node (node (node (lf 13624369291) (lf 6862873421732043227152) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 1318932) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465229) (lf 909820588183601172) (lf 5436465229) (lf 5436465229)) (lf 140204310323415)) (node (node (lf 29139004497941) (lf 6346391615862070296604) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577454263) (lf 1071967772794011722) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 8781397861293667696666) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 51129237069845) (lf 8043555122140730982430) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 8781415865796572561416) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 9076563787469136674854) (lf 14967070879) (lf 14967070879)) (lf 3391789)) (node (node (lf 31338833174537) (lf 9371927876426256826426) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528713) (lf 1098987170125365260) (lf 4899528713) (lf 4899528713)) (lf 62129856700463) (lf 3473785))) (node (node (node (lf 112709673787525) (lf 6346391609265000529936) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 747686059164614682) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823237144659) (lf 1108016358136594452) (lf 185823237144659) (lf 185823237144659)) (lf 16712114361)) (node (node (lf 1252047979033116695) (lf 7379454319987958022172) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 7453115184498247565320) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 891803996690890790) (lf 67626072694859) (lf 67626072694859)) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 8855274911780210950174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 16375676936) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 9224317884044176670758) (lf 2105567) (lf 2105567)) (lf 3162439)) (node (node (lf 101716168319113) (lf 891801246032773128) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314800843) (lf 738675010813771790) (lf 129207314800843) (lf 129207314800843)) (lf 140203773452495) (lf 3473791))))) (node (node (node (node (node (lf 1597579) (lf 981891930814890000) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1107974028146950152) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 891802895702867982) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762366017710)) (node (node (lf 112711552835717) (lf 8043492064049366286352) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703017) (lf 1157540563290570778) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739748034) (lf 8781343815899115896854) (lf 981902380739748034) (lf 981902380739748034)) (lf 68727731871803)) (node (node (lf 117658348617879) (lf 6862972507520915324956) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622837) (lf 1098956383530893320) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 134151560003622) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 122606218076303) (lf 8043681222930297585694) (lf 122606218076303) (lf 122606218076303)) (node (lf 516153) (lf 1126034056389017608) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 9076870032243798425638) (lf 1777873) (lf 1777873)) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 927848736896958504) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 134151224262668) (lf 1417261) (lf 1417261)) (node (lf 120960239378572) (lf 16375726094) (lf 120960239378572) (lf 120960239378572)) (lf 16577880275)) (node (node (lf 113810124972175) (lf 7600977371862391160848) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308986039) (lf 137449960644730) (lf 16308986039) (lf 16308986039)) (node (lf 47834326425623) (lf 91269531746326) (lf 47834326425623) (lf 47834326425623)) (lf 9372076526007534436538)) (node (node (lf 119309428007049) (lf 7822257242551085383708) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325083) (lf 9076473698983914684424) (lf 12819325083) (lf 12819325083)) (node (lf 6241869909) (lf 1107994370991112262) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 1319069) (lf 8043618180232095678508) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 1098960781845905420) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9224480015829785559082) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 900812294115631236) (lf 954876383787122766) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846773498580074636) (lf 1125988427059118094) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717199) (lf 130852890460180) (lf 131405532717199) (lf 131405532717199)) (lf 2023543)) (node (node (lf 79724190736521) (lf 7379481339386699038744) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1125993376136511530) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 891802896508174362) (lf 135804116066455) (lf 135804116066455)) (lf 140204310388927)) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 6272640657369000624136) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 16778559610) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 161631833538599) (lf 8043618184630142189620) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 6272640659568023879692) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355549610152) (lf 16376512622) (lf 136355549610152) (lf 136355549610152)) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 8043465042451602014224) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904783) (lf 725164212468531222) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 909835981346619412) (lf 14027448525) (lf 14027448525)) (lf 9372063017957968363702)) (node (node (lf 10182836931263069331460) (lf 7379409283991684235292) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802505322647) (lf 1108000967859552338) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 8781415875692177211418) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 121506572230797) (lf 8855220868584682405918) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309039) (lf 108860778528776) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 8781541983078813581350) (lf 14966972575) (lf 14966972575)) (lf 3350935)) (node (node (lf 97318121824421) (lf 10805583892) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 130851279847436) (lf 14027399305) (lf 14027399305)) (lf 1648386740299874350) (lf 3244411)))) (node (node (node (node (lf 1409359877) (lf 963877532842246168) (lf 1409359877) (lf 1409359877)) (node (lf 163831125213227) (lf 725162012774154252) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436448843) (lf 1071946880798015502) (lf 5436448843) (lf 5436448843)) (lf 9372022478413690945710)) (node (node (lf 7527046286980976582794) (lf 7379481334988652527632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 1107974029354909722) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 891802896239738902) (lf 1744981) (lf 1744981)) (lf 140204713140459)) (node (node (lf 1253401) (lf 7822203199355556839452) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 765686706262409224) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 909820594223661098) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 122608365592727) (lf 8043735266125826129950) (lf 122608365592727) (lf 122608365592727)) (node (lf 96718788214909369626001440) (lf 90169348882444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925351) (lf 108863060230186) (lf 1925351) (lf 1925351)) (lf 3260747))) (node (node (node (lf 9740205152083120300036) (lf 954870335063883822) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390292645) (lf 725162012908371982) (lf 97318390292645) (lf 97318390292645)) (node (lf 43435743043599) (lf 1071939182068416532) (lf 43435743043599) (lf 43435743043599)) (lf 1990867)) (node (node (lf 783713206245908618) (lf 6198808653873847435288) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16241868980) (lf 909818394999078950) (lf 16241868980) (lf 16241868980)) (node (lf 119311441748167) (lf 9224119716864478986262) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975676)) (node (node (lf 7969822190145161576584) (lf 9150422815860589019164) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550758555) (lf 8781343808202534502408) (lf 12550758555) (lf 12550758555)) (node (lf 6241820701) (lf 1071967772995338314) (lf 6241820701) (lf 6241820701)) (lf 3244315)) (node (node (lf 95119098552453) (lf 7600878309163263246382) (lf 95119098552453) (lf 95119098552453)) (node (lf 630857) (lf 8781343810401557757964) (lf 630857) (lf 630857)) (node (lf 15503777959) (lf 9224281872839343685702) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 10403029131) (lf 1144027568137027662) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 17248321556) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491791) (lf 765703198936973332) (lf 131406606491791) (lf 131406606491791)) (lf 1684412239320891446)) (node (node (lf 114908697059465) (lf 7379517368183718068248) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 1071965573770756166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 1071946881603321882) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099197104318)) (node (node (lf 837756402579759242) (lf 9298140883638609985564) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685107357) (lf 8781397851398063046664) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 137455329378426) (lf 6376054815) (lf 6376054815)) (lf 3457321)) (node (node (lf 100067236446375) (lf 8043708259921224646714) (lf 100067236446375) (lf 100067236446375)) (node (lf 127008023109831) (lf 7305676342096147333132) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 16779214970) (lf 16846250187) (lf 16846250187)) (lf 3277175))) (node (node (node (lf 9887797112474236461060) (lf 6641530507245635469328) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131404458746023) (lf 909815645481811990) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 1126008766681628692) (lf 14027432137) (lf 14027432137)) (lf 13872528070710259286072)) (node (node (lf 1237015) (lf 7895918118056491204636) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 16778535034) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 1098987171064889370) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 1302559) (lf 8043600158137004769310) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 7748542312855034740744) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 8781559997477323096102) (lf 761945) (lf 761945)) (lf 3473729)) (node (node (lf 97318121824393) (lf 725157614459142152) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 9076870017950147264524) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203907735783) (lf 3391869)))) (node (node (node (node (lf 172037) (lf 918841536836894748) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 747686058225090572) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132458688525) (lf 7453232281387094294542) (lf 51132458688525) (lf 51132458688525)) (lf 16175194321)) (node (node (lf 43432789811215) (lf 8855220860888101011472) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 108862658322502) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 1071946881334886422) (lf 134705007206611) (lf 134705007206611)) (lf 140204578660539)) (node (node (lf 31337759301641) (lf 8043591149838238384156) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193450011) (lf 1071931485487005704) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 134151828439082) (lf 138003407855771) (lf 138003407855771)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 9298140884738121613342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 945832893064839180) (lf 1564833) (lf 1564833)) (node (lf 1925315) (lf 8781559999676346351658) (lf 1925315) (lf 1925315)) (lf 3195219))) (node (node (node (lf 110510650499205) (lf 954870335600754742) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059277) (lf 765700456868823054) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 747682203089190932) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028053)) (node (node (lf 927837191354310794) (lf 7822122132363240767512) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622757) (lf 1107976778603741222) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 111060741341206) (lf 122609976631495) (lf 122609976631495)) (lf 69827243729007)) (node (node (lf 50029859676187) (lf 7822320292945868685340) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 891802895300214792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 14094205010) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 94569275629700) (lf 9371783754641110941742) (lf 94569275629700) (lf 94569275629700)) (node (lf 696397) (lf 891802895568650252) (lf 696397) (lf 696397)) (node (lf 16712081609) (lf 1099009164250562630) (lf 16712081609) (lf 16712081609)) (lf 3244399))) (node (node (node (lf 11476787339) (lf 981902379597906006) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 108862456250388) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 1107976775717404692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672183)) (node (node (lf 7674638256168252850316) (lf 8043681219631762702360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 1126008769299300422) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 7453232287984164061210) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 981886983952621706) (lf 8043537107742221467678) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091061) (lf 7305676339897124077576) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 7748398214159633039398) (lf 14967070935) (lf 14967070935)) (lf 3260715)) (node (node (lf 126456052433063) (lf 8855419042361449857082) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575462789314) (lf 1098971776962347020) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1957999) (lf 3408249))) (node (node (node (lf 112711552835723) (lf 7822122127965194256400) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 1107974029086474262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 15972810772) (lf 14027399313) (lf 14027399313)) (lf 16712130777)) (node (node (lf 47832447049751) (lf 9297870667660967264284) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 738667313829609480) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905947) (lf 1108019659087462426) (lf 52232909905947) (lf 52232909905947)) (lf 3416479)) (node (node (lf 34636696870927) (lf 7822257243650597011486) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 9076743914961557405704) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 8781596026274342125606) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 11342766217) (lf 90170759118856) (lf 11342766217) (lf 11342766217)) (node (lf 181425459019851) (lf 134149948211214) (lf 181425459019851) (lf 181425459019851)) (lf 140203773485263) (lf 3539325)))) (node (node (node (node (lf 90169349832837) (lf 878304192522305566) (lf 90169349832837) (lf 90169349832837)) (node (lf 1053944579064430763) (lf 945844441829752844) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121509793849485) (lf 93468018163726) (lf 121509793849485) (lf 121509793849485)) (lf 16846332147)) (node (node (lf 1216014783430656015) (lf 8043618164838932889616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686377) (lf 1343649) (lf 16174686377) (lf 16174686377)) (node (lf 134155184308437) (lf 6272640665065582018582) (lf 134155184308437) (lf 134155184308437)) (lf 9372081034555501134010)) (node (node (lf 84628054252200188107210760) (lf 7822239228152575868956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 738672811387830280) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 945864784405479494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211543)) (node (node (lf 270365) (lf 8043618178033072422952) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 1107962482066096140) (lf 1515697) (lf 1515697)) (node (lf 2023655) (lf 16375955498) (lf 2023655) (lf 2023655)) (lf 3342675))) (node (node (node (lf 110511187435657) (lf 963880284506996808) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580123812) (lf 10805690382) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609439695047) (lf 108862657576980) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982863572)) (node (node (lf 82209907356971112272592904) (lf 7379409281792660979736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443154597) (lf 945849391041364010) (lf 16443154597) (lf 16443154597)) (node (lf 118211661586583) (lf 9224443976037650251798) (lf 118211661586583) (lf 118211661586583)) (lf 115457138711701987074490430)) (node (node (lf 1270064574955225115) (lf 7896125283639350624284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107771) (lf 1071946880395362312) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 1126015366570393682) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 30239724216359) (lf 8043708253324154880046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1071946880663797772) (lf 1630279) (lf 1630279)) (node (lf 136355549855944) (lf 1099009164518998090) (lf 136355549855944) (lf 136355549855944)) (lf 3342703))) (node (node (node (lf 13624500363) (lf 7379382255796850196496) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 130852689133588) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965263) (lf 11408850964) (lf 7583965263) (lf 7583965263)) (lf 140204310323383)) (node (node (lf 46731190542357) (lf 6420178592157042720796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282290327) (lf 134153975898186) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 1098969578878582810) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 33537051025421) (lf 6862972508620426952734) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341815) (lf 1098971776693911560) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 9224137740059081523238) (lf 14967038159) (lf 14967038159)) (lf 3359023)) (node (node (lf 10920724719606218145800) (lf 8855365006862502707272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 8781559983183671934988) (lf 14027399367) (lf 14027399367)) (lf 69826438094895) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 6862900443329807499280) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 765700457674129434) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 185823505580115) (lf 135256305745940) (lf 185823505580115) (lf 185823505580115)) (lf 9445854497302812229816)) (node (node (lf 118208171548823) (lf 8043537106642709839900) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 1098955284019249160) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 909818395200405542) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 9150422816960100646942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 137448081276936) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 130853024677926) (lf 1826977) (lf 1826977)) (lf 3211591)) (node (node (lf 12416524453) (lf 909815644542287880) (lf 12416524453) (lf 12416524453)) (node (lf 120410416439435) (lf 8781343811501069385742) (lf 120410416439435) (lf 120410416439435)) (lf 140203773452463) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p28229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a3f4c7bb0fd13cf635b87ed0d1937be1268dee9e770f2c79ccde70ea53cde03d82469c5338a40e34f2b9e560f2a3dbc7cd0f6d3cd627e8f339c0e0fda798c4ff1c453cbe35b868c9e5b140c1fb4f2b8f021adc3e687b70bcd3ca62148f129e4f071c792c6ef0e8d3c8e16f810c9e43000410887550dd13c7e2538f129e3b1e141e54e498d1a39242404f1b8302043278cc4ab1e251d6e3ad868d0ece1fb2375c6b70bce1bac3db4f17838e3c5616382b09e270f2c3bfc0010efe1f943724ea18fca3a823cec7a50f3a1202788c6b70bcd3c3e0c080b69c631e2c2f387b58fca1ed24b3ce31038d225e2ec8897012e259a3a0c7e505621d0416381c69e1b07ac0db49ad934e1a144d64dfd9bfa083a4f0c891114e026c441489593be221c04d889493bf025c04c8964937326e44f085db13bd228e4b088a29c0b05c4386c0a1000238143864f0b833e037c17a81208c6718cc2cd4f0986b205b2783c55b0da13c162b084c89e0711bc29b858c8c271b643094f0188ee035a77fc6dd060e18e433f416d834e05b277ec2131d493bee14c8242847b0e9415b823c9df318a42464ef786921aaa080c10105fe3bba77ac4e10abe11a42c64ef38b5e169c13e47398aea1ce40bf4e3d800238f409e471585f213742ba871502393bc602984049ddf13940964eed848e08723a4c74903893bae131822485ef0bdc0f24ee98402011a773c05301153b9606f852f02c51c5e3d8871693bb0a3423280c0933318744c1c59f0b35254625f8106926718742cd43d9874e16841ec48f993062544499813b11f1260e4cc8983026e2772771c6211dc30e9c2d0859a933304e409a89989dbf0c641074edd8b4e181276dc3310a3d3b6624184989daf017c0044ed580ae00223e2c1df0e561d3e3e2874e82c706840b147298fb61ca2769c76d071d1fc62ce85c08f97068409080c50f831ca43ed87128ecb1fec3b2472d8f621cb23b1c05900111ce639387a68e2b1ca43ed87aa8df71bec38a47278ff61ce20b1c1210e4e058a3aec7e50f9501d603a80088e6f165431f47198aea19cc37c87aa8dff1bfc38c46f78f821d7215ac6f70ec60ad2393c7370fe21c9a3e1c6fb0f853b4600c82469d9f00740044ecd80ba00223f7c7f10fdd1de63d287788b6b16d42cd460d835a1702305c60d0b1e182a765c62d06660ac2701c6231c053b2602a81569d8f12043cdc0010f361eec3764ec58b4a1812761c333029d3b062d38e4c9d7f06040a84ebd8eaa1e62717c00100621c0437147e3805e1cfe39f87018fc61c023a4c7491c5e0f2275dc4bf1c993ae602a80089d6f13f423f4eb58db615942c64eb3852e06b41024eab88d23aaa0b5c1a702d53ac631482b08ce315d433887aa9d5f013c0ab4ead8aea1aec3fc87a69d573a7c1f44ea9834e0d3c1b883a49d4f187c2cd4ea5851e090a751c04f00113a863bf83c88afb15f42bf83a4949f293c52683a48ed71dac1c74985890e1224315852092c3261404c809712c126164c2809513713a4e749838e9d3f0e9c0044e9d83e20baa74dc629055d3a6602780888fb3189433247af8dfe1eca338c6710df31be43ec47a18fe21e8237ec6fd0f5e15d274bcd27094e34f274ac57908a53a4e3b487f98ff61fe238fc7e50e3d3a4669f84ff1a693a3e0a18e8d8f321cbe3e6872e9d170ca416c8e898c5a0ac250aca1514260e92743c29706a606b411e4e858c4a166a741c61f1d0317442cd4e7f8b5e166a73ec353052e0e92094c1a9025106460d2819095572aa455583a49c37386c38f47578e621eec3ab4a5594a629541d24e7b8b52075a73cc4df0a7a127a097c1a909de04ba73bc1a506ea0642385c70b0fca1e2a73ac3f51ce71e343cc4e718e6639be3d287ea9cdb0284735ce5f0f0139a66ee878a9c3f129c70f83c89ccf169c2cd4e658ba6166a731c5cd0b35398605087431cbf1f343864e5d8b960ea472cc6291cb1396e1d485d3081539662d2859a8dcf0f1c3bf86e70f160fca72bc3ab0011394e2e88e529cab172c2cd4e5386620892728c5c90b35393e2ce86c10cd539361d383d887a30e9c1e846bf8da61afa725c6d90c260e3c3e187c50edd1f063f887c09c931e643f3c7cd0fcd391e0288235011137f66fe83f49c8b1d14390c7bb0e4138a671483c68f0b1e943c246f58e92120437a879e9c8709341084e41802638fe70c80011c7b38143974e3b82de050a71cc6f50eb51bc63ac86ef80021bc43774e3787ee38d66fe82109c671bd43a44e318e920f2c717c6f50f0d38b63f2870a9c5712fc0864e298f0a1e943a34e278efe1b9c3c583f69c4b16742cd4e23894a38861e58e1f890238763bf8e1b8fca1e5a3c6c7cd0f191e56316859a8eef1ddc3ca471b8fc61c6a70cc1590281385e3d2879c9c2b1eec3cd4e1383b20712708c24f0419383e12981c69c1b056400980ec9c17002410a81ba8e0f1f8c3834e0987ea381e000878d1c0b1f343744e038dbe1b7415f86409c0337ec1fb4dff8756166a6fec7591bf71e943c84df9885a37de1fb8df5879637ce6f3878a8eef1f8c3bb4df1809a031c0594def844e08326f6c04d001137ae6ef82109bd31d641084de78fca1dfa3aac7cd0ea91bae0e386eb0e8537962cb8595097e12326f1c24f1bc337640e38ddf8ea637763f287409bb710b41e54dd9849e08426ebc24f038d) (q (ReplayFast.packedGroup 6 0x3e6e7cd80a092db25e44b680f51179415e02f8222a0ab01f406c505380be0892828c235003a06da827c04d04853c3600d8f0c8c9b1adc326504d8852259a825c17101411d6e3ad8210a09306cc1575047806e0362822c7ef0ee1410e02a814f00f202ba820c32f044940fe0578456a07b3c940e2503b9e72083281cc2a303751ff63e187fca06f07ac0e9438d8c061b420d1c1a30f521e9c37d872901860e3409050358a6a1482819c2950c3540c613c827b05220752817c37f032d01060208309026140b627384df07a140ae315851709151dfe3bf83c6a0530f6c2e14de1855e0ab418782c71bc1409e00d82011fdd409605b80b120470a4c06c5021885a0fca80fc56508a140762548f78a037187c7f05019821a405e082901589ca04c2809c6ab0fde1daa808c30f201f1bc4107407382b201cc38486e8a01b145c7dc4f7f844e3dfa805c4290c1d3a8e1d58ea2a0130eac75c50078dda1cc409f5005832a02da801c353051e0e92800c5a707a93ffe353869f0a723f22510ca21143e0e92543ca87150a0e927fec61f0c7a1a927fdc3a70f293fe6378820c9fef13240834f6b8c5a0aec7b54fe389563f8a7fac30509d604b27f9c29b0c353fc63e787449fdf0afc0dc4fe58b463f927f6c10509ca13227f5c1d9058e07127f4c4a507913f9e23583d49fcb07b40e94e939d261af27f1c2cb1ef13f8615f82ac9fbf0b040dc4fdd803a37b27edc20107ca170a7ecce070efe3eea7ebc01116653f566fd87d09fa716841ea4fbb885a376c7dd83f6961712fc75d83d708d22c2a7e8c0110dd12c2e1eb8fb907c61432048c011002e2c2a047c0910006023a7e7c62b09161224257850c9f9b1a9434f837d0db53f2e353869d06a21aca2e3c1c90b8d3f261ab86b29f8f0c0433f4fc588720f7c1ea4fc38b3a37fe2e4862b1bfd3f0612481c69f7f0c3c3534fbd8c560f7c1f1850d1f72122c25b84970b193eee27984a11f711436283850d0b193ee6315848c9f6f07d40e94fb58b4607d416b81d49f6717243ca4fb1801e1bb27d7c42d07e61e2c7d6cde71bb53eae238861a9f5311ac30d4fa787ee3e96739847e9f471ad43284fa18b46097c7cfc1f103a53e760a881a702ce163277bc4ff1ded3e6e38787589f3319fc2e04f978f3611f2351c29304ed1a8635185950d413e567bc8c469f2710b41e14f918596071a7afcf5f07e91cf639e838e9f1f10a40b780b69f1b10a46fb4f8b849a071a185c5c30b7e0c2c7c4c4e30cfd3c561878f149f0f004c3774e678c5a17241d38e669f0b13cc1fa4f83849a08327c0c0c7008d3dfe0ec81b69beb10bc6fa83f29efb0f247bdce1d08f93de6088800f1eef03ec39086ec9eeb1bcc7b9c79307e53dc600786f29edf01547b6c181015d3dae18f82ae8faf1f5c3f786aa9e7f16a412f8f0b83ce074a784c37b03313c1e00786ee80e302ec0384f0180222c7a77ec3f7094210a47264ef989fe0f541eb842909423bde1fb8e730f9939d627f8e750f993bc613881d29dcb18b416f82b09d4317241d385a71d4d39f637e87fe930b0afc44bc62d06660aba3f2ce1708f91f6e75086e48f9b13fc24047bb885e0f2a3d9c65109021ad427986a6847b0d4c11e47158bbe225a0d0c1a10e291ec61d589848f5b136477247ab80ba3cfa3d2c4d91e151dd636a8ef68ecf0c0c73e46738dae19ca35dc6d30d751af636986bc817b068c05e40bf834602fa337c6d70cdd03160d180c48183068c06046158db21852090c1a1024104760d0811c823f068408f46ab8daa1aaa3b0c7750ec11cf63d8873c8de71d9c37947358ece1cd2391c7670e451c163b387048e671e9439947a38fb61e8a398c7bb0e611c763dd871c8e131f3438447038fca1c0a2bac7b30ae91ea63d685748f4f1eac2ba47718f5215d23b7c7a70ae90e3e3b8838e8dc71dbc1c740018dc60002379c6f300011b96372800082fb06740be40c38346030a0bfc19d02fd3bbe0418f088db71b6c7834eb383563c0272dc3ab1df1391e0d48eee93bb0ea477847af869a3bf2370c1a313b91b7e1818eb28dbb007472340d98356036206ac1ab01a9035e0d580d6880f0ea42034199834a06620cac1a50329186e370861a89130eac24444878756121a242c3ab09090f5e1d383d687a70e9c1e943d5874e0f52245c3ab091512361d5848c88070ea4201440b8752102a098c1a9026104ae0d4812a825b06a4096440587521012204c3a908111ace36e86b28da31b6c368467f8dbe19fa0c9c1a50325065e0d281968d9f1b6c36746cd8db61b32365c6db0d951ac636e86b08d5f1b743574101835204023b6c05f1cb5078e0f1838f0eda1d363ed874c8ee70e3c2ba87af0ee53da62a184208ed31da41c74f67871e1dd43b94f65830202c27b1c04d018e0232764c1811d913c3e02a8f0e9ec30fdc7afce730901116e25284fd1c41115612982511aa509fe22d857b08a909e613c839504fd1fee310859a8ebf1fec3af4f5d839217027adc05704c602da775c0571dd53d662e88e6f8c56166a3c8c68d1cde1e42376c6ed00013d5e13181d69eab098c2cd82a703ad3d4e02b8f51801600227a7c057016d3d3605d809e9e9700647514f498a0211fa7a3c2c70942259a387c7a50e1d3d1625583ca9e871404240403980720412374c6e900013d06320849e9e7f145420547cf8f76) (ReplayFast.packedGroup 6 0x6ac0d2893681bb06ac0d485e9009627b450b83a1072e007c484889d01ba0bac2cf85c50cea289a06ec0dd113617a40d581a90096007c0d28107114a234c07288cd944e0afc46648a58b12161476c489b8352069445f8003034e054446b8137142103762f481ab0352012c4f68a17003e24242c481a50b0a037c06e8111141e041c250889b004a26843a48499097e286a44dc58903561614452889b057e127a44ec1ab035226744678025113924260d281a9058e041450782cb145218a4156873f857e289a2f4ca17000a15fc1d081a5073a0e5c0d48a0d0e7e0b1c0828a0f059628a431482ad056206c4162859f133219d433385bf0bd21a5634a86ce8e7f076400181ab034a06a4484885f117e1cfc49bc249012a02bc505473f80160e841ce83a3072e1cfc48dc9ed122b006c50a473f80621cfc0e0490983b216241d081a5073a16141d183970352037c06e8a15003606c44f689c9022212645078107094212fc3a48a1a91fb00842c483a1035606940d38585074606a443988b3004a23f4484824912360b1c0e48205142e06c40e08a0d122a1d1c08880e10f0a283c49b81070932128425f83c91435246e0d481a7116606944738105123603c45074909834e069447381ab10e6000c0578909012a282a8a3c7030dc94516316831f0d3d450e17f81d4a2830c0c17d81d49c0714d42ab8e02a27f0c741d2513d80aa0604764913b829e44e629d816c910b0f941ea46318b82170c27683070c6218a433f4865910a03c44325137955e0b2c5375135821a041427284c90c5e0916156834b05610906120839b048944ce2178f12a263012402184e108ee16323e0c28d08ca184a269c2f909ba047c3e080c2899f134c2bc84cea25f0eac1d383a90abe114c2c384c8a25b02541b5817ea2570e9c1d4846908a544a617c866ea24f15a40cc51258c5e449c1588e779cee0dd40cb84bb2249449e317837b2166065c892c55d0919448e2ca858f2243075c0ea82ad05620dcc1488303057a0e9211dc4e709be0f5a11cc23904760e9288fc37d0ac21984368511d80b2110c203511b9c9a182430585c912013bc62d48ef0a233168c2e151178b96111c20342e585ca075a88ac4a708f9444e0f5801b0b463f940dc8f0d222307541bc82fb1541443e84c8e4d09c21332886c6af0d6615dc29c86d10d4d442e1c18569032d442629c86b0a20f06c40e951058442000c0db510384460894119822f04c20e92880c5a303da0c040ea421384263f92874c23521d141c62cf9070a1d30884111907b21d143fe2ad86970d9943f62e9837906e2414a1c6c381071943ee35086a70c3e1aca87cc56521ef0df436650f586ee1b32879c5d3219a1db4878c3d51c9a3c0e2ab8f02a1df158c81750e9803a08d482890df21d206ea7d3c4fd1f4d411682286aaa1d30d2c87450ed8b9a0882875c5d320ae08841b990e985220e92873c54302d943962a0816ca1c7006c0fe81b6a1c3006c0fe81b8a1bf08d400e9051060606ea86ec4df09a1436e2b18196a1b31cd43c950d7817600ba86ac01b03d64342869c5a904e2075a868c1b706a606e2867c1ed0b460752866c05f080d432e2b286cea19312f4335438d8aca0e32863c309020943160f981cea18716bc0eb4f6189fa3d82860c5131f7142fe112834d044142f60fb81d29e07138478150bb88620fda3dcc7cf0f7105261a7814902d542e602f85d30b5e414c0e9822106e242de17e90b0a16b08948588220a1670dec081856303311c2e1fb870b0141415e2e99056a1630a5c1a683a4a15f140c34650ad83da168c2e250ab83a6073c2c78371044942a61e6845294d329a44f990a1835606a485050a7942e418450750a594fa056452850a180364282830c1a503524182851c1a5034e0cbc0a750a183d6010a84fc263015d42760ec83db009538862538e2091b30e741d1823e918306ac0d281a911b2219404b88c0a13718bc24450998b5e0f5273dc2651cf5425e2b181928e4703f41e587230f0d425626f90938abe1632848c6970561423e0058de70e0637741e48031038a128408782c7021142362898408a11718b4157508986ea15740a581949e6f0a6479b50878c5a0ab27b1c04d018e00647b1808b20bb0d640b540d581b20354149905ca10b19647e3508389be120c26650138b92167475345738ade15c42b9868506ca404a480c56106fa1984366488b9202019c035888a920324040348872a1030a8406c507f8bda186a2d8c61b0d6216c42e4907d9d4e1aca31ac63506ae166c2e486b0a0f7014411083730445400e29b853d09152a8655090029f7b2a847de4b0b95422c2a7cecaa11f393f3e5508fce8a1b2a842864f0395423c0a77acaa11de908f6550823c8ecf2a843b34ea995423aa22c6caa10b190e9655083a4878712941e1507989e610a42055077a0d2265a4dbc137126126d64da89b70d0626ca306c60d047d1ff63fe8612a0eb110c2054ead8aaa0dbc75650738aaa0dbc3b950718c4a3a024aec51702a1256646e895d02722562701c4830a392bae2e8833504452a865758e03154141be00c8ea2a0db0c641084e278a06389a835c42d0dcd3d9602a8f64a0d3276c09a894ea0cf016c0ab5065897e1232831c503063238da830c2df02093d8e00c8f62a0bf07dc13b505d80ae088282dc6b71c91416602e85150811))) (q (q (ReplayFast.packedGroup 6 0x3dc53944ad8d0215fc1cb86cd0c8e1b3c2c2839d0d6206940cd81a909ea140427d854f0d0615f436a87dd026e1a144b6897909ae1e9c3d184ac8fbb06940d4810b034e239448c868781e229ca2a7c1a5034e1a1a08bc0bf0b0a0e7434086b1034a069c08b854f0d0f04ec09c868711ed153e340857f072e1b3432386cf0356069c37d854f0d0a04dc438846508c224b42f889248a9f153c34147a98356069443f828d12f91bee0d281a712fe04dc497457d834a069c2be46858356069443f846508c225f42f889748d0706940d381a9116204dc45e454f89f613d418bc19b03450c4637081590239045e340857f072e02fc36686470d9e16141ce86b1034a069c08b8311062e1a0c2a7894d026a26522a7c1e30c8e06ac0cd81a70dae0be426e866f0faa1f743f087650f863d9c34281a30df604d42a9854f02ea21e44a18949059a0a14301866112091bee2eb81ab034a221c3e08285132617cc4b246858bae06ac0d28685026a221c3e08461132617c44c546858bae06ac0d388790f8211844a585f112851a0e18c8585073a1a0435881a5034e19c440d8ae9158217344cc4671826a14cc4cb41e3834a069c0d488c3026a22e20d1c6d705f2137433841178bae06ac0d2819b034e06a44bd889f13b624ac46889d90daa14cc17c84dd0cde1f743ef87c30f82275c2f889cf0aa6118437e40bf8b0a0e7434086b1035606940cd81a70b1606a447c86d30d0a1a0c4bd889f13b624ac46885550a66045c0f18289051a0a2c14289ad13ae267c4da8ff30b7216ec2fa89d9139a273c26e802708c6025c3d481a30df6056405f41e3834e24ac2c2839d0d021ac44ed8533069206944bd855506de06a446881ab113e1b4c0cd81e31ece1f844db89d7156627642db89cd08c6136c3b94ab38352234426e8672936f066c7b387c903561f0444f41e3834a25ec2aa81a911a206ac44f86d303360bd417c899f13b216e44eb84650b7a184c4e687c709b61bf208bc585073a1a0435881a5034e23e434286831256276c299834912f615541b781a911a206ac44f86d30afe066c2c583a30bae186c4eb85db051a11942ec89b5139e26dc0f1845108ae024c55987a90ede1dcc37d87270186045c0bf4ab389ae136c4ea83cd139926de0d488d10356227c0d2897b03360e8c1cb827704f6024c4db89cb0392267c01282f50557030c37d86e283c716141ce86810d621a14341858b0746175c30d89d70bb206ac44f828d0bb61adc0d2897b034e24ac4ed83490aaa0dbc0d488d10da6066c1cb82ab04fa06f40f1899f0392272c07882f10ed21d9416741e3851a009417a81e28557273c2eb82ab0356227c2c583a30c36275c14681a712560d240d488d1034a25ec0cd809311fa098c4db89cb159a2bb4559896701e60b8c53949b781e20bc439e817e8d0b06940d386890d0a41da341c1a5034e1a0c2bec9b713010aae2bf858b00ae017c22b41d185c218a4156862905c2172436082ab0b52199c7658e4f060e07448be869d0652155c2cd83a9075614740eb858504be0e920e8c5a90b921b04170862922fa0ca415586670c7215f40e8825f074a16147e4457d8b520b8431486c10cce17248be83290556434c2dc81f10b363b141d2857d07520e9c2c58452a2fb0b8475842ab863e45141ab82aaa2f70bec1755179847616328bbc3810bfe09f42d686d0a2eb0a3c1235173892231228b8c31d055d45be18d82aea2db155c265516b860a13ac098516984c6074a8b3c5cd0c11459612885e4a2c71b3480986d0a2c3040c2b18194a19b174c866515f853203628aec5cd04d608928adcec11e064002385c43104a61c2a8acc3d708d239327cdcf9b04213a3e7a185011d1d455e20484670815455604785370841454e2188f329d7f000c75f5151865e415a8a7c2bf0c4619128a6c01b1da9452e1d487ab0a2a45262ca848ca16f099c12c83a4a14f18fc1838644a12b0abc17d82b09f97173c7e5508386e206ec85b81b89c4f10b47138dda9f73119c31590030c563ee484a848a9db3124423f4a4f8b96102a513c0191bd928560d581a7073a162c2c283a30842023c4e4823e941f09dc05749c98356069c00e808a934307b40ea499d8952416a4aac6c11d8925462508106926f12942538a7692370f6c0ec85c4921306ac0d280b091a7234c56548fd8356069446bc4430161235651e85151461234e28a8a80919f0e841ce83a3072e288428a8a10919b2a041ee89f481bb0f7406e48c7834a06a44a848c58cea190245fc6270b3522ce2488a3c913b1ca4769489b873a0e841d18397149d037606e801d153d21962c4857f0b5a16bc268485f8cea1712072c623055903761d0839d07460e5c07280dd11fa246a072c3a1073a0e8c1cb80e513da428450a40e5837a28340728111214d03960d381a901ca22ca2f4c4290161039606e88650352233c0d5885f034a22fc2f488c7039a226c0de857f20c2429c1708a29113a420c072489d835223541eb84ab143503960d581a901ba2194467885f034a22fc2f488c70392012c4698a0d01ca233400f486581ba16242bf81ab034a06a41638105141e22740ec804b03aa27b42d685af1452134450d84ab10ca009446a489d835206941638105141e227406e81ed114b0e841ce83a3072e285244ec1a50352255407888c481bb037450645e98006) (ReplayFast.packedGroup 6 0x1bec394835f123224a407884d70e71057e26e815e82c3069c40a839d0b0a14ac2938931124e18cc359415f8356069c4388465051a1b640cd811d8dfa1f1c30940238356069c07a813710e2205434180bf034a0e241b7817702e60dac1b488f9120e24642f98729125a1bec23284d3004a008c37788fb0e8e1aa40e481c10cc22ae42fc86c10a9d03d60d281a701ea25ec08e89d702be0dbc1b588f90be626ca0afc1a701ea24ac0d2897b1076162c1d1811d13ae186c0ad9069069214cc2eb81a911a2078c4ec84dd05f20aac0d5889f017e066c0af88f90aaa1af43ff88010dfa3d9c2308285139e17d44d9415f8b160e8c30d81ab113e06944bd819b0be617c44d989cf050a154c230877282bb1f5c339415b873a161435890130d6504760d480f511a2078c4ec84dd05f20aac41d81a7125606ac44f81a512f6066c1ce858507460a34232817b20d21ac4359861f02ba04741a1834502b6057c4e389a70f960084012899f035a1b7c11f85a31d01057641d81a512f6069c1b7828911f104760bc8465051a1dcc1c7815d02c21c5c39686e102e204720bcc28d02f105ee14684dd05f20d240d0817982f605e40ba838f0e2e1cb418841a1869214cc232828d09ba0be43b9857502ee05cc37f86e102b206820f1c2ab01ea20ec0d488d1034e24ac0d5889f034a25ec05f85890742066c1ce8585070e078c17a82f105e6267c4e589c70b721ca44eb88f908ca15541b186b30cfe16f48348647139a14cc26d8eac86c706a446881a7125606944bd819b0c7618e44e990690a5e136482242ab81ea20ec0d2897b017e069c1ce858b0b0a0e8c36c86d30daa27ac4eb88f920d21a3c30d85ef20f9078e07a8551070e078c0d488d1034e24ac0d5889f034a25ec05f819b073a16141c7876b0e5a1fbc1b1899f004a1e944e982ab0d6641a4299877486c703d42a8838703c60d8a2a8c83b034a25ec0d3836f06d223e439489ca870f069c07a892b034a25ec1ce858506860d244e3876920d10d8e0d488d1034e24ac0d5889f03360e3c16685bd13990b36396871709b6194a155c63720d214cc35541e38356227c145828d133e16e44eb40f5817e06ac0d2819b034e078c07a8135067a209444382ab0ad615c42b784d909ae136c26e898f1322261c4ca82cd06be23e41b183871ece0a2c14689570b76264a1c3c1a505ea16f44ab43638b120e840d288010fee1aec323867f0c6e1a021afc5890afe0e841cb865505ef458c33f42cd834a20940d3835f06ca25bc39488f88557069407a81350356221c412833d03c602fc0cd81a7059a255c012828b05ea0e1c47c82ab13261b64232836306be25bc394899505ee031438986f90ce50bde17a828b004a0564090872b0e9e0bda1b1c2f5051600941c7860d0e2e0d8a155c1ab034a221c0cd858b0746186c2f885f3131602d44b2846113be0d844f282aa870f078c17a81ab034a04d4443828b004a0cf40cd858b07461b4c1b2860d1ece0e3c0ac88010e2e03142b684650d7a264c2eb861a859b069407a81350356221c41281e3017e066c0d3839d0b0a0b342a8838705e20be4179896f132a25ac2dc899308ca1ca447c86b90c8e19644c8854d0d761ffc37e86710ed318e435946b9834a069c09a88250e5223e40d5888708ca0cf42c4819b1dfe19c44cb86a115e21aac3f987f50f861bf435c87c08e5316242bf83970cae458c7e3455181ea04d40d28825017e069c2a8836106be0d944b2896f11f2072435486610bf21ca42a7c57f072e153c36647298d822bba330c57f07460e5c33046a9873a1614358868585121aca330c6d10d9e09dc31285d10d4917ce2c583a30be6186a2a8c0f5026a0b340d581a5110e02fc0cd81a7073a162c2c283a30cc20a141468965132641fc30d85bb0bae17d42f98987131623e487d84630aa21ac435e86711cf9198607a8135059a06ac0d28887067a078c0cd8ed3071e1ca438b8653130e19842de89948d031aac4cb466181ea04d40cd82cd067a3d9c3f086728ca7009c231812106c7056406242cd834a1b6436b89930b72265207ac1e3035606940cd81a7073a1614478887906c603d44a786b3059a18e431b8917128e0ce417980e109b2279c30688ff0b72252c1468ed30e52048401385bd12711836012828b113a0482166c1a701ea253c0f1894d05f213740d3894d0dae16141ce86b10d66187c0d288f106c606ac43c881b0336162c1d190130ce6186c3f0894b051a3d9c19d83391206245c14486a70b1e174430642898afe0e5c347899922c503d60d281a711e20d8c0d5887903c6162c354833f01ea253416686a10ca60a24142828d120624444a585f31fe5194e35486a109ba0be436a857f03360e5c7b387e10cde191c36885c90a9f18b435244f58c520ac43308e5a81eb1aa407a84ad8d420b3605f8aee822f06ac1ce83a30352012c02282011da103d635485890afe0e841cb80f50da21b3433f85c90c3e1a9207ac33f0daa06940d388f106c606ac43c81e3017e066c2c583a30352191c32b86551242042c07882f114f21b0430d894b051a1da43b282cc817f15fc0d281a7072e06a434080bf0d9a1b3c2d281170ca6195c32a810b095a13d418c81e301ea04d440d8949124203dc2a740f5834a06a4085882512de264407a854f9cc629aa27ac1a50352042c4bd89d51396)) (q (ReplayFast.packedGroup 6 0x18ca070c1a5034e03d4011813b0272204c2bf839701c2163c08e815d13321b420aec0e10b1e03140d380f5004604ec0d581a5027221a406088f308ca0a3436c81a9115a02fc0cd839d0b0a23e487d83650d6223dc295833f0d561fd43fb85a30b421bf47b38ab915ae135c26d82f505e21d2208ec0e1018a069c07a8023027606ac0d2813910d203044798465051a1b640d488ad017e16241d0839d0b0a1acc0ae88f711f214ac19f836502e613742cf867f11e9038605f839d0b0a0384359815d023905ce0d281a9034e22b42c4819b0ede1dcc3fc82f105f21aec47188f50c8e3f1a0aec1a701ea008c09d81a5027216141ce86b311ee0cfc29580c5035621a406088f308ca1b6405f819b208a056e0d381a5102606a445684d709ba23bc1af88f481c303140d380f5004604ec0d581a5027221a406088f308ca0a3436c8813035222b405f819b01c223dc295833f0d561fd437e84d909ae137447688ef11ea18ec1af88e111f20bcc2b940e1818a069c07a8023027606ac0d2813910d2030447984650db206a4456819b01c218e431e88f511da0be426e85270e3103862c2839d0d6203140d380f5004604ec0d581a5027221a406088f3051a1b640d488ad017e066c2c583a3072e238419c82f301c223e487d83650b9e17441c78f670e2e200435e85db11be09ec04986e100c2109412188e900d22562070c1a7034a16141ce86b10c3e204c347859a818b03d4011813b034e069409c88130afe0e5c2a2854909f213dc2a388ef11f223ac0b981a701ea008c09c813b034a151c475854911f2204c1ce85850bfa031419f833911ee238431a86b2818b008c07a813b027206940d3854911f2151c475860311be0d842eb81a9115a204c2a288ef06be23d417c81ab10d203044798465051a066c72540c181ea008c09c813b034a069c2c583a30c3603042a4854711f217c447540c181ea008c09d8139018a03040d281a71026162c1d1861b02b623dc19f852b0daa02fc0cd9044818b06940d481a7115a136c26e88e70b6e23d2060c023034a03d409d8139034e204c2c583a30c36056c47b833f0daa175c0d58869035222b405f819b0ada118423188eb11ce03842fa85b711f2237c47a8365050a0be4749402381ea02fc0d581a50336069c1ce858b0b0a0e8c3418023103e239443f8179018a1bec17c80c10ada1194230846312fa25d44b8861b01c217d42d885d711f2257c2be836d050a0d2474940c181ea1a0c06286fb09ba066c0d281a7004623942968179018223e42a486fd0fbe0be433940c181ea1a0c06286fb034a069c01188e50a5a15fc0cd839702ba03043688647034503060bc80f50d06031437d84dd034a069c01188e50a5a066c0ae85750dfe06ac43f81e312ea06842f9895f050a02640bb80c08343069401185d702f203d434180c50df613740d388e50a5a066c0ae86fd0f8e06820f1c5d702f203d434180c50df613740d281a700462394296819b02ba1bf43e380e1034325f43d4861282f7196c2cd41738da21b3c32e865b02e6173c2cd41738afe162c22884bd15b1057601181a501ea151c4ba80e10f5215144bc8683018a1bec26e82f9035621fc0d388e5103e15fc1ce858b0b0a0e5c0ae86d10d9e191c32d866f0fbe0b344b883cd203e173c4cc86b30d49057601181a501ea1a0c06286fb09ba0be40d388e50a5a207c05f815b0afa0d240ae40e18b160e8c2f8861a818b05e40d28023103e03d40d38173018a03842a2854912f20d7c47c4179834a008c40f80bf034e0e742c286d30daa27ac47c8685130103160d2802301ea1a0c26d897102ee16dc3d481a502e606ac43f85bd12a6009417a80c50e261d340f24177834a06ac43f81a711ca162c2c2806100ce109c4b94173834a06ac43f846508c625f42db897081c303d40d281a700462394296819b0dfa1fd407a81a5034e008c472852d0d0602fc070415f8b16161421340e1834a069c472839d0b0a1dd44c086b30c6e25dc06f8a5c804703d434181ab034a066c0d3839d0b0a04dc2a58871004623e4369815f125a11940b986b10d6643ec2e781770df618dc31c89271226149c26c80e10ee229643d084ff092505de0d380f5026e057c2a581a5004623e43698585073a05cc35890fb0b9e1a0c17c84dd0356069c438892d08ca066c2c585850ce61f7c37e85290842248a0b9c023095905863fe86bc82bf069c01180f5026e205405f858b0746186c0ad811d8d422bba011c1ab034e03d409b8871034a162c1d18023125a186c2f985f1120e02d404a8a3e8047069c07a8137102a1a0c05f85890afe0e840d283970352008c08e86fb0e520d7c48c810b01e229e436082f6823b175c0d581a7026e21c4232828d0db2152c341819b09ba04740d388150a56056c498402381ea04dc0d38023120e06ac438854b0d0615fc1cb86d10d9e05cc32386fb09ba05dc29589310d1e0584894865d0cbe1f5449489190e4e03dc8964023804603d42a581370d0615fc0d383a3072e057c36886cf0c8e05cc37d84dd02ee14ac498868f02c244a432e91770cbe1f54494809312321c9c07b817e82ef03d434181ab034e04dc43884650a960c5a0b9c1a7026e205434181a503521ca41af891902161a1a0afc1ab034e04dc43884650db220542a586830336175c2fc85ff0c06249404b816102be) (ReplayFast.packedGroup 6 0x1fca5d0c4ff07ed2e3e0b88e8e96173fc409c4aed8ac21b2a575c2cb137d2ba627e8ed89567188c2cd4a4f8d6e1d6a4f5c24920d9279e113900e93bf076481449db89523e5a4ecc25120d9275e30885e493ab3c9470749d39d1a38624e7cddd1c1d27367928f8a9397005c37949c78b9e3a9a4dfc4fd027223bc24040fb822203ea4dbc41517910fb61f683bc936b147401149538c3a254a4d9c0110ddd26b60b88142934f13fc7d286b8933f0944108499789fa26563798ec70f263bf24c9c5df0d19262e2508ec6930f381c7964981910a373c4bfc79b1e9125f627f8f3292f713f44bcc79b1db125de1278e3692eb38e447d497389fe35ca4b8c3191c8525be2b086ce92a719d44a986410a7e12623cec4f30f3925960b888f192ca1bb2085c2c702151f660b888f10dd91a3e2ca858f0cea1f64347864091c32384332496d8cea03842e2829f1f5125ae00a86ee92cb1c8407e495f8f9e04e24acc2511e4124a6850892892af18744a9494b849e1bbc3a38759129525562e78e8492a719d4321494f861e10924a6c24f129708347bf81c2929308d40dd49478cea19924a1c5d1044924e618c89069263140c1fa492f8cea06ec1afc64306be1902496c3a5216e0cac10e47958b9e1e52495c62d1d0124a686a903703d63c340ea81b9051e0de48a083a4924f113429149258886148a491cfe503da06e488881b692434504550491986ee1b4248bc44d04e215f486946a98b961aa2489c5cf1cdd244621888fe920f1bc46ec490584a60282481c015177523fe1288e0491fb12f4726444b889610ec2c648fb89fe1e7c3c98efd0f9923e628c840891ef1d1c0e348138dde204a47ac35b0d3d23ce1288ff891e31cc40a148ef9c2e1f42473c37904e9237e88e84430a4e237a472c4430a4e43ca471d0891e9d2386334837d219512ce1f184b307ad237e878840a91af10bc79948d186ea0652461c42f1bed1d7e3af8254917b00545dc48ad802a22b245cc567032922c636086a6915b005c5c747c78f8e387488a48a9802a2ed244fc3590445227600a80171731221e00a8017174122162488c7890e339b41e3483b8866094c702481f802e30ea40ac43304a205c47cd48138eb23e0a044c0c701111ffe3c3879f0cdd1ff60ec80428ff30f741e347f7894e1f6a3fac33104451fce27f85fc86c70d8c02347ef8aee160c22847e18252010a3efc24f07ba38a23eec2e11ead1f5e1278ff88fab0dfc0ca47cba21a3f323e3c4a707911f0e25283ca825304a409684ef008d1f0626f84988f5715dc2c084ca8f530224046854302d51e9e2ac90348f4b128429247a3897e0f5a3d0c053083a163421a84068eeb110420347718816101c2ab85370a3d1dae1a9823e8ed3069c0d580888e9b0d2c1c745f389be127a0cec19d0be51ce61718eca8e570de455047298702199a20fc3710749107620e841e8e4b10fc25b83d88e330f741e4471783ee0752389d05d01191bfe1f080448dfb0dc41b990c28df7102c8ab909285af0b5c86381d48df315dc2bc849e8dc3160c2c3849e8dbf0bfc09646bd89121af424646d586fe066235ec535093d13de25783e309ed1aee22985590abe15ba35cc4ff07e91aae17082ac8d531104205915b080d1a1e16f82ac8d0b0c646ec4683861e0e2225ac3e3096a0f5a340c5350a7a1022339c10f006119c625884888cdf0f2c83c84808cc30cc41c4465d8032002232dc5130aa23ee4205465389e615ba31cc3e507ad18de27f8e088c6b0cbc157449d898e0f5a24dc49d0b02126a318d00b0795107e20f858c8c271104291460d8f3e3d22301c23104b608822fec79b08fd17e61278de08be71b4c83945f186e244fa2f7c5910c61176e2d08b0a8b63013c7ce457d8b4e446a2bac05f21d501c600680708ae7098485540d5a2be03522b8d0b9218503862cf80e0818b167c062456f8c5e12322b6c5c912a915ae02c88d68aab0a3c83f45518b9e42322a7c057213d152e3128e4e8a930cbc833454780b641022a2c5a11fb514ce2d38fc48a5f0eac3d543618ba60d820f1c37703c514b61bd91608a57015c8ae452780b223f2292c5af1c99148e2d0888489f30e0c89344f78b5e0f5a26dd0a12225135e02d90a2895b138c842449388f24202232c05b15d5118e1bb90fe884b174c829404189de01021c7c62f05610e2631782ae870f1504777436f875239921b4c4f3094212321b2c6231fc10d8e184812c86c3017c204435f86b60d2629f86b0868b0e9c73f4343858606d219fc34b05890ce6219825312cd0c5e18d90b6862314942bb852285f316a412f81d685e712ac1e442cd8b5a0ba40eb42ab8c520b8c156428d8c46190a144c28f04e9079608f82cf0eca1c920f1c6970347156c36740c38aea1bfc06141a189fe3b1a0bcce0d0e3600020bbc1a50352041a0b9c1ab034a262c4548095137d05862d2893282bb189c25e848c82b7111c52741398d6e194208ec58b0b0a0ea421040f5840206da011c1a5034e054c0118a8881c319d42df40c58cea1702060cf7b079502fe12480ae804706ac0d281a7017e03d4011813b027221a406088f3051a119406280e10bae047447c836502c1047607085d7018a069c07a8023027606ac0d2813910d2030447984650db2204c0cd839d0b0a056c2ce87c10f8e1bf4295852711ee23b435886b30d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bba4d8c39d074626be50a82428e2b162c2eb89af1fe61c524d7c8950afe162c2eb809308ae0e8c1cb8277044e06940d488c7020a0b1c4cd8107094226bc18789b102e629dc1998a791c1e2abc55884fd157129e63a187450eaa1f3c1048ac502722b1a53bc8951382071c3a1875504122af455f84ff14fd27065578ab109fe29f24d8c57f0b0a1474199851a935f15fc2c280232116146a4cdc2c7112a236411381ab035206cc0d68043004a08343a987591bba37ec1518e0f00462abc27990ba8e2b0e5c2bf85d70da222542c5809308ae0e8c13b88d90b120e840d281a905d61c544648963138626bc0788a770c921adc4e08a79203619fa44ac3a1073a0e8c1cb8894804b15fc2c585d70126115c1d1839704ee0e841ce8abd13f62aac218825300491c561d0839705d606ac0d284310e2a2b8489b89b0912b09441298aaa804b06ac0d488c9112600944cd41738356069444a8172a39310b42188a38936b15fc0d281a70b0a05440a783350a3508562bf8585042a016c4da51c7894e3b1a8e2c58b0b0a108276fc331141125862bf858b0b42167422c48818356069444048a3888e09da2d8c017002a283208ec0230b1215fc0d2839d0b160e5c2d840878de23b7a03bc077010e0474004488f8022005c4f8488192c2228c447809b1101228e0d581a51145470e2bf81ab034a162c05780b104e211428e0c4f3061e008a8dfc57f034a069c2c2851d0a361a640a751bd8b1215fc0d2839d0b1616141cb862d0c5e146c01185b18b620cda373c3dd0dcd46ee31482aca3730ddc19b50ab83d20adc85541cb8b22072c156428d857e0a32878c62f06ea43c28dbd1a702591d36170874d0d5546d62ad856ea36715bc8bb84df0abe1342357c6af0d66141c29f9176a363134435e51af80b202da8d6c1d50522075a8d5c1ef04ba074a8d4c6af2212460435846db8da21b6c2b0856ea34f13942758488a15742ac0ea51a5853a03628d1c4df0a7e16328d0c5c91f51467e02780530a4146761bc837307260e4416286230561466e1bd8109032546660848194a32f0c7c845519587523b328c9c01b036d46461b882ea81af11e406b518f80a208d410e518d845e07e40db50a38c460afc851518b853206da8c4c4a908f9461e2d78928a30b0d540b6518386aa43928c0c497213d45fe00986e4883f0bec20f51218c46164c8904f0b849e070a395c25d1e150b9617d87f50e56394a137c26f05c945f62cc82ad055e0bf4754517b85d207528bcc623055d431634382df0b220752134c62f1ef23ec4163871d055a0acc846425b84d2096a664ce9119aa332c27e8cc89d233a4428185011a553d5616c82df032935f616890c49ad7174c1d48f551dd533668bc845899af174c02f832504c208922f9c5f322ed25ce4b98d7d19b2140c6b5497392e6140427e8cd692e725cc67051778c5e122a37dc6810df540ce23585f52065458602f85d30441457615b82d521d5456e15f81b4a27f18a426385ab05c619aa88ac4c105c60432888d11106210b5e16882d7222a42aa7edc2571fb544b631482e10b5a19aa894c38f22f60e22893c78b22371ed4788489f80b6227c0a74d7998aa12446bc511585a60c140825113899e133427083d4a223147c29b90cca20b0a6403f8246a1ff0e248458310a1f7053c878c37b056108ce11982bb044616541574fdb83ce3f6a45cc0af117202ca875c62f055942ae2c882ac9fb708bc855858f1fb543a616f81cea1970cbc02d821c9003016c00447618ec2200206bc2a101ad431e0ca80b4a1730c9419886cca15708bc12b9104a147420c157509f8c42122a849c379052a0e922aac1ed036a15547f2508d8222003c07550858b22163c204848b091a14f437dc4df0df5420629a84df0aae163283fc41507e941f617d83010c813f9e1ef8fe70b7d35de12682511aed3d3672f8f4ca0f3014c0044ba980a601745d450778b5624ca839c543084d41a68848644a0cf168446f505d810a439a829c49113b524b602a892c92270ea4489479587521e5232dc5cf0cb51f762d687dc9eb30eac7ac44b38b4212ca355c6270d551fd62e887f48c07014430148f980ba23e225ac5a1096918e62d08638893b16ac24e4f8180323e0236cc6d90da6178a822c0a109e60c3c0b78156a08313cc0ab4ed787523b5a81bc3a71bd940a602986a8a03f09942d481d292ab0ea44aa425b84b60e92805c24912853fe621384049d8311048004b11987e006c588463788823b021dbc7f3076e18da7f0c4751fe53f6e0da9107036d3f262808ec69f8b11d427083e89f73168c291863907ca07dc2af85c509c613327d2c05121d13e76100801b037125b62cf852307ca25b27bdc05704453bfe002892291bf016446f4efd87521d8a4efc4431c99275e4eb89de9ddf1e7c77749d1894a326a4c6c9d1128a04d44c64eef89e63b62769c42d1e61277e6f38ddd078e277c0e148f98b9e23e2727ce7f094e393c7cb4ed185963e2a762c17104a621c2742c59f1d093ab632783db0cda171238bc5a30e2d3a3668985d31a5911c62388e8c9d2713f42168e209d1f1714746c29f0c3539fe1dd83b50f8d39f6252905a9cdf18744624e65802a1bca491c5a31245396e2e5861a9c9f0ecc3fb4e4b8c52167c1b74e1d8f561f026fbc7d10ca12bae2548aea9bc312a47634d738922) (ReplayFast.packedGroup 6 0x6a435d827502e6104455689511185104646384f30356069c126841109b20fd420681c1011e286a26cc78b0f26377471c8f8b1c86105e163830f071d1046279842f07ee042c3c5417382e6231c01284f301de066c51c89e5146210445058313145910460d581a7011e10341fa8793139628b2189c4f302b2004c37986e90dda1e4c397871d07ea0fdc70c813f082e1044215830f062605fc87f872705661dbc70684d901cd21b63c6907e82e700941d1839720c209d451f81a520c213cc0d38173029e0c3c436817691032ab434dc69b1c8521b646381a5035212844618aad1c8609343a98ddd038e0f16163810482e715fc1cb81a5222a05cc366858b118e1aec27985850352000c02781070942108c1e288a11102232443688c313f90f1627985890356162c0d483db07d2010c10085bb0c1629ac1fb878b1bce0f1454b40dd8b12162c1df80dc935306ac0d380778ed201dc0454935808616d445040dd87d20372450c1ab03520112445c1ab034e222c49a88a100ca26a21e2c3c514763e4c52049f38436166a4e4c57f0b0a016c76b85209383009404743c594d60f121f8c42f0f7637cc1f849b18b1215fc0d281a91fed26be2c48585093126862798ec690df06ac0d380bb02b221ba4a0c0170ddd24de02e814e91b306ac0d48043008a07641ed874891270014001857f034a069c2c285a7118e224c0a891bf1ca2146a449ce6704112236001857f034a069c2c28023029e14722fdc57f035606942c584530bf602ba444c1a50352224a436c1ab034a070405d89e0838306ac0d281c1111a21b4035887d01362222436c1ab034a069c436809b10d122360d281a700d2025c03388dc8383223403381c0911b06ac0d3888d00d621d2464c9ed07ba286a0a6c57f034a069c2c280070756146c0a84025804a05342d688d905c226820a6c14d11b223240a68025073a0e8c82791c291930e741d183a71fba090a38ac05502a1053601285890afe0e742c583a320c205341d385af11921334292871508ad2326012814d0b5e0e9c46c839d07460e5c317893703a609ec121801d1192002249bc02503da2362460c43104a23c420a6c02520c205344608a69145e29bc5248a6d14e210bc00789371e25230646c802520c205342c4857f09a2162c22990a1034e26bc4e089b113fe27bc50089f1085e23044a080df018126c64e089c914b228b421789b09393270408888c11ef20b1c1b28a429383129c2558ae6935f27f451c8ad514ae2b2c08884a9118105362c4802520c215fc26888d92142089c1d5862f0ade13cc0a689fd15762b2452b800f138216a47d988c9135e08220a6c8d90b120094830857f09a215bc4e4814d09e642844f98a0f09562b845038a4514c610bc0078f32941f00948308a7493e7162401290610afe13442b784f313e628bc4618a6e93e723642c4802520c215fc268909b0ade162c22984f3091e42844f988c1118627fc0888a5893e727bc1348a2c829b18bc1d5802511b23fbc15f91790396166c0a6800893930e741d189c891e728bc47989ee9393007412149c19472454c56749b180223c4a464c007119124362d789a091e73de45164025804a26c4003839d07461674121804f041246f472848c99382166a44ac62914511c567d987150485224e171810482e70ccc28b8022804b26c4012822702e606940d48893020e27242508aaf15522ad455687bb112a40ea449c1ab034a15fc2c5845107460e5c13b80b502e629ac50788f3112609341288ab49127000c0d581a503520834464889312c61d4c6f383c707960f6c01380f3008a27ca479c3a3072e09dc0d381a9159e115452b890d1192036c4794a6b94d62b248e48ace94d710bc2198adc941f0e8c1cb82770afe162c22881a5034e06a455e8ac3157629ac529842f112a2434464896301b603cc78949c9834a06a40828107058e12844e48ac306722aea4e4cf830d37377c7c54173835606942bf858b08a20e8c1cb8277016a05cc51a414d829a1a6c1044173948205cc51b49c18afe0e742c283a30b92090c8cf811c935f06940d38a57029e054418784f31bfa083c206875913921bbc0098a1a91fb0924826410b834a06a46f38ddd0796071c250810a91d727fc7838a58838306940d3890d012a23aa012c1ab034a0e741d1839704860094026888f141d009647e82090c5a009446c8227135e07640d68e67055a2b0c55a8a41058e3e0c12687531bba07024d7c8d9073a0e8c121801d11fa08240128227035606a40218e671586297c5208a05001e204c55a42098afe0e742c283970411266e2148fa691fb0e741d18243009e2852447c1ab034a113405847fd873a0e8c12147158afe161428d811c804b0e741d18715209e0092104c3370a42008a012c227004a082238ac227004a0e8c1cb85d704ee06ac0d280af041328dc51a8173945a093c10687531bba1d640d581a91e0e1f5c78589ef00161ff2012c3a3072e175c13b82270afe0e742c5809308ae1c54314820911fa266c0118173061e0ccc53b82c7135e270446c8227035606a400182ad035a010c012888f1025266e2bf85850a3a225c4cd8eca91fb16ac47e42098e2a16ac2bf858b0bae024c22b88fd072e15fc2eb858b0126115c44a83a304ee089c2c2851b004605cc08e830f14f2082455e8abf09fa2b1a53cc7590b62)) (q (ReplayFast.packedGroup 6 0x103454d8e7514f50c4e50881a1143d042e50d8a17143a2864085831314150e360558099004616242bf81ab034a16141d183970352108c08381050bf608248308889054e16d448480af071a09dc2ce85c9111e1a7426483ab22ee18cc24f45b58132008c05584230bf641842fc81a50352041415382a31112082408385890afe06ac2c28003000e228402183e50b6a16f426486911e8245da2fdc1a5034e1c522fcc5fb0bf2092426c809900460c3c5268f871bd117ee26c8a948bf306940d48423020a041c25084d90132008c15182a7152a06ac0d280b508522a4c4fb800d0bf23c4c551844d152d108e03084d90156162c2c283a3072e108c83082750bf628cc54c841503562a4c4fb8a95049a02ec44845fb89b228cc0d481a50156041c1d1839720c209d42c2858b00c2108c012857f0382114c22b83cd1126228226cd061034a069c04c85fb02a213622fdc0ab004a026401181a50352000c81c810489b313641cb80ab041200942bf81ab034a162c2c283a30376000c002801d02be108c13b80af08ae288c0e08a3e89b3026401181a503520a8c08243fb94ae056450d415f8b3a3eca085c42f049a390c0858752815702ac1d48099004616242bf81a5073a16141cb81a91112041c08282a707f6017419b85cf02be100c4b08ea7093e3f2c24586d108821322205c9610b3510067c3874682bf0fec029815e87f7026401181a50352041c4448397075216242bf81a7073a054419b85cf08160fec22084c922ee16242c29013093d0fee04c8023072e0e740d281a702a20cdc2e7840b075206a408282a7020e02ac2bf858b08b20f3c2cd40ab835606941d1839700b202bc058844720c209da04cc1ab034a0e8c1cb90610156026402c80af114602c204cd0610156100423d88c70a2618bc28a8397073a0cdc15882c70bf61bd435d84f30132235451b8a4706320fec4f788d9001600645168e3f14150fee516800f02e5026620086f50d764184055847b118e144c3178515072e0e7419b82b1058e17ec1d1827507521da43ce800900a60fec1ff8099049a3e2c3a1875509b237bc0e0409993f6286400680988f3b18bc28a8397073a144c19b82b1058e002c04cc1ab034a06a437787db1e261d1c0e381c51f16026c04c89fb0056216a3b4c6f50d76100483080ab08f6231c289862f0a2a0e5c1ce833705620b1c2fd88d9001606ac0d4903d213a1f6a37ac6bb08024184055847b118e144c3178515072e0e7419b82b1058e17ec1c483a304ea0ea42798a35155229f455c86f513f21da4004876f80362a7a3b4c1ab0352000c02983fb07fe010c50b8e8703811bd618c83a90dea00245288053001e38fc50b46f58632002c37a86f18de241b237ac00b0356069437a887f01363c4a37ac00b01323c4a35dc1a5035225422fdcabb11a628e456b831911011366289847b119e41b45154401834a06a44a89061080213642fd800b09e63b1c55f45fb880206940d48105058e002c2fd89cd147917ee00589a089b3002c2798ec7156110060d281a9078a1002208c00d0de5100644480ab075241e43fe83a3072e418413a80ab0752100451a8a1708220ffc0044411875207041fd8008880313640d485890afe06941d1839720c209d405583a909e6041c00484c907f610041ff8411147a28dc24087971bba1d7432886b5038e093c52085a70c1d10460e08a1f082228620e0c1ab034a069c0e089e10bf62694032890a8bf7025404c898889b341845738ac5156e29147c5879d0e8d02ae83084f30afe06940d3858503520094055851d0a363b0c7658055009e0b1c08384a109b213cc2fd8ab10dea285a2fdc3a3072e09d427985fb0d7628f450586f5882a3d7a35dc4f30d762afc50c80131d8d1aee2798f8b0e8e37ec70b83f507ee10a40e08481143d17ee27983a1073a0e8c1cb8a2d14aa28347c587471bf60fd41fb84290381136656c8abd155e28ec208c6f51f1502ae83081a50352231c0558ac9155e1044083810509420b1c1898003009a236450e89ff001a05ca208c1a520c2231c0558ac9155e2af40d48a3b02ee128408282c71f161d1c3c283c907b61044450842180362a62208cac90e3227fa055c8c7004a418427981a50b160e8c1cb81a901562aec20886bb04ea28dc210895107e110860d581a7081a07040478a1888230e5c1d0839d20c20e8c55588c7157606940d48107020a128416383130006013446c8a1914a627ec009817387ba1f6a055c8c7004a06ac0d3858b0b0a10440558a1b0842023a055c173118e18bc1d59061035606941d18397015602bc05884d904ed02ae05581a5118e10440d48173020a0b1c279857f0356161400180550a42295c2fd80b504921c9e7c388f68c0306ac0d489348bf7231c52b81a90c5e0eac2bf81ab0b1610a422883f70b921e4c7b8893513f9104605581a5035205cc08282c7020e128446384f303560c4c001804d11b210447c680b4882309240e387470f0a37ec1e483f5082a2322189c1ab034a02bc47e80b0815705cc46383ab004a418455680ab142e0134513876901ba27e2055d061118e2ab44f48173012618bc1d580ef03360e8c1cb841104ee02ac1898908815702ac26cc5fb0c02166a208d06113d2069404980ef0356066c057831380aa29441898a7c82e7231c0d2802520c213cc2c583a3072e) (ReplayFast.packedGroup 6 0xcda1c6c1d922b50d0613290ec854f13cc4c5421b88523dd210ac02914e506760d281a70339068600e89a880e7015c039419d8a2a01740a8411780e60e8c1cb8e531de60e9c4954073826e01cc49581ab034a153c01483a1072e16442cf82eb022d04de1d385a1125501ce1d48072826b18b408bc331056102ae198838e813300a453384ab151d01ce2bf81ab034a162c05580b0805706ac0d280bf038d00a6444809909ae04d4198802300e600ac08b800909e600a404c84d70afe06942c281a900be014402b810713fe14744f689ef0942231c4fe841507e1045e2bf858507520eac28e402b805604d404c83311d120b1c00580031ca609247934073813201cc1ed88a10006045c3fa4135834a06a408384a1005600a403983db035606940d48105058e04dc50388a1009600640ec8a29026a298a09bc1370052280c03983db07420e741d183971142006448a4137834a06a408282c70056067409b857f072e1b3403983db0356068410a804b03b204d210ac01301321734015802909ae27d45048f870dca1bcc3a38de70f3e071c7a182491402231c2ce863113f90686163802b005201cc1ed81ab035206840e281d9009627c20d0c0990b9a00a426b87471c2e06844fa8a091e8628041d5862f1c49068603983db1142006c44d419d834a06a408282c7005201cc1ed819d0e8a1f3c09c8a0911420064515840114c906760d281a9020a0b1c015802900e60f6c04c81ab038a383c0e381d90492012c4f78057015d04de015802900e60f6c0d581a9140a2284025801903b2289452f813588020712015d061005227e403983db0ede2282014c5f900e6418404c84d7005229f409b802b026904de83081370bf200a4549402b918e00aa09bd0610132135c2fc8029004201cc0d581a70dba285c85281a1033a00ae1ee8aac804f009c074402980e6026426b8589035616140d4813704362a1410a80290056292c24c849110c5086e01080730132135c46388cc842b04dc01080730132135c466809909ae2a1403983db034a06a424e8107020a2a3c25082c7038a1d1c3a28e170f9e194410a84f300460cc454886b709fa2a2c7608a82842b026426b8481150906860d581a7035221ac01388ae833b06940d48105118e0e9c03983db20c2026426b857f074206ac2c58585074608142d083d51256147c01182a3054e382c1b7859b0006086c2e6903e826f0684463819d026b01cc04c84d70afe06ac0d281a70b0a06a4014802b10b2216c09b813510ce3b6c42e41a180e602640d581a703520674014802b10b2068454b86dd07f506861ee8072833b1bbc0d281a90e8e0f140e2402fa28e00ba08dc7e3038901ce039809909ae06940d481a1042a231c08384a1023606745058a3d146228b47b8800d0f3e3b1c7a184f3148e0c4e1988022833b08541d3809900ae0f3c004411b834a06a410a8105058e041c2508889118e01cc04c84d702362a145478a4b071a3dc4763879f0fa613cc23e864f0046123c33682a70546190c546411b8342026403981a9034a085408384a1118e046c5068a5b001a3b1c279850100460cc4532411b8342026426b8073034a06a410a8105058e041c25088c720c20e841ce83a3072e003c08d8a21142e0c4c3778a1d1d8e1d1c0e3805f0a0209247298a2a823701cc00781a5035204140838889118e026426b857f0356069c2c280bb02b221a442c88730002046408d83cd0e021c1c43a802f00da01bc22e8287081a433428e802310f242e4151852910f621bc1a0819c842b06842118a1b14ae4184211809909ae2a040ac8aad035606940d482151472015c057810504920b1c393421580e600842c481ab034e162c05d83e910e5068621181a1013206ac0d386dd152d068604c8051035206940838061074e002400584a1118e06ac0d386dd0b6a2a6c03bc4911f2d01ce03980770032280a039c423042a068403989fc8c03076481e4073884601cc21180990352069408282a30b1215fc444810709920eac54b801b1c1501ce2bf8a1b0132135c2c2802300e6148476b801b152d01ce2c4857f111206a40d28107099218bc1d5809909ae2a042e885130c022b2400184150fea295c11380728343108c10a8099034a0e741d181a9118e041c25081a10d22006c35d888d048e415a35dc09906622a6c04c84d714f63f2455346918132135c4fa8a011d8e13cc2808edf00450f3e00181a50352041408388c7074e02640d58909015e0f3c293888d054e27ca0d0c69101323b5c0d481a5020e128446384d713ea28040d089fe842b002c10a8a970d2227da03bc0990356069c02880768d230f9445042158016026426b857f035606940d3858503521b7434883a7118e041476b80090a3a085481c80228d23286c0098a568bf30264006800f0b6b06ac0d38a0d0dba293226cc48f2135108e44483bf13620eac0d281a912a202643ed800b001201442d8438d8132135c0d581a7001a284436e8a7a83873c940e1410b8356069c00c808a815702bc13584508133418426c8a9309b22a5426c80ab0132008c0d281a9020a042c0268a3302ef0b1c187869a82170e3426c88a48157108c05581a5013241841c68023061e06a40bb810509420b1c50a810a884702ac0d281a7013205441c684d9004a06a41d388c70012041c2508a99001606ac0d38313011e))) (q (q (ReplayFast.packedGroup 6 0x6940d3806b00d221a207ac0bf01ea00945608adb1cca1e4c01481ab034a105483f83f309e613fc2148023061e2a7c5718f210ade0afc1b28249094206ec16381c1016a006c47940f5817e16242c2849f15be39943c9907f09e613fc8bb8ae4817f12740be8a9f0356069c36e8a228133006c07a402b8356069c0bc80bf005602641b5817d045208540d581a51456287428183fb0fb2282c02b86f30f2617a4796436b80560dac1e283fb802e28321e2c36b017e00ac04c821515824334214836109e605e43ec8a0b0a4e286c78984ab1c9628a21b5c0bf158206ac0d38228813302fc04c8a8884531b7454f417d8356069c4e08a18805705f4544802b043608a400a8e090a062bba114c02b15b5086e20a8ada8413198c175419d8a0638220bec0bf013100ae05f802b0133135c560402b802a02fc04c852702660584214817d033a18bc015419d842a06ac0d2839d072e153c19b8abb071e3c4c17084ab158905f62bf839d0b0a0e5c22e851f078904ce02c9116805702640bc80bf072e15fc3678133002a1ba4397817d09e60504852809902c210a4015416180b22422015c96b0e8e02640b0802a82fb0d842944161802a0854374872f0132149c0308179073a0e5c163838f066e0d842798141028603dc78983fa8267149c00a821514fe2a0453e90cd08521bbc3a3802b058e0b2c5478f13094204762cf866a805701640154099802a02fc2bf8585072e04cc53f8a3106c2174c866851f0c5e026422086cf1516047453e89d5042a0b1c1658a8f0b56432204cc1330afe161405f8a7f06c2147c23d819d0b16433422c84290ba6005431783a90b123c4c250809902c21af2099c015017e05e410a839d072e04cc19b8a370046053627987d88267085400a817906c213cc3ec86f4823b18bc1a2411389fa3782033c1ab034a069c4ad88dd00ce21f205fc20702f206ac0d2811d017e08240a6840b022628ec02a8eb9015e09241088759084223aa089c2070412009400a8415201e044c10d86308227105409980150356069421481130bf602d427982491c6a41fa089cf2113ca08540d581a5033606a4114822b145a05f403288610226220a0bec215034a066c0d381a911d222d4089c36b0aa605f4089873c8c6306ac0d388a71356019449d440b817e081c012811d002a05e43188249049a0704214840b0d7710547ba440b955e3f9454c40bf82f204743188249017e047400a817908161aec51f46f59c7e28b235dc9e70381102e08e801508521aec2e584410dea09342058706833b2b2c0ce8a80881705e408e80150b9611044f380bf07521bcc3c38acd085208547a28a9f0b12162c85083e911160f742058629140d1c1e10a85cb07522ab437987871e8a396455b46f5817e0ea44b08ab314851aee12480bf023a15fc2c584590d7609441278a351fca28ca35dc249002a29041268ab50b5e074c0ec86bb140a428455146bb842a02ec8a3802d0222297a05fc11d02f206ac0d28059017e18c2348c3dd0efd18c600a8f208a530e741cb80230bf60cda08ec20702f20474294863114161a4479080590356069405f4691840e06ac0d2820900aa02fc7904631840e04740d581a70c61037651989f70a4e037454b411d8afe06ac0d385850016005c506811d233e022a294c6f302f206ac0d38787093a14a4318c9e7011d14a610a86ef0eb208441288a250b9614a42148441143616d47a288948b6b1bbc3ac821104a228942e58e43142e16a41d4859a8a530854201840709e601743ec8a10893b081c1b7c1ab034e00940478a2282f315fc2c2830f004611741c48179233e0dbc39f8a1286df0c3c011845d06de0674279801507e20c3c22e838915320afc56f436f861e008c0bc8003139215fc2c2919f09e608541d0839d07460e5c290805906de29fc50c8a37002a17e40ac8a5486df0c3c22e8389004613cc10a836f063228ac52380150bf20564532436f94f60afc54641798afe16141878023034a069c22e814f0a420e2431783ab00520e841ce839702f2174c82b836f22520024824899905890dbe212838f0c5e07341b74179861e069c22e838903560e8c294830f08ba0e3c0d281a7029e12742da82e10afe16140118521058e0e242d8817915222a3c37987d30c621a4425081391516172c3ba46918b5e18bc72683fd068918c6014862f0b1215fc26886bd057e29ea0bcc30f08ba0e3c17081a5034e053c2bf8585004614841c482b309e608540d5817906322bc45328a2b02b217e4523852701622b5c2148f1882f308541d0839d07460e5c52a8a1902b205e42938a370bf305c48034179805216242bf84d12136123c0bc45b5955229f418c8ab8893b0c3c22e85b50b6212722dac3890356069c1d18529811e06843b5449d842a0c3c01181a5034e11740a7802900021c6c374872f072e06f4894857f0b0a14841c782c707120acc279849d1522299451581591c1a04fc073848f02e203cc84d8a47097a24247948ad6893b1bbc3a386e90e5e06f40d581a507460e5c24e8277015e14a418c8a3113aa2a2a294ca3713aa2b0a24ec30f004613cc10a83a1073a0e8c1cb85cb080e111c24e831914aa286451b815902e204fa24eca7f1f1628c222ec0230afe06940d385850a3e24dc28d44239e9a1ba2200c1a1153d0fc620a8e08879f1bbc3f543c586c2) (ReplayFast.packedGroup 6 0x21ae2188869882a0fca433c2fb084a415c87e81a6854b0a8c1528fcc8e7f0b6c19282a8839b073439f48658b5e0752431d02f02191c9e0578727016d1dd60a8877502a9218630486cd1db90e1e02d902b0a2e119419a838702a9217619a852a82c339348ac816090b7144c24548598ade107c8bb48178b62449488a47fd85620aa42ca815b04451dbe16f90c28ec30abc84a81a68d7f18b402d8ecb05ca18d2177c3830edd0b3e36085c90c0d06fe17781bf059d04be01f812e84ab1afc3b082548fc70ca4353837d05611f5e1c8839b04f51e9e2ac84568d9b0e0436647a186e20702011c02306c91e7600a85fc8eeb0dd40cc476f8ad206523b5cebf1d711da629e846f0279037623980dc861b13c4186867e85ef1954271856105ed12e631384b909191d9e60c8d771aad1d161a58373022d1d062d182df0c460854242859a8e7f0de422e430b8b1e0c2a39ec42d12ed1c9e23691a48e2b004400a8af68e0f0e6c1c88223043a173413e4681883a455c25f836f088610fc243868108151bee276846902791bd624186448d9f158c26446a9994232b42528ca48cc70f7c09e4439887204f232dc4b7027918c6233808c8bf7466c0cb45f9a2e634ea2f8c28f04ed17a620a8d948bb7105469643d98ab20f62292c5af0a4a45642ac813c89d73e440b88e6080cf041c08684eb00cd16d60c081068b634454260810b029615ba2c6c5a11d76419425f81a1096a156429491590a1204f22c5c55d0ac615ba2c4c1c71c8a03f22c2c5d10b9a1b3a2bfc32f05610c86190889e8aeb10c489383f68ae31adc18c824f0eb5154e18c875a83e707bc0f981168aa318942e488b08a5312243d3848c80eb0e9c00c8099040201d4293c3e5008d14361268f9a89af0f743e3449f89e6121a24ec0050b35008e01190a2890b008c890445d8046248212dc02304b5112e01191a28843008c849441f80461bea20ec02321090b9601182e48837008c84044198046107a205c02319b110260118efe8803008c49143fb804624b21e2c0231f490e96011844a8747008c32d43a1804610721cec0230f410e5e011902886df008c354431780460c5a11cc02304710dae01185f086c3008c8814313804644c211ec023216d08a60118f028437008c84142158046448a104c0232169074601185748383008c85841ab804643ca0d4c0230ae1069e0118aa0834b008c7de41a18046176a0cdc0231f9d05f6011850c82f3008c77a4175804608f20b0c0231d69056e0118766827b008c2c6411780460e9208acecb0c5a0ccc1638fa30d4d042e1718eb081ef01640ad40dd8102457a061c055030e4092047c42f0efd01ae0c08f1b00d3041c033c2ff026101962798e08805718ac2424029885a3cb2012c4fd07e9008e01280230b1616142138053080100968e280238046002c01485b10356069c047808b00a20092014c023002a002c0d581a71dce0fea011c215073a0e8c06e806100d6008c01481710486019a014c02b00d223e45444023805601a447c821507420e741d18397004628c402c852702c2154454084291e3e2a1a011c06b01ba00ac0348215035606940cd81a707460e5c0d48065000601644f2802301ee26bc0148a2d04ea056443b88b711da24f44878115022205d420c841b050a030a014c215005216242bf81a5034e06a45168159116e23b407880f3123e251417084cc81ef22cc5164023946e173c014857f0356162c1d183970352144c86080230806128418780f710ca042c13d845903ae0f34163804511e5042e289844103a246ca07bc429146a241c52084411e2628e2032c06b005601a42e781ab034a0e8c1cb81a90aa2101c2148065147a149c0998acb0de61e1c1e383db07ba2804025905f015d0196034802b0b9e101c03580650a4e110451b8a410c5a01cc1a28a3480e7241c12786e5061e1d02032c069042a00ac2e784090aa2037403580290b1215fc26580730952129c56a8abb147204cc56786e51bba03d455687d7049e019407b81c681eb189489682e1212101ce034802b0b9e2684204406b805601a447c82150afe162c1b0805f219a01cc2798513085201ac51e862d0662045c72982b108b228e41248265058e129c4b38a3480d7085402f806b0de61e7c1cb839d07420e8c5438ed914950376015806911f2085406e8a1101ea0d8402f90cd00e613cc214806b141503d610a83a1073a0e8c1cb80f51416016429381610aa2286c2148f1f144103d650c83a1073a0e8c1cb86f30f3e03d4279851314423b6450640f580460c3c31685b481bb01a401585cf0752014c0d0840701ba024c4b08ea71549037602981a11352042c06e406b8fb23814187900a80d306ac0d3806900d603d4508808f0452009207ac02b01ea01ac1b740f5834a069c02d895d136901ae10d8069005601ac54481a5034e0154761406780ca019a035ca3f00d62b6c01286f30f262b041f983f5085213cc0e08023049202fe1878f2080d700ac03486f30f2601ac1898f85150501ae0d281a700b60cd40a740698056085401483a1034a069c1cb81a9017e1ba439780f500e601a420a806b145a056440b88e9116a290c07980f11d0624fc48e8865041101ae20a8215034a069c0b888e902b22972034c21514b228ec0ac8171027a47042fc4065835606940d3806911d2019444140698356)) (q (ReplayFast.packedGroup 6 0x8a652f84410b4e172c11484070806014c285850507aa18dc27084bd14ba11d443042298c6e110480084b704521da48bb465185963e447f8865094c70b2c4b24a5f8b4e1e5252ec13d084e155c2014a5b88ba0a2252cc0111675295e001836e94ab0f8c09e49478b96251c31b4a539d4a090c14d860883d30de41b8839507223bb20f3c1e703d2045a528c623057e0a341b282af12ae19f48c84a4d8c4608547d082d105b2045c49682af06a21912525c325022d147e02c813301ee111c29b8f0f016e063428f458982e209342c44a498b962aca4f9c62f074e430c4f982b0948f12943dd4a4584b2099c0d387451ef523462c588d09487091c10f4a4184ae0c6c08b4a3389d2426a3a6c55f0161130e26185591c99078e15782b122520bec1c882c481eb1d34241912d01ea46e451981e2947b071c2148a3c947f017c42c4a3d84923c3a51dc37d0cc928e625b8497027923e64968a088147000c024804301460a4c75946a18c5a0ac435286a10b92447a357c39107360c7c50286a10b921b6a28cc6af06ae465a23cc0030666225c47c851908f2055251bc4a11e3528d67218f151f1528ce1708e7a946307bc43d4a2f84120c947754a2d920243e47264a2ba2ee0e248c18154945310cc79d899e944b10bc22d4a23894a1ffa391c4ab0e4528862798e40943f00645074a1d802e31124e9c9d30559286e1818744943300f4082435b86b645d250bc305034d28561828130942700dc23b80d894230bf418190ea93830bf44e049f9872a27e20f9c1f303a5283e1d49078838709340e14a0d8862094471b4a0b88663d12504d197210e281e1688116940b18b415886a5055e0d5c17d8116940712947be4a0188661dfa4ffc445027927f65598d3a93f70c64490472182e204447d8872101f127e614e88b88327425c0c985671c9927de184914293eb10a42f349f180261bb23d9c75d1c2a1eca4f7c375015d27b67d8871d211911c62e284710b7d27a62e9876d1eb6422477549e59d1e16fa4f0c5050279068e33a887d0cd20df40d149d391a60ac24e6c6190fe127262af90a893830a440e48204936b0a3c14987a88a4b0ba4086423b8a6a08ec29249b1855e086c8dd46b38cea167c06285c506db11d41f4425586da0952178c5390d65079617881e482c3167c0b040dd8b9a037244fc2fd113d030e2bd80c28fc718b43f149af864e43ea47bc46f11ed029e2b380a690fb187443e485b8c56216a4d5c01b230d26a600d918c84670c6c1194929803624a23d0c2fd0f41269622690009117189c445476989ce1da24d0c5a3217909be2d4826e8c071734301498b8cea187431f835712ad058627384970c4e12f40b0887c93130b7c084497780363b5a20dc8ed083525be33586670f5623b42b184e30279259e33e811692c309e4149907b04f925762d383d692b70dfc1bc810492a3157c2b0860e928f157c2b08604928b11ac307493f89c6139433381052225065e058844f032d195e32a84d089e30e0c278865723311aa623485c28abb1aa42ae8d69094e35ea2aec4a90956358a0cbc43d0279052e2ae83750296065a48cc5611231239e352855b0d3d117e22f86148ecb0dcc0d341bf8eca0d9c0df43d18b5612f41e8411d85c6042c26081e302391aae35582e10b5a239a08ec62f023924f62ab84d10b02148249dc0ab05ca198249bc05b065e151c3b082228bef0e9c1718629021616ac2fb859a926b13fc8a9492d85720af408b4923803240da27ac5172056225c1998ecb0c7a3ff4350837d0b9213d436d44eb84a613aa45fc5ab0ba60ea445f46fb897a10fc2d586fb07ad24864cf825122361d4a48fc50113a63d2248ec227013124561ee842d0efd0cb61968116921f18a4197886681bb09ac02b822101ba02ca485c32f0551242602680c71171241e1488379039209da47ec5af03a51f563168331055d1dce28a805d20b210142ca843f086a122c246877509be150409e469981ee1a6429546d381621f5405943878756016c1c38008814f0e9c1d480a708a51536369836d0a9a1dca47bc03720a911e61aa905c854311e4150859d0c3523ce31782df11ce0ab2476c57b0b0e132a475c0030ab2157405b48e9a1d6239e469838e91bb0174285857b0aee3fe246cc50b0af615dc2b7855f1ff12356334866706ee25ba469d1ad03ae45043a2429f873e3e242c7830b053e1712467c05907451bd625f806721351a4e31086930de923361708eca919342cc0ab46d58ace02b436a444989620494084434f8ed63b241a7816c8873112421c48c78b422aca45bc4a508f922d623e84a10c7122ce86882428adb17242b6860f052a239a0bbc2ad02ee0aba458c2c70d3522be2638636839b16440ea81b903a607340db43b987720eec4d348a780161002452c011002e2c52451c1fb036d228600b801500222bca44fc2eb03ce045a44dc43311fd225616890aa91270adc0d348918b0e3a5243bc62d10ed223e0b784a10219223602c9074911716ac25e8889891a1a562448e4d22b2156429a823b027917de2ca85ab1c9a19ac2b283770bee1a5220cc34b0831220e276867e910319d430e89570a7e190243fc053074521f62cf894690f709740e7487987220e6c13a42cf8b4a0b3a43bc33110cf0abc43382b090eb158c2b3914a90e7055c0a8834f21cd21be2d384410355) (ReplayFast.packedGroup 6 0x1641d48ad5144e2b3c048862d0b9e0ea437986ef14460d6c0af8e851b912b3e43b85cf07522cd456783dd094a3df456cc49118792b5643b862d153e1f0c02c85cf15aa2b7c37986ef14460d6c1d4815f0b9e0ea456c4adf80163bf256ac5cf07522ed47328ad4953f2a7c3e14acb801a01ca54fcadf0c5a173c1d49067144e21dc59b8d0d00221bbc3a38acb049e2a7c7904adf8b9e0ea456585cf20ce21dc6868bb7002a2b7631680728f870ea43e1862d10ee30140af8c0f15b70d6c3778ac9802e2fd23e1cac904821f0c56d801718852b6e31688771a220ea456bc073159b057c69c47c387522b5c56680110f86287c59f901316f91f0e56680110b9e18b41d4843306b61e143e18a1f1d0a2d0a56cce851a912b5e43b805307523d4402985cf07521bcc56aca23159f3a1468c4ac98b9e2b243168ee1180d2b265648acd002e18b42e78ee1187d2b36377862d15852b2e316815f1dc2348a564c62d0b9e21dc7708d0c848306f41208c0d0c5a22b4563c6ef0e8e1d6451a8d12958b1bbc561c7470eb228d2560c24f157d1fd61d48a2686b71d643a3824f153e3762036c10f00da02e4025424180be173c316879506621fd4729824106b617fc34f496192c2088234cc5cf07521a62120c05f06621fd4729828f04fa0e441204abf9e4a3e4234cc6990b352af602b826b21d92aee1298574834f069c1124ab9894a0ce255bc2531e212ad633f8fc7060e0ab22a7d1691eae10ec8d2852d0a9d2ac62528ec6955f10b478c429f853e4682556c25d1f3d2aae79985451d8d2aa60fb89a107ca148c81985c2922f269448b85bb1de12a9e30b8452954b0b8409a4a7f8c5a0b7c53f8ee48dff034c37f4a4d80f60c6c10e4a398a663b8c27b87b114722932551cb2f1ef230e2152c5d10a32198415280aa8f231e441fb4aa1827a0f7c1d242e585ca04d23ddc95f0f75235631488d505611e6e3cd8eb6953f0c3c78b4a9b8776023a54cc10b05c6235254bc24f085a275a52fc4c114bd24ae495813492370b1c48d49d78f6a275a54ac6110b7d116e216845a952704e43ae86e4952345dc84d84f3094237e24a1c6b712852a3e028865c92bf13cc4af4a8d85661a0a495c62d05ca001c49542e586620b9415743a5874a0f5a4afc4a10add19ce08290ef02110b3608481d90ce507c62d6917b059a0aac08581f1143523e64af87828f4b3a2c47c45f78c520b844e9454588521e92293c92d22f1131e26385f681af043c08440758036080429180750a8a149c05280d6896712cc4a940fb895203ec8c44a8b83da0afc011915b071200743d78fe494bf15bc84d811d05c644542a58a5e81eb0b8407a838e9513168c0f685c11f8a42b2543c1eb1e1a1d940e7491b9bce37741e4891b03890e961d283d4950b18bc34ac4bf0d2a4192541c6f92069086e875821b0711110631384409503141c8c04a7f91a60ab253ec00b13290d8e1b1804494f73a7408b4a7989061f020f7c0d103de010a53bc4bf090d29d60c380b094e7161c0964a71a276055a537c11118b10e9625783a494db15943654a6b88d6181a2fdc5fb020d29a67398eb694cf0dcc13b4a659a2232348328d0c8d473c3c3518f648257469c0954a5f8b1640d24f5c9eb20b129761bc860a94af452482c434986a20d224ffc43713fd25764ae825304a235524aecc17049e30720e8c05d0a2a41642028de503a11ec6317823a8f4f139c270909a80d301a4086453d87ae25742c887a720c914de29b853d090d13a609e84e309d21ec201ac29d08e601f401a80d894ab43c40ca4a538c5e219a508c88d0b1e277a37dc5ab0c4e1bec47049eb8b2a122a4f0c3df00b2101c09e90030809070631781c08ee7007450741c18382219a0e8c4430ee50706508831b064a07040e8494799722dc40888c729287093c3284241848245d44a149338da60364811839520091a6e165869a8b130b2c2c44757863241b43ab89ac892703648d28493073e3e62457c249134121be75c80551e1e02c4149904690c3447429b888c8eef419425f85911c991d6e0c080551d92053c154835522711b3627c896e847716bc244823b091918de2d0915914aa0f5a220c5ad02ba12f411d8488872f16441b7ce331c7228d2153c05d0a2a10720bdc5cb0b4e110452b8a5f02f60a9c1ea88af1c9a0e5c43786cd094216ec29189470e2a0dbc31b8fc91a3518de4f58d4686df172c2d3844114ae0a9c1cb886f07aa22bc36685bb128e0dbc02e8ccc854f295c76b82a68c2711fc3bb83bc854f0a9c4308d9e81f7386c07d42a7872e0a9a201c30f0eb50a9e153805d06dd0a9e309817b0c6e128476384410b9613cc20182a70882169c2e5817b08f618dc1ea846f0752109c2bb9113126633ca309c2a7002a00443098af4854f11042d38a5f0b9605ec31b84a1054e27844f5c50113d5278600880150a462c0a153c17b0882278431b85cb054e100a4f5c3191e8639243cc86b50eaa27ac30749e182f611ec22085a713c215dc31b8e5d2225278622085a713c20f54270863693c311042d385cb07aa18dc2378a5c8453005400b8b9682f708a41b784410b4e0f5402f805314ae172c0bd85bb128f06dc8688a5282f718dc22085a70b960ea476e817b0d9921862e585a707522aca114c2291a6d1b3652f84410b4e172c3048edd128e1b32203c50b13c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec016853d00460afc00d8389147e18bc832814b0de928fe1b282bf07120dc40de862f14130bac1cc893ba35241f229ec02d120a0fac49d862f097e426c35e86e109ce14f41e9493b9976371c4478dcc920b169c542813b005a06f4038802d0c5e1bbc561862f0a82367a21cc6210b1905864098f7f038504ee0168161027610e4607862b00e62cd4602413b88720584482893b120a058427a9125005a3334315847b077e10c409d8a09191a299471584f3058e2e5a51cce691c1d282660381349277068464b4905805a058427a8ccd02e21ba472f89050dde10e43158ac3166a3452482c431120910e650481619276057425e909b0c5e350c29a84bd0346058424a8438927724ec6064a2da12a0b1249dc02d127635141f5862f0b1a35044478c94927718bc5638541874e1502486c62f097e419484d83d9206918de2c08579095e18da12fc32f00b61524119913a83e7045c12f81f28e030b4416c8f3f06d6196e08b82bb055d16ee3308135066224ec15f82bd22520144521457da23e1a9a299c5cd08ad13de317832f0c6a016c0f4912914560aec89c89ae83d318bc197857f03d244a224fc4ef0bf50c2e247849e805b0c2c0fa802c871b15f412884a10ca615d20fac5a1074e07b427b890d03a6222c3178a8b112a166c0fa85bb0b82155415d842080e318bc2d08a51092e125444485330cb500b601685a1150a329a016c30b00ea000438086e90e122d3460d8c51005a2f2400e80231b0100b605d841500e200b46c082270719286e00e802292cb10544984075874e006c03a800886170c2c68181a10b42303464a84f5199a1ec447484a1058e2592504c5a11bfd281626d8a888a7b12fc29e46fb82f61bea0d1c59f034515a63608568925f187449749f987662a6a4f9c6291531272617e8a7a936b1f8c5024655852227e2278c65509e126c61cd89b48eef18a44d846818d021dda225c5770895195e2718656927f098452049378b5e27ca490ce8b14110f662ab83d88bef168c55445ad8b5a17da48ac53514f123062d88a5e8ff7145452b41ef803207ba3dcc5d3147d120e1d587fa8837120c20d470788d227221acc35922091a961488a1a814f11b405341498a760522331c5ad22f515b62bc893e8ad316942b644f18ad213c22fac011122917b63108af7111217ae25786a48b8f173457345bb8b423f9a2a0c5a71cc514e616283530e0d115e2bf893706f2151a185c5391a060fac317858d0b421ec447484a1058e0c2c6668c0d12ca3252185c4410b4223a451684570f6212dc27b862f0b1a15041a28d1706162bdc33145418b4223a416c87b1096e13dc220862f0b1a016c49b85410cc60c2a22bc5a111d213dc22087b10c5e171a185d09908ae11ac656830a8a7314e4681457d88621ee420b89208a83142465091768a73150466685af11e61ec425088e9058e17ac18c8441145a18bc29c842920c609242be8a390b7515f62148441194a303229cc5af11d211043d884af0c5e14e451c8ab50af917ae60a8965193914e610383eb0baa3b82225c539089645da2e3ca39156a15f41e685bb0bea171a2ddc3cd0b5e16ec2f583448b770c2c303457d8b5e0f542be85bb068a17b40e9457d8b5e3d742be47b982721ee44604cad85b20b4466c45418b5e23a416c82d10f6242cc25b84af088223cc3178cad07aa0f7c09e850915ee45dc55a854102a60c7453d81d308421702656c5af11d20b6416887b1216612dc257844111e618bc1f583cd195a11ac7f38fc719b3446453d82bd22e132b622b813d1f4214241b5811702d2054a652cd45124235020fac67f1f8e07d44324ca18a821dd257bc50923012b9e2d383a71daa11344d2805704d6459c059822108ea00dc03d915e954318b4573402d822200b248cc3e107a521be29f911290bf423c3724335866a33323b5c5a111f5031642f8fe101891a962d084b715410d3e3b58541069d066e493852307ca066a29fc18110dd10ee57b9020874b10b41ad87851bf6376c1b483f6853f186412341a58b422a040d283a4833710ec2d0862b074a12f40cd8507230214fc34e829f06151a7634e89190d49316655a89e4983b187c77042cf8c320b3a60cc05705c9305e253913291eb0efc2eb843304f209fc416469f82de410228cc5c90c4a1b0447a869e89eb403428b84f5066614643504af38b3e2bca603c2c713a92ede2168ba0887310e41e8406780ce12224a2c5c90d8216944a282ce94870e541bc8a42972f383c73490ba89d710c42754b358b423d62386c42d0e1a0d6a57bcdfb06b52a9e303860f12a22a9a579c67510fa3d1c3334af19c022b0a34fc6c10c4a17242a882f185e21a7a577c3e50b423be2386cdfb174104ee1268f330e1a04ec790485f8b3e217a46bc4ff11ad275e219825313ad19761d3865c85cb18b41724ae79ffe0aba3e1c017187d09063e1887f0f86233c1204ad780ba2b5c5d44ae588663c4a489c5a112252b8e75c80850ed52b86671817b19cd2b5e0098c3495ab10cc78e8ac288f3017423c488f85962752386c24d0e1911e61d484790011037622380dd026514362198a29111e1432567c01517112b3600a8bc2953f34340bd8d148cdf385c3c284a50cdd1f0e1d487c3153e2b343168877144e344452c8ad6959b2a7c31683a910ee34445668bbb12d60d6a54fca9f0f86) (ReplayFast.packedGroup 6 0x53635b90ae829307e48c9413b8bda00b2095d07f1cca1e4a054c0a9009500b61fc812b005a05ec09d8149127e074411d8cf4829304ec095802d0c5e05ec1df81f517fe321c570814919ba30e44a08ac2829304ac016817b029a16bc3d888e909420b1c4d58aa2827704ac210813b03a208ec6448c01029a00b40bd8421027606840ae812b03a225dc452823b0d9606640a48cdf0ca233da09dc421025607d411d8c01084207d411d812b191206840ae812b005a05ec0cc83e1114a04ea11dc15d03421bd40a6413b82921b2c317813b19bd052667c888f19c104ee328807319d504ae1fc815d025605340d08421120904ae0a6815d084204ac016817b0476174c529805f0f7225dc187814909e6229409d87d9174a3904617423b83420574210812b005a05ec1f088a5047632a465f8a09196508ee0a681a102ba1084095802d02f60f8445286ef0e8e1d6411d86f51b3e0c643ec8e4309e6314c5a7839d0add08ee6e98d891da236920aec15d005904ae0a681a108422414016862f047604aa09dc23512c21b72095c14d0342108401681990c5e05ec13c807502561bd409d88a51b3e1a5421a413b8c5e05c409d8d9f04a20c643ab86f11f3613cc450842922ee15bc0298e79080910d60398cae827705c409d843504a201cc45d8a6f16a910d66af888f1b4d1086016817b029a16bc49f87b1088223a444a81ed1fca2a2c3eb84211f121702205c2bf0d050fe6016840b097e05342d08075096a0fe48ac87a30e4a101c2fd8a7722d601040dc41d1805a017c2e9814d0a2a07442979157078a10fc83987748817145402e8de50d010ffe885819106f619aa1f0c075029907d6016817b0a2a074415381f5229614dc2438435087e102a0fac02d00ba0a9c0e88515095e12dc3ba8543027a10d423783d48343244c016412b8c5e04aa016c02d184606840a681f50b420f84542888b0dea32ea1f0c1a1029a07d401680ef11161bd46de41a1805a068465b888b097a053403a85a11bfe0e9c3158e81005a0f8416583ff0e8e229437744bd829a07d40168d6c87c336643158dc107c201ca1ffce0f1f16365a1f0c01718e90e7625087208477174c770414d981a240411d8901097a232c1ce83e1029a066434d8c9b07fe28fc68c469b82ba24021ffcc9b1162334a0a6c17b077e05341ff8ccf14122a7a0a6ca53117e1ee4187814d19a50ffe317815d00e634621f0c39d1196240425e824102f618bc6a58d51117e01cc68d439d920208ec1f088cb097a24040cc817b077e1a6c1ce8c9707a71684542439d877e24040bd8199097a232c1f0869b0482191c36581bd0c5e0e9c12986b7192a12fc8328a3f073a041c13c8009234e25a41ff840713860f4c04b847711311a6e12086470d9619446678a6302e2128437786ed0ade1d1c39884f31f223b440a18249129e2a7a1f0c4bd120209040cc862f07c2145402e87b920ca055c68d8c9d061e1a6a1f0c901097a09040bd8d4b11960664317888f193a12fc8328a3f073a041c84d8e571a36469c1ff8177080e0f4c1f0916a833318bc89290f110ea14548328198919724043b4c00b141e22b2328c2cb01de06f431782530d6e383c328874309421f9c2b7909b09e61a3418782af14a63fd413c88cb01e625a237dc3d10022287c5a244bd9a0624043d884af096e290c6a1813d080e46021e8c015178908ee0ae85a1150a05ec317851503a2017411d91770ade12bc25b87750ed20e84238918314562ad433e82ad064e0baa0aec9130b4212f40ae909b0a0a1bec1e8902d1299290e21a83df213122c6715831911611b2e57691b50d95290628a805d10b128fe31789010ba6115c1ce8ed6927f18bc2d789d305a2294c49f81a8941309343784919917a0044027865d16710e7600183f90b1e16441ce469584a21bc21cec41d0a16141425f85fb234e101c1ce801f086a246224fc6211a850fe600184bf0d2a45643d18ebb0b2a10fc3408515093e101a11dc1d10a2a08ec1a2848b096e0fe43b49098929b0f7c203490d91061702480c02d1a591c2e2378f688dff005c620417d8c5e0ac4894890114b9054e0a982b0805b1bfc016817d00ea22820a9d0b302a51bfe0be88ad00591abe2c4837105d60e6419b41e38c5e078a2c4c2ad048a0b141c9833683df05c4281870a82fb05f4452802c82fb00b40058ea307d605f4486807503dd13ae2b78a83213510e600b8c5283df00b40058ea3074e2a3c3178ccd029616ec2fb881f03de2b220bec02d00163a8c1d38a8f02fa01d4317802d199a207c564814b03de06842dd41ef911614f42758589087212842d3888882fb222c31785af0f62274c53f8e8b095e0b4436f81ef1242045c1ab86af0dfe05f22ddc017185914f600b8c4a8873005c623414b802e30f209dc01116fd01c60388b0100262c6a038c00d001e2e7a016c53d07d610e40a58bfb00e204ec4a6888b1ed603bc01681bd0b7614f40118365057e00741c4832905d6227c1cf824322b52536445802d029606f409d80ef120b309c37ac62f06ca0afc1c48371141101c601681bd027603bc038853c8b1b1d1c3ac894c8a7b309c0a5c88b02961bd4482802d0c560fac2d0858d125614f40398cb08deb00b40a589050de916ee2e885bb05491bd631585a112561bd46d080730a791bd6447853d8dde2b0c6ce414b9116)) (q (ReplayFast.packedGroup 6 0x149625084a50a4a34ca13dc27b0cb51a0659d8c0b14b21a0232dc65b1a6d1a0e1208d028cb72cf464a83b709ad0f963fb89d10fb509ee1f2827b0d0611145998b050b6f02442db444580221a421f2c479077e153c1f280c9067e10a422286af058e196c59d87df1a01196e35d83cb0ff2196a35dc7830f0e38547198dd70d411abe0c08fed1e351a8661d8d09092222da34dc181235e3d941498277064e0de43ad468388663032340c3dd140119ee1638a3681930ea475c818100ba46bc7b280790192299c0a7465b894a2d0a1f2c3a907c9194600188eb14aa02da2fdcc491a9a32642fd8bc08ac70c3c5144417885a0fdc3c58ddd0e7a105c6eb441b883613442b181508c73257c79946378b4623ca315c5a311d117ee0098f188bb710b479884ff1a121c3439e862d09791436171810b0e720c3c2ed873d0a1a13f460a45ed95aa30522edcc030bb6342a2f5c04f07a5178639c833e8bb713f4506409f9cd6027a2dbc0730dca16444eb4423801a108a2c4cb45001e31322bac67b13c91556252813884f7168c7da82df0e82153c0eb91ad0fae09ec16283270551153e7da82df0302405c78d45458c46334219fc59f13e60aac08586790cea0cfa29fc1810c460ab478d81050572405229bc43313f514be2198ab68a1710fc6814507989a33547208bc489ef312c6698e411785130e18c891e898318bc2c4838e80a7014c1208ba9178a25c475e8f42897f140455844bd9aa20c6466944b78016217a257c5011c41124e311836e890f408c7b244638c4601ca22fc83b12723012226c4331d89047631784c1023a12321f9cec90302130c1f943df87be14fa21ac4fd0d6e416c2a2879087e7146c29d814e87cb007c75c43d3a17610c41289045133d0f3627e907e876f1244622439d8922312a0f1c4311f4d074627e8aaa834b13f42ba419b80aa00b47b28e4d0162061c889415d8386204c0ec815c815318e41f2852301521c5a0bec3b9076d055669b802d87a600b20a6c015176500b6445802c8203176c1f9402d829a00b431781010b4222242f585830c6e3b840f1844d1b9905366a281018c5e00b41d381011fba05340de815500ae171c0be914d033612bc25b83cc82ab05340de802d074e04047ee862f08be168444484a10bd611340d280550a1205548bb90e502a205bc65d88a5086906960de802d0c5e168444485eb089a0e9c25081d11fba06941ce8cb9114a0b2c4a38f76873b118c6608c89196a30c41ce8ba688c722941658c791ef21bcc5988aff170e1e4c4b2445f80ea04020a6c02d074e04047ee862f08be015c2e3817d229a066c25784b7029a0f3627b85a10bd6160c22683cd1265053625b802d074e45347ee862f0b5e098c49b814d0a9e3d547a7445f805a0e9c080862f0b4218dc03a88890b3612842f5858303c6113422f850922ee123c6558c5504d22d4222fc02d074e3f740e880750c5e168444486370b3617ac2c181e3089a35c40d28bcb082a2d447e88cdf0f1a24c46c5444d892e29421e6c3cd18b110d616588f0834b00b431785a1111217ac2c1844b096e01d431b83a71fba3dac0d28e670a0e124c3508c59065223441e68933016a000c13b8ea511450e7628183191c81078e44a81ed1fca1cac545867f0b8209b408b82bb0aa905362d7889513a61cac1b582d90cb504ee28183191c310406016814d02fa066c25085eb027633340808d2d005a30642e3805703c6351c6a08b3d192a1adc4d982cb1bed078e72b800b0a4610a44c38d46820305340be819b005a17ac09d8583096e04040f18d0282030404681413b8b4218bc016832f0c6a04ec0aa8a2c83c7168401680571cae098c49b91691eaa02bc16c89c9149a46920cdc02d183218bc2b7909b111214d42c7845707b214820bec02d00ae395c31784430ba643343b68a5308ae142c46886d3235e01f4239839d20450536317802d074e05340de85a1111217ac21a817d1a2618bc0a6819b012205a40f18073192d078e31785a111121284165843f1f2905a60398b3e829b18bc01683a70b4222242f5843502d205340bec44d134a05f409d8d4282fb160c22581e31566460424b84410e6e16dc0be8463066e09cc305414d82d2066c21a845f1fae16840a6813b1a0d05360e88ccd19fe34140a68d0a88bf33ec0b4c19b005a18bc2d088890bd6160c22584a113a60b1c16c8421088205a464c8f79189105a6016862f0b4222242f58583089611045a0415580aa142418e816902a911063178497057a191221ac02d034a350a210c5a113a60b444e4811704ba23f20f1c62f0d5e078a1fcc25d0caa23f20cdc02d12460fe40e889270c72148c250819b0852108421a8c911746327464b84150d6e093c71883f2886b10d400a843f0d7634ba21fc62f00e510d65e28943177d10865da8d0f191a345468d841505960fcc7ea813887f300b449181d1124e18e429183e50942066c2148101176633fc2d0841507e61e2c3da875d1a16341432686b70cda2a542f0410187ca148c31c85a1005a23a4054c1f71342040405443e19566350a1cec02d00ae110c2e9911d111a2184285852f084e033c369423b803a25220fccf670f92117a0fac42907b63f4a0a6c3190de61fb40a641d1805a18dc2d0844320ce277c7e98595096e27820d0caed14da39320ccc4f3094228420aec2272325) (ReplayFast.packedGroup 6 0x28a418c845e86b7002c83c83d0859b002c1d58ecc810b00c4042862f059a173c28990c1094211bc60642cd810a00c416b82cd06b618bc21d843f0866112447f845f094212ac2b7909b19a603d40398cc288bf09442198ad51e56330c2d68cd2889310ec34a8c84887f2fe45fe845f0de222bc60142cd85ae0214018862f087e11242e7851321821284166846f94520c3c2be838e88930d6c21d844908e212842b784f308de10cc12888ff1652108c5d444718c5e0b34219825114522b5447f8f2b097a1aac661443f86b60e8c21f843a88df2c145fe83dd13660c64378877f0fd6264a224cb1f190a2fe421989d91e721fe221fcccd0d2a303221dccd5182a226c64e435b80ba14542b784a1181a28a418788c9071d0b3616687da810b0b5c01883ab00b202141ad8a2711b210ec2d6850a88770eac51388cf077e351c20d84f3199a0c643798f3d09ed106e8bb90dd0add0d6e01882d7010a18bc1ad86ab083d0d6e467835b083613cc21d8cd316861bc41ee8efd0efe0924214865088771adc666841d8632107220dc8cf06b60efc8bb856f2366137c2688ccd0b161bc412491ae86b718bc64e8b4507ba01cc3ed8d0b09561aac6a840858a2a15bc8bb84df010a0d6a206c40d08521012042c5150ade45dc26f862f00b20efc32391b30742106c20280851df910761e7868c87431454245848d09be13442af88dc86b7351425c8d430a2a0a9c02c8af70cea27fc09e840508de11c216bc2d7002e1da462042d785ae00c4317835b00e633fa1adc63700610d3e1d5834f09150b5e1ad8031083a112408e912505ae10ec31b843f07410b5e08e862f077e173c289885b2182149434e84bb05be1a1c16b863d226a0b1221dd125182a10ec16f8f23071e12842b14449943e124a20ec35b00621074285441f80e6340a20ec62f143e01641db88cf11e60b7c343841d071e112451884c1057224b428289ff0e8a43c48d743f7883e12321dbc059075614540c08873069e27aa1adcd2d006204741fb84790a4a14341ad83b68743330c60185371a110d6e08e85250c5e0efc15385150ade128425d84b106b60e844ee842908b211a423583cb0b7e170c3c187870cda07643e78e330c9a3c2c68445258c5e09042e7851321821f8c60184a10db63efc514450d806204741fb8479076e124e02e85150ade28ac250830f1452303223cc8f305be0a9c8928f2305ae0414258813087ef0eac02c88cf00120fdc0298637076f0edc21dc43f1a150fde1d5805907cb007c00443b78c5e01cc3798b33198634243c387ed07ba0c6435b83c912be1a32029c3ab0a2a3afc57181670ff6277425889fe8063350469b803100a50e5e48d88d486b717b4685410f8f164082029ce4f192900c601880531a22043c66586811a02093c1cb8d2b085a418c69f862d06b610ec3c283c7076201ca1cbcd01049e332c50f824112061bc469f410f80a63444018810f07d616dc680824f076e302c47a8f4b177621ac3c58793072e2a5a1dbc42d07ca1e043a18ddb0cf6375a087c0531a2200c469584791a7e16dc680824f067e34f40878c0b0a5e1efc2498d3a821f01748ca8a1f077e1a6c2928429058e1baa029c053085a043c1db8cc5029625f21dbcc3d092207c42f08d18821f014c01885b7076e33345db84ff0bb61e243c782ab05c6042c314871b0e620acc187870d028605bc0828c3b103e043c24880ea876f00c402985b70d46143421686910f1a0fdc27e86631d960edc163853d1a12275460946a3885a0f942f086918f02135c6ed84a50a791a0e1dc897c83e312940f84663989a005c26b43b7894a0edc0f8c47d1f5a1e5a029c03100a6343c2db8cff049e07c4085830f0dfe3c820f8cc410b6e005c331405380a61a0c0f88cfb04820cfa341c031143e22a42788d188d0316dc018405380a607c4341833e80a700c450f83a90b6e1a04005801515be2b340a68009171212940294681806216dc331c4f105d1039649680e48a4b060429245b785be1c5a292c105021a0494019874d099113c63798787094a3fa41d98f968063350468980310122135e216827a87cb1d543c683f709e63b2418783330422093c68084fd1a1509ee3bf8173875e3dd2018c27b006205cc69584d7167105ce0b98b3b14b2324c66583dd0fb612ac69e85ad1a02090449c8d3e859b0f74582417382e60b3400883dd0fee322c23183e482e722942d68173059b393c58f417387ba0f92018c27b006234ac59c801107ba1f6c37284a1094a1c0c69982cd1a6233fc30e8072806300c43408173160a13c42db8b3282e70f7400881730efe1f6c21984a51806304c231c62900e500c62318b3b19960f741d480590012002c37286e90fb61c0c3aa84a10062340412086851a7d00c616f8f231312062c087803103b2431443d81d5060a1644122811688c70ea402c80090016118c59484f116661bbc120824f0eb241b45a244f18e822d02231c3a900b2002400583dd02e61f6c25084a505d218a415582e30b3e19ac08681090cd213c450a42e99a12118c6a6417383e205cc25287411a990b3617482cd0cc509ee13d8d2b167200441ee8a011812149426bcc910cb6135a292c27b16720f74695852516720f7434845258302128425285251e3634cc67f82c705ce093c71484290d451a461e487831c2a11f432dc4911881))) (q (q (ReplayFast.packedGroup 6 0x14b426683f90ad6155c47b8404806f00dc69a8c410b5a34cc2d78d310922188c4e982c705be3244254918911de04e201bc5ad00aa0e9c75c85af11be277c22185952132066c4e984e1006e0b7c2668511030e030c03c815081c70c6434287590e66385c0a08f4901c624e21d8c2bd125a08f411890ca874b0a3c13e90fd233a242a129c2531e910e36131838d0b2a151a116c43122ca08b437b8614870f140c1c34397805a34821c3d07f21b238621b7c02d021d0d6e0488c091ae62fd219cc5d3088622341ec911084cf38647388f2e84a71e643f38f2e840b16ac4ca41ef8852108a0f4c5d320cd06362488c3a82b714ec28d40339d723c3c7b282930066256c13b410f8156348207ac4871e1d02ae6a08031806202ac07a82e500a222b207ac18d02b602ac03d803101ea07a41028ccd021e207c56481ef0b75043e2168c151a16043c64e420581ea2a442168d470c5e15fc16384570b1e18d440f8ac90b760dbc21f83390c7614f4250866505ba15bc2ad858483d300c403d80ab02b6063407a83ab023a07a41028ccd0a06207c5648abb0a790816005880081eb2a441d5820503d2094c6668e27094215bc07a85bb095614f2129c00b07562002102c62f07560b7c0f4838f0afe39dc1028ccc831b00c403d818d015507a61e88a8f0b1106361d5835a82b702ac018807b07563d4a055c07b0062056c1c38ccd01563f6443b8c191812094c67f883b192102ae03d803102b6306443b80ab058e18bc16f818d0dca30244e78cfe82b70e5c0ad81e900f5081679184a11c4d07a6317818c82b70e5c1d28d4707620fac0f48d43006201ec317857f05ba0cbc84a815b0c6907a6018807b0c5e0e3422b858f065e425402b83ab077e44a40f48391072a43c413389af144e08141fd854900fe143c05a84511f521aa21d2c031072e01ec6a383a507633334014ce0700510e9602b83ab001218bc197863503024254764814f0a1246141aa823d20850e5e1cb8d2c82b70af411e90cb02b60312060c39301810e5e0188e4b1a8a01ec0188a53061e1ee42798d47079e3cba1c6c26308ae15fc31a90cb0b1e0b640ad916884a7306443b83a506622a94772825286df016c1978635212a14e2129cd331e323242087c253089a043c8254369875e40821adc00b114a2a3c76b88bc867f0f74162c41520d50a661d58762820f041c899418d885a0fac1b7810786d23cca047c42f011d01ee6a0807b1a6d03061cf82d301c901ee03d80310182306417286bf071a0e940288ccd094e3c7c1ad88bc8183030403d845b020e3334664818d1c421a0c648418d806210b41d28c911a621f742538cff0902167c33a83970f2d041e3148031040e115c6a38c951d263a32060c07b006203bc1c6833f01de0e3422d407b80f603047258030818300c408380c102e7393c64d40c18866174c02f84a50ffe03041dd86f2820f10cc049803110ee017c1d481071ea20632083c5d322a2115c2a38623051e041c1db827d07260b1439f41078ba6115c2c8854722a20cbc66b82df08ba0aa203dc07b0062174c1d481070762304a083c877182a174c608862310ce115c1878bfd0a0239f203dc0311c9600c403d810708520a64214887702e60ecc6a88c9b095e334a1d9c8770ba6017c25280c1079612443c18e15185a1a8422f8c4c82e7174c02f817308ad0a6601880830752017c00488770016063627886f30efe0ecc6a8860d19a5041e018807b10ee174c02f876d09e6041c0c681738c4605ca0c6c8770ba60ea44338457061e063470f83dd0532289c27b899d0a0d0a665a28e7d1685063664e8e7d193505ce64c8d4d1a9e117c68341078eda21dc0418107031a444203dc5d300be335c2248efd04c627a48b08547217e22e421b829900f603646be8116811f05cc047446f93f23e9a083c3a90ec6174c02b90cd0ee202c4239810700fa00cc06a445b9a8e351422d8d2c88bf0b2c33787d10aa9020e1d4805f0012174c19791510302053c19080832279112666b8d6b04c60b7c2c8916121d2056c156438d90ee1afc6668135058e30641c6844905c632445fc8c8b14722eda224c3a508923cc45db8d091472304a224cc0919fe2ae4699438d90ee1afc6668331154a3b941c6443f89560b2c47c8f448877188c6a744178b3e170a1dbc5d300be0e441cd827d217d0ec64cc8c10874b10b42198c08871b326c7698c9086df2b94789842d18110d6e2168ef685af0dbc57887870f7502163c387f8806300c46a0405387561d8c02983b6806300c46894049892a19c2018c031010a0d6c16b838d074a094421683eb09ea33348928a91077e09fc64a8911102a05c400588a5061e21c44b1838f07120f6c4838ff500910e9656483a4821f38b41d8810e871b0d6c16b808500620e3421d8417103e135a20bc62f082e257c56a443b8c5e2b6c601438d981a16b4128842d08760e348318ccd074a002c7518acc887709442168c9d1aa2282c25587811bea397c3aa878d082a412c5e285eb19990d6e042803106b60eac51388ad074b10b431c8f1286b70eac26b800b1bda1c5216bc085006218bc31b83a51a050b362d1859a810b34b416b8031010a005456f82cd10fe43041d18ad7159e2e8c25081710866094473683ca859b18bc56f801707562b2412882cd0b760d6c21d84a10ade13cc3ab8c348877) (ReplayFast.packedGroup 6 0x43c03580770de61e7c8b98f491a9d01ae1d388c719a100ce69b8d130bae00cc03580fb1a5a18b405f8adb15ba028445640bf8bae043c1d380bf006618b407d8a27115a01ca07dc5d7021e02fc2fb8d02817f344c2eb8033017e024456e40bf81f601ac2eb8033021e02fc0488d03119a3334080c4ff155503ee2eb810f006601ac05f8d1301f6340c048806b0bae00cc08785af14fe325460684310dde244437986e90eb233343c98e5f07a604040278bbc81f7340c2eb810f006618b42d78a7f1d1610848cb80e3857a350a05fc62d19fe310459c85af092229fc2d689d3192234cc16380fa814310c4127862d15862bc438784f309fe0284666816f06663aba054c4a911e21a7c6f0406b8bae00cc1208d030bae043c01985cf0c5a0d1201cc0370066043c19c8ccd1a5a168447d8aef01221bca01bc033021e016c01b81bd007201ac6968d4709fa02a4456865d012102a68a98c0c80d70cbc8a883a5084900e6019803b006e06f402d832f021e0e9c75c803907e634b46a3806b003e350c4b68c9515d63512035c32f1a8601ac3119179057a15fc84a823d05d60614821406b865e18a474d857f212a0b741d8403b8b1e164422b4039865e219c2c888e4806f00cc0878d03074e16b401b8801001600e401d81d11a5900ee01b85af0352174c66b91510356095c22e86d512160c845034039989a35448298c9c806f016c19782df0ede219413087fc806734dc689803b006e00cc01c8d03049e01ac62280170de21ba437787550e8e151451a4039989a342c00b803880d72fd45fe850101c500ee0198037007601ac68d8c0509fa10c40a58f3280d7043c05480bf189a2fd427e806a817f02fc27e80c908622aec5788f330c5214f2064c4fd09223b647d3879f08523dc42918b04817f093c60a8431002e3dd479086ef0386204c207841506761ef4143822c8153342c0c681e3180501ae2188abb15e218a4625403b9a2600dc0198279021e00ec681806b123201cc3118d3080d71da4231806a80ef188c770406b849e043c03986f31e421644311879f0bf2126c23f86890342271201dcd351a161bec01cc43b00e500ce01b810f006600e4666803b187a052c6b9403b87d63324666806b007616ac47d8e390d0a063440f87f280d7313403b80170b22265201dc31900761a1471c876a807734240c68252807300cc01b810f0072345c3118e8d1dc100e601c806b0c5201dc681803b1882333400b893880771da401d4077989a005c05f406b9a06351c03c8cd30a7a24e201cc10f00d6340c6a380770152249401c40a98a02333203bcd47012200ee49c8ccc807333342b88d328067043c01b83a71d72002c01c80331a3633ec27e803b191a2bac1028d188077346c27e8c3d07d6131c68c8ed90f321f9c03b8f2e806700e408783a71d72002c01b8033019200ec0548aeb05d102a627e80a8819316ac3148997017f01cc68540a99bc2342201dcd0b15823542019c039021e0e9c75c800b006e00ec27e8033191630b42488ed91f4e32643cf84290c463dc4291816880ef0c3c03b4033821e0e9c01b803900660fac75c800b049e02fc03bc18100aa3b240a783d902b500ce0c68fa70852341c7b28f0f006614fc14982db04ed00ee08783a71d72313464e849100ee128478d85b505a600ec2d083d6807713bc01d813080ef3ae40058f968073344c087803700ee00e40548629074e3ae4005841e8153340c6a280798952250a01cc10f007201ae2638c94807300dc087806b1a6600e464d406b992a043c01b80770072310467f824f092201e40358d3080f31adc1d380330852179c3de8e17116901ae62084910a7e0b1c25a81c700d61d1c25087e48073110c01c4077874e3ae40058d351a16110c1278039193a2afc2318d508073032434d4037821e00dc01c85ad00f201dc68d8c051a32323421884a91ec101de2d6807718263544218839d1f4d01de03c85af015212a403b8435137e0c3c16382a9218646748184077815212a4626801700ed02a65fc8c9d04a2069201cc037021e00e40548d1b0b5e16b468c8d170c46274c16382df137e12a464640a9821e05041f58ccd199216bc2d688fb0e6a02a425e8c4b1c322f0c53e9036815312a43e68e15030e31347d880a91689061e18c899c828333342d68141193a326c18c8434828316bc47d8e3905be1dbc4e982490c4641b46a74039806e043c2d785ad074e3ae40058039030e0e9c75c800b0b5e265c2d780a9028100e601c85ad0b5e327464d843519320c3c311917913a60af416c8420830f265c6a84141895231345a28f79058e10ec4e94039874e3ae42a782df030200e44324037821e00dc0c38141181234d46878ccd1992094418c85530eae293c35a8c91227e34ca0a0c187006e043c2d680790282346c68c8cc5191a14040a58de08283043c01b80790ed205040874187806e043c2d68079030e31046488d330952246403b41879a26043c8ca800b00f205062d68fb90b5a32540a08b43073a312c609895913da0c3c15991791a9905060878c950952050431185f91f2d05062d78c950952274c16389db09222a4c62640798b5e0b7c3b790310dfa46741544037821e00dc2d680791a6a343c6998ccd19920c6435b8553133a09243b78c9080f316b42d78efd11be277c22180590b2a42644e984e105be)) (q (ReplayFast.packedGroup 6 0x112a0a5c5610cad040668080a98152010207cc62101f102762e58e248123303404e8d37020201040488cfd074e00c4682814b2026341a0a5c0410122040467e80311a0a05ec67f8c3b1a1613f440f89788123040469081cb0122350c311854081230e9c6a19013012205ec6964091812233342d381910296351c4ba897083231bbc3ac8d4712fe25c456c4091812222b46a384fd0de61e4c0e983f48123013c32e80910b4e265c6a34173a12e0ffa080c09d020234da08ac59d1565040608080411a0504060b98193020202ac2e4842f0322129408a41918a7a023a080c10102e6064c0558d430082344c1268190820302ac6a181730326040436088c3094221f20c9c193189a005c0474193885e11ba0c8c59d0c3e1b0433a8af30cce10a42b441739a8634b409fc0ab026316741d48a4882270cc4550410189e613fc19a8550817718a422b409f8ff202ec04f409d805a348424f80ab013a03f668985cd01f30eac71240e58b9a389204ec36f008200b4690862f0756167404e8e551a5902766818085885e18bc16b40638b962902020cc0d008234dc1cb80ab0082018c0428c9304de0b7c17c80e51a75021605585a911e63252031c5ad00c60214317809c810b03e405585a9085e33340b8808511d20b1c391853c810b10bc3798e05115e021207cc0f9114a41bc45640f98c5e027421780ab01de16a407c906f11d20b6416881f3073645c449685fa81f318bc04e842f0de602163c380851e8a2d0a04ec0ab041234b2031c5ad008234f40318d2b085e310c00b8f1880c7010405585a90752172c4fe40418b5a30340e58041013a05cc2d48062813b16a469383a702f634cc7d98d510a7a0742031c26f05be46b40728d4c8083095c0e58041013a018c2d48a7f1929018e031809d9cfe13c2031c4a5077e16a419d826f05be46b40ea80e503ee03e2020c47b04ae072c08080630082027445280fd1a3a044c69440fd914a34b40e88fa10282353a04ec041013a347469484fd0f86378204ec0ef08f63ee2020c09d114a01046478c9103a23272020c5a905be09bc8d680e51a4a16a416f81d501fa12844c4804107ad03f62d482df04de46b407280f9914a45cc7cb409d88f60272031c47b04ae333403180f9114a16dc1dc8c9081f311ec12b81010396018c66480f901fa0ba464740fd8b5204c207cc47b00c6027638b82df1f72323a031c257199a04041888cc9039616a407784a902e2378424087970f3238b438f872f01fa03e44d6813f058e0b2419e8e7b04a6064c86189910492412c04e842900c6004488787ad0aee1f044c74101839616a42e48a7f1d1604047658333112e0b440c881f307360a4c15e89b5115a13cc6f08c98832316a453f81911cce323a0c8c8a51d960b1c19985c90c5a0a1a080c1cb1d1616a453f85c90c5a095c66681910202274c16881f307360c7c8cb87a5136a0d5c1aa849b22e6239c28e8581099a26342548c98820333342d48a7f068232446478f0102010d0666685c90b523fec254834084af0ea412b834506b60dac1c68f4b115a13c21c6c769094a0e347e485b719090e362db8c9c86d70244278435b9c9e0d160e5817b0b960ea42d48ab31a49095e12b81ca86832cdc3908c3e8677323c64e8a251921094e6638d0d04a634a2174caab192104c616f8130859b17cc2b74293809e225c0b283571d8613e48a2428789521b943d986ec84cb174c2a385490daa1db2129c31904a504565238e230f0613cc27f87cf022a3332131c5a90b960ea41f042578b520ea47d9425389522e3a070c61701c1041e2178106848319d4310863f131646a2116c5cb1b8d08563ed84a1218108261d485a91ca9075e2818e188263075c33989f7026215e42728862840b099480f8e7b06821e8411241e38c420fdc84f41d3882a2ef2015c48f0055072e0188d40838f0eac31082cc838716a46ff41ab806234ba054cd43015204cc3d240f588a203d20d4c0311a9500be1ee802e806b00d477e407b80f6347a054c0a9031b168c0c6838d00ae098c7ab91691f6e0b6432a8209022e165418d82af06a608720c6c05704c60b7c8748f570396163c1818a2e82d300c469c40a9815200c448b8d40815316b40548d1f0152349c61f810f04e2434c16382df191e40744d08b36815316b40d48d11035205a4054807b199633246218d3f04e2434c18c818d05be0b6448481aa831b01ec0c690d2835739045dd41a9815205a403d8cc904e2434c16f89a10122471c5588c9a82b712ac78c8f8f11e105060ad81410909069606380190fc106860638019008502a603d827121a602a44d0818d98860b1c59d82df19263de42d684ab1d2d061e21480b2815301ec86982df0b5a0b6416385a904e23edc09989a106d603ec04880551a9a02a464c41699dfa00d4087415b8b462acc10a814185b20b4407d413789563ab417941338b462ab207dc36b0a4d032648685c2806b16a402c844704e200d409940bf8b0e0f9c06786df0095028672d85c280d701ac4dd89bd0bb226e2035c2491372177c2ee89e280730b0c3224035816600d40e940378a060fc2019cb0b038d00c62eb8031072e34dc2eb810f006604dc01985d7021e0e9c01b803900d6333405080bf019224d454788ac819330540648bf4817f02444be843106b50286696806b8ed200cc2e985d7006e) (ReplayFast.packedGroup 6 0x456c117896706bd01be57f85f517d901b6317802d1f3a00e44d482bb056e045c192838f10ce0b6c16e84eb127a0fca01cc3ab0c5e039483882a48057294c3dc830f1441009e0139027007233a401c802d1b1e0fc401c83d1004e409c631802b17ad00e60139027005a01b4677806d004e409c00d83ab00de057c67a8039066a33c2037c027204e0fc40368015003618bc0378cf11dfa2b14600406f804e409c1f8806d17620fac20a84eb09423ebc67a902700363e7410080990576090c094835b139a0a64186406d804e409c0168db3004e409c1d5806d00de039c639815f0071039e813801b0756057c19a8c7a80df0fc481380150c5e0eac039802b023501b61f89027002a006c0378c8100da31cc77e8a0917ed01b681383f1002a01bc640806d082a24741a0406f87e2409c036802b9f3a080404c82b3005501b65f98319078d00e631783ab0a26173c86082cd1306064434e402b844e05644f8809f0dd21c741ed870900da039a013c3f1005a0eac01c802b004e2eb46718b2d07ba33a401183a319e20b140af8ce6804f00ac01c83f1114200b40768bcf18b62d5c0ac8f710dd21bb46c8877b0e121c7401182bf01d20e8c1c486931b1a45dc20a848f00de009c1de40ed805600e41f883ab02be228407683dd0276027c6318c6100460b141d18c5c813f27c404f87da82772f5c5ea802307463f645e840ed96be2d7401183a31fb22d6204fc71d094203a2015c039005a0eac015809f19de0d9415f82c707120c3c0af8de319d9027e015803907e222841d5815f01da04ec21083dd19ea093c162809f19e2233c600413b87e22ec40348bae81db2cc403483b2805700e41f888a100560eac0af83fa805700e41f888a101da0f7409d83f10756057c1ee862f042a01cc638802b173504ee1f8862f075601cc37687db08421c7425080e90237057c5f640ed8756057c317807308422e02074c159213615bc24784f301da2a34720403980720fc445086ef0e8e367c1b282bf058e0e240e28371066e07641a6834280730fc4450802d007203a46778365057e0b1c1c4837102330cdc1a68601068503a61f88039114200b46da802d023631a418c86ef0dda3c8480787470e3a092c126822702760564720822b1c7a13cc27d856f22ee1284247826901d203b40bf8119056a1cea09dc3f1005a2f741b28feb22b5046e0168b6680730fc4450813b03ae00e2034c24f06ca0afc16383891bae0c3c6f54039884608b41ee80030c5e33cc1b282bf058e0b6c1c4830f066e0d341a883430072076424a81c5211e1d2408d87470ea6128405c8785042201a43fc8249030e4492211c62f037a33cc1b282bf07120dc419b839906a22314175422d88422cc20ebc13b07e222840eb842118f1075e1f888a10c5e1bcc03986e90f0e1cbc210822d1b9e000c317831903ae1c64250856f00ce13cc71d422d8dd21cbc37787590de61e1c317807307e210845618dcf00060c64836824903ae111438c8429094215bc27986511c822e320ebc31915fe075c7208b7109e608b442c44218dde1d1c1b282bf058e0e240e2830f03b2403c11381b482770fc4016802304360acc09d8d9119d222845af8c6317ae0f744f881590fb61c7425084d901d904ee011813b19e50a664608299102d04ee01183f111421ba439784211dfa2fa46e78c79027636f2210c62f0dde2b0c613441f809e0074197823321be15fc8c7825706f2045a1f8c01d07e2014472b43f187e200740118d9e883716743f885c50c2e0fa21f8c01d141e0fc2206c37307c102862c780a087ff18bc16e83d887f718bc01680731b610fc600e802d00460fc46d98c27010a36f21fcc02d1b650fde1f9802d127a13aa1f9d1770df207521f8c04d003a395a1f3c02d23610f8608b823902910f6619382b0802b005400b8b9c87af005400b8b9487a7006c10088b301310f4600a8017172504a600d820101323e74868835b1df60c1409443cf8922269a1e6c055015e06043f043c7923a403a0b0c161184d07ce0bd84430ad602cc1bf85f081f3172c07c41a38c3a19d42cf83c70b02161c0f984e1084e068c4708404878f254c0d886b28747000c1d143b994d2009218ac6f30f3e1bbc3de84911db23e5c250868913ea39320fcc6ef0f7a1d643a3824f1e16384435b8f211e22076c0ee822b0bc60c540fc43b798ca0f3462e43b39f862cba015c4150de61f6c3c9877b094241fc1de84f3005508561ee82148617105483f830b07790ec631081a309190e5e2488e651dde0e5a1d2cde71bba28f43fc439d914a0f74379877b0bd20ef21cbc6f30ef60f74222840d07790e3624884fd0f390dae08b8003030629c420c901886d33ea47d590cc86b706dc8688efb00850d5e1d586271305095e11781b705220872112c057047a089206ac057016e02bc23680d4844b089412b8220868b11d42e043418632140c6fe433b882a13f400a8e0886731b1417443358b1a1e146fd8fba813f10cc04f42f9847206da178c7471f810ba617886a685af09cc0c580ae85931b0431285c91ffe14640dd42bd885a16343c28dfb06d20f1a025c5c5061a012a149c0571d3d0a1e1569191055d09be828823503f60fea12bc22f0656045a089c5d10225094e016833883e7161c2ba41a38c3a068a0eac02d083507463568440832700b48d941918b06)))) (q (q (q (ReplayFast.packedGroup 6 0x66423e4079914201a408d800102f601e46e38c27049e168418a895880f305ec6e380730b2a419a000cc7901ea002c034811b0002035c08c862900f104660398dd081af002c72e80799b7613c46ea4001823201a407a800b023601e400080d681d70f7450140d78016035c5ee8db71b722b445b48ad303f1035e001800b09e22fc41cb8b8480030aac15982e30922002c37980010f3e1c6c23e80eb0942035a03cc1531b8e32ec03c8dcc82a718a40a5c0731b8d046603480f50006002c08d8e5d0b9636cc3798a231b99003e009800f160503d608d8efd11420582034c11b0ee6009c114811b00d20afc311802306ca45e41638371027204641b282bf22f20dc418782c70c46052c1278dd70e861d5407a820a8297009c6e141398752027208dc11b1b2a046c09c814b0046007400d815317262c3c1db84110f25054e09c814b0046006c00e800b023612440a98bd916c21054208877b1ee60ef4214839d07b63f4c6c941538922008c00e84fd1d6e1e643c6907f17a5052e08d813b804e366a09ccd9f0237039c08d915b03b20d941638023001640f208dc2bf22f20c3c011800b13cd03d6113915b05fa00da076c2bf22f20c3c1b282c70dca03a68078ddd044e384c8ad40e780d236f463c801709221e6c6e74085856e4382034c0271b89014e15b81ff037100ae27e8eb71ce60fba013c62f07e2009c036805300560cbc31a805b04be00ec2bf9095057e43c408b822f04ae432c0d8823d052a42cc35e87a70b85014e31783332056145c8068a2b21ca014a032c03722b501767e88f790f1a128432983f4805700ac813805c805718bc015802700da46a4032914f07f10196015802d1b1e00ac016802707e218bc032806907f20afc0bb8c2080d30d3c0c0891500cd0196317802700da0fc487291a9037a01740118365057e000c73789af00dd017601583f880a701540a9402b8c5e009c03683f1005a00ac28a805d0ade45dc46c91a921ca054402983a100ca01a46cf40538a2a45dc2b78a410b960174317802d00a6040c1b282cd0dc2400c22c840480cb18bc013806d235214542b7806500d30d9415f86590c810196013851500ba18bc1f8917714560c9c247856f09be128452085cb054e00b416686e12006101421483cb232a1df43c0801b0e361edc1f4801b004e16c48ae862f006e279420b84ad0c2243ac08d82b3170231ec8468cbc805701946cf802b07e2409c6ca8d9d17a60b141ee8b5a8057009c1f88065005602146cf40658056019407382bf0c5e05dc0138389064e0c3c1f88365058e008c81381bd00d203a4060803722b6089c107875316f60e9461240e9857e0e2419383650c5e01b403740e780ca0fc4013802b010b0afc1c48327204e0d94011862f00da00b41d5859d235241f48a78117006e125430c915b0b863a941f4857b08d2458c3054065805601941f880150c5e02140398dbe810b0fc4317802700da00b404280e701d203b415e8a91058a006c37086f907ba03d458340ed875630a475c834f0302006c2798067170241fc250878b1bce1c62074cbf317da2e345f886b7049e03b2073c0150c5e0fcc27980730dd221b45f6406587e20054015862f004e01b41d581bd1b7a2fa40428415184e019475c801b01ce0adc0d880e880cb01941f9402b80560afc013862f00da46a4737411b849e1792076c34f227a13cc20140e986d606044e68f8900cd00ae317802700da0fc4016915d0b620ffc1ab81170baa07ec30c802b139a105c00d867707b60fa423486bd0942052c25683c90c160ac43c08249061e1d541088d9e81cf1674317806d071243ac193806f05a600dc08b8619139a170c2768ab480df272417581b5073e090a036c2bb22e100de0d881fb22e2045a015c21b056e0aec31783ab07fe045c0fd8619036e273420b8ea50cee1af417b860b20121c1a013c02d004e00ac01b806d0cc20afc677406d806e00b401580270c5e33bc0118365057e000c1c48233064a00e449d8116807308bc0fd915a806f009c01c802700da00ac013862f006e33c402f8a53038208cc192811b19e500de1d5862f004e03941f888a1005600dc07687470f0a1de46fd806f07ba1fe438c842d09420c2c5d7406f965e2bd42168868806f33d4598833f176100ae0138039004e01b41f8802d00de0f5c01383f10c5e00b40158b9518da008c15f8003071208cc192803718ce07040734037805a00dc637402b827600ac09d83ab0c5e0394016815916c636ac6d78da908220d944f88f870fa60b1c38e8747038a03a40ec84a122b604e40628dac82b304ec016841502b210443c989311b6905660168b6d16d2102c1c3413b87e200b45ed406f804e01bc01cc661057e00e2037c02700de01b6813806c80df18bc013806f0276056402f8a53038208cc192811b18f105661d5862f01ca0564076896b0e8d056663d8b19067e31ca09dc3f1173101be1f880270c5e01bc02f8a53038200ac119832517d2046e15f80e680df009c1f888a100de046c04f8f8707ba1d1c0768b7082370eac31780e507e22f845f28afd17be0afc07683890e8e1d0c18787850fce1c64250856f076213cc7978be280df009c1f888a1075618bc07286f30dde1e1c3c9874701da13ac03784a1082a1c644988b8681db18bc0118365057e000c16383890466071419281d901cf) (ReplayFast.packedGroup 6 0x45c16a86790cd2199c25086b51c92351a041c3eb08f6000404885a50c5203ac29985cd157a09ac02b852b199a0d34729830f1d2203b42148ba10f1e1cc4041816f01fa02bc066824681fb000438a8f3281db0a7c30440eb8002344a06bc04901ad03863fa80dc813b027468740d7800234dc314800101f90126024800101ae05ec0e540d78002072c06b800100920e9c2d38d2d000202440758fb31a8e25ec62240d7809200040aa4049809202660008d208093000402483a90156172c08a8d428093000404480491a5a000469b8a1d188a1244379827b1f2e17f43bd83c107d901260008d2d000202ac2ce8dff000202441d580eb188a2a740558d470092289c59e83dd013235147f18c9501ae37b466689cb0632140c0ce87db096e1fb43468f21201e1a2c2078413094607740ed83470a99026659e8c451182090433a8c95092a106c08881d91c5d01260008d4701220eac07580ab03a60674666805501c23514076804901323252076c00107c903860008091075603ac6a381d3033a333457b8bbd0156090424784951cca1e4c3bd83f5077a13cc1ed84b901c204f2075c8ad144e2292074c0011999039e2148f3480932bdc02a86210091035e1d58a27009a188457b818100ce12ec258813d0196065a024c34f0302143c02480cf827a033c0cb409985961bbc178815a811300046a1407983660d7a039c3790e5101be11c814904ed013e02780c7089e29d201dc2c1007500ce31080e4804f07f47ef401d809a0222002c3331ed644f402a80d68003000400e8877000200742e7806f183a009c000806f0216001415f8f9d006601e46c74033800a04ea00ec001003a0cc401982bf22f100ce000862d003a174404c833105d2039c01980730da24434473407380020074039892a806700cc49540e786fa04d2019c5d1066218b404c82e90bfe1f5410f82b7045e00ca04cc2bb22dd00ce019811680e7044c32f8134803b00146ca800100de009c00282bf1f3a366c452898500460074379879319ca2f4c2f486b880df00146cf4053803a0be2002c00501da0014025c2bf1f3a2292002c001000a014c7ce8099010a0aec113806f0096163c07380e900d201ca074c0850132089c4098c270402069409440e780a602140008f9d05760014037804b0b1e18b444e83e106523ffc1be8e8880df039c0298099044e03ac0008f9d0576021403740e78002014c7ce82bb010a039c03483e11139039e00080e7000a167c7ce82bb010a080431681bd113a06941f0827902e60ca416e86c30709039e7ce82bb010a1ce4037c0e707c204a2029c001000a01bc00580530001035e7b58ecb112e0ccc53882b706f60baa039d0110c5a1f2c744406f80020014452894b1b8d014e316814a800b057c039800500de035c02980e90131042e15f8e6f12ae22042cf806f0c661f04347404b8132080400d80f501920f4c7f98fe101a6012a07ac1fb036e0a6c06440738c5a057c00280531ed603d4039811681eb16740fd89cd0c32220c2e140eba022042a074c2c906521d9411c82cf02e9039e19482dd1d11035e2cf862d02be17243608007000a01bc7ff80531ed60ca415181170a96199c0fd861909c6170c7558604810713fc0a14073865200ca037c0050eed01a619482db1d1100ce2e48338800300cc000803980720afc311836522f20c9418d811720fa19f41a4828c807707fc0da4033800200cc4d4808501ce017c0348233022e096c19290fd06d2415c15882a9035a17ba019c001004e00cc073803b00de371467988a5130101be02f82330ba6097c8a88547045e0dfc08b889312160b4c784851104c900ee00080e7004e00ec1298dc516fa36cc4428e4b07ba280c6e6403b8002039c06e805f0466174c019825f0076243c8a880830a8e08940c2822f11260da4485889f06021702034c05f04664584212822f149500ce0288233046a00741e290df20a2165420f87a9053a045c192918f002b0de415840018066409c08d877300d200cc15f8001004e0f4400a80731b1e12cc62f803306ca0afc8bc8371061e0b1c311800102360ea40de84911b462f4c6ce891f13aa339460f806d0886035c0374015800200cc034811b004e0efc039801500f3317c2488b5b01d6368200ac2bf002901ce000813a802b00544974069823604c4019cd9f0003046c3b9811b00020afc034803306ca45e4163830f1bc601e2019c11b00d20004019862302f6221c0398dca8067046c03480010046002c01940d787be3f4a019c2bf22f20c3c1b282c7004e03a431185a102f605dc5c58be70886277c1278fd309420f8c019895317d501a600082bf00d203d406b8c6f110e008c00d8b1d07ba1fdc61982ab09e2320a06bc0f50002188c034811b004e008c098801501ae31ac5ca8acb1621035e1b282c70036002c31180d7162a2b2c2788c7c81af2e6c06b8b9e81eb0004034811b004e008c0058131002a0afc3119179061e0d9416380e917b601cc2788bee81d303a48bf40d7849e129401940158036000c0d140018002046c0078c27002a0572007c01b1df9000608d8001001e320403c824f11421bcc03987bf0db218a45308b9d163207e463f407982f631da007c11b000201a403c800f02f61bcc3cf80d7092211f42508dd1049e01cc2c88e4d17e62e1c0f78c2a81af1bcc3cf84911db2)) (q (ReplayFast.packedGroup 6 0x35d460d83a9074e0eac0298251074e359460d83ab074e165c1d48593094e214447680731ade1b1c307895108a501ce047806f802e3142029cd571aa635546278017182d0116067801c807f007406780530b2e00741e28001075604441d383a90b2600841ae806f183600fc0c1818f06fe0dec1c180450116183c068804f105a213c41a884902b2192c1288d86808b306c07783ab074e165c1d48593225e03fc367860f09aa138c068884d109e20d4405864903c900fe02983ab074e02f40398045003a00041d5811100a601bc60d85970b320e9c1d4859300320b6c0868a19020a15b40db803f099202042bb8499012a05dc30780d1107a21041d68846812b1664158407380a601bc89782db0219011600e800107560444029806f183616641d380070b2e0ea42c98045021a0de41be837100e609fc303846b08a615640418833104a02544034073874e165c1d485930c1e029a022c053003201cc09284e1008901ce897801d00020eac0888c1b0b320e9c00385970752164c78284c90aae01cc041817712a2029e068882d1006025441040838d4e055c4b940739096209404b880680df031c0c5808d021a020c272810480a7001c02980c700de0b5c00e801904720f8409381ba80df014c034816307520e9c02980690fde031c2cb801d078a0eac0888019014e01bc046810d02f208047c0406f8b2e00741e283ab022201ba034c597003a0f1406b4053874e0ea4034827f075604442cb801d078a09e40008c1b01a220b432380ef00420804029882705ce0a0c0f08835037e1d2a034c01d00d201cc067c20100a501ce2cc83a70b2e0ea42c982e70d8e2a9c335406980d2007400083ab0222165c1e28599000e0ea42c9887902ee0f841c0837f00e60b9c33584c5029e055c4b98675019d053e1d5800707520c4428d8167029d01a600e8f6b00d20f820bbc597003a0f141d5811110f210320bac3a90002306c1d3827f04f2034441681091e66005c627825118a505961d385970752164c36089450c1e156422940bd86fa02f408681251e0902f61c1837d0209022e1d3800707520064229858308da119c389808a815b0eac1d384cf0aba201441c8285017a0d9c3af8710814f0e9c00383a906fe029c0568567051218c42294163874e0ea413f80c70fde001c00c80af0ace11442c3846708d23d8c7b6836281af0eac08880070032031c6f880b106fe09dc4d88f6501ad051622a8d66821325746b740d181a235842188d6681a310cc2178d6e819f0eac6bc849b10a502760558cfc81070eac1d38007016204342af84c8808f0eac2cc83a7000e164c0638909015e0234177896e803b0eac0888007008e033c04e801d01a20244063808d11720bac0848083018e02341d58111000e09dc1cd828f02c904262cc8597148a0c5c15740d1813a011c048859905620914156800702c619541ca81a11212285c0b2401d803a0ae46a1401d873e166415682af003a024204ec0470b32027408482d3028a0ab204ec599000e165c06882b1055e0b6c04e81a70445034602380d1013b027406740d1800e0064192831b022e034411887a882cb031c00c87a882c716640b182ad003b007417f82fd034100761b880191d52045c1a6801c82c7031c003834b028a1d144f78116828b0c1418181a0824f0d5400e408d800e0232067c3ab0222340a046c37906f602ba023c0470121013e1d583a7075209fc3b3882c808f013c1cf8047018e006410183cc809f011c00380c7015e06142cc8019009e0abc84a811702ca0d4c00e404f808e001c06380af0b32165c22b8019063a051411f801c808f16642cb8457008e0e7c1cc823f0b32058c1d581110b2e115c1cf827504ee013c0639095000e00640468e990a860514067812703421a948be40478b32058c2cb84570756044400c804704ea045c18e81650ec20072023c0070752006414880d1051e011c046870b1d3105666278d551aa6356c0ac8d5c82c70de41ec41118b260442090c2f502c604841c587c481eb168c07a80c9052a441a0b7c89505b2462c08b4161803607ac0e6889505be431454382b082bf0afc0f68fe5036a286c3d7917882b312440f841438c3a39bc4409171112e1ac209dc1590276050c0204159984e05648138c0c82b304ec0168041112a05642d181ed02bb03240ad90ad0f4e0db20adcf89146619fa0acc13b02ab2a2c020415385be0d920a5c4190369027e194831f03cd004e00983dd013d052626d804082870b84867413b983604d6000809081bb024406e811482630dcc148827c825302a42d488f282470c1418481b88237017c102410987260b4c091810921b6041208cc18d008104560188d0482270c8c1964111925202a2085c10b238e328a085d1c71e6610b465440b380aa02ca07ec4f1076a0eec50140f784d614ac07e844701ee147c47140fd80be111c07b826b0d321a5c30582a10165038621686e681af0e7c14881a4819b000404ec0491a25020e2d286290092000404880d70106027429985cd157a09ac02b852b069a394c18780cd0c060c9408b82d50cf219a433384a10d6a038423d8d3519923922066c47b000202442d280ed088e2ee46668cc91c82310204ecd0f07520272041c0d708f6000404885a50c5201241f58083009a03ac2998603157a09ac2958ccd046e394c18783251d22) (ReplayFast.packedGroup 6 0x19042dc805f003e395c03080b50326380c2944061814a0364305857b21e9017e02688b9016e032c22784e880b7167414f860680a70044000802d021e0eac31780e480a300440008d2c804f01442e98077004d014600880478002043a013c0890021004e244893d213d00460088027002500f631091811502125c83440338af6161c1f34011800600440098fdb112a08cc08b8261064a15cc0d7821c805311d430d402788020042009c119002100260c0805b0b9a14ac1358abd06420cac06a8f6f1e1e180c1ac8f37089e045c0a880092212146c2cc8535214d00460238d81002200cc0098d6d0c4601bc013803d00460afc3ea8d8512e600a42e6859d093900a64bc8c370052314a027caf916560e1c58640279b02188c00883bf004e14cc04e402780de011c00880131ada333427f88d7183630646c286ef0fd6009c2e6859d0a5609ac187868d0d6a039c30740119aca0044023cd75006700cc01cc02d1ac900ce01c83ab0066360201ccd7f00723604310802d0756004c6b6809d18a2005c0838c1b229a2d341ee82c5179208ec86f82c304dd00f615f86348073360401c8d7f19b6004c6b6804b00523f646c24039805a0272009c03d007200b4009809d0072004c07c8d42802725dc009803d0ba60f1406e4013807200f402f85d3169a2f240098cdb0a2a078c6c04013807a00e4628802d0026359201cc039007a35d2022c621092a190c2718488807b00f408c4039807211ec01e80a88073011402f82e50071011623d809101ee0452021c1ed01e900de0ff8036805701640f94025800222f200ec0011ad9005600381488023004400e8043008a0a4c1d38fdd001600545c889b709220f3c5d58465179a13f401581f50c2500562e38057082a011c7bd8221061e096400a8d85022600ec6c04015874e13f4012878f1b0238543f490771db20052023c4150ba2314424883b91b09010e0218010803b004400e8042808b07a46b640438b8e045200ec04303d235b46c08293035e0e9c7ee914d18a212442e383a70b420314740801c80870e9c7ee914d0b2216544728d6d1b0241dc30f801d0922314200ec9b7134e336c6c2899b003900460488011074e01140218ee0808b188c6c040438b2a086410b9049001100460488c1b008601140238d6d00221bcc3cf879300a2013c2328053082a00946c2405397222ba45e6405189fe04ac6b98b90809f35b40168bab025621ac4b98cdd1d423602023c17b22c2415c098915b1b01011603a8b4c80870e9c0288ecf012100fe04885c7035500e601c8d80807b3f6c02f85d303da046c1b4803d219e052c82b403d8b4607b42e0821322020d82013c3bf0139007601683a70336030c1ea8e4d08ee21ba006c00d21ad006601d8623064e0194011401598a63cbc62b4007944e006403080210b260ea42cb83a70756044400e8001078a001c1c982ed03fa048c871802721c20684021822700fe020424d8d7905f60c1c52d8c1b103220bc41b880d108620a442a819f0a620d9c14186d709ba077c09087510e9e036c39686e3023e0cf48078052800f007400083ab02220e9c2cb83a90b2600fc0228015099e15740238c1b000e13e41bf803d04fe159c04a403d874e165c1d485931092183c0684007803a00041d58111008e306c1d3803f002a15742678045194e006441180071092026c04b8831100a0de441c80f1101e04bc01e883f037206dc7fa808110a20eb44224007803a011c1d383a90032001c229912b01a63ba2003c3a70752011c44883ab007e00542678111003a00042ae8823008a329c2cc80070b2e15642b2885701060dc441c80f1025a203a023c3a7007e0eac088801d000200542ae84cf008a166400385970752011c139838106fe0dcc034804f0ab2020c42b404f874e00fc1d58111003a000400a855d099e329c0638045011a20e4023837f104603c4407827300d20ea45398450808f031c022808d01260e9c01f83ab0222007400080150aba133c03080211be220c405685d702c50056022803f000e0054063804f015e0614023404f802a031c022808d003a16641d383a90b2609cc1c080690cd608043f781791f0100560228599009e05dc00a404f803a00041d581111836011401f8ca7074e0ea40278073011e1b1c13f808a811f306c1d385970752164c047827f012b29ac229408f874e165c1d485930c1e022e068882c80e70eac2cc83a7000e165c1d485790d9204b4404807301160dec40e80f3106245b4041883281170eac2cc83a70b261b341c2407386ea0dc440e80f11055013e1d483a70756044400e80010b2e0f1401f8ca71836014c02285990b260944039837106ee199c33584e309962544068804f0212051421c8c1680e7007400083ab0222165c1e2803f194e01141c885990b26022c039808f0af21b240968095031205ca04ac5770002306c1d483a70756014c1288599000e165c04a816b014e13cc04140a78002306c1d583a9017a029c18840bd904a206c408817101be30da04acc1b074e001c2cb83a90b26055c27985590c1e0252053c16502e9023e00e8001007e0eac0888045074e022c0398d79003219d404787ab1c8e0804189409581a2013c0a284390215022e1d5849b011619d4047c5990b2628ec334408b87560e9c70e40738756044400e80010b2e0f1401f8ca7008a))) (q (q (ReplayFast.packedGroup 6 0x9c0498409026607b486784011fba3bc4163801f162d009e03f8b828037006c5b9842d0812433c7ee807105be3c7c593401b804e006c16f90ce804f024c2048133219e10047ee82c7003e2c4a00dcb25085a229c78f400b80060074007801b16ee2d2c5b28b6f015207b486784011de20b7c0058b75155e2c8a00dc00300360404012d0271b01006e00180a9003602140f5816121aa1f8400b816f039d0076001800100920074688801d0006000459d807b000e167455e85cd0a5609ac1a680ed00b6113c85c401d801e0334000801d000e009c0128b36804f000459c40258002009a00ec00f003a033400080250132009e0be8ccd01560cbc2954025800234740128001015600342958d35065e12fc074401d80920004007801d004e015c68c4027800e009c17280010052354400084fd02562f0a014c0011a65009e00080491a3100760008b42801f007400780490002005468c400f8006003c6bd802916ed003e013800f16d62d4c86782df1c9e2c9a013c0030152342200ec01d004e00b40178003015204fc6c0402f804e00bc77e801b169900ce00d8b0c805f0ea404981331dfa136c8678fdd058e007c16f8e4f1611007e0f685a3094a124445b87971bce1d7409b864f0cda42b4502801f07b6284c27784e7078622ac4d188db08c20a2c269402d800600b45a588a5015200d42d190cf16ea0b1c16f879516462de42558a92805b000c77e801b0201009e00180271ac62d94014c4db0151009e0018027169222940548efd219e0b7c58890531641009e0018efd003602a467e401d8002012400e80151a1900760018001019a03dc0554015800603dc01340138752271a006cc190269000e029800d01d6000a006c04900070034001801d1b010036001862f0c56004c38080030026018c0068d42802718ac16c80030b5223cc3558061002a098c0208ef104e200a40168013134200ca016c62f006d00a60e18002802b000c2d488f30d5600541c48029027600d4778800d013e0fda014c09302aa005400185a911e618bc3558029124208241fb40299e7e000a00ac62b05b20b4415d81170d560afc02140138b0615ec29081d48007000c1c790eb0026168c46940138026360402980cc8027000c8758029057e02aa001c36f002a000c00980011ada286c8138d7f005226dc0708b4c800718bc00080150052014c016802f1436008c15f804f204e000c1d183891b0a1b2c1878371007200ec0da8019050e241c19b83510c8216cc2de85b9090635fc01e848d09e60ff403583dd16a62be45868267165500f625081030e4e2b9409d4039857e0e241b880230746000c50d862f00a601e41a68301066e00f4143851502da15bc0818150805f0054009402d800200542cf82dd023a25546c0862f00a60afc0a1838900be0cda00fc4db215a01341f4401580a600b431b86ab05b20b4402380410266045c01c8389124200bc02a81c7002a074402285d51dfa01644ff801f016246bc06581c907d2028202ac6ab05a2011c6a1403985b20b443558047008204cc0718116805300a43158038805300e43558028809b07b42d18345215900a601c82d1008e01040148d43002b07dc4d0801505b20b4409981170c6e18bc02981c7125a07443d291b7017e01142ea80a311b204f2014c03905b20b4402380410266045c31b80530052071c0a0892d03a21e9403080450baa3bf402c89ff003e02c4065807d080e1012014c03905a20b640238041026618dc2d18028806702d405b804d234900a60ad862f0052270402a803313c9015601687a707d211a423b857b0166431a014c0c900521712023c5a3005a136c0f6815f02b900e601680470071013e0058023029900de0328528805f162c84481d4803b188409c800c802f09741368116802700046c0400d8c42004c00b9027006e23040a980011ada0afc1c4830f008a008c00188a500a6286c1b282db018200b41d59013136e361400e8337009e0d340e8834306a2076432085b90a4204f4246852d001a06745d5400d80a600b40068879032e02e40178d64806f162c25d8066801b26dc016857b21ee182c214843d1ee604ec382800d07ba359200ec59d0046286c1b2806d006e006408b87af0536170c1f484690af643dc305401780aa004c02481291a05004e00b801d00ba004c037405d94360d941638a8b204e01244db8ca718a201745a6401d803a01560298d12803b000400b80531516327c62783651436409c1638bc7168e105402e4017802e34b2009c5a9008209c47db8ef121a6004c1d58eb900aa1aac16c80fb23560a5c14e801f016602bc21e8193028e455200bca8b0039004e009800100ea005c03f8d6c802f004c03a8001002e01fc0394017802601d4000801700fe336a00bc075002601fc0408083002601d404980010bae0eac8098d850a06314400b89cb033a09ec04386f1083a1e1c1d7842b05020bcc12a4083802600046534081802600040168d6500ea004c03fc2711fc901d60aa8075002600b403bc0011ac901d6009800100ea05546b6407582aa004c0008c1b204e229431081068027004c048407380a63562009c01300df014c034cd130092340a032c02d127a064a030c58b0329017e1cc834b06a239bc14340138756404c310802d21a61aac778813304e20b6400981f7125a149c24b834911a2) (ReplayFast.packedGroup 4 0x35d4628838d14362f22003c00900023604007804b0002360450d8003000a001c0008d751b022f2415f862322f204e4628830f1afe12444ac84c31836336c0a1801900da360c77d800d0056002a007c009000236046c280130b9e0ea4000800f0b42002c006c003000203f46ba4009800600240548d02801301240024007840e001600b8009002a0074008800d0002024400f800b0156001400d800300220004006801f001602ac2e680bb199203a4048800702fa04ac5dd401f800600440008091000e171c0b4803f006206a419d8bbe802b004400080150121007600880011679006e00180110002024407b8d2c8013005c00880090016000404885c70395002600180090022000469b400987ba008400d87c70006004400080ab012203dc028817d01d221746a180091929006e008801b02fa03a4008800101561734048826b0a8d006e0018011000202ac04880f70cb5005e689801702be367a00bc0011ab1003e4cc8d828017000c00580a901323592005cdb302be01da002c0050016136c00e800b004a0012005c003015200740088068800b0074002800301522cca002c00b003a003c00b8d6d1b02286c0118af9006610541c683cf1b0a001459540178016003c44a801b16c610242008fe51fba2c4400b8afb071a3dac5b6401b8036)) (q (ReplayFast.packedGroup 1 0x3c1c63c40038b5a22540f690cf036a0b6415d8043022d000600480011b02001c6b6800b1b0a000c0008d75130a286c66d89b7079e3142005c0030002) (ReplayFast.packedGroup 0 0x40048fe50492136c0af8003044e2df4002820d0eb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28229 : (runProg 6 (evenMask 217) (s28229,get4 s28229 0) p28229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h73 h74 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28229 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3886,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1031 116),Z6002,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1917,(R Z7079 u58 58),Z1917,Z1917⟩,Z2832⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R u32 Z1203 32),Z6314,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7291 u58 58) u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3105⟩,⟨⟨Z548,Z5092,Z548,Z548⟩,⟨(R u96 Z1446 96),Z6729,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z7494 u18 18),Z2314,Z2314⟩,Z3351⟩,⟨⟨Z761,Z5266,Z761,Z761⟩,⟨(R u96 Z1607 96),(R Z6878 u58 58),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7624 u54 54) u58 58) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z4224,Z141,Z141⟩,⟨(R Z1091 u81 81),Z6076,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7140 u54 54) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4859,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),(R (R (R Z6384 u18 18) u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z7323,Z2189,Z2189⟩,Z3154⟩,⟨⟨Z591,Z5133,Z591,Z591⟩,⟨Z1500,Z6770,Z1500,Z1500⟩,⟨Z2345,(R (R (R Z7534 u18 18) u54 54) u118 118),Z2345,Z2345⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5375,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6916 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7680 u54 54) u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3708⟩⟩,⟨⟨⟨Z187,Z4592,Z187,Z187⟩,⟨(R Z1144 u118 118),Z6154,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2015,(R (R Z7207 u18 18) u74 74),Z2015,Z2015⟩,(R Z2994 u114 114)⟩,⟨⟨Z377,Z4931,Z377,Z377⟩,⟨Z1348,(R (R Z6474 u54 54) u118 118),Z1348,Z1348⟩,⟨Z2231,(R Z7396 u58 58),Z2231,Z2231⟩,Z3248⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5166,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z6803 u18 18) u58 58),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7557 u18 18) u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3500⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5563,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1770,(R (R Z6956 u18 18) u58 58),Z1770,Z1770⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7813,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3827⟩⟩,⟨⟨⟨Z247,Z4742,Z247,Z247⟩,⟨Z1185,(R (R Z6221 u58 58) u74 74),Z1185,Z1185⟩,⟨(R u48 Z2039 48),(R Z7234 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3044⟩,⟨⟨Z475,Z5060,Z475,Z475⟩,⟨(R u89 Z1401 89),Z6622,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2273 112),Z7422,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z680,Z5225,Z680,Z680⟩,⟨(R u32 Z1574 32),Z6828,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),Z7597,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3543⟩,⟨⟨(R (R Z1012 u18 18) u52 52),Z5767,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1851,(R Z7013 u58 58),Z1851,Z1851⟩,(R (R Z2808 u51 51) u53 53),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4068,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1063 u5 5) u17 17),Z6026,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1922,(R Z7087 u18 18),Z1922,Z1922⟩,Z2836⟩,⟨⟨Z294,Z4799,Z294,Z294⟩,⟨(R u32 Z1215 32),(R (R Z6330 u54 54) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u73 73),(R Z7304 u58 58),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3121⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5105,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),(R Z6748 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2328,(R Z7499 u18 18),Z2328,Z2328⟩,Z3375⟩,⟨⟨Z766,Z5277,Z766,Z766⟩,⟨(R u32 Z1629 32),(R Z6887 u18 18),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z7629,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩⟩,⟨⟨⟨Z160,Z4288,Z160,Z160⟩,⟨Z1098,Z6094,Z1098,Z1098⟩,⟨Z1977,(R Z7167 u58 58),Z1977,Z1977⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z336,Z4878,Z336,Z336⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6402,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2205,Z7328,Z2205,Z2205⟩,Z3158⟩,⟨⟨(R Z612 u74 74),Z5142,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1505 89),(R Z6779 u18 18),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2350 48),(R Z7538 u18 18),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5464,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6932 u18 18),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z7772,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4628,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1148,(R Z6170 u74 74),Z1148,Z1148⟩,⟨Z2020,(R (R (R Z7212 u18 18) u58 58) u74 74),Z2020,Z2020⟩,Z3006⟩,⟨⟨Z382,Z4971,Z382,Z382⟩,⟨Z1370,Z6570,Z1370,Z1370⟩,⟨Z2236,(R Z7403 u18 18),Z2236,Z2236⟩,Z3256⟩,⟨⟨Z654,Z5178,Z654,Z654⟩,⟨(R u32 Z1535 32),Z6809,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R Z7562 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩,⟨⟨Z967,Z5610,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6966 u54 54) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2718 113),(R (R Z7844 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3832⟩⟩,⟨⟨⟨Z263,Z4751,Z263,Z263⟩,⟨Z1189,(R Z6238 u18 18),Z1189,Z1189⟩,⟨(R u112 Z2061 112),(R (R (R Z7260 u54 54) u74 74) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3049⟩,⟨⟨(R Z481 u9 9),Z5064,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1406,(R (R (R Z6678 u54 54) u58 58) u118 118),Z1406,Z1406⟩,⟨(R u112 Z2280 112),(R Z7431 u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨Z707,Z5234,Z707,Z707⟩,⟨(R u32 Z1578 32),(R Z6853 u58 58),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),Z7603,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨Z1017,Z5903,Z1017,Z1017⟩,⟨(R Z1866 u98 98),(R (R (R Z7028 u54 54) u58 58) u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2815,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4104,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6042,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1928,(R (R Z7092 u18 18) u58 58),Z1928,Z1928⟩,Z2840⟩,⟨⟨Z299,Z4817,Z299,Z299⟩,⟨(R u96 Z1232 96),Z6346,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z2145 34),(R Z7312 u18 18),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3140⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨Z1476,(R Z6755 u74 74),Z1476,Z1476⟩,⟨Z2336,(R Z7505 u18 18),Z2336,Z2336⟩,Z3392⟩,⟨⟨Z771,Z5298,Z771,Z771⟩,⟨(R u96 Z1643 96),(R Z6904 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),(R Z7657 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4400,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1124,Z6110,Z1124,Z1124⟩,⟨Z1993,(R (R Z7185 u58 58) u74 74),Z1993,Z1993⟩,Z2976⟩,⟨⟨(R Z348 u67 67),Z4910,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6422,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2219,(R (R Z7338 u54 54) u118 118),Z2219,Z2219⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z617 u74 74),Z5146,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1510 89),(R Z6790 u58 58),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2363 48),(R (R Z7543 u18 18) u58 58),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3446⟩,⟨⟨Z923,Z5531,Z923,Z923⟩,⟨(R u34 Z1725 34),(R Z6943 u58 58),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u116 Z2660 116),(R (R Z7787 u54 54) u118 118),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4652,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z6182 u74 74),Z1164,Z1164⟩,⟨Z2024,(R (R (R Z7222 u54 54) u74 74) u118 118),Z2024,Z2024⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z391,Z5007,Z391,Z391⟩,⟨(R u89 Z1388 89),(R Z6589 u58 58),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2240,(R (R Z7408 u18 18) u58 58),Z2240,Z2240⟩,Z3262⟩,⟨⟨(R Z666 u73 73),Z5186,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1549 96),(R Z6815 u58 58),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R Z7566 u18 18),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3514⟩,⟨⟨(R Z984 u81 81),Z5732,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z6974,Z1812,Z1812⟩,⟨(R u113 Z2725 113),(R Z7850 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3856⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4757,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1193,Z6266,Z1193,Z1193⟩,⟨(R u112 Z2070 112),(R Z7268 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3077 u52 52)⟩,⟨⟨Z518,Z5068,Z518,Z518⟩,⟨(R u32 Z1419 32),Z6710,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R (R Z7463 u54 54) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3326⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨(R u96 Z1599 96),(R Z6860 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R Z7609 u58 58),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩,⟨⟨(R u116 Z1022 116),(R Z5962 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7034 u58 58),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2821,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4164,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1078,Z6054,Z1078,Z1078⟩,⟨(R u34 Z1937 34),Z7100,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u116 Z2873 116)⟩,⟨⟨Z310,Z4825,Z310,Z310⟩,⟨(R u96 Z1241 96),(R Z6370 u18 18),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7317 u18 18) u58 58),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3150⟩,⟨⟨Z579,Z5127,Z579,Z579⟩,⟨Z1486,(R (R Z6761 u58 58) u74 74),Z1486,Z1486⟩,⟨Z2341,(R Z7510 u18 18),Z2341,Z2341⟩,Z3399⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨(R u96 Z1648 96),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2518 113),Z7665,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3701⟩⟩,⟨⟨⟨Z181,Z4492,Z181,Z181⟩,⟨Z1133,Z6134,Z1133,Z1133⟩,⟨Z2009,(R Z7198 u74 74),Z2009,Z2009⟩,Z2985⟩,⟨⟨Z353,Z4916,Z353,Z353⟩,⟨(R u89 Z1337 89),Z6446,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2227,(R Z7374 u58 58),Z2227,Z2227⟩,Z3228⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨(R u32 Z1520 32),(R Z6798 u18 18),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),(R Z7548 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5543,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6951 u18 18),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u116 Z2672 116),(R Z7794 u58 58),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,(R Z6202 u74 74),Z1177,Z1177⟩,⟨Z2028,(R Z7226 u74 74),Z2028,Z2028⟩,Z3035⟩,⟨⟨Z405,Z5030,Z405,Z405⟩,⟨(R u89 Z1397 89),Z6602,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2255 48),Z7416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z676,Z5211,Z676,Z676⟩,⟨(R u96 Z1559 96),Z6821,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),(R (R Z7573 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3524⟩,⟨⟨Z989,Z5744,Z989,Z989⟩,⟨(R Z1817 u67 67),Z6981,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2795,Z3860⟩⟩,⟨⟨⟨Z284,Z4763,Z284,Z284⟩,⟨Z1197,Z6290,Z1197,Z1197⟩,⟨(R u112 Z2076 112),(R (R (R (R Z7284 u54 54) u58 58) u74 74) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5072,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z6718,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,Z7488,Z2310,Z2310⟩,Z3333⟩,⟨⟨Z739,Z5262,Z739,Z739⟩,⟨(R u96 Z1603 96),Z6868,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7615 u58 58),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3639⟩,⟨⟨Z1027,Z5978,Z1027,Z1027⟩,⟨Z1900,(R Z7054 u18 18),Z1900,Z1900⟩,Z2828,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1034 116),(R (R Z6010 u54 54) u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1918,(R Z7082 u18 18),Z1918,Z1918⟩,Z2833⟩,⟨⟨Z290,Z4775,Z290,Z290⟩,⟨(R u32 Z1206 32),Z6318,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R Z7292 u74 74),Z2110,Z2110⟩,Z3108⟩,⟨⟨Z557,Z5097,Z557,Z557⟩,⟨(R u96 Z1450 96),Z6730,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R (R Z7496 u18 18) u54 54) u118 118),Z2315,Z2315⟩,Z3352⟩,⟨⟨Z762,Z5267,Z762,Z762⟩,⟨(R u96 Z1608 96),Z6879,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R (R Z7625 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3647⟩⟩,⟨⟨⟨Z152,Z4232,Z152,Z152⟩,⟨(R Z1093 u81 81),(R (R Z6082 u54 54) u118 118),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1972 u98 98),(R (R Z7147 u54 54) u118 118),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z329,Z4860,Z329,Z329⟩,⟨(R u89 Z1281 89),(R Z6386 u18 18),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2197,Z7324,Z2197,Z2197⟩,Z3155⟩,⟨⟨Z599,Z5139,Z599,Z599⟩,⟨Z1501,Z6772,Z1501,Z1501⟩,⟨Z2346,(R Z7535 u18 18),Z2346,Z2346⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5397,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6918 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7681 u54 54) u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4596,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1145 u118 118),(R Z6158 u58 58),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2016,(R (R Z7208 u18 18) u74 74),Z2016,Z2016⟩,(R Z2996 u114 114)⟩,⟨⟨Z378,Z4932,Z378,Z378⟩,⟨Z1351,Z6478,Z1351,Z1351⟩,⟨Z2233,(R Z7398 u18 18),Z2233,Z2233⟩,Z3250⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5167,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6804 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3501⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5565,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6957 u18 18),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7823 u54 54) u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3829⟩⟩,⟨⟨⟨Z258,Z4744,Z258,Z258⟩,⟨Z1186,(R Z6226 u74 74),Z1186,Z1186⟩,⟨(R u48 Z2048 48),(R (R Z7235 u58 58) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3045⟩,⟨⟨Z477,Z5061,Z477,Z477⟩,⟨(R u89 Z1402 89),(R (R Z6634 u54 54) u118 118),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2274 112),Z7425,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3317⟩,⟨⟨Z697,Z5227,Z697,Z697⟩,⟨(R u32 Z1575 32),Z6848,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),Z7598,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3564⟩,⟨⟨(R Z1014 u52 52),Z5785,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z7014,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2809 u51 51) u53 53),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,⟨(R (R Z1064 u17 17) u53 53),Z6030,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1923,(R Z7088 u18 18),Z1923,Z1923⟩,Z2837⟩,⟨⟨Z295,Z4803,Z295,Z295⟩,⟨(R u32 Z1218 32),Z6334,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2134 u73 73),(R Z7307 u18 18),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R Z563 u67 67),Z5106,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z6750 u18 18) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,(R Z7500 u18 18),Z2332,Z2332⟩,Z3384⟩,⟨⟨Z767,Z5287,Z767,Z767⟩,⟨(R u32 Z1633 32),(R (R Z6896 u54 54) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2485 112),(R Z7631 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3663⟩⟩,⟨⟨⟨Z161,Z4376,Z161,Z161⟩,⟨Z1103,Z6098,Z1103,Z1103⟩,⟨Z1988,(R Z7171 u58 58),Z1988,Z1988⟩,(R u113 Z2936 113)⟩,⟨⟨Z342,Z4883,Z342,Z342⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6404,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2209,(R Z7329 u58 58),Z2209,Z2209⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z613 u74 74),Z5143,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1506,Z6780,Z1506,Z1506⟩,⟨(R u48 Z2351 48),(R Z7539 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5473,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6933,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z7773 u58 58),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4632,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1159,(R Z6174 u74 74),Z1159,Z1159⟩,⟨Z2021,(R (R Z7213 u18 18) u74 74),Z2021,Z2021⟩,Z3018⟩,⟨⟨Z383,Z4978,Z383,Z383⟩,⟨Z1380,Z6574,Z1380,Z1380⟩,⟨Z2237,(R Z7404 u18 18),Z2237,Z2237⟩,Z3258⟩,⟨⟨Z660,Z5183,Z660,Z660⟩,⟨(R u96 Z1546 96),Z6811,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R Z7563 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3508⟩,⟨⟨Z971,Z5658,Z971,Z971⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6968 u58 58),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R (R Z7845 u54 54) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3852⟩⟩,⟨⟨⟨Z267,Z4752,Z267,Z267⟩,⟨Z1190,Z6246,Z1190,Z1190⟩,⟨(R u112 Z2064 112),(R Z7261 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3051⟩,⟨⟨(R Z483 u9 9),Z5065,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1411,(R (R (R Z6680 u54 54) u58 58) u118 118),Z1411,Z1411⟩,⟨(R u112 Z2281 112),Z7432,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨(R Z720 u74 74),Z5242,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z6854,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),Z7605,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩,⟨⟨Z1018,Z5951,Z1018,Z1018⟩,⟨Z1871,(R (R Z7029 u54 54) u118 118),Z1871,Z1871⟩,Z2816,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z6046 u18 18),Z1070,Z1070⟩,⟨(R u34 Z1929 34),(R Z7093 u18 18),(R u34 Z1929 34),(R u34 Z1929 34)⟩,(R Z2865 u52 52)⟩,⟨⟨Z300,Z4818,Z300,Z300⟩,⟨(R u96 Z1235 96),(R Z6350 u18 18),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2159 u58 58),(R Z7313 u18 18),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3141⟩,⟨⟨Z568,Z5116,Z568,Z568⟩,⟨Z1480,(R Z6756 u74 74),Z1480,Z1480⟩,⟨Z2338,(R (R (R Z7507 u18 18) u54 54) u118 118),Z2338,Z2338⟩,Z3394⟩,⟨⟨Z772,Z5303,Z772,Z772⟩,⟨(R u96 Z1644 96),(R Z6905 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2513 113),Z7659,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3670⟩⟩,⟨⟨⟨Z178,Z4404,Z178,Z178⟩,⟨Z1126,(R Z6114 u18 18),Z1126,Z1126⟩,⟨Z1996,(R Z7187 u74 74),Z1996,Z1996⟩,Z2978⟩,⟨⟨(R Z349 u67 67),Z4911,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1307,(R (R Z6430 u54 54) u118 118),Z1307,Z1307⟩,⟨Z2223,Z7339,Z2223,Z2223⟩,(R Z3210 u118 118)⟩,⟨⟨Z618,Z5147,Z618,Z618⟩,⟨(R u89 Z1511 89),(R Z6793 u18 18),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2364 48),(R Z7544 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3447⟩,⟨⟨Z926,Z5537,Z926,Z926⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6946 u18 18),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u116 Z2663 116),(R (R (R Z7788 u54 54) u58 58) u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z6186 u74 74),Z1167,Z1167⟩,⟨Z2025,(R Z7223 u74 74),Z2025,Z2025⟩,Z3026⟩,⟨⟨Z392,Z5014,Z392,Z392⟩,⟨(R u89 Z1389 89),(R Z6591 u58 58),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2241,(R Z7409 u18 18),Z2241,Z2241⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z667 u73 73),Z5197,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1556 96),Z6816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),Z7569,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3519⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5733,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1813 u67 67),(R (R Z6977 u54 54) u118 118),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2726 113),Z7851,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3857⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4758,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1194,(R (R Z6274 u54 54) u118 118),Z1194,Z1194⟩,⟨(R u112 Z2071 112),(R (R Z7269 u58 58) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨Z519,Z5069,Z519,Z519⟩,⟨(R u32 Z1425 32),(R Z6714 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R (R (R Z7480 u54 54) u58 58) u118 118),Z2295,Z2295⟩,Z3327⟩,⟨⟨Z736,Z5259,Z736,Z736⟩,⟨(R u96 Z1600 96),Z6861,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),Z7611,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩,⟨⟨Z1023,Z5966,Z1023,Z1023⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7035 u58 58),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2822,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,Z6066,Z1083,Z1083⟩,⟨(R u34 Z1942 34),(R (R Z7102 u54 54) u118 118),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R Z2890 u118 118)⟩,⟨⟨Z320,Z4828,Z320,Z320⟩,⟨(R u96 Z1242 96),(R Z6374 u18 18),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7318 u18 18),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3151⟩,⟨⟨Z580,Z5128,Z580,Z580⟩,⟨(R u89 Z1497 89),(R Z6762 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2342,(R Z7511 u18 18),Z2342,Z2342⟩,Z3412⟩,⟨⟨Z777,Z5332,Z777,Z777⟩,⟨(R u96 Z1649 96),(R Z6913 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R Z7668 u54 54) u118 118),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3703⟩⟩,⟨⟨⟨Z182,Z4536,Z182,Z182⟩,⟨Z1138,Z6138,Z1138,Z1138⟩,⟨Z2010,(R (R Z7202 u18 18) u74 74),Z2010,Z2010⟩,Z2988⟩,⟨⟨Z354,Z4923,Z354,Z354⟩,⟨(R u89 Z1338 89),Z6458,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2228,(R (R (R Z7389 u54 54) u58 58) u118 118),Z2228,Z2228⟩,Z3234⟩,⟨⟨Z634,Z5157,Z634,Z634⟩,⟨(R u32 Z1521 32),(R Z6799 u18 18),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),(R (R Z7549 u18 18) u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5547,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6952 u18 18),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u116 Z2673 116),(R Z7795 u58 58),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4734,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1178,(R Z6206 u74 74),Z1178,Z1178⟩,⟨Z2029,(R Z7229 u74 74),Z2029,Z2029⟩,Z3037⟩,⟨⟨Z470,Z5036,Z470,Z470⟩,⟨(R u89 Z1398 89),(R (R Z6610 u54 54) u118 118),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2260 48),(R (R Z7418 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z677,Z5213,Z677,Z677⟩,⟨(R u96 Z1560 96),(R (R Z6824 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),Z7574,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3525⟩,⟨⟨Z995,Z5745,Z995,Z995⟩,⟨Z1818,(R (R Z7004 u54 54) u118 118),Z1818,Z1818⟩,Z2796,Z3861⟩⟩,⟨⟨⟨Z285,Z4767,Z285,Z285⟩,⟨Z1198,(R Z6294 u18 18),Z1198,Z1198⟩,⟨Z2083,(R (R Z7287 u58 58) u74 74),Z2083,Z2083⟩,(R u116 Z3092 116)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5077,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z6722,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z7489 u18 18),Z2311,Z2311⟩,Z3335⟩,⟨⟨Z740,Z5263,Z740,Z740⟩,⟨(R u96 Z1604 96),(R (R Z6874 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),Z7616,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3641⟩,⟨⟨(R u116 Z1028 116),Z5982,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1906,(R (R Z7063 u54 54) u118 118),Z1906,Z1906⟩,Z2829,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1036,Z6014,Z1036,Z1036⟩,⟨Z1919,(R Z7083 u18 18),Z1919,Z1919⟩,Z2834⟩,⟨⟨Z291,Z4778,Z291,Z291⟩,⟨(R u32 Z1209 32),Z6322,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2130,(R Z7293 u18 18),Z2130,Z2130⟩,Z3109⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5103,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),(R Z6734 u18 18),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R Z7497 u18 18),Z2326,Z2326⟩,Z3359⟩,⟨⟨Z764,Z5269,Z764,Z764⟩,⟨Z1624,(R Z6881 u58 58),Z1624,Z1624⟩,⟨(R u112 Z2480 112),(R (R Z7626 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3649⟩⟩,⟨⟨⟨Z158,Z4236,Z158,Z158⟩,⟨(R Z1094 u81 81),Z6086,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1974 u118 118),(R (R Z7163 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2930 113)⟩,⟨⟨Z330,Z4861,Z330,Z330⟩,⟨(R u89 Z1284 89),(R (R Z6390 u18 18) u58 58),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2203,Z7325,Z2203,Z2203⟩,Z3156⟩,⟨⟨Z600,Z5140,Z600,Z600⟩,⟨(R u89 Z1503 89),(R (R Z6774 u54 54) u118 118),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2347,(R (R Z7536 u18 18) u58 58),Z2347,Z2347⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z6928,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2612 113),Z7684,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4600,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1146 u118 118),Z6162,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2018,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u118 118),Z2018,Z2018⟩,(R Z2997 u114 114)⟩,⟨⟨Z379,Z4942,Z379,Z379⟩,⟨(R Z1359 u74 74),Z6486,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2234,(R Z7399 u18 18),Z2234,Z2234⟩,Z3252⟩,⟨⟨Z647,Z5172,Z647,Z647⟩,⟨(R u32 Z1533 32),(R Z6805 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7559 u18 18) u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5571,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6958 u18 18),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R (R Z7824 u54 54) u58 58) u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3830⟩⟩,⟨⟨⟨Z261,Z4745,Z261,Z261⟩,⟨Z1187,(R Z6230 u74 74),Z1187,Z1187⟩,⟨(R u48 Z2050 48),(R Z7237 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3046⟩,⟨⟨Z478,Z5062,Z478,Z478⟩,⟨Z1403,(R Z6642 u58 58),Z1403,Z1403⟩,⟨(R u112 Z2275 112),(R (R Z7429 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨Z705,Z5230,Z705,Z705⟩,⟨(R u32 Z1576 32),Z6849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z7600 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5883,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u116 Z1854 116),Z7015,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2810 u51 51) u53 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6034 u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,(R (R (R Z7090 u18 18) u54 54) u118 118),Z1924,Z1924⟩,Z2838⟩,⟨⟨Z296,Z4805,Z296,Z296⟩,⟨(R u32 Z1221 32),(R Z6338 u58 58),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2135 u73 73),(R Z7308 u18 18),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5107,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),(R Z6751 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R Z7503 u18 18),Z2333,Z2333⟩,Z3385⟩,⟨⟨Z768,Z5292,Z768,Z768⟩,⟨(R u32 Z1636 32),(R Z6898 u58 58),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2487 112),Z7652,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4392,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1121 u18 18) u54 54),(R Z6102 u74 74),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1989,(R (R Z7174 u18 18) u74 74),Z1989,Z1989⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z346,Z4904,Z346,Z346⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6414,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2212,Z7330,Z2212,Z2212⟩,Z3203⟩,⟨⟨(R Z614 u74 74),Z5144,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1507,Z6781,Z1507,Z1507⟩,⟨(R u48 Z2352 48),(R (R (R Z7541 u18 18) u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z920,Z5501,Z920,Z920⟩,⟨(R u34 Z1723 34),Z6934,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2616 113),Z7774,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R (R Z6178 u18 18) u74 74),Z1160,Z1160⟩,⟨Z2022,(R (R Z7214 u18 18) u74 74),Z2022,Z2022⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z385,Z4981,Z385,Z385⟩,⟨(R Z1383 u25 25),(R (R Z6582 u54 54) u118 118),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2238,(R (R (R Z7406 u18 18) u54 54) u118 118),Z2238,Z2238⟩,Z3260⟩,⟨⟨Z664,Z5184,Z664,Z664⟩,⟨(R u96 Z1547 96),(R (R Z6813 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R Z7564 u18 18) u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨Z980,Z5712,Z980,Z980⟩,⟨Z1796,Z6970,Z1796,Z1796⟩,⟨(R u113 Z2720 113),(R (R (R Z7846 u54 54) u58 58) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4754,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1191,Z6258,Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R (R Z7262 u58 58) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3052⟩,⟨⟨(R Z484 u9 9),Z5066,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1413,(R (R Z6682 u54 54) u118 118),Z1413,Z1413⟩,⟨(R u112 Z2285 112),Z7457,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨(R Z723 u74 74),Z5247,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z6855,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2458 48),(R (R Z7607 u54 54) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3616⟩,⟨⟨(R u116 Z1019 116),Z5954,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,(R Z7031 u58 58),Z1873,Z1873⟩,Z2817,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4148,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1076,(R Z6048 u18 18),Z1076,Z1076⟩,⟨(R u34 Z1931 34),(R Z7094 u18 18),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨Z308,Z4821,Z308,Z308⟩,⟨(R u96 Z1236 96),(R Z6354 u18 18),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2165,(R (R (R Z7315 u18 18) u54 54) u118 118),Z2165,Z2165⟩,Z3146⟩,⟨⟨Z569,Z5117,Z569,Z569⟩,⟨Z1481,(R (R (R Z6759 u54 54) u74 74) u118 118),Z1481,Z1481⟩,⟨Z2339,(R Z7508 u18 18),Z2339,Z2339⟩,Z3395⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨(R u96 Z1645 96),(R Z6908 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2515 113),(R (R Z7662 u54 54) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩⟩,⟨⟨⟨Z179,Z4484,Z179,Z179⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨Z2004,(R (R Z7188 u18 18) u74 74),Z2004,Z2004⟩,Z2979⟩,⟨⟨(R Z351 u67 67),Z4912,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1329 u18 18) u25 25) u58 58),Z6434,(R (R (R Z1329 u18 18) u25 25) u58 58),(R (R (R Z1329 u18 18) u25 25) u58 58)⟩,⟨Z2224,(R Z7340 u58 58),Z2224,Z2224⟩,Z3211⟩,⟨⟨Z621,Z5148,Z621,Z621⟩,⟨Z1512,(R Z6794 u18 18),Z1512,Z1512⟩,⟨(R u112 Z2375 112),(R Z7545 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3449⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5540,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6947 u18 18),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u116 Z2664 116),(R (R Z7790 u54 54) u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4664,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,(R Z6188 u74 74),Z1173,Z1173⟩,⟨Z2026,(R (R Z7224 u58 58) u74 74),Z2026,Z2026⟩,Z3031⟩,⟨⟨Z401,Z5015,Z401,Z401⟩,⟨(R u89 Z1390 89),Z6594,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2242,(R Z7410 u18 18),Z2242,Z2242⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z669 u73 73),Z5198,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1557 96),Z6817,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),Z7570,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3521⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5738,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z6978,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2731 u118 118),(R Z7852 u58 58),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3858⟩⟩,⟨⟨⟨Z276,Z4760,Z276,Z276⟩,⟨Z1195,(R Z6282 u58 58),Z1195,Z1195⟩,⟨(R u112 Z2073 112),(R Z7270 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z522,Z5070,Z522,Z522⟩,⟨(R u32 Z1430 32),Z6716,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z7483 u58 58),Z2305,Z2305⟩,Z3328⟩,⟨⟨Z737,Z5260,Z737,Z737⟩,⟨(R u96 Z1601 96),Z6865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨(R u116 Z1024 116),Z5970,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7039 u18 18) u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2823,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1089 u81 81),Z6070,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1954,Z7110,Z1954,Z1954⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4839,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),(R (R (R Z6381 u18 18) u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7319 u18 18),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3152⟩,⟨⟨Z588,Z5129,Z588,Z588⟩,⟨(R u89 Z1498 89),(R Z6763 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2343,(R Z7531 u18 18),Z2343,Z2343⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5353,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),(R (R Z6914 u58 58) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7678 u54 54) u118 118),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3704⟩⟩,⟨⟨⟨Z184,Z4560,Z184,Z184⟩,⟨Z1142,Z6142,Z1142,Z1142⟩,⟨Z2013,(R (R Z7203 u18 18) u74 74),Z2013,Z2013⟩,Z2991⟩,⟨⟨Z374,Z4926,Z374,Z374⟩,⟨(R u89 Z1340 89),Z6462,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2229,(R Z7392 u58 58),Z2229,Z2229⟩,Z3235⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5158,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z7550 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R (R Z6954 u18 18) u54 54) u118 118),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u116 Z2674 116),(R (R (R Z7809 u54 54) u58 58) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4740,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1180,(R (R (R Z6214 u54 54) u74 74) u118 118),Z1180,Z1180⟩,⟨(R u48 Z2032 48),(R Z7230 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3042⟩,⟨⟨Z471,Z5058,Z471,Z471⟩,⟨(R u89 Z1399 89),Z6614,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2261 48),Z7419,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z678,Z5217,Z678,Z678⟩,⟨Z1572,Z6825,Z1572,Z1572⟩,⟨(R u112 Z2431 112),Z7576,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3528⟩,⟨⟨Z997,Z5746,Z997,Z997⟩,⟨(R u34 Z1822 34),(R Z7006 u58 58),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2797,Z3862⟩⟩,⟨⟨⟨Z286,Z4769,Z286,Z286⟩,⟨Z1199,Z6298,Z1199,Z1199⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7288 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5078,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z6723,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z7492 u18 18),Z2312,Z2312⟩,Z3337⟩,⟨⟨Z748,Z5264,Z748,Z748⟩,⟨(R u96 Z1605 96),(R (R (R Z6875 u54 54) u58 58) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),Z7617,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3642⟩,⟨⟨Z1029,Z5994,Z1029,Z1029⟩,⟨Z1911,(R Z7068 u18 18),Z1911,Z1911⟩,Z2830,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z6022,Z1042,Z1042⟩,⟨Z1920,(R Z7086 u18 18),Z1920,Z1920⟩,Z2835⟩,⟨⟨Z292,Z4779,Z292,Z292⟩,⟨(R u32 Z1212 32),Z6324,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u73 73),Z7303,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3115⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5104,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),(R Z6745 u58 58),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R (R Z7498 u18 18) u58 58),Z2327,Z2327⟩,Z3372⟩,⟨⟨Z765,Z5272,Z765,Z765⟩,⟨(R u32 Z1628 32),(R Z6882 u58 58),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z7628,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3651⟩⟩,⟨⟨⟨Z159,Z4284,Z159,Z159⟩,⟨Z1095,(R Z6090 u58 58),Z1095,Z1095⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z7164 u54 54) u58 58) u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u113 Z2933 113)⟩,⟨⟨Z335,Z4868,Z335,Z335⟩,⟨(R u89 Z1293 89),(R Z6398 u18 18),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2204,(R (R Z7327 u54 54) u118 118),Z2204,Z2204⟩,Z3157⟩,⟨⟨Z611,Z5141,Z611,Z611⟩,⟨(R u89 Z1504 89),Z6777,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2349 48),(R Z7537 u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5459,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6929 u58 58),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z7687,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4624,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1147 u118 118),Z6166,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2019,(R (R Z7211 u18 18) u74 74),Z2019,Z2019⟩,Z2999⟩,⟨⟨Z380,Z4969,Z380,Z380⟩,⟨Z1360,Z6490,Z1360,Z1360⟩,⟨Z2235,(R Z7402 u18 18),Z2235,Z2235⟩,Z3255⟩,⟨⟨Z648,Z5173,Z648,Z648⟩,⟨(R u32 Z1534 32),Z6806,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7560 u18 18) u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5603,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6959,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R Z7843 u54 54) u58 58) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3831⟩⟩,⟨⟨⟨Z262,Z4746,Z262,Z262⟩,⟨Z1188,Z6234,Z1188,Z1188⟩,⟨(R u112 Z2058 112),(R Z7257 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3047⟩,⟨⟨(R Z480 u9 9),Z5063,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1405,Z6646,Z1405,Z1405⟩,⟨(R u112 Z2279 112),Z7430,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨Z706,Z5231,Z706,Z706⟩,⟨(R u32 Z1577 32),(R (R Z6851 u54 54) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),Z7601,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩,⟨⟨Z1016,(R Z5887 u74 74),Z1016,Z1016⟩,⟨(R u116 Z1863 116),(R (R Z7027 u54 54) u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2813 u51 51) u53 53),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6038,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1925 34),(R Z7091 u18 18),(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z2839⟩,⟨⟨Z297,Z4816,Z297,Z297⟩,⟨(R u96 Z1229 96),Z6342,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z7311 u18 18),Z2136,Z2136⟩,Z3133⟩,⟨⟨Z565,Z5108,Z565,Z565⟩,⟨Z1466,(R Z6752 u74 74),Z1466,Z1466⟩,⟨Z2334,(R Z7504 u18 18),Z2334,Z2334⟩,Z3388⟩,⟨⟨Z769,Z5293,Z769,Z769⟩,⟨(R u32 Z1642 32),(R (R Z6903 u18 18) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2511 113),(R (R Z7655 u54 54) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3666⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4396,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1122,Z6106,Z1122,Z1122⟩,⟨Z1990,(R Z7184 u74 74),Z1990,Z1990⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R Z347 u67 67),Z4905,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6418,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2217,Z7331,Z2217,Z2217⟩,(R Z3206 u118 118)⟩,⟨⟨Z616,Z5145,Z616,Z616⟩,⟨(R u89 Z1509 89),Z6789,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2361 48),(R Z7542 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3445⟩,⟨⟨Z921,Z5524,Z921,Z921⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6942,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u113 Z2617 113),Z7775,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4648,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1161,(R (R Z6180 u18 18) u74 74),Z1161,Z1161⟩,⟨Z2023,(R Z7215 u74 74),Z2023,Z2023⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z386,Z4992,Z386,Z386⟩,⟨Z1385,Z6586,Z1385,Z1385⟩,⟨Z2239,(R Z7407 u18 18),Z2239,Z2239⟩,Z3261⟩,⟨⟨(R Z665 u73 73),Z5185,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1548 96),Z6814,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R Z7565 u18 18) u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3512⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5727,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1808,Z6973,Z1808,Z1808⟩,⟨(R u113 Z2724 113),(R (R (R Z7847 u54 54) u58 58) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3855⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4755,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1192,Z6262,Z1192,Z1192⟩,⟨(R u112 Z2067 112),(R Z7264 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3075 u58 58)⟩,⟨⟨Z512,Z5067,Z512,Z512⟩,⟨(R u32 Z1418 32),(R (R Z6686 u54 54) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R Z7458 u58 58),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3325⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨(R u32 Z1582 32),Z6856,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z7608,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3617⟩,⟨⟨Z1021,Z5958,Z1021,Z1021⟩,⟨(R (R Z1892 u33 33) u53 53),Z7032,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2818,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4156,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1077,Z6050,Z1077,Z1077⟩,⟨Z1933,Z7099,Z1933,Z1933⟩,(R u116 Z2872 116)⟩,⟨⟨Z309,Z4822,Z309,Z309⟩,⟨(R u96 Z1238 96),(R Z6366 u18 18),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R Z7316 u18 18),Z2168,Z2168⟩,Z3147⟩,⟨⟨Z573,Z5122,Z573,Z573⟩,⟨Z1482,(R Z6760 u74 74),Z1482,Z1482⟩,⟨Z2340,(R (R Z7509 u18 18) u58 58),Z2340,Z2340⟩,Z3397⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨(R u96 Z1646 96),(R Z6910 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2516 113),Z7663,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3699⟩⟩,⟨⟨⟨Z180,Z4488,Z180,Z180⟩,⟨Z1129,Z6122,Z1129,Z1129⟩,⟨Z2007,(R Z7189 u74 74),Z2007,Z2007⟩,Z2984⟩,⟨⟨(R Z352 u67 67),Z4914,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1335 89),Z6442,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2226,(R (R Z7372 u54 54) u118 118),Z2226,Z2226⟩,Z3222⟩,⟨⟨Z622,Z5150,Z622,Z622⟩,⟨Z1516,(R Z6797 u18 18),Z1516,Z1516⟩,⟨(R u112 Z2376 112),(R (R (R Z7547 u18 18) u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5541,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6950 u18 18),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u116 Z2671 116),(R Z7791 u58 58),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,(R Z6198 u74 74),Z1175,Z1175⟩,⟨Z2027,(R Z7225 u74 74),Z2027,Z2027⟩,Z3032⟩,⟨⟨Z403,Z5016,Z403,Z403⟩,⟨Z1394,Z6598,Z1394,Z1394⟩,⟨(R u48 Z2249 48),Z7415,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z670 u73 73),Z5203,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1558 96),Z6820,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),Z7571,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3522⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5743,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1815 u67 67),(R Z6979 u58 58),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2787,Z3859⟩⟩,⟨⟨⟨Z283,Z4761,Z283,Z283⟩,⟨Z1196,Z6286,Z1196,Z1196⟩,⟨(R u112 Z2074 112),(R (R (R Z7283 u54 54) u74 74) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u116 Z3086 116)⟩,⟨⟨Z531,Z5071,Z531,Z531⟩,⟨(R u32 Z1431 32),(R Z6717 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2308,(R Z7486 u58 58),Z2308,Z2308⟩,Z3331⟩,⟨⟨Z738,Z5261,Z738,Z738⟩,⟨(R u96 Z1602 96),Z6867,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),Z7614,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩,⟨⟨(R u116 Z1025 116),(R Z5974 u18 18),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7050 u58 58) u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2827,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4212,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1090 u81 81),Z6074,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1959,(R (R Z7113 u54 54) u118 118),Z1959,Z1959⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),(R (R (R Z6382 u18 18) u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2188 u74 74) u98 98),Z7320,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3153⟩,⟨⟨Z590,Z5131,Z590,Z590⟩,⟨(R u89 Z1499 89),(R Z6765 u18 18),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2344,(R Z7532 u18 18),Z2344,Z2344⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5368,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R Z6915 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R (R Z7679 u54 54) u58 58) u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3706⟩⟩,⟨⟨⟨Z185,Z4568,Z185,Z185⟩,⟨(R Z1143 u118 118),(R (R Z6150 u54 54) u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2014,(R (R Z7206 u18 18) u74 74),Z2014,Z2014⟩,(R Z2993 u114 114)⟩,⟨⟨Z375,Z4927,Z375,Z375⟩,⟨(R u89 Z1342 89),Z6466,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2230,Z7394,Z2230,Z2230⟩,Z3236⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5159,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6802 u18 18),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),(R Z7551 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3498⟩,⟨⟨Z941,Z5561,Z941,Z941⟩,⟨Z1765,(R Z6955 u18 18),Z1765,Z1765⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7812 u58 58),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z6218 u74 74),Z1181,Z1181⟩,⟨(R u48 Z2038 48),(R (R (R Z7233 u54 54) u74 74) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3043⟩,⟨⟨Z472,Z5059,Z472,Z472⟩,⟨(R u89 Z1400 89),(R Z6618 u58 58),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2269 112),(R Z7420 u58 58),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z679,Z5224,Z679,Z679⟩,⟨(R u32 Z1573 32),(R Z6826 u58 58),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),Z7577,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3536⟩,⟨⟨(R Z1010 u18 18),Z5764,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u116 Z1850 116),Z7012,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2807,Z3863⟩⟩,⟨⟨⟨Z287,Z4773,Z287,Z287⟩,⟨Z1200,Z6302,Z1200,Z1200⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7290 u58 58) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3101⟩,⟨⟨Z545,Z5083,Z545,Z545⟩,⟨(R u96 Z1445 96),(R Z6728 u58 58),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7493 u18 18),Z2313,Z2313⟩,Z3339⟩,⟨⟨Z749,Z5265,Z749,Z749⟩,⟨(R u96 Z1606 96),(R (R Z6877 u54 54) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R (R Z7623 u54 54) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩,⟨⟨(R u116 Z1030 116),Z5998,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1912,Z7078,Z1912,Z1912⟩,Z2831,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28229 ok28229)
