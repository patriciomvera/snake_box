import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14231 : Store4 := (node (node (node (node (node (lf 90119) (lf 14362935495) (lf 2105597) (lf 7305793436785970806798)) (node (lf 7969822190145161560200) (lf 64327135158341) (lf 3416479) (lf 9076563778673043652630)) (node (lf 1062952877763674276) (lf 14832853149) (lf 8707773004689676255240) (lf 891806191687614506)) (node (lf 12416622761) (lf 140753663295664) (lf 111062083518506) (lf 909835983762571334))) (node (node (lf 4764917767) (lf 128657491853515) (lf 3293461) (lf 675621315348185108)) (node (lf 1319071) (lf 47834326425623) (lf 111059801817096) (lf 1107967979624972310)) (node (lf 11879702673) (lf 17114587295) (lf 107761669537806) (lf 882803390479368242)) (node (lf 12550824107) (lf 136905641205973) (lf 13154189380) (lf 111058057232458))) (node (node (lf 113811198828687) (lf 114912858300615) (lf 3277107) (lf 9076563777573532024852)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 9002677715489687502856) (lf 7748524313849688014884)) (node (lf 29140480991253) (lf 16443547845) (lf 90170020102166) (lf 1062947375842918450)) (node (lf 12819325103) (lf 2039929) (lf 135253487173706) (lf 1126035154961088616))) (node (node (lf 30238650343447) (lf 16174948559) (lf 3293523) (lf 945837292990906388)) (node (lf 102816082665643) (lf 14832853203) (lf 801715507442368520) (lf 882796793409601574)) (node (lf 65424633258007) (lf 16846266603) (lf 11006705700) (lf 9076707919149887209540)) (node (lf 1613893) (lf 9372081034554964132026) (lf 16778215534) (lf 1613893)))) (node (node (node (lf 1613961) (lf 114912455614661) (lf 3195139) (lf 7748524301755060109326)) (node (lf 14631026844) (lf 134704738771155) (lf 9297969747952281223198) (lf 801723204426416150)) (node (lf 97318524510375) (lf 16980353229) (lf 945830695921139720) (lf 909820590197129258)) (node (lf 1531963) (lf 16443662515) (lf 107764085456946) (lf 945864780781600838))) (node (node (lf 10268844169) (lf 114912724082885) (lf 3178789) (lf 7748371182666264117268)) (node (lf 1351717) (lf 119311441649815) (lf 9127706632) (lf 747687705479266340)) (node (lf 11879653521) (lf 1827025) (lf 9530359822) (lf 7453376416366379712562)) (node (lf 9224227824150620029098) (lf 9150688575524852891828) (lf 115462009143366) (lf 1098989367538335818))) (node (node (lf 113261375897743) (lf 113813078204559) (lf 3178821) (lf 9224173758960495902740)) (node (lf 12215238823) (lf 14564384969) (lf 7305586267904576503816) (lf 909817291662245924)) (node (lf 103915996995749) (lf 909417) (lf 111060741341206) (lf 1062947375977168946)) (node (lf 12819292319) (lf 1153058410315284664) (lf 134154512400466) (lf 1126035154961088622))) (node (node (lf 10256777044238889312262) (lf 16174948553) (lf 3318163) (lf 1107966880113295380)) (node (lf 128655344107691) (lf 14967070923) (lf 7305793433487435923464) (lf 909818391173873702)) (node (lf 105015642841255) (lf 16846250155) (lf 135250937036836) (lf 1062957271447568452)) (node (lf 178126521434181) (lf 139105067245805) (lf 6567716508253387145230) (lf 178126521434181)))) (node (node (node (lf 107763146588296) (lf 972891882211803272) (lf 3293443) (lf 909805197436993550)) (node (lf 12684861589) (lf 134704738771141) (lf 1319022) (lf 9076680872263355498518)) (node (lf 96218744414351) (lf 14967070927) (lf 1107960283043528712) (lf 945849387618811946)) (node (lf 12685107371) (lf 16846315731) (lf 129754318340146) (lf 1107994367903989830))) (node (node (lf 13490266249) (lf 990906280989769924) (lf 3309861) (lf 6272640663966070390804)) (node (lf 11611218085) (lf 118211661586583) (lf 6567680476157833232392) (lf 9076563786369625047076)) (node (lf 168229171789875) (lf 9445732885817342951584) (lf 93468420816916) (lf 9224263847445717893170)) (node (lf 12685107357) (lf 136905775308983) (lf 134153707094086) (lf 1062964968163213394))) (node (node (lf 1243039680132481045) (lf 8191291231262545068174) (lf 3342663) (lf 9076680871163843870740)) (node (lf 97318121824421) (lf 16711885013) (lf 738665112659066888) (lf 90167336304676)) (node (lf 6936804533563976614036) (lf 974959) (lf 135249997512726) (lf 1125997771565678642)) (node (lf 17114325151) (lf 68727731871803) (lf 901224) (lf 17114325151))) (node (node (lf 117658348617879) (lf 50033618231379) (lf 3277173) (lf 1107966880113344532)) (node (lf 97318390292645) (lf 16846119123) (lf 882780301137838088) (lf 91266847932454)) (node (lf 135802505322663) (lf 9298240007368016167116) (lf 108862791794726) (lf 1062957271581818948)) (node (lf 15369609413) (lf 9445872513900345131196) (lf 675618016410648590) (lf 15369609413)))) (node (node (node (lf 1543626759) (lf 1486230763086635018) (lf 3211529) (lf 1107963581578412046)) (node (lf 10671546511) (lf 9003002017000365523092) (lf 90169080578056) (lf 1098960780235964438)) (node (lf 855780697969082510) (lf 17114587351) (lf 1125974681821495304) (lf 1107978974741250090)) (node (lf 12819325107) (lf 68727597867093) (lf 137450899849266) (lf 9224480031222948347974))) (node (node (lf 5033287691) (lf 1695823) (lf 3260715) (lf 6567806583544469602324)) (node (lf 1026919682631073957) (lf 135804116066455) (lf 6567707497755597504520) (lf 7748515306650433257508)) (node (lf 133053122248883) (lf 16242262244) (lf 9932963860) (lf 9076707909254282559538)) (node (lf 16980091061) (lf 1144050661371822262) (lf 13556842570) (lf 1108015258624950376))) (node (node (lf 12147990677) (lf 999912930287337614) (lf 3162451) (lf 9002902902068126203924)) (node (lf 1400875) (lf 9150562459341049888920) (lf 7453250292487068925960) (lf 1125990074984284196)) (node (lf 9002857885867424645268) (lf 974887) (lf 107763145932836) (lf 891820485741428804)) (node (lf 1548473) (lf 139105067032763) (lf 15838593132) (lf 1548473))) (node (node (lf 84122774184073) (lf 133055269994707) (lf 3187075) (lf 738672809643114518)) (node (lf 130304812884139) (lf 8389369947) (lf 8707754990291166740488) (lf 801734199542693930)) (node (lf 12416639157) (lf 9298226494919463764140) (lf 135251071254566) (lf 9076897070334237114436)) (node (lf 4899528711) (lf 2089087) (lf 738668411596603406) (lf 4899528711))))) (node (node (node (node (lf 17314168838) (lf 14362984647) (lf 2105593) (lf 882783599270068238)) (node (lf 12550660253) (lf 46734814781461) (lf 3383707) (lf 7231925400095752077334)) (node (lf 1062952877965025444) (lf 14832804045) (lf 909801898902110216) (lf 891806192090267690)) (node (lf 12416524441) (lf 16577896691) (lf 115460130095146) (lf 9076707920249398837318))) (node (node (lf 4765048839) (lf 128657491869899) (lf 3211543) (lf 9076473705580984451092)) (node (lf 1319069) (lf 65426781003799) (lf 115457848393736) (lf 1125982378402889750)) (node (lf 16174686383) (lf 106390194915959185433296928) (lf 108861181181966) (lf 882803390882021426)) (node (lf 138001260109995) (lf 139104664461525) (lf 13154238532) (lf 1098989367538286666))) (node (node (lf 95668115996815) (lf 114912858300559) (lf 3309875) (lf 7453286327881157722132)) (node (lf 100067236446375) (lf 9076798001593970114710) (lf 9076464691784659927048) (lf 891802893152731172)) (node (lf 64324987412517) (lf 16443547813) (lf 91269531746326) (lf 97863917699122)) (node (lf 12819325087) (lf 66528440393833) (lf 137452510462026) (lf 1108015258624966764))) (node (node (lf 47830433718279) (lf 14027448465) (lf 3342675) (lf 1062930883168501780)) (node (lf 129205167055019) (lf 138003542139083) (lf 8707664918298619166728) (lf 9076680881059448520742)) (node (lf 101717107957927) (lf 15906726091) (lf 129753378816036) (lf 9224281871739832057924)) (node (lf 46734412161093) (lf 9298289549712696230074) (lf 135256305746036) (lf 46734412161093)))) (node (node (node (lf 1351829) (lf 119310502125765) (lf 3227907) (lf 8707754993589701623822)) (node (lf 14631256220) (lf 134705007206611) (lf 7822347327737772490804) (lf 882787997316579350)) (node (lf 97318524510351) (lf 14832738461) (lf 1062924286098735112) (lf 909820590599782442)) (node (lf 67623924949035) (lf 16846348531) (lf 108863597101106) (lf 9224317901636362715206))) (node (node (lf 11342585993) (lf 121509793849541) (lf 3195173) (lf 738671709728833556)) (node (lf 160531650773029) (lf 135804250415255) (lf 134149546344456) (lf 9076545771971115532324)) (node (lf 16174686377) (lf 1810649) (lf 134149948997646) (lf 7748524321546269409330)) (node (lf 8389107741) (lf 9298262528114529304756) (lf 13288407110) (lf 1107996566927294538))) (node (node (lf 97316511015049) (lf 122609439694991) (lf 3227973) (lf 7305793440084505690132)) (node (lf 1384489) (lf 16711885015) (lf 675614718278418440) (lf 909817292064899108)) (node (lf 134702322573461) (lf 974953) (lf 115458787917846) (lf 9076861031641613434930)) (node (lf 17114325175) (lf 1153058410315055288) (lf 135254024044626) (lf 17114325175))) (node (node (lf 10256777044239291965446) (lf 14027399313) (lf 3408225) (lf 1125981278891212820)) (node (lf 128655344124075) (lf 16846151899) (lf 7453367386077380771848) (lf 909818391576526886)) (node (lf 100617327796375) (lf 15772246187) (lf 137449960325156) (lf 107759522349124)) (node (lf 178126521466949) (lf 139105067245789) (lf 7305586271203111387150) (lf 178126521466949)))) (node (node (node (lf 1006706695) (lf 1663051) (lf 3318163) (lf 945833994053369870)) (node (lf 14832345237) (lf 134705007206597) (lf 2105454) (lf 9224263832052555104278)) (node (lf 105015105904783) (lf 17114587355) (lf 1062924286232985608) (lf 93465871188010)) (node (lf 138001394393259) (lf 16846315699) (lf 11946278962) (lf 9224434995226674561094))) (node (node (lf 92919001391241) (lf 1062963875027697860) (lf 3326245) (lf 747678908983590932)) (node (lf 12148088997) (lf 135804116164759) (lf 7305550239107557474312) (lf 801730900605157412)) (node (lf 168229171806259) (lf 1925349) (lf 108861583835156) (lf 909824988243640370)) (node (lf 16980091067) (lf 135805995245751) (lf 135253218738246) (lf 1108000964973805650))) (node (node (lf 1243039680132513813) (lf 936862535504150670) (lf 3244363) (lf 7748524305053594992660)) (node (lf 101716168335525) (lf 16711885001) (lf 8707601867903835865096) (lf 1062939679395774500)) (node (lf 9002857885867424759956) (lf 909383) (lf 91270471270436) (lf 9224480020227832070194)) (node (lf 1564861) (lf 1702429936633724986) (lf 16375513192) (lf 1564861))) (node (node (lf 117659959230615) (lf 185823237144659) (lf 3309941) (lf 1125981278891261972)) (node (lf 130304007577771) (lf 16846119115) (lf 9076680864566774104072) (lf 1107976775717994534)) (node (lf 135801968320663) (lf 9298240007368016167084) (lf 115459861659686) (lf 1098986069003452484)) (node (lf 1026937276964864197) (lf 9445872513900345000124) (lf 8707538820807587446798) (lf 1026937276964864197)))) (node (node (node (lf 2617368583) (lf 1486237360290619402) (lf 3211535) (lf 1107963581578461198)) (node (lf 14966579343) (lf 9003002018649834291348) (lf 97865662087176) (lf 1107967979624923158)) (node (lf 855780147877691534) (lf 14967038111) (lf 90169483231246) (lf 1125993373519167530)) (node (lf 12819325099) (lf 1675405039931916340) (lf 108864805060676) (lf 945866979402203210))) (node (node (lf 5033517067) (lf 61028197556295) (lf 3309867) (lf 7453250299084138692628)) (node (lf 1368103) (lf 9076798002144061571270) (lf 7748299118475156291592) (lf 882795693897973796)) (node (lf 133053390684339) (lf 16443613413) (lf 9933013012) (lf 9224281861844227407922)) (node (lf 12684992669) (lf 1117028513516011702) (lf 129755928952906) (lf 135247849963624))) (node (node (lf 14295474325) (lf 5436448841) (lf 3195219) (lf 909808495569223700)) (node (lf 1342097980676988938) (lf 1794139) (lf 765686710423339016) (lf 765703203500408870)) (node (lf 1499191) (lf 581671) (lf 108862657576996) (lf 9224263857341322543172)) (node (lf 1548465) (lf 9372081034555501134042) (lf 135255768875116) (lf 1548465))) (node (node (lf 119307280507017) (lf 133055538430163) (lf 3219847) (lf 9076536757075279380502)) (node (lf 130304007577765) (lf 14832853205) (lf 9224263824355973709832) (lf 882798992432857130)) (node (lf 12416639145) (lf 9298240007367613317292) (lf 97867943788586) (lf 9224480030123436720196)) (node (lf 5839052807) (lf 1153061709118423230) (lf 7453250295785603809294) (lf 5839052807))))) (node (node (node (node (lf 1220745) (lf 1646665) (lf 2105585) (lf 882783599672721422)) (node (lf 14698143901) (lf 64327135158293) (lf 6641539518842936737816) (lf 801723204023762966)) (node (lf 1433647) (lf 16980353237) (lf 9002920909869565952008) (lf 9076689890457726533674)) (node (lf 16711622825) (lf 16846332147) (lf 11409358890) (lf 9224281872839343685702))) (node (node (lf 40133852209159) (lf 1679437) (lf 3277079) (lf 7231862348601457147924)) (node (lf 1319065) (lf 119311441748167) (lf 9127657480) (lf 9076897045045469675542)) (node (lf 11879686313) (lf 1827037) (lf 9530310670) (lf 9076680887656518287410)) (node (lf 16845856947) (lf 9298276040563618513108) (lf 135253084520516) (lf 1107996566927245386))) (node (node (lf 113260302041231) (lf 114912858267791) (lf 3326259) (lf 801722104512135188)) (node (lf 11678318759) (lf 5973401673) (lf 6051207670890045292552) (lf 891802893555384356)) (node (lf 64324987412501) (lf 15369543845) (lf 97866601611286) (lf 1098976173398753330)) (node (lf 17114325179) (lf 136905775554777) (lf 14093713490) (lf 1126029657402884204))) (node (node (lf 47832447000599) (lf 14027432137) (lf 3359067) (lf 81371243282452)) (node (lf 102266259734699) (lf 14832853195) (lf 801715507845021704) (lf 891803992664358950)) (node (lf 101717107859607) (lf 15906726059) (lf 11006754852) (lf 945863680867319876)) (node (lf 1459212463857270853) (lf 9372076526007534436538) (lf 137455463252086) (lf 1459212463857270853)))) (node (node (node (lf 1613973) (lf 936859236700815496) (lf 3252619) (lf 9224263827654508593166)) (node (lf 14631256222) (lf 134704470319301) (lf 1319016) (lf 8707745990788493377558)) (node (lf 97318524477583) (lf 6376087639) (lf 74774173515784) (lf 9076707904856236048426)) (node (lf 103916399648939) (lf 16577880275) (lf 111062620389426) (lf 108859033976902))) (node (node (lf 13490069641) (lf 130305886871749) (lf 3227941) (lf 738671710131486740)) (node (lf 160532187643941) (lf 135804653068499) (lf 135249057988616) (lf 765702103586127908)) (node (lf 1466419) (lf 1810641) (lf 82473304375316) (lf 891810589734125618)) (node (lf 12685107381) (lf 2023543) (lf 129755660517446) (lf 115456103743570))) (node (node (lf 792721505079378056) (lf 122609439662223) (lf 3293509) (lf 882786897804951572)) (node (lf 57727112241189) (lf 14564384921) (lf 7231862342004387381256) (lf 9002956954059747770404)) (node (lf 134702591025317) (lf 860231) (lf 10067181590) (lf 9224434984231558283314)) (node (lf 12819226783) (lf 1153058410180837560) (lf 137453047332946) (lf 12819226783))) (node (node (lf 118209782210711) (lf 8855378520966094717072) (lf 3285391) (lf 1062930883302752276)) (node (lf 1417261) (lf 138003407855819) (lf 882780300735184904) (lf 945847188192903206)) (node (lf 135801968418983) (lf 1941613) (lf 93469628776486) (lf 1107993268392362052)) (node (lf 13758963909) (lf 139105067245757) (lf 7453160223793056235534) (lf 13758963909)))) (node (node (node (lf 1543577607) (lf 50032947060747) (lf 3326211) (lf 945833994456023054)) (node (lf 990895282853224596) (lf 134704470204565) (lf 909835981346619425) (lf 945838392099880982)) (node (lf 105015105872015) (lf 14967070879) (lf 9076861008551869251592) (lf 1107978974741200938)) (node (lf 16845873339) (lf 16309182643) (lf 134152364916786) (lf 1107994367904038982))) (node (node (lf 110512261243017) (lf 1062970472097464516) (lf 3162411) (lf 747678909386244116)) (node (lf 12148121765) (lf 135804653068487) (lf 639585920856735752) (lf 801730901007810596)) (node (lf 133603213631667) (lf 1990885) (lf 111060607123476) (lf 8707773027779420438578)) (node (lf 12685058221) (lf 140204310192311) (lf 137452242026566) (lf 1126015363751723090))) (node (node (lf 10537345173) (lf 999913480378728590) (lf 3293515) (lf 891794097059708948)) (node (lf 101716168335497) (lf 14564270233) (lf 738665113061720072) (lf 1098968476817408036)) (node (lf 9002839869819446395028) (lf 909351) (lf 93469494558756) (lf 7453376426261984362564)) (node (lf 1564857) (lf 140204713140411) (lf 16509747304) (lf 1564857))) (node (node (lf 117659959279767) (lf 185823505580115) (lf 3342709) (lf 9224480003735157653524)) (node (lf 103915460059301) (lf 9224371956933029675210) (lf 7453376393276635529224) (lf 7231925411090868355114)) (node (lf 7010591510958326464662) (lf 8855504637150434525356) (lf 11140923430) (lf 1107993268392411204)) (node (lf 1630279) (lf 9445872513899808129212) (lf 675618016813301774) (lf 1630279)))) (node (node (node (lf 4764852231) (lf 119860593524939) (lf 3244303) (lf 6567716511551922028564)) (node (lf 8191210140627843072142) (lf 1761367) (lf 107761266884616) (lf 1125982378402840598)) (node (lf 11879702701) (lf 17114587343) (lf 93468018163726) (lf 9076897056040585953322)) (node (lf 138001528610987) (lf 1675407238955171892) (lf 111063828348996) (lf 945866979804856394))) (node (node (lf 1171471) (lf 43435743043599) (lf 3162419) (lf 765693307493105684)) (node (lf 3691323431) (lf 8191327264458147414166) (lf 666607518621007880) (lf 882795694300626980)) (node (lf 133053390700723) (lf 15906676933) (lf 134150351650836) (lf 945853785262669874)) (node (lf 16980091053) (lf 1144050661371592886) (lf 13556891722) (lf 137447141654632))) (node (node (lf 954862087519273109) (lf 14027448525) (lf 3227987) (lf 909808495971876884)) (node (lf 1342104577746755594) (lf 67626072694859) (lf 7231925392399170682888) (lf 801732000116785190)) (node (lf 30239992635415) (lf 8121032777) (lf 111061680865316) (lf 909834883848290372)) (node (lf 1515697) (lf 9372081034555501134010) (lf 16375513198) (lf 1515697))) (node (node (lf 6789122479188201341064) (lf 133055538446547) (lf 3244411) (lf 765694407004733462)) (node (lf 130304812884133) (lf 14832853197) (lf 7748542312855034740744) (lf 882798992835510314)) (node (lf 12416639129) (lf 69826438094895) (lf 107763548586026) (lf 7748542346939895201862)) (node (lf 12027664488512367419398) (lf 1153061708849987774) (lf 801718805977251854) (lf 12027664488512367419398))))) (node (node (node (node (lf 1351817) (lf 57729259970569) (lf 3162371) (lf 7453376396575170412558)) (node (lf 12483543196) (lf 64327135043605) (lf 9150395795362336374814) (lf 8707664925995200561174)) (node (lf 61026049810447) (lf 14832803997) (lf 945830695518486536) (lf 9224263843047671382058)) (node (lf 16711622809) (lf 16443662547) (lf 11409408042) (lf 945864780378947654))) (node (node (lf 9740205152083657170950) (lf 59928551710789) (lf 3375389) (lf 7305649324896429572116)) (node (lf 1319057) (lf 135804250415303) (lf 129751499767816) (lf 9224480004834669281302)) (node (lf 16174686381) (lf 1827033) (lf 129751902421006) (lf 9224254840246463135794)) (node (lf 16845856939) (lf 9298276040563618513076) (lf 111063962566726) (lf 1126010965705162826))) (node (node (lf 113261375783055) (lf 122609439695047) (lf 3350935) (lf 801722104914788372)) (node (lf 12215189671) (lf 14564384981) (lf 6567716504954852261896) (lf 9002902910864219226148)) (node (lf 64324987297813) (lf 1099008066820014244) (lf 108861718052886) (lf 1107983372787712050)) (node (lf 12819292335) (lf 1153058410315284696) (lf 14093762642) (lf 1108019656671527022))) (node (node (lf 47832447049751) (lf 16174948557) (lf 3391835) (lf 1098959680724336660)) (node (lf 128654538801323) (lf 138003676356811) (lf 9002812823478508863496) (lf 891803993067012134)) (node (lf 135802102669479) (lf 16846250187) (lf 134151425392676) (lf 9076743947946906239044)) (node (lf 178125984563269) (lf 2072701) (lf 666610817155891214) (lf 178125984563269)))) (node (node (node (lf 1613989) (lf 972888033719779464) (lf 3260675) (lf 909805197034340366)) (node (lf 1279072875734892573) (lf 134704470319253) (lf 2105448) (lf 882787997719232534)) (node (lf 105015105904807) (lf 14967070935) (lf 1098953083654569992) (lf 945849387216158762)) (node (lf 12685107379) (lf 16577880243) (lf 11946229810) (lf 1098987168515031110))) (node (node (lf 11342651529) (lf 130306960629963) (lf 3260709) (lf 9002749779680795328532)) (node (lf 160532187676709) (lf 135804116164807) (lf 5534662808028219293704) (lf 765702103988781092)) (node (lf 168228903354419) (lf 1777873) (lf 91269397528596) (lf 891810590136778802)) (node (lf 12685107373) (lf 136905775538359) (lf 13288456262) (lf 1108000964973756498))) (node (node (lf 936845490254913672) (lf 999913480378728646) (lf 3342661) (lf 882786898207604756)) (node (lf 57727112224777) (lf 14564368585) (lf 7453223270889304653832) (lf 1062939679261524004)) (node (lf 134702859460773) (lf 860199) (lf 10067230742) (lf 1107983372787761202)) (node (lf 17114325167) (lf 2056315) (lf 15838576744) (lf 17114325167))) (node (node (lf 100066162573463) (lf 1728595) (lf 3178869) (lf 1098959680724385812)) (node (lf 59926403964965) (lf 14698569931) (lf 8707745983091911983112) (lf 945847188595556390)) (node (lf 105015642742935) (lf 139104127393965) (lf 107763280150566) (lf 1126007667170279492)) (node (lf 14295867589) (lf 139105067180221) (lf 7748308128972945932302) (lf 14295867589)))) (node (node (node (lf 4764803079) (lf 1486237360290627659) (lf 3350935) (lf 78072708399118)) (node (lf 1302559) (lf 9002984002601856041108) (lf 909835985037639750) (lf 82470754910230)) (node (lf 792729753094504590) (lf 14967038159) (lf 1098953083654619144) (lf 9076861027243566923818)) (node (lf 105015911276715) (lf 2007157) (lf 135251876560946) (lf 1126008766681956422))) (node (node (lf 2885804043) (lf 1062970472298815684) (lf 3244331) (lf 9076545763175022510100)) (node (lf 15369347237) (lf 122609976533143) (lf 639585921259388936) (lf 9076599815166644076580)) (node (lf 102266796671155) (lf 1990891) (lf 115458653700116) (lf 909824988646293554)) (node (lf 12685058205) (lf 1144050661371822294) (lf 115462277578826) (lf 129749754937448))) (node (node (lf 12147957909) (lf 999913480378695822) (lf 3342667) (lf 891794097462362132)) (node (lf 828759099802157192) (lf 16711884953) (lf 9076536749378697986056) (lf 1107975676206366756)) (node (lf 9002857884217955877012) (lf 974919) (lf 97867541135396) (lf 891820485338775620)) (node (lf 1564849) (lf 139105067163835) (lf 16778215528) (lf 1564849))) (node (node (lf 13745439023113) (lf 185823505596499) (lf 3252619) (lf 7453223278585886048278)) (node (lf 130303739125925) (lf 6241869901) (lf 7748524298456525225992) (lf 801734199140040746)) (node (lf 9076653869361651925142) (lf 9298240007368015970476) (lf 11140972582) (lf 1126007667170328644)) (node (lf 5839069255) (lf 9445872510601273245884) (lf 738668411193950222) (lf 5839069255)))) (node (node (node (lf 2617434119) (lf 128656686547147) (lf 3277077) (lf 675621314945531924)) (node (lf 270365) (lf 65426781003847) (lf 108860778528776) (lf 1098960780236013590)) (node (lf 11879702697) (lf 14966972575) (lf 97866064740366) (lf 9224480015829785559082)) (node (lf 16845889723) (lf 139104664576213) (lf 115461874925636) (lf 1062960569982451786))) (node (node (lf 81605370723245044522893318) (lf 61028197556239) (lf 3195187) (lf 765693307895758868)) (node (lf 3691307015) (lf 9076798002144061571222) (lf 666607519023661064) (lf 9002893903664964468772)) (node (lf 1482805) (lf 15906676901) (lf 135249863294996) (lf 945853785665323058)) (node (lf 12819325111) (lf 1144050111280234678) (lf 134153975529546) (lf 1108019656671527016))) (node (node (lf 1237015) (lf 14027448521) (lf 3277139) (lf 9076707892761608142868)) (node (lf 1342104577880973322) (lf 12765696389844770185290) (lf 7453286321284087955464) (lf 801732000519438374)) (node (lf 65424633258023) (lf 66527500509225) (lf 115459727441956) (lf 909834884250943556)) (node (lf 9445588753034933305504) (lf 9372081034555501002938) (lf 16509747310) (lf 9445588753034933305504))) (node (node (lf 7969822190145161576584) (lf 1744981) (lf 3309947) (lf 765694407407386646)) (node (lf 1062946280693907620) (lf 16980353243) (lf 909801898499457032) (lf 7748524317148222898218)) (node (lf 16711622839) (lf 140753663525040) (lf 108863060230186) (lf 909835983359918150)) (node (lf 13826064583) (lf 2105599) (lf 801718806379905038) (lf 13826064583))))))
set_option maxRecDepth 524288 in
private def p14231 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbfc1fa40b3816603123fac2650fea08da078c0e901d603d407888d5821e055a469c36b039e071407548d186d6087c23e80a383fe080c18780a2919f03dc19f8378919b0b7441b48cb86160252464c26906fd08d615c8072846708d41968232918f0ee41df82cb07990c7618e83fa918b061406b48c3863a0ff2460c18300dd22fe16e87e4915b22b440941af81d606bc07340a38592028a45ec23f04351f9610d87e504ed22ee07c819301d12016216880485fb0bf411848b98456082c0ef48b786d622d607588ad818a039c0df817b115922ce07588ad01cd01b60e4806d11630c6c04e48af86d603a2456c125035e055a455c28703d122a605380a1114f044402148a5806e1002451c7e304e90dce1b9837503720c241f948a184c2048c1bf489f86e6099e133837e913b0b1c44dc31703bd22661768220912f0e4c09d4895872604e20bfc17f0799224e16583ca91230acc1c6827890cf08b4433488f85ae061c040488d85920b54039485985ae0f323fec2fd060609ea247c48f10b1065624781948147123c0514445891e1112198c48f0ff9077e247833082af123c0ef415582ae07640aa40f381e6039a445c48f01ce031406480f302f6077a444c0ef0819221e22684728903120413a437b86f607a23eac3910fa922161c587d491070da40d380e890f3086c11c8879040521ae1b4886a9103062c22040dd81de037243fc429015921f614081e890f71f5c0974879853a09da43bc7e304e521d61c18870892711240f444138826037a247c4930692123a439c36310e30cec19c486f867e0ce2436c2dd04ed21ae0d380ea90d30684075486786c6087a08bc1170232047c0634865806a060c040486387220bc413d412180920114090804e903b041440e486184220ca415f4069854601a242fc06f059a020242ec15b018d216e0698163018d21660da811d03bd215e29b82870b9121560098470907b104c06d4219844e15ba0f2c1e5089610b410c8239107a080a429c06f059a0aea428c26103fd2096103882490970a8c42541e583ca0814100883d853a20f21ebc3d70755213e1398205053a0802426c25d04a9212e0b080689093089c0f54471881620ec2168470908f04cc3eb840e908b0d2c3c6420f87c60f740e5820e90870d2c3d6425984b204c20f3c44d08aa079c238c47104311b861a586e090830a3413c483f872209f241ec27308ba11642168449043211c40f2483b9062079a41cc015081d20de10d87e504e9111e1a8844688bf117c13943e1841207fa1efc3e1066e0f7a41ac10701b51aa61a886a88847108c0354833828604ba418c449000520be07780ae87870f0c1cd482d8876036a034c077002a01a4212840e9057004c20848298822110c097419f82f605da0cac195033e077a413c0d10189209611381e6904703bc40f4821844e0a0c0f5481f819e02aa40ec15b01911fb610d87eb853a08e410144478696174206ec40b00061f3421480dd015e062422347e983fe117411c842d04351f6e2188483802a1042240c461086111ee0a0846e88f30a140a287dc881b0324063810501961032238c205047207fa206c40d01b511be097846d8fb602ba235c16b019111a60b5880688cf02ac06d80cb020a031204fc385013d11961c981a50275111e09f813a888b06043f64401888e1002210c4470889107e234842088331204233441589061192204c46d08e1101e236841e880b11ec20c440388f211ba191c46b0645000e20380028803105400143ff8812000a107c3ff041d0e0620087ea809f029c027404d814e013204ec0a101390dfe2028380814b10141bf4081814a02021fbc40107ed0f3620183cc87fb0ffc1fe43cb88060f2a1e4c40307910f1e20183c687f70ffc1fd43f588020fd21f9c40107e50fc620083f087cf0f9c1f144418266037c12cc7e90881094e04c8044823709641948252822f045c0eb811a874704441d1440f881e000a40dc1110191206604c8074902f026404643a3813201221cfc39f07460ce202dc05b03760252107c31307f90836106832f041d028e13282fd066102560518094902b0e1c147827a90270444075481187060ce204fc3410671023e04f808e8fbb09cc3ee812e90170d0c1d343a5866e0e921bdc80b01590dde1bd833306ed203e06b80c6901b07ac2278417015d202e218844d88d21132404c1a1026d201e1c981a50279201601c82188fbf062c3ef480384ee117e001845f08da103a400c09901111ffe0a380ae8ffb028c0d881bf03bd1fee29c87f9869214ea3fbc18b0265108e23d84228feb0cac10847f3872604f23f8c36106e91fbe1c583388fdb06d409281de80fb029403e47eb86120fda219c2770866108a3f4c46d08711f9e19e833880ff029403f47e5885a11723eac369067111de1b58338883b11dc20e447d86d6088a22dc369034603aa229c47708f910962368424886f1f5410d440b8816000a209c43b0823000c2098410883711ec20d443388f6116a216c47708a5103621b80ab081a10b220bc41708651f8e22484588f9f000c3e780ae88c311a423047e188da117a3efc27702661f76230846908851f6e21e842988f210a23ecc14302611f5e23684408fab000c2298477081511562348454889311e422447d3815a1f4600187cf885211e420347cd88ee10da3e5c2b104f9) (q (ReplayFast.packedGroup 6 0x1c2c384473d93221cf24dbc3490b8d26d62e389a586921712283c3490a0d13960f3896081b703bc06d44e189ca0d24270470f8e220d2438745fd882e10842fe41e7844e079a0dac1b5030205424afc10701bd1bbe208895e849b0ad412682028ddb1bb41a486ee93230d2439f462b932218aa10ac44d08c208540f546b3934a1aca4d9c99712bd26c620089988c2318443a049af85e608824d6c5d90692173a06ac10901a91c0e2b086d386921592356c6ad06921aba367c6d306921b3a308c3490e910f9617983e486bb0d741cd446781de119a307c6110692183a06ac10f01a91c0639b83490e651bde38187008dbf1bdc1a486f88dbb1b741a786de8dbb1b743a1472d86921cb236ec3550db926ae2c789a98692164a4d3c22703c9191e3238644932b265439649a586921ad24d1c0ef10791b7e1a486de932b0d24397483d8032041c41e46eb869216f2374c6e906920d3c37546e98dd20d543d0477f932a1dfa4d0c3490b0d12d600a84b4933f18f41a4863e933b0d241a7857681470d542e840a18142028a4cdc249014223424ccc463089e213a4cbc283127524760f5891d04e91c2e1a4870a932b0d243c0499386920d3c373470386921c0a4c8c3490c59263e00c88a48397072c18e48e5854e0802051c8e50492028a4b1c2a712c51d9e1a58766931b0a1413a498b869a19f24c4c18b01bd1ede1a687b68f3f1e7c19d87a2930f0d2432e4985869a16e24c1c34d0e1107e614081f893030a1c1af497f8676174a4bec34f0ae5191e1a4864692f716841a085d292f30d343a14977866a0ccc44181a710d60bcc08e81bd07c525d614181f9080207da0fcc1fb03f21f8a0ddc1bb01d10e061a1833f066a0ccc1798883034e088407a8380929f0a0c140853c868b253c19f83450ed125ce1a1856092e30d4c4b7c34d0ba125b614181f68d2b0d3434a496b869a1c3a4b4c3530e7d259e179822292cb05040564963866a0f141db496181de10c421d846687cf0f9c1ce446d828211b24afc141124920be0a0882e92bb03240bd80c492b7199c1a0864c92b30d24310495782ce03224aac333115b0444456881a92a70314064817b01ad25461a9834d0ed5253e35d833d0d9d25360b980c692970d342834949869a1e6a4a3c1a301d12516192832d049d250e1a987ad869a1eb23acc3510f5d0e061c083e28eaf00543e888228caf1d5c1a487588cab19541a4865692830d4c49fc34d0cc920c648b801510611b1648286c38d860d24362493d864a0cac15e493b889a1184427c84f03d124e619a8333032e04f40e380ea85370b1c14d493782da030a0dac1b5035a22ba49ac1c7091d09b608d826c926703240cf80c485b301f416c4485837e1212407c1d303b607640bb880e92630cd4498492f865a23ac45043d987b224ba498c2a5059e09e2497c1b307e52306064811f01ad226e11188fb1135186e0b288c1018d12160e080c881ab055c0b3806781aa031a032c06700ca121230cc1cd0139185e30c83510696185a30cc6190692186a496c0ad125721ec2174929839e0fea493c35306ae186a1fcc3f9077118560768189115d184e30a83490c2517fe20b84210bf117f60a185f8880717f41a485fe86bf10a42248403015a07a41af839a924b10c442ec4430bf302b4065885d025d17de2fc83490bed22660b6813883ef118c227827303ee07a23fec2a904010c0e17d83030441085e113821685db0bb444c87fd0445248e17d81de924310a421e87d8842b085413a487f834204ea14cc87f08790a5e14c832b052d11b60c5846c87830a740ad83c10775247616d891c923f087c051c0a304452476112822091170d9444542c380720b0a45cc209117122d645a80c8891b08b4246491b821e031245bc8b70191209e084882691ff0d8c47f48bb86d222ea44cc367113124660d0808c90cb0dac1104859830e21621cac2d510c90c1e1ca813c80b70c1c02d4917840e07a246ac0c70192034c06888d4922b06f4489c30507e924460c08138921f05cc064490d85fe0fca485c2d10799242615c820091870f8c1ef838b1185109e00c8436882b105421343d185f20f4416f490781da03a2482c34d06a61b4208ec11d02051afe0ff82030c5f081414e87e28c4b189431782830d7d189614082850c4909a6108826904ca0dda3c6c35506b60d3c3c648d991fa2362481c111018924061b5821e85270a4414981de91ff08b4110446d81de11b247ec20104be080a47dc22104ba088a47cc361070a0fa41f148f784c20dfa47ac013047e10da479c7e1092123c60d088ae8217044c085815691df04ec0bc813c913b0504057813101da062407447fd84ba0e443fe8391107e227413d4491850609d2246c86706220882053c48d06921242050c0a701422016124804488db11b4098442d885a085a0c0c18102f2031a012c41f089a1044028802503d10c0604381018602025207fc0ff03b60402161c01d047a201420542c185860c9c16048ed85920aea167c2cf058e0802475c325065a0952474c0fd01f6055a3f1c2730fc607a21dac1cb06320ed41fe48e784160802472c249043d2146464885106fd22860ff820305920842091c123114223240ff48e386ce1fba470c16f0191237e150827291bb0c4412b48db82fa031a1fbc3f107ee0c9417f83fd07c92366108820091af) (ReplayFast.packedGroup 6 0x1bcc2ba488d806e257a3a2c08d011206c4465404f911a2362024c043009e0122178c8e102de073403742ef8112070c045405b90c60bc444181a700b6022a163c33505de0b1c13e4371866a0acc1b88890858f0cd419982ef058e09ea1bcc33506f209f2222c13d026e0cdc1d080e8827704ec477844482f30e4c403817910fd1b8e0e981db0231109e11f8039084d1b8616481de8d9b06cc0ab46b9823a21ac07f43a5870e0a3c13c42d786660e920c3c18705ae01fa0e1c1c3013919161c682ad04f911760d681c102ad114e1b5896705e6069c461419b904e055c0cd88e8809f098c027437d85ba062c466827508ba1f34229837d01bd18a615a820285d70bac1f146258dc21b8a2bbc6250d721b341438628828f15dc0a081470e8915de33381430c89049e093837e89cf27542bb41dd869215820a9c1db03ba054a038c09900e10b4e0b982b905a50ef60d0813c837706440dd42d384020324063803111b20c9c169894712520ef2260c4c109ce051c25c44c182860504260490b82b61fda3e5c13d027212140d6815685630cd43e582b106f1029e05389ca858f029c16348e9814e285a0bcc0a702f10f2e05383ca845f029c117410b814e042a46ac0a7123d035605380d485db029c1764293814e0a4a468c0a711a903c605380f09193029c47448b3814e22ca45cc0a7117122de05388d0916b029c45b488b814e22d2247c0a711151116053848e832b029c0ca43a1814e11120efc0a703bd055e053815686f3029c101831111fa09e4498892286e305cc06383bb030a0e844854209814e08b419e81f30416082424688ff03be0bfc1b88379024e2322090c09b0241288e04c881902fb01c40be808094430d044084a1f86c21fba50ec22d06c60dc250dc2a10042200a509c81d0fed1f9e1b087e6928f0e2c1dd49358726068c09e47e385061f8a495c33d06f122660a0892a910f0e2c44348938162031a443c36110dd21e6230845510f10f0e48b88870785116e18b82be87970fd406481cd02ad0b461e5889305a209e21fac0c7023e03221f8c3f111ae0a2c1fa4419871e2262027c129009d05660e381c103aa074c0ac8151071204f2191c1b907e50b7e191841905bd05d6062817485170a2c509417982f2251c49a845a94330e2409d40eb86d6065c08780ea942f0dac07842c786060b1a467c365119d10ce1b580e680d710cc03541bb8376021a160c2c1057e0b240ff414981ea052407483370275040e081836501d528560d080e494270e1c13d407780ee0142508c2a9010201ba44dc37506e206f418283f2858f0b1c44d4a0f819624b2506c0ef0b0d282e140891c869f0d3c0514a098492259a185c8fb061608da02cc059119525de1c0897685db0d9c1764941928219524c9c34d1325281e1c68898928f0da44a3448d86c61232420c3871081281601f82db03122802501c2db0119280604b808c934326842c249ff869212a24fec5ab10270d242d7419f9036240c4098955037e067a456c34906961c62015c02b12a521c61c2836110e122a645488ac8de70d241a586f293f70fa41ed4955822222a44ab89fa920f0d4c3d547cf9152255230ac189120e1f3a1e0c28106d618521cdc28102860e6c13983c1025d27ee4818111114622ca30ac1430c2a2476231844f123927e612481fe93ef0d5c1a685d493eb0d5c1a6871493e716cc4f8c34b0b551e063c183510f0126be1b389ae92cf0d9c4b34845908a1e523c8c3510f2127be2088960914705c408a80c890930b7445188488ea70d5c3a9471b86a61c6a23bc38308ed27b63ca879186921e4233dc67b06a219e23a6c0390b191ad61a886b481f30d9407c819101d11cee3a6836106c61cea3a6c74d06ce1cd235fc2810d7d08be1b1822e93d700643d7c03908211aae3d783490f6507460e883fc8d531aa435547bb86921a6a358c0190072278a2fec6b106a21aba288c2810bfa26621acc359069e0d543dd450d8a220d4428649c1869227024f4c9bf137b0d244de4837828217fa364c36510e913fe27f85028a170d2428543eb8d921b2a1d5c3eb07551afe41b86be93cf0a044cc422f8482091c0ef822f13cb0b9411049e385ba1fb6200880308ae1fb2427c281109d211e01d818b108d0df61be83d291eb00e447a4493840a124a41bc2dd047220da4f0c31907f5277e4ef89d786a2275a4efc71913bb0d2c38947598eb2210e42187b28c2b105c21080af0c2a04c23acc3490eb11d1e4ee83490e8d27763a7834b0e8525960a089031036032c0ad892b92562592320c9dd0c811e6e1a4879a93bb0d4431f49db8492080a4ecc3510c411096212840e93af0d2438a44e5807613923d1c3490f451096212806a93ab0d242ba43f982b60fe231bc2a3100518ce31b863293a70d2431949d18692196a27fc34909fd1e9e1a487a68d930d24364491586d203aa1d3c3a9122a0e9a085c1570216066c07249cf85ca08724e6c4470dad099613288a09397060424741cb87760edc0e58202838b07141fe4309861208da363c1450d8d264614181e48e8f26443a3474b8e920d443a549c9869217d24e3c3490d11271619a82b90775270e0e7831c93830d2c33849bf8d360d4434b49bd86961a824ddc283133126e61a589b88c6f0d2c31b49b986a21b424c8c3510e85145e28783490a2d261e4c3865a8e17))) (q (q (ReplayFast.packedGroup 6 0x2f401380cd0196056c0638571066a10f422c806102c215e40fe85730ffe11cc1cd4061817e26b400d80bd004e033406580c706960cec2bc8543014615c2013c02704fe047a013c9ad003602f405f8027028602b4217840900c20d7419a8279040e0a1c0968533000a127a096c2af069612b4002853e80c326b400d80bd017e009c1038061023f26b400d80bd017e009c0a180ad085e10241ae4061850e0a0429b80050945009e19d8143125a02b42158431089a21f41bd827f02ba22ac19a833310de04b44db881304fe0cd413d8279080a056c06380c9055e0ac4152811f078e0d2c29f80050aa209fc25680d7101e00540c08183004e0174030808510c6121c48683990911057619a813b04f225f209dc13b02ba05842b88573055e15e209dc15b027616a42b9854b02be028c2e5413b82760ac4448857102be16ca09dc12d0a86151c0af82af0b2d02fe1a6801a817b0cd419989ad10de1b4c00d40a3846a21644e24059827e24b2011c1a508ca26bc17980590115007e2e7833d0b42008c2d580a30a9a007c2e840a3804616ac2e7833d0b42017c06f85b9014617140d682810036163c09d8585007602f416d82dd0bae0f9c3ff8472817b09d422c84930fd1028e366802303fa16aa011c01b0b1e0d6c1ab89390ae9007e0f0835106aa175416985748037006c05e81ad03f2050c41985cf067a168401185ab003e17143ff84310bf202fc2ba401f856209f42a681610ba9006e2e7833d0b4206b422187d70036007c2dc803b081e008c2d587ff0b8a17441a8827d0ba9007e2e7833d0b4206b421083330309006e0fc81ad0b9e0cf42d0858500360de42dc401b8886006c05184108037173c19e85a1035a008c00d85ab06e21ffc00f85c50562153205ec0bd0862104418e858507ca16e4051c03901460dc21f2c5cf067a16840fc81ad06f30f041bc431d8b9e0cf42d084310822105c0d68333007616e40c2c2c71416171205ec1ad03f220cc0a180ad017a17e42ba401b83f2173c19e85a1035a050c00e8019003616ac2a68575056217143ff892481bf153419980a10a4a06142c2803701bd06160c2836d12fe07e4163813b0b8a0f042c74185830a0d3c2ba41858666028419a888b11aa043c08485d1048e02740dd897702ae0c741a885d502e20ee40c280c681bf1614051857501be028c2ba8585066602842928019114a1044231844f12c225cc2e9884f06f30b1c2e240df9222037c0c483330142036419a8379027a03242c781170316073c1f243798b9e244406f85d103f20cf42d081ad02b624841008379040a171443e844f084220cc1a8858f12731f2c2ea49218ba206241998335076a24842c7818b07cb0f942eb49218f960d442ea49118666028429281070ba1037e06f86cd8baa0d442e840df866602842928037035a07e406f84390fae1f642c787cb0aea006c20941fd855e0de20fcc3350666173c4378560804706b4011802103f207f42e243718aea14943e7858483fb15d42a6837106ae17520f1c1fd03c607da0d6c97f0b9d04ee19a8333127204ea09cc1ad027107060e086cc91cb00cc037436f837a0dbc08e48b1924222c23e5c16d07ea0cd448887ca91b7058c0ab45f18496077a03ec18300f9082e10588e4896b12d42f841838306236a503c0c912ba254c0eb817690bb004c42e49fb85ca077a4eac0130ddd23860ea80d691130d4438a487b82b6283a417c141105e2224217815b10f50966470818b04b121760018411085221724e5c34b0ee9018e1a486bc80a3018c028475f86921d7a4c4c7db0d8d20e6363882b0861101e087815680ef20e42038076927b05c446846bb8d761af2469c8d307f51aee1a486ba91c300ec4c448b182861b1a0d6c1ad027920f65088074906b05cc03a46c7819e02b21bec03b06f9120601b883c82430ca409043d9850a1202190c037106908261b18208831b0cf450e4149831a052217fc2ff07b1074619081d08cb300ec21b40f3821203ca091c12301890c6e1df83b9127a252c18d82cb03bd149e28d80ef0a4d11460a284508c4f0a9c0ef45978aa205742cb445182821b5218cc3190282050c32c43198d8e189a183c1cf03820f720e2c31903890b8e1b0833884630cac197823083330c44171824103bd063e503816d060d04ee0d08869027603a202bc16b0132186c037818f00ae06640ab88e1021a04a4021405780ae04da0c7c091031e021a0fec40108a2115c0fe81f682e305c40b381568fff1134230884e890312043ff419d833a055a06dc03701b507360e688b0828f033c0a3495f869a19a20a9c0b90016054a0dbc5bb01de157202cc1b700b1252e194832f057908a611481de928f0e141b089fa84fb0e3413e4307835a0c1a491c24107c106b60d6848507ea248a498c22b0452091c45c88e503bd248e0c08156900f05b4403426b86660cdc1d4425f84be09ac02243e7866a0ccc23281a5027e0f9a216c2390859116e100845b03fd247e18f80410c3101e603c806e917b200440b81b10129223e039888f077518164ff84a489ef0d2c25642fb89ae0d4426a42ab929613da061c0d302ce030a040c06f05560202167c6050692180a138c6fd06921bea10dc039117907f60fe8271043509f6157827d04f2080c47e831105f60b3c0ef40f386ca03ca477c1410bf1238608680c28de7) (ReplayFast.packedGroup 6 0xfb61b488a880930124062421b8076086c11f8107140a22321a2c5c504fa26da175c27d134909c6481811101320122129c19101c908664d5800703a1079e37585b883a300240e880bd0dd20fac00286cd1366261a0e8c6b7017b00241a780bd09cd04760d3886b11060da4175811d03760fb40e840bd800e18a405e81e70ac2079c00386d283cf26cc0f2800513661fe20f2c0050a7102f631481e5004e0d142d080bd00760014129821903ce0b7443c42538076287c1a4864f105e1dc205ec0070d76001401a80bd0df61934345888502821dac3b782dd084e180c481887b103508662188443069223bc32741e786921dda0f2c25303ca079c00d82190ade09c4003855284e309c407784730a5d09c600283330ada105c4e982708adb15b44c886308a5f001429742718db6105c002863483cf079c3e7801b04e2089c2b98005000e1ab401d862a8ae71f3c2b94271868a1f3c334836d01520d1c0028271072e03bc206815b08f6193c1a4895a83cf079c0038702868b001c35d406380c60d120f3c33303ce157c2b9801a83cf222c169861883cb079c2cf81e5000e1aa20f2c25303ce167c19980050c4a07942b684170a5d079600d821903ca0a0c319459f800e009c2cf815c8c570794141862a8b3f1f3c00d84e513bd105e14a89ba83cf07e4003859f000a0574199801b004e185c01c81e70862110c0bd89c1082e0d44332459f82ba006c013857389ca26822afc0bd0b41094e13e869d0b3e15cc3e7800704fa094c2af459f800e167a314c27d1369167e13e859f0abd00d601a89088b3f09f42b983330b3e00d4129888b0c3303540dd8619123e18a201ac94d02e600d411a459f866607fc48482531116035448f81ba84a709f42cf858309ca006a022c27d04a6080c022809b058104b609685b88dc30d2c32d46cd8ebe1d7235bc27d0f3a09f43cd46b584fa1cf22d2c5a50eed1a8e1a485a08d3b09f4355827d06a2210a16ac2d500e11a5e39183490e4109f613e86268adb00ec2b64669807615f232cc35113b9189e28a85df888e177a311c3490f8118561b180a08a2b0d441a485d489af145426b45f189060e6a28ac4e50a29165e2cb86a08bd3272c3b545a586921dba2cbc34b0d2d16560c1807e8af3062c24185778826110c50944c18982080a2bac2010406091c45c45718f761a822b4c6a306921a722a5c3510a95159e1a587bc8aa31eac2a5c34b0f41150e1a883490f4914de1c683388a4f0fd406388e1022d14764ec8622898323f426044d1869619aa263c9c70d090b8e2c8801b05c5130646c832704a906f611681bc867708b419d44b186da006a248c03713450fa6444871285c30d443e0428b85c20a2a1f0c6b50d6d0f761ee84b10032131a1eec013002a17a2122c24507c1012e025804285ef00ec2c241d183a20f7216fc84f0b2907161ed81c507c50b1601c859c84b7025c50141eb852a0a0c231844f092209cc0f581e9061a0bdc162825b05bd0c06180808c860f111c39242eb87d20e141b081a710d60bac1ee830707f9128e47c81c5128d0c1e1b0838507d20c1a0a5c3930296027a249c3570e71123e1c587e688a71e7c19c43df92b2187a1b7c34909a1095e11b832504ad073e17989af034e21ac441836f08a6073c1ef448986aa1202243c22911721ff2173c2e703bd11ce14181411019066604f831882ef05dc0cc442f90e215da0ccc229033110ae14182951239105e44e8668882b104422181430c2a1f62204c3570e490b9e15488e682f710c4221889c82ef091c173847c8207240c40d817b020605da0cfc903033e206c088816502de22ca202c0cb126d0ede0c583b687cf00543f641af86ca044440d81af0206123a1f2c14310b90f5e141891687a30b7421343c78546005440143b7802a0eda1ddc18b076f00ec423881d082500ae4538111120604a4015439b8076258214ac417084222720a5c341052a052c1eb81fc87330a0c424437b828204ba1bcc38f02da04e21bac14105061f72184c22111f60c221b8c03b0cb21fac401431386260efa1afc3b913c20eea1aec30f0dc102fe05f85d486b700ec45f415182a20ea2157c31703bd094618b82af04a10d66479840e86ab03bc2c8417f876e05fc1df433b86c624aa18ec1b3122509861308866837b0cf41b1818d11fe06f41ba42f986c6226a121c2430be106f60de890c835723dc43380a482fb05f403a408f83560be41e88415011d0ac6075815680b3016402e422b856a189a07fc0ff023a2452114c22b04510666480819910c90abe15481de828f051c26042a586961712143c567050215620ebc5270a39040e0e381bf03ae074c08180e484eb0d9445441fd829628620fcc3590de506162f283510bc1057e1a5854c82bb26e42b440a3928616a200fc3170089006e00f80a3003626a43e5899c82770d2c05f40a3803e028c05f412d86961702066c0cd0bb5047e14082a308bd03361a885d8817f0d242ef40a38696007a013c0a30b41006e01389ad00360cf405ec3490b45028e1a585a480c30d2c2f14027804e26b400d833b06921772013c0bd0036050c05f8027019e0184419843d06be260414089b70696028c29981fd0a7d028e40981fd000a12b2030c9ad003602f401380cd019602fc0a1833b066a056c063806106be09fc140813b04f215ca030c0bf0036)) (q (ReplayFast.packedGroup 6 0x7c482898b0542260c38d835310da18fc2b086f88097007c4fa403386ae1c6200fc089003e00cc090837912921a5401085cd077625a2019c01f005e048200fc089120a007c1bc802f00660024025803b00e20d4c344868f05aa1882025c34d0e661d7416a865a8067261401d8033007615a416e804b03f600ec1dd8175086d012e16e880302ce22fa00fc089003e012a038c0211436100416e846306a6237c3bb82830ce5012e014803b013600ce50d82dd00f500a62a58906803f007c0de816b0051007e04c8089120a05f400f810d0095007e00480990c3600cc082807104c2206406388e5003d00ce04c861b018a00cc064417d813202240be82bb1179026e1a9809a82eb08ec34441678476005c265407b86a61782038c15b064a0b6c038807b02ce124c01d835306ae25d433841678fbe0b5414f895e80f701ec16a875280f70d4c339407180e210240c587df08820a7c01d876080e31d8c3bd8777047600ec14f87e480670264192804300f600cc038412993ee27ca044c08906f204a442283790f2104a6044812786f227da090c3530521026e1ab86a0811307cc2d781f3120a02241b1812110ea049c4a189790136168a090c1f312f21d640448121120a07cc2f482d5128104861b18009091a08b44338127024205d41148128811324140f9824b011225e415e809b85aa24fa017c02f010102260f9859303e6241412582430012020404482db013614ec0a085ff08c609dc4c682a10d3d026e12188a303e6241404482e907f600240408a21066206a40ec82d90361022600480811146022404d83fb063604841118221008207c40f781ed0192059c19c431b866e0c6a198c38306370c6c16cc15b128211ec50687b682eb0d040ba42d5828217fc4b642bd8eee193c37e846d0ee10a461ab87b2848707cc482824306ae1d3a125c6610e7e1c443d8846d0f69090e1ab86710e321f0c23687c8845323b416a41f386a60d242d54175852207ca094ca07101e045402081a882430484125824304522792090c1210452087a023c8a312ae03240ba89530252011a0d8c33707f60ee446383bf078a0af20b3c167075e0ecc16c406b80420a840354089811a02240d88530864b02341988088835306a418042bb80f60bd41938a2282fb0c9419582bb02f90b0601d855c84b70a8c212825b0c6d029e0d088b506d603ac47888b70212029c48f88090376236a0d0c1a102d611ac063810f08890a4e49181ed139e08aa0acc20302420b0209bc1bd02d6026414980c6822f05ac2358117090a056409b42c982d6149c23542bf86f202844ed8249066e07fc0228139059200b40b58121057d0bc608882f1066e21a2095c283053a21dc48b4123824604ac428431f92ce0bcc4d782470aea24c43a28487039a281a18bc14500ed020604c8173106a186c040430f802a15e2154c2dd07cd060e4b1847680e7060c154816500e5025604a808c860b1d1443242e7916e091c491848710ca0b9417342b78876115c20d821a8063248c10181ff05520adc0f689cf03bd00060c5824904060a740ff802d0062201402380c7012e04140ad87f7088210fc000842280ab026402a825f05ca0d72178c111077a21fc50a81690742240a159c36b10d223c40d080eb02d6029c09b429b864e0c5c18f817c84af219423e88fb04ad09ee1b5819e81ff0cdc221847f02660fe41e940d782e60fd41b487ef067a253406b8883034e076407f407b861e0bd419582ba80df0d841c8883f04f6128c0e283050535015604c8817100206c40d48011037e01540374075940200fa014c09900de01d403d8029003e0aea017c173121e253415983f5005e0bc404c811886770d8c43a42b382e62534149c02f00dd098604c8853103109361c681730566223a0dec05702d6026440c861b10bd06ae0b98818824f23fc0de82e504c206ac09381db07e60cea122c3cd118e0c9c49440bd885a02f401d8039048a149412689650b0909360068538848b00ec01c8245049a0d244b28586849b00343fc4245869214a205ec56d0c52189c2168573017a082c25b82350756109c122824d0fda0b7420884430862082c0ef81e10bf21bbc09f8143096a199c335895b07060a4a1d5c0bd07561fb416e8411088610c40f085f90dde050c25a85e70cca256c30f866b110a123c31e84910cc512d6218881f069203b4339848f110619b4411863e8757005400989c909690a4e14983aa846b05cc11a4573801a10b225bc595030605cc460894c889712dc00c84ca885b139c10ac0bd0022157c10a803b007202f4313804f0ada18a42888627017a268421685250ba609d44aa81111206206c01585cf06d2254c065815b0bae0494496884901ca04fc13f808304d6061c02e442d8692177429486c912aa044448185d906d2254c41282270bc204a422582dd085a011a167c2cf0ae60d2432689650df515ce32789650df915be337867310e219b210ac6290abe144405e8627009e15b410a8427802a15341a4854e842b1fb423882dd044e109c1a482150bc1013e48482b902e6013a2b6c0bd0c09158641b84628aa7105c0bd4531890a06a2297c03b0a61143601c83e489ef00e442a4215844e177443885d8812306540ab8091010d00960a08283042a0092239c4f70a19109e2e985d710e2173a04ac191012a022220bc0130f5d) (ReplayFast.packedGroup 6 0x124015804186c20e4c2588338805700040248361005a21c41b68a0900560104313838b00a2015c1b6805d87160b8a02bc1e10429014638085110f520d2422940418056000401680490082189c24782150d2d0106000802d1412012402b848f0d9900ae0008049005612c450f402b80020fb42fe83e1000200b4504805d04320fac031802b020a0454086805102b2010433d806b002a0bea035c03b08261fb40c48a0280c70784000804910e20774316842f09aa1b5c36a845107861b4202ec00100920db40ae848f00c6287a028c0990c360242024c02d0002282402e83790092014405d85bb017a1642024c051005a017400083ed06f2012403584e5010215ea035ca0903cd0126038806b00ba00b400083ed00a202ec0248379017a1bd2035c071009200b40008a0900ba0de410c805100d600ec1cd808109ba120c3414081805a014403fc0bb017901c6024802d0002282436640518d9e00041f680510aa901ae15c81aa80a301ac0388227007601240168001141201741bc821908e20b4c028407180921aea035c02d000228241f5405d819a00041f689df005a0574024805709ca009a02bc001005a28240964049800200b41f687031412012402b88070416086425b82350af600040168a09043216341aa803b00ba1d0434384e30fb6207a02ec03b000200b450482190b1e016624d87570a89015e2ef8001005a28241f68703001201243a3812d13ae11a401d847306a20d2434d85f10f710126000802d0e06282402a404781962532022c0ab028e02ba021c01b0fdd00c61b382f3135e23ec11b832b0606024c25b805c805f25944a04001805e007c01783790002001402b803102b208e417882bf030a277c4f480430b82026c256404385460d6c0964031805e0de4094402f805e18a4051802f935600b40008005005e09c4081811112ba22a419b80450092240c4a9812501ca020c0c48047047209d4065881b02b6266c01881330886115449d804304fe0162022c07f030e0b340e540438ad60fac16e82170ac500c6000802d005e266c00680430ab100be000802d000a00bc0188045011215ea022c02d006200bc000804500ab02ec05e81e6808b00142b58555058201141dd8051893200542a040458cee0c3c2674043817602f42ce4031805e000401680050c2a09244ed803103fe010c16d82e50456097c04289ab13b60a9c2ca824903fe081414e800d0102011413b845908c610a422484210bf204fc02e827f03d2157a021c00d0085011635689db053a09240ff80a10c2a062c02182db04ee1f7c230815b01fe031c1fa88c480871fd410e402f8002003401682d30c4d00ae0158099009100b60f9896f0b5d00ae064893303920122000c00105e200bc2c9802f00020444178802b116a02ec2b280bd005a1972017c02f00020bc41a4858e805f077400082f1005602ec05e81dd005a000408888b513a100b64b2800080570004362802b005e19844b2873e805700bc29d8001005e00b4362804304f600ac40d809702b6259439786890e6e0b74035402f805e2502021c001005e1b644b28750805b000413d802c805f0774000896506a61cb2016c111074602644a2804304c6093c1888094803f0de43ac4001803e18a400f800106f200b432082bf06f200bc01d805505ba01141b880150a7e0a8c1a8886d117e12fc3f4823900a1011609b83790a3900be1bc8070805b0004016837913bd00b6000801f005e00ec1bc812105ba1fb4098801502ce05d4016829d0546080c3ba823905062332016c2dd10da22fc3f48239040a01143f1802d09e105d61bc851482cf00242394131826e0de42cb8351026e0de43dd41218bc20de41a482e081031784025c3490bad00be1bc82bf0aa20de42a14001803e000410c8627005e020402586390c86192425c861d013700ec154404b8102007c000804b017602f44c3408181021b7c040801f0002012c05d80bd0e15020600f8627005e00040408219011316342cc82dd06e2131c00a84e08103007c0008219009602ec03d80bd0282062c098843d0852128436385b880f702ec05e85c280e31b8432f405589a219d2000c01f049207fc10289db053a012c01882930002267c01e87e3059e1bd2000c0550c8e01c402a89db049207fc149807b0002004203dc9db05720f7a038c0550ce60d24335405593b60ae412481ff0526081414e805500e21f8c34b40718c2a26cc0a0846d03161a340988001087a13bc21486c70ed101564ed824903fe0a4c102829d00aa1f8c393405593661692025c01f03ba1abc36c804b06f20afc365803b05ba1b5c09b8679054622fc1e3886d047213543f48051805a0112025c01f03ba18b436c86af0096086436584d500760b743f680150cf202044e6404b8492276c0ff829d040a00c414987e30d7900c612481ff008a00b40ac824903fe276c0188054803f022400f804b06f20144360878b0dfe1df4329872b0282062c03d8131020a10f40628429019602b2028c01f0afe022400f804b0d8600bc4a0837900a203240638105019601c42da899500f7050412c40718f0a1ca40a0818b053204c2028c37902b6169c01d80510a8e16bc2c5837d076e0a0c24f80090b350146398869302820dec4148443002a107c27d80090eb60a0c0288374809727cc00fc01f12d60224025802f06f2)))) (q (q (ReplayFast.packedGroup 6 0x11c2e3403f807e012c00485a280970364022815b031600dc0998443105612a201fc123006e1ddc01887c5105e00343394035806e012c0c5888d06920d4421a843908521f5c48580c7081a032c07780ad0baa173c0a1833b0ba5009602a89a1004a09f400d8035068a00fc2d180479366001429d403f869216844d981e4806b18a401f85a3078222dc1238241116a270c00885d10bba04ec027818303be0b9401a403f86d60d242d083c106a2175402785d301be204201ac09305dd009602a80250c5100c61b1833d045a08240c6839f05f100960048605004a161c2e8836b116a22dc08780cf048e0b9c006807d013a153c29d81b5060a05040bd889905b611840328276804b268449188b5116e043c123834906a20b9c00685d5013a0c1410589fa8037006c01886b28037006c0188994803700c4201803f10e200c402380250036084c10c8035009e0f7402e40358e961394183401b90e20f3c3a380530e7620443a4801b006a1224343401b8e92006c27140538e8e03bc029803500b212042a24059806e1a2400c89ee80a700dc02783dd13dd011e01280d9001200fc022887100621d1c0b9861101de011c34284810e85011e01b8058807f00c428f80310d6a00fc018802500a6011c105803f042608640128031096e08d41ee848f00bb084c10c83550f5e10c41cd80ab0e82033c271405b91d60942029c05300262294231844f05be1622029c2130432126a01fc031080600fc1b6803100ba1d1a01fc025006e00c402982190e6e137c01f873480a7011c4718053068d011e3a38031806227f201fc82b020e03bc4164031807e00c42fb80bb017a183a018c03f04fa184c01f85f7007e014c0188071008d00c601f802500a6011c438838501b201140ad81d708de04fc1b382f3135e004418487f50062071410040478a421444295403f8c52009402d803f03a2011c031887100d6157400980370ab211c4113856280d700dc26684cf09a6111c11384d708e2013c00c84c480c700fc0318013006e10042ac82871331018e0e88498808f009402d803f03a2018c0238871006e12a441585bd07361762023c1d1006e011c1f285dc808f02ec05e804680c7041c01b80d90176130402280bd053a01b40ad84410312018c438808d05b6200c13b801308c225842804063806e011c1f287a2807f00fc13e85c705d600fe01f806300e2077435e86d5050226644c78679006a2732031c03701b201140ad806b10e2018c35e86d109aa081c009883b044a26ba031c037020e11040c4806280d700dc03586bd0daa13541408013136101ae06c804502b600dc083844103120bcc4d7808d044a01b410082050ab220ec009836e807f00fc035807190e20e141b382f312ce26bc03180050612091c3a2848507b6070c01a83fc80d700fc03580710a22168a038c77313660014337406b80d61444351406b8692174a031c36705e626bc185808a807f00dc031882b08860364022815b0266062401f8871070a0d9c179830907c5006e01b882b0876041c06d801a807f00dc415844302660624009840b083a0f941798967011a08e404b803f020e1772031c36701b20114031851710e20e1417989af06121fd41ed83b50401018e288849c80b7009400480530e06016c031887100fe16f401b882b087606dc1904063806e0f9405d80bd0b7d016e03f84fe80a7002402940458a4e0322012c025132a009402286df0806073c10c805b00c6013c038406380b60e1408e405b839e08643a38885009e0d1c1ee80f30e9a155c3e884c1056a0a9c091838b06d222ec0b880c70196231405583b901da03a41ea837704d221340ff4045804a011436f4053801a0c7a022c6b30806014c10c8369013e1d1c06b83dd001a220c076874d082210c4022405382ee082c3a34025804a1ab4361851b039e07440e7886b034e041424c855d0aca004c01c840b083a23d411f82db00e90096012806300a61bdc02d807f0c75016e0e880bb00d6016c05e85fa80b7275401c858080a70094031857f133e014c13e8583136615f2029c009063d00960e7802500c6074402d807f0a6a13fc1b4809f028209f444185b70b7e16e4076817b052a0a1445883d9083e118423a8053073a09cc186808e80b70094031805a808f09f402384ea80b70744008404789fa14442824025839e0094031852306d20664004804700721dfa023c369013e127c0098839082a1e3a012c1cf00c602041b480250c9618043aa855309d100960318369079e14cc02d80250efa125424b81ea804b14cc0408369004a00e40a0849f0b520a0c02380770a8d009630484b3004a05ea040c36901020bb42d485330856166a040c59b0102016c2d886550282220c07680af0862113443583850b4e16a408e882101aa03e42d64081872e05540e785230286016c1cb82970b4e046c2d485330b3616bc141823f091501ae03f84d880c700344d089fd000a18a40318521039e1274162862707ca22142d1834912f5018e288806300be073c038806b0a5501c6441886b06d221c435c84c1039a06ea035c4ab0b7e17743138349110a13dc11381ac80c7073c031804f0c4d018e10a8548808f169c291849f082e10c428685b1070a220c076811d008e02aa02bc019002a12ca028c27d13e50126000802b84fa04a2014c0290f01000601686290002) (q (ReplayFast.packedGroup 6 0x130c03e84ba80ab0154418406184fa05142e480610a1e1a643df82f700d1020613e8001135e221c096406b84fa224c000401b84fa000407e80110036031c069806a80ff123c313407d86960a8c0b08479097901ee50f812880b31e3402c403784fa00dc02c404f8116013c04340798be6269c2f6407791b221840184075925e228412a8327055e2362038c33f00e1011e1b1804680e3209c036c0f706ca03a4073802f00c60702033c067018d01ae1e5883c80cf000c19f80c5038e046407d815280cb09940ff4035804200d42f5406381a6060405c405f801e000200dc1650035017600b80130c0d002611b800880af209c0a4885b0561011e41380f7067e10cc457802f0382034c05c814d007d00be19f80f7113e233a00fc00312aa007a011c0f10326067200dc16f1191004613e800d800e0002004c22111ba087a002c05709ce02a4000827d12e200143968046800b006c48180cb1036056c05480010f9e09f40888971000a0034004805d12ba00041c6828d1082254c1d881db02a1001600d8971000a02a4000827d0046240c065881b02b625543e787d502220044017892d028616c2017c001051e0e9440a83b112a60b5c0ed88d6800b0014054800104fa00ba02ec3191259016602c86e7069a1bc202cc99306a61b9202bc0a9003e07e202ac94f10ad014e05a83a680a326ec00785a080970dac0d3896705e621ac18482570226230a024c00f0b45011e13e872e808b02941364039807214a201fc37306fe099c1968323119d00de13e878c806700e4292403184fa116a014c9510cad00860108056804706bc001401b8152006a00fc04900050006000800280330a1418b400380360de40ae801b0006063c4fb801b0006063c028400380360de400186ab054a000e00d83790c2e008c001803f003d000e00d8379003600a402c801b004600a400f80030066006406c801b00620e2409c816b0ae100c601c80310d7e011c3534031808e1a9200cc0390032014c018879907a21e52018c01900720ffc20d89eb0876263c22b86b100621f22019c01b06f2006c0118029003e000c02e83930072006406e803702da00ca01bc01900720ffc20d89eb0876263c22b803700621e5201bc01900720ffc20d89eb0876263c227845708c6213c02a80318032086a00fc029003e006c1bc85c080530d5c025801f008a018c014804b008e057a014c037075a017c00c863700ca00c416e802880cb0d441d685bd0d620612031c0450046006c03183ad00b9018e1c983cf006e0064151811f06a2117c06e82830ade06940fe85dc80970d5c06c80038046007c00d804506f2012c382800300c5012e00d801f00960de403287950f060f440bc879880cb0de40bc85c10d621792031c0470d01000e00c83790e1a00e4358840f00061c7c23887e10892089c427871710e21c7202cc37913d9012e1bc81a10ae1011632c801f0036011400d81a102bd01161d689f3075a05e42a5803906a20162019c7f30096225200fc033003e006a019c01b06f200cc00d8045124e007401b89f700a70e3c0b680528067006c1bc80450036019401989f50566018c14f86a080cb0d4c022403380be0a841a9803300c703ac1b5886911e2018c08480ed05b60ba413b809d08b206ec2148157015e058c09f880880c70dac4348919123e11f2022c01b06f2185c4f9801b0046018c03280450036019c0d0804680cf029c34040658036008c0318065008b036400d804513d1019600d802300c60d4400d80a7008e19fa031c06313e6006401b840b0f9a000c214898f08ce0194033838910e6176a033c44f08c6213c2f14065803200dc20587cd000610a4233898f089e118c42783510bba0e2443985d880c7019403185b280cb27c4031c0a713bd017623489e880ab1f0c43887c68047008c093801a80a7106409e804b827e062402540238046006c1bc8616809f0c5404e404b88261f4c082840480631c1c3cb87850d2600dc00c898f07fe1ebc15b4023809627cc00d83790062008c0278759008e014c0238054809f1d64027803100460174029c0630ae2006403280530f91019600c80530c45018e01c85c080bb00c4011804f00ab0d4402a89e900b30064029856680ab00e42de405393c604b2027c1a1003500c60118031004e012e1bc801a808f006c022c2c908d605ac03386e3022e0f2c03c403180360de4023875900360de406c8045006227a2022c04b003500c6091803101b2006c1bc8009008a02fc0ad8019006e104421d825b031204d444680dd0bb1011e00d8379008e277a025c0090591011e053801a8047008c023801b100e009a023c047003611a4403804b137e0e4c3f38037003203742e7404b937a0e4c3f380370032119406e813f0012262425340478036011c04f814b06d20024387804502b6006c234880700961c2433e87150c7a136c01c80688097006c40388ac808f006c1c987e7100e011c1f4801b07261f9c40388ad008f0e4c0d18369126a083c0b483f70372225a011c023003500fe01c823d003a10040f182c2803725c400d4035802e12ba00dc70313fa26ac00d80258a520d24292401b804a006c01a807b031600dc01f8013105615da01fc07f006a00fc0e88502807f00d4012801b020e074401b80d900fe01140ad88810f4d00d6012801b006a09f401f85e10096) (ReplayFast.packedGroup 5 0x5e00b803589ce00e4442800300460da4094819f00b2011200bc4e70006005c08880c5016200d200bc03d000a005c2008041089e028c1eb896d0b55010602084e70006011401881d30006001c007800b001224bc03a8329008f027417a8094808b000c003800f001201d419780768083001400b803d09ce000c003800f0016002402080a305a61d62020c401089e118c1ac828304e60a7402081f70b4e0b7441087928083080c47e829b04a9005e01e80050012004c00a80170082000c00784e705a6185a020c5ef050601e200bc013002e182402e860d0732182a01ec00b0ff500e631384e700060ccc05b80e9032200c2005c00b000500ce119804d041a011200fc0310251000e00184e6800b139c00f80038002000c4b8827d05e200142ad401f89ce00cc00f8035904e1f3c088802100c6042a019c4e7003e02c4481401f8012079c019834900710026004801f006a1bb201bc38705120ea41658278806b002401b801f803e0dac0208019003e00f400f83490069007e020836b00c2007a020c36b003e010416381d900621d62004c00909cd004605880f51236055a004c0110012012c014401184de017a004c26f000201040088059067e0e0402b81e100960dac12b82e905ca234c004832f04de00041a18335129605fc094401180ae09bc000804103b207540f0804b06d6002c008804704ae0404032805b009e0384031405b84de016c000406584de00040258041018604a202bc26f0002015c13d4061801622d41b588d50082076402c8063123e0384180404b84de0004025805b808201660ec816511a1012e1378001116a0dac46a891f06d606ec0188626805f0d9401740118022012a02ac0f1003d010e12283c88083066c0c888e8807b250c3c340358f5a1e22011c82706d2008a018c8271279008607a8252803b00d401e801d0042004c26440198a6e04a2008c031008207d400880190db900c602c80118082004419f800112e209f400c858a802301ec50f801100821d1a00cc36106da010c4fe81f90023006413e8001067e0d8400881db01fa0fbc44f401180fe09f4000888700aa0044032807110e20104465803105e6185411782470116019c177807301a20652018c06504ba08c417e821100622364400805a80ab09f400dc00b0001006613e8001001609f4000833f0032048c3f84019803609f40008871110e01c4008807f0102015433480190eda1934276876510961a2a00cc767069613cc328877900321a4202ac27d0002221c038801110e2006c035815b00aa01840978443084201a41a589970b9501a613e85c513ce174a02ac52f0a7209f429e852d00aa))) (q (q (ReplayFast.packedGroup 4 0x93400e88291355002601481d30012000c273801f0046005c13e80210182006402a833700860d7c09440198042005c13e803901c60062010c003004200a6008801f09ce000c4138157021e03940df88d08013004401480088023007c2738003104e0042014c01f09ce000c41380b3029e101a004c017070e000c273801f00560b4401880210006139c00b8387003e00ac1688039006e02e4014827d000e003c413800902220304019802f0516077a017c645055a0c4a015c01f000600e400b84e7005200bc05c8387004609ac40583f1063a074c07280c106be00aa017c017070e000c273801f004600a401c882700aa2044168805301ce070422e880a803f139c00b827d0006076400f4029802e139c001800f0072002c413836501ee00bc07380e9038206cc06980310172053417f806f0051005e01384e7000600e4413806d002d00a600180f706ca139c01c8827007d009e2738003104e216c0a48157021e065c48d80b101c9005e01a803d002e139c0018007001e002c0048029004e24bc03a803105a60ca40e98046807b005c2738003001e044401380210061005e0018007002e11cc00b803d0006001c01c8005001222140208045055625d427c839909f5011627a897509f9010627f80410a2614241cc85188083141c14189a70a15) (ReplayFast.packedGroup 3 0x276a00cc005134a003600285c7001a12a40028009005a000400880030026006c00c803b001e17442de85a30256276a00dc00b001200b400b854e803300240168013002a10044dd85a3000a017a008c005000600340058009005a005c0098001004a0064008801b114a26ec024401b800a171c00cc0050692171401280050692000c0058009005a005c00980010a9a263c0284003801202ec00189a0802f24244a6839504690036002800d0011004e00587fa8023112c00980150be9002e002801b00130d3c273400592e209f44fe40038072002c2738003000a001c01380170022002448180b9027e031c0ad827d0252)) (q (ReplayFast.packedGroup 1 0xe313800500120004007800d0692168400c800b001200b4008800d0692000c00b80131376006c2dc803b080200542a6401b80260a0c01689f90c5e) (ReplayFast.packedGroup 0 0x69e139c00180050001000e0018009000e27fa004c007094a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14231 : (runProg 6 (evenMask 217) (s14231,get4 s14231 0) p14231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h66 h67 h70 h77 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s14231 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z1815 u67 67) u97 97) u115 115),(R u112 (R u96 Z3306 96) 112),Z7128⟩,⟨Z617,Z2144,Z3875,Z7341⟩,⟨(R Z1146 u70 70),(R u112 Z2378 112),Z6858,(R Z7654 u116 116)⟩,⟨(R u96 Z1450 96),(R (R Z2891 u116 116) u119 119),(R (R Z6974 u6 6) u70 70),(R Z7772 u119 119)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1922 u69 69) u97 97),Z3418,(R Z7184 u119 119)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2204,(R (R Z6723 u6 6) u70 70),(R Z7393 u119 119)⟩,⟨(R u96 Z1235 96),(R u112 Z2437 112),(R (R Z6891 u6 6) u70 70),(R Z7691 u116 116)⟩,⟨(R u77 Z1509 77),Z2986,(R (R (R Z6995 u6 6) u70 70) u116 116),(R (R Z7804 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z2004,Z3559,Z7236⟩,⟨Z967,Z2239,Z6761,Z7532⟩,⟨Z1315,(R u113 Z2556 113),(R (R Z6918 u6 6) u70 70),(R Z7718 u116 116)⟩,⟨(R u96 Z1600 96),Z3052,(R (R Z7014 u6 6) u70 70),(R Z7842 u116 116)⟩⟩,⟨⟨Z518,(R u112 Z2064 112),Z3704,(R Z7274 u119 119)⟩,⟨Z1070,(R u77 Z2328 77),(R Z6833 u116 116),(R Z7591 u116 116)⟩,⟨Z1376,(R u113 Z2712 113),(R (R (R Z6953 u6 6) u70 70) u116 116),Z7746⟩,⟨Z1712,Z3155,(R (R (R Z7033 u6 6) u70 70) u119 119),Z1712⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1845,Z3319,Z7138⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z2165,Z5245,(R Z7349 u119 119)⟩,⟨Z1175,(R u112 Z2388 112),(R Z6865 u119 119),(R Z7661 u116 116)⟩,⟨Z1466,(R u113 Z2928 113),(R (R Z6982 u6 6) u70 70),(R Z7778 u119 119)⟩⟩,⟨⟨(R u66 Z178 66),Z1951,Z3488,Z7208⟩,⟨Z883,Z2224,(R (R (R Z6727 u6 6) u70 70) u119 119),(R Z7497 u119 119)⟩,⟨(R u96 Z1244 96),(R u112 Z2474 112),(R (R (R Z6897 u6 6) u70 70) u119 119),Z7697⟩,⟨Z1514,Z2996,(R (R Z7002 u6 6) u70 70),(R Z7812 u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2016,Z3632,Z7247⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2273 112),Z6770,(R Z7540 u116 116)⟩,⟨Z1338,(R u51 (R u49 Z2576 49) 51),(R (R Z6924 u6 6) u70 70),(R Z7723 u119 119)⟩,⟨(R u96 Z1604 96),(R Z3100 u116 116),(R (R Z7019 u6 6) u70 70),(R Z7851 u119 119)⟩⟩,⟨⟨(R Z536 u9 9),(R u112 Z2073 112),Z3756,(R Z7281 u116 116)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u77 Z2336 77),Z6839,(R Z7606 u116 116)⟩,⟨Z1397,(R u113 Z2725 113),(R (R Z6957 u6 6) u70 70),(R Z7754 u116 116)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3189,Z7057,(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R u66 Z87 66) u70 70),(R Z1870 u116 116),Z3325,(R Z7148 u119 119)⟩,⟨(R u77 Z703 77),Z2176,(R (R (R Z6086 u6 6) u70 70) u119 119),Z7360⟩,⟨Z1186,(R u112 Z2429 112),(R Z6872 u116 116),(R Z7669 u119 119)⟩,⟨(R u77 Z1500 77),(R u113 Z2936 113),(R (R Z6987 u6 6) u70 70),(R Z7785 u116 116)⟩⟩,⟨⟨(R u66 Z183 66),(R Z1972 u70 70),Z3495,Z7215⟩,⟨(R u66 Z921 66),Z2230,Z6737,Z7510⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2487 112),(R (R Z6905 u6 6) u70 70),Z7704⟩,⟨(R u96 Z1548 96),Z3035,(R (R Z7006 u6 6) u70 70),(R Z7823 u119 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z2025,Z3651,Z7255⟩,⟨Z1016,(R u112 Z2280 112),(R Z6800 u116 116),(R (R Z7553 u116 116) u119 119)⟩,⟨Z1354,(R u51 (R u49 Z2586 49) 51),(R (R Z6930 u6 6) u70 70),(R Z7729 u119 119)⟩,⟨(R u96 Z1608 96),Z3115,(R (R (R (R Z7023 u6 6) u70 70) u116 116) u119 119),(R u96 Z1608 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2084,Z3847,(R Z7288 u119 119)⟩,⟨Z1122,(R u77 Z2340 77),(R Z6844 u119 119),(R (R Z7619 u116 116) u119 119)⟩,⟨Z1404,Z2781,(R (R Z6962 u6 6) u70 70),(R Z7759 u119 119)⟩,⟨(R u66 Z1757 66),Z3206,(R Z7062 u116 116),(R u66 Z1757 66)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1894 u33 33) u53 53),Z3352,(R Z7161 u116 116)⟩,⟨(R u77 Z761 77),Z2187,(R (R Z6717 u6 6) u70 70),(R Z7385 u116 116)⟩,⟨(R Z1198 u119 119),(R u112 Z2433 112),(R Z6880 u119 119),(R Z7683 u119 119)⟩,⟨(R u77 Z1504 77),Z2958,(R (R Z6991 u6 6) u70 70),Z7796⟩⟩,⟨⟨(R u1 Z207 1),Z1977,Z3522,Z7227⟩,⟨(R Z931 u81 81),Z2235,Z6753,Z7524⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z6911 u6 6) u70 70) u116 116),Z7710⟩,⟨(R u96 Z1558 96),(R Z3047 u115 115),(R (R (R Z7010 u6 6) u70 70) u116 116),(R Z7835 u116 116)⟩⟩,⟨⟨(R u66 Z502 66),(R Z2029 u119 119),Z3697,Z7262⟩,⟨Z1042,Z2292,Z6821,(R Z7563 u119 119)⟩,⟨Z1359,(R u51 (R u49 Z2590 49) 51),(R (R Z6949 u6 6) u70 70),(R Z7737 u119 119)⟩,⟨(R u96 Z1648 96),Z3141,(R (R (R Z7027 u6 6) u70 70) u119 119),(R u96 Z1648 96)⟩⟩,⟨⟨Z593,(R (R Z2133 u73 73) u97 97),Z3866,(R Z7316 u119 119)⟩,⟨Z1130,(R u48 Z2351 48),Z6851,(R Z7639 u119 119)⟩,⟨(R u96 Z1440 96),Z2785,(R (R Z6969 u6 6) u70 70),Z7766⟩,⟨(R u51 Z1775 51),Z3211,(R Z7091 u119 119),(R u51 Z1775 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R Z1817 u67 67) u97 97) u115 115),(R u112 (R u96 Z3309 96) 112),(R Z7131 u116 116)⟩,⟨(R u77 Z647 77),Z2145,Z3881,Z7343⟩,⟨(R Z1147 u70 70),(R u112 Z2385 112),(R Z6859 u119 119),(R Z7656 u119 119)⟩,⟨(R u96 Z1456 96),(R u113 Z2921 113),(R (R Z6975 u6 6) u70 70),Z7774⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1923 u69 69) u97 97),Z3424,Z7186⟩,⟨(R u112 (R u96 Z819 96) 112),Z2205,(R (R Z6724 u6 6) u70 70),(R Z7394 u119 119)⟩,⟨(R u96 Z1236 96),(R u48 Z2471 48),(R (R Z6892 u6 6) u70 70),(R Z7693 u119 119)⟩,⟨Z1510,Z2989,(R (R (R Z6997 u6 6) u70 70) u119 119),(R Z7805 u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2007,Z3560,Z7240⟩,⟨(R (R Z984 u81 81) u115 115),Z2241,Z6762,(R Z7533 u116 116)⟩,⟨Z1316,(R u113 Z2557 113),(R (R Z6919 u6 6) u70 70),(R (R Z7719 u116 116) u119 119)⟩,⟨(R u96 Z1601 96),Z3054,(R (R Z7015 u6 6) u70 70),(R Z7844 u119 119)⟩⟩,⟨⟨Z521,(R u112 Z2065 112),Z3706,(R Z7278 u116 116)⟩,⟨Z1083,Z2329,Z6834,Z7595⟩,⟨Z1388,(R u113 Z2713 113),(R (R Z6954 u6 6) u70 70),Z7747⟩,⟨Z1723,Z3156,(R (R Z7034 u6 6) u70 70),Z1723⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1846,Z3321,Z7140⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z2168,Z5625,(R Z7356 u116 116)⟩,⟨Z1177,(R u112 Z2389 112),(R Z6869 u116 116),(R Z7663 u119 119)⟩,⟨Z1484,(R u113 Z2930 113),(R (R Z6983 u6 6) u70 70),Z7781⟩⟩,⟨⟨(R u66 Z179 66),Z1955,Z3489,(R Z7209 u116 116)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2225,(R (R Z6728 u6 6) u70 70),Z7499⟩,⟨(R u96 Z1245 96),(R u112 Z2477 112),(R (R Z6898 u6 6) u70 70),Z7698⟩,⟨(R u32 Z1535 32),Z2997,(R (R (R Z7003 u6 6) u70 70) u116 116),(R Z7813 u119 119)⟩⟩,⟨⟨Z385,Z2018,Z3635,Z7248⟩,⟨Z989,(R u112 Z2274 112),(R Z6775 u119 119),(R Z7542 u119 119)⟩,⟨Z1343,(R u51 (R u49 Z2577 49) 51),(R (R Z6925 u6 6) u70 70),Z7725⟩,⟨(R u96 Z1605 96),(R Z3103 u116 116),(R (R Z7020 u6 6) u70 70),(R u96 Z1605 96)⟩⟩,⟨⟨(R Z538 u9 9),(R u112 Z2074 112),Z3759,(R Z7282 u116 116)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u77 Z2337 77),Z6840,(R Z7608 u119 119)⟩,⟨Z1400,(R u113 Z2726 113),(R (R Z6958 u6 6) u70 70),(R (R Z7755 u116 116) u119 119)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3190,Z7059,(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1871,Z3326,(R Z7152 u116 116)⟩,⟨(R u77 Z704 77),Z2179,(R (R (R Z6088 u6 6) u70 70) u119 119),Z7369⟩,⟨Z1188,(R u112 Z2430 112),(R Z6874 u119 119),(R (R Z7674 u116 116) u119 119)⟩,⟨Z1501,(R u113 Z2937 113),(R (R (R Z6988 u6 6) u70 70) u119 119),Z7790⟩⟩,⟨⟨Z184,(R Z1973 u70 70),Z3496,(R Z7221 u116 116)⟩,⟨(R u66 Z923 66),Z2231,Z6739,(R Z7516 u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2507 113),(R (R Z6908 u6 6) u70 70),(R Z7706 u116 116)⟩,⟨(R u96 Z1549 96),Z3041,(R (R Z7007 u6 6) u70 70),(R Z7828 u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z2026 u119 119),Z3665,Z7258⟩,⟨Z1017,(R u112 Z2285 112),Z6801,(R Z7557 u119 119)⟩,⟨Z1356,(R u51 (R u49 Z2587 49) 51),(R (R Z6946 u6 6) u70 70),Z7732⟩,⟨(R u96 Z1643 96),(R (R Z3131 u53 53) u57 57),(R (R (R Z7024 u6 6) u70 70) u116 116),(R u96 Z1643 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3848,(R Z7289 u119 119)⟩,⟨Z1125,(R u77 Z2341 77),Z6846,(R Z7628 u119 119)⟩,⟨Z1406,Z2782,(R (R Z6964 u6 6) u70 70),(R Z7763 u119 119)⟩,⟨(R Z1759 u97 97),Z3207,Z7063,(R Z1759 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1897 u33 33) u53 53),Z3384,(R Z7168 u119 119)⟩,⟨(R u77 Z765 77),Z2188,(R (R Z6720 u6 6) u70 70),(R Z7386 u116 116)⟩,⟨(R Z1200 u119 119),(R u112 Z2434 112),(R (R Z6887 u6 6) u70 70),(R Z7684 u119 119)⟩,⟨(R u77 Z1506 77),(R (R Z2970 u50 50) u57 57),(R (R Z6992 u6 6) u70 70),(R Z7797 u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z1989,Z3524,Z7230⟩,⟨Z936,Z2236,Z6757,(R Z7525 u116 116)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 Z2553 113),(R (R (R Z6913 u6 6) u70 70) u119 119),Z7711⟩,⟨(R u96 Z1559 96),(R Z3049 u115 115),(R (R Z7011 u6 6) u70 70),(R (R Z7838 u116 116) u119 119)⟩⟩,⟨⟨(R u66 Z503 66),(R u48 Z2041 48),Z3699,(R Z7266 u116 116)⟩,⟨(R (R Z1065 u17 17) u53 53),Z2295,(R Z6823 u116 116),(R Z7574 u119 119)⟩,⟨Z1360,(R u51 (R u49 Z2591 49) 51),(R (R Z6950 u6 6) u70 70),Z7740⟩,⟨(R u96 Z1649 96),Z3152,(R (R Z7029 u6 6) u70 70),(R u96 Z1649 96)⟩⟩,⟨⟨Z600,(R (R Z2134 u73 73) u97 97),Z3868,Z7318⟩,⟨Z1134,(R u112 Z2375 112),Z6855,(R Z7646 u116 116)⟩,⟨(R u96 Z1444 96),Z2786,(R (R Z6971 u6 6) u70 70),Z7768⟩,⟨(R u51 Z1785 51),(R Z3261 u119 119),Z7110,(R u51 Z1785 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1818,(R u112 (R u96 Z3310 96) 112),(R Z7133 u119 119)⟩,⟨(R u77 Z648 77),Z2146,Z4924,(R Z7347 u116 116)⟩,⟨Z1148,(R u112 Z2386 112),Z6860,Z7658⟩,⟨(R u96 Z1457 96),(R u113 Z2924 113),(R (R (R Z6976 u6 6) u70 70) u116 116),Z7775⟩⟩,⟨⟨Z150,Z1924,Z3427,Z7205⟩,⟨(R u112 (R u96 Z822 96) 112),Z2217,(R (R (R Z6725 u6 6) u70 70) u116 116),Z7395⟩,⟨(R u96 Z1238 96),(R u112 Z2472 112),(R (R (R Z6895 u6 6) u70 70) u116 116),Z7695⟩,⟨(R u77 Z1511 77),Z2993,(R (R Z6999 u6 6) u70 70),(R Z7806 u116 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2010,Z3561,(R Z7242 u116 116)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u48 Z2247 48),Z6765,(R Z7535 u119 119)⟩,⟨Z1317,(R u113 Z2558 113),(R (R Z6921 u6 6) u70 70),(R Z7720 u116 116)⟩,⟨(R u96 Z1602 96),Z3081,(R (R (R Z7016 u6 6) u70 70) u116 116),(R Z7845 u119 119)⟩⟩,⟨⟨Z522,(R u112 Z2067 112),Z3733,(R (R Z7279 u116 116) u119 119)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u77 Z2330 77),(R Z6835 u119 119),(R Z7599 u116 116)⟩,⟨Z1394,(R u113 Z2714 113),(R (R (R Z6955 u6 6) u70 70) u119 119),(R Z7748 u116 116)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3157,(R (R Z7036 u6 6) u70 70),(R (R Z1733 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z1867 u116 116),Z3322,Z7144⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z2170,(R (R (R Z6078 u6 6) u70 70) u116 116),Z7357⟩,⟨Z1180,(R u48 Z2402 48),(R (R Z6870 u116 116) u119 119),Z7665⟩,⟨Z1497,(R u113 Z2933 113),(R (R Z6984 u6 6) u70 70),(R (R Z7783 u116 116) u119 119)⟩⟩,⟨⟨(R u66 Z180 66),Z1956,Z3491,(R Z7211 u119 119)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2227,(R (R Z6729 u6 6) u70 70),(R Z7506 u116 116)⟩,⟨Z1254,(R u112 Z2478 112),(R (R Z6901 u6 6) u70 70),(R Z7699 u116 116)⟩,⟨(R u96 Z1546 96),Z2999,(R (R Z7004 u6 6) u70 70),(R (R Z7819 u116 116) u119 119)⟩⟩,⟨⟨(R Z400 u70 70),Z2021,Z3639,(R Z7251 u116 116)⟩,⟨Z993,(R u112 Z2275 112),Z6796,Z7549⟩,⟨Z1348,(R u51 (R u49 Z2578 49) 51),(R (R (R Z6926 u6 6) u70 70) u116 116),Z7726⟩,⟨(R u96 Z1606 96),(R Z3104 u116 116),(R (R Z7021 u6 6) u70 70),(R u96 Z1606 96)⟩⟩,⟨⟨Z557,Z2079,Z3823,(R Z7283 u119 119)⟩,⟨Z1095,Z2338,(R Z6842 u116 116),(R Z7612 u116 116)⟩,⟨Z1401,Z2734,(R (R Z6959 u6 6) u70 70),(R Z7757 u116 116)⟩,⟨(R u66 Z1751 66),Z3191,Z7060,(R u66 Z1751 66)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1880,Z3327,(R Z7154 u119 119)⟩,⟨(R Z723 u70 70),Z2182,Z6569,(R Z7377 u116 116)⟩,⟨Z1191,(R u112 Z2431 112),Z6876,(R Z7676 u116 116)⟩,⟨(R u77 Z1502 77),(R u113 Z2939 113),(R (R Z6989 u6 6) u70 70),(R Z7792 u119 119)⟩⟩,⟨⟨Z187,(R Z1975 u70 70),Z3517,(R Z7223 u119 119)⟩,⟨(R u66 Z926 66),Z2232,(R Z6742 u116 116),(R Z7518 u119 119)⟩,⟨Z1293,(R u113 Z2508 113),(R (R Z6909 u6 6) u70 70),Z7707⟩,⟨(R u96 Z1556 96),Z3044,(R (R Z7008 u6 6) u70 70),(R Z7829 u119 119)⟩⟩,⟨⟨(R u66 Z496 66),(R Z2027 u119 119),Z3668,(R Z7259 u116 116)⟩,⟨Z1023,(R u112 Z2286 112),(R Z6802 u119 119),(R Z7561 u119 119)⟩,⟨Z1357,(R u51 (R u49 Z2588 49) 51),(R (R Z6947 u6 6) u70 70),Z7733⟩,⟨(R u96 Z1644 96),Z3135,(R (R (R Z7025 u6 6) u70 70) u116 116),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3849,Z7292⟩,⟨Z1126,Z2342,Z6848,Z7633⟩,⟨Z1407,Z2783,(R (R (R Z6965 u6 6) u70 70) u116 116),(R Z7764 u119 119)⟩,⟨Z1765,Z3208,(R Z7064 u119 119),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1919 u69 69) u97 97),Z3385,Z7177⟩,⟨Z775,Z2189,(R (R Z6721 u6 6) u70 70),(R Z7387 u116 116)⟩,⟨(R u96 Z1229 96),(R u112 Z2435 112),(R (R Z6889 u6 6) u70 70),Z7685⟩,⟨Z1507,(R (R Z2971 u50 50) u57 57),(R (R Z6993 u6 6) u70 70),(R Z7799 u119 119)⟩⟩,⟨⟨Z300,Z1990,Z3553,(R Z7232 u116 116)⟩,⟨(R u51 Z945 51),Z2237,(R Z6758 u116 116),(R Z7527 u119 119)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u113 Z2554 113),(R (R Z6914 u6 6) u70 70),(R Z7712 u116 116)⟩,⟨(R u96 Z1560 96),(R Z3050 u115 115),(R (R (R Z7012 u6 6) u70 70) u119 119),(R (R Z7839 u116 116) u119 119)⟩⟩,⟨⟨(R Z508 u73 73),(R u112 Z2058 112),Z3701,(R Z7268 u119 119)⟩,⟨(R (R Z1067 u17 17) u53 53),Z2312,Z6829,(R Z7582 u116 116)⟩,⟨Z1374,(R u51 Z2636 51),(R (R Z6951 u6 6) u70 70),(R Z7742 u116 116)⟩,⟨(R u96 Z1652 96),Z3153,(R (R (R Z7031 u6 6) u70 70) u119 119),(R u96 Z1652 96)⟩⟩,⟨⟨Z612,(R (R Z2135 u73 73) u97 97),Z3869,(R Z7337 u116 116)⟩,⟨Z1139,(R u112 Z2376 112),Z6856,(R Z7648 u119 119)⟩,⟨(R u96 Z1445 96),Z2807,(R (R Z6972 u6 6) u70 70),Z7769⟩,⟨(R Z1787 u33 33),(R Z3262 u119 119),(R Z7122 u116 116),(R Z1787 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1834,Z3317,Z7137⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z2156,Z5244,Z7348⟩,⟨Z1164,(R u112 Z2387 112),(R Z6863 u116 116),Z7659⟩,⟨(R u96 Z1458 96),(R u113 Z2927 113),(R (R (R Z6978 u6 6) u70 70) u119 119),(R Z7776 u116 116)⟩⟩,⟨⟨(R Z165 u2 2),Z1930,Z3451,Z7206⟩,⟨(R u112 (R u96 Z823 96) 112),Z2223,(R (R Z6726 u6 6) u70 70),Z7397⟩,⟨(R u96 Z1242 96),(R u112 Z2473 112),(R (R Z6896 u6 6) u70 70),Z7696⟩,⟨(R u77 Z1512 77),Z2994,(R (R Z7001 u6 6) u70 70),(R Z7807 u116 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2014,Z3613,(R Z7244 u119 119)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2269 112),Z6768,Z7536⟩,⟨Z1327,(R Z2574 u116 116),(R (R Z6923 u6 6) u70 70),(R Z7721 u116 116)⟩,⟨(R u96 Z1603 96),(R Z3099 u116 116),(R (R (R Z7018 u6 6) u70 70) u119 119),(R Z7849 u119 119)⟩⟩,⟨⟨Z531,(R u112 Z2070 112),Z3735,(R Z7280 u116 116)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2335,Z6836,(R Z7601 u119 119)⟩,⟨Z1395,(R u113 Z2724 113),(R (R Z6956 u6 6) u70 70),Z7752⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3158,(R Z7047 u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1868 u116 116),Z3323,(R Z7146 u116 116)⟩,⟨(R (R Z695 u6 6) u13 13),Z2172,(R (R (R Z6080 u6 6) u70 70) u116 116),(R Z7358 u119 119)⟩,⟨Z1185,(R u112 Z2428 112),(R Z6871 u116 116),(R Z7667 u116 116)⟩,⟨(R u77 Z1498 77),(R u113 Z2934 113),(R (R (R Z6986 u6 6) u70 70) u116 116),(R Z7784 u116 116)⟩⟩,⟨⟨(R u66 Z181 66),Z1958,Z3493,Z7212⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2229,Z6732,(R Z7508 u119 119)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2481 112),(R (R Z6904 u6 6) u70 70),(R Z7701 u119 119)⟩,⟨(R u96 Z1547 96),Z3029,(R (R (R Z7005 u6 6) u70 70) u119 119),(R Z7821 u116 116)⟩⟩,⟨⟨(R Z405 u70 70),(R Z2024 u119 119),Z3641,(R Z7253 u119 119)⟩,⟨Z1005,(R u112 Z2279 112),Z6798,(R Z7552 u116 116)⟩,⟨Z1351,(R u51 (R u49 Z2579 49) 51),(R (R (R Z6928 u6 6) u70 70) u119 119),(R Z7728 u119 119)⟩,⟨(R u96 Z1607 96),Z3105,(R (R (R Z7022 u6 6) u70 70) u116 116),(R u96 Z1607 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2083,Z3842,(R Z7287 u119 119)⟩,⟨Z1102,(R u77 Z2339 77),Z6843,(R Z7614 u119 119)⟩,⟨Z1403,Z2780,(R (R Z6961 u6 6) u70 70),(R Z7758 u116 116)⟩,⟨(R u66 Z1756 66),Z3193,Z7061,(R u66 Z1756 66)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1892 u33 33) u53 53),Z3328,(R (R Z7159 u116 116) u119 119)⟩,⟨Z724,Z2186,Z6571,(R (R Z7384 u116 116) u119 119)⟩,⟨(R Z1197 u119 119),(R u112 Z2432 112),(R Z6878 u119 119),Z7680⟩,⟨Z1503,Z2946,(R (R Z6990 u6 6) u70 70),(R Z7793 u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1976 u70 70),Z3521,Z7225⟩,⟨(R u66 Z928 66),Z2233,(R Z6744 u119 119),Z7520⟩,⟨(R (R Z1301 u73 73) u81 81),(R u113 Z2515 113),(R (R Z6910 u6 6) u70 70),(R Z7708 u119 119)⟩,⟨(R u96 Z1557 96),(R Z3046 u115 115),(R (R Z7009 u6 6) u70 70),(R (R Z7833 u116 116) u119 119)⟩⟩,⟨⟨(R u66 Z499 66),(R Z2028 u119 119),Z3670,(R Z7261 u119 119)⟩,⟨(R Z1041 u116 116),(R u112 Z2287 112),Z6804,(R Z7562 u119 119)⟩,⟨Z1358,(R u51 (R u49 Z2589 49) 51),(R (R Z6948 u6 6) u70 70),(R Z7735 u116 116)⟩,⟨(R u96 Z1645 96),Z3140,(R (R (R Z7026 u6 6) u70 70) u116 116),(R u96 Z1645 96)⟩⟩,⟨⟨Z567,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3854,Z7312⟩,⟨Z1128,(R u48 Z2350 48),Z6849,(R Z7637 u116 116)⟩,⟨Z1409,Z2784,(R (R (R Z6967 u6 6) u70 70) u119 119),(R Z7765 u119 119)⟩,⟨(R u51 Z1773 51),Z3210,(R Z7089 u116 116),(R u51 Z1773 51)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1920 u69 69) u97 97),Z3417,(R Z7182 u116 116)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2203,(R (R Z6722 u6 6) u70 70),(R Z7392 u119 119)⟩,⟨(R u96 Z1232 96),(R u112 Z2436 112),(R (R Z6890 u6 6) u70 70),Z7687⟩,⟨(R u77 Z1508 77),Z2978,(R (R Z6994 u6 6) u70 70),(R Z7803 u116 116)⟩⟩,⟨⟨Z326,Z1993,Z3555,(R Z7234 u119 119)⟩,⟨(R u51 Z956 51),Z2238,(R Z6760 u119 119),Z7528⟩,⟨Z1307,(R u113 Z2555 113),(R (R Z6915 u6 6) u70 70),(R Z7714 u119 119)⟩,⟨(R u96 Z1599 96),(R Z3051 u115 115),(R (R Z7013 u6 6) u70 70),(R Z7840 u116 116)⟩⟩,⟨⟨Z512,(R u112 Z2061 112),Z3703,Z7270⟩,⟨(R (R Z1068 u17 17) u53 53),(R Z2319 u13 13),Z6831,(R Z7584 u119 119)⟩,⟨Z1375,Z2648,(R (R Z6952 u6 6) u70 70),(R Z7744 u119 119)⟩,⟨(R u96 Z1658 96),Z3154,(R (R (R Z7032 u6 6) u70 70) u119 119),(R u96 Z1658 96)⟩⟩,⟨⟨Z616,Z2136,Z3871,(R Z7339 u119 119)⟩,⟨(R Z1144 u70 70),(R u112 Z2377 112),(R Z6857 u116 116),Z7653⟩,⟨(R u96 Z1446 96),(R (R Z2888 u116 116) u119 119),(R (R Z6973 u6 6) u70 70),(R Z7770 u116 116)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R u112 (R u96 Z3300 96) 112),(R Z7124 u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14231 ok14231)
