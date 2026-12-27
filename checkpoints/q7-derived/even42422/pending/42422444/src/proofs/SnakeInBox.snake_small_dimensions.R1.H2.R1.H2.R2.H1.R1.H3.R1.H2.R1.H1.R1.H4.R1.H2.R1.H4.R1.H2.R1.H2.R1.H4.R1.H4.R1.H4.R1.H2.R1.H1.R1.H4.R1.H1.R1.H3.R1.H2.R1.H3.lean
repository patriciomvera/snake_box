import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s20881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1157554855733985288) (lf 90117) (lf 90117)) (node (lf 11611185293) (lf 1062926485121548300) (lf 11611185293) (lf 11611185293)) (lf 14027432081) (lf 3408193)) (node (node (lf 1812062219) (lf 882794047985975322) (lf 1812062219) (lf 1812062219)) (node (lf 101717107859607) (lf 7231862349700968775702) (lf 101717107859607) (lf 101717107859607)) (lf 1941733) (lf 6198817656675055681552)) (node (node (lf 1252030385236410391) (lf 107762945015876) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564861) (lf 882795691481907236) (lf 1564861) (lf 1564861)) (lf 132507192058031) (lf 9372026939125384740892)) (node (node (lf 99517413531813) (lf 7453223270889304653832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486230763086635018) (lf 111058593857586) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3195139) (lf 8855337970971087274030))) (node (node (node (lf 11074117765) (lf 891801246301208588) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 675618012786769934) (lf 11745419407) (lf 11745419407)) (lf 1777865) (lf 3195211)) (node (node (lf 112711552966797) (lf 891802896977936420) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 882787998256103446) (lf 16711622839) (lf 16711622839)) (lf 62129453998121) (lf 6198817661073102192664)) (node (node (lf 12416393353) (lf 111061479899210) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 8781559996377811468324) (lf 1613893) (lf 1613893)) (lf 9445818464106941382832) (lf 7600959365160463040542)) (node (node (lf 100617059377319) (lf 7305793433487435923464) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849541) (lf 8781560013969997512772) (lf 121509793849541) (lf 121509793849541)) (lf 3178761) (lf 9371864823832450269238))) (node (node (node (lf 1122313) (lf 882794047180668942) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 8707610878401625505806) (lf 11879702673) (lf 11879702673)) (lf 8389369933) (lf 3539297)) (node (node (lf 9961593105864873598986) (lf 909818394999078950) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124061) (lf 738675009203240986) (lf 4094124061) (lf 4094124061)) (lf 16040960235) (lf 7527028270378879615000)) (node (node (lf 10478020867438799962124) (lf 141304022384758) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13893181639) (lf 1125991174495420454) (lf 13893181639) (lf 13893181639)) (lf 13872528070709319761976) (lf 7379517376979811090472)) (node (node (lf 57727112224777) (lf 1062924286769856520) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 8781695125257353756746) (lf 61028331806735) (lf 61028331806735)) (lf 3424537) (lf 9372081006510169096264))) (node (node (node (lf 92918464454789) (lf 1157516373765963798) (lf 92918464454789) (lf 92918464454789)) (node (lf 1515701) (lf 891790799464349710) (lf 1515701) (lf 1515701)) (lf 2105565) (lf 3408249)) (node (node (lf 79724190736521) (lf 111059332055090) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 891797396534116378) (lf 1564735) (lf 1564735)) (lf 139104127639757) (lf 7600977376260437671960)) (node (node (lf 720663361889681550) (lf 9224011622776840503304) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107132035271) (lf 891820483057057842) (lf 128107132035271) (lf 128107132035271)) (lf 69826975227999) (lf 9298077839840896450600)) (node (node (lf 8560118009301034107016) (lf 693631316348059660) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1071971074416656582) (lf 3227943) (lf 725156514947497992)))) (node (node (node (node (lf 1089541) (lf 1125988426656464904) (lf 1089541) (lf 1089541)) (node (lf 15906218125) (lf 7453367388276404027404) (lf 15906218125) (lf 15906218125)) (lf 1531274456747122756) (lf 3522881)) (node (node (lf 15944059559941) (lf 1157552657918656538) (lf 15944059559941) (lf 15944059559941)) (node (lf 104465954168982) (lf 9224119716864478986262) (lf 104465954168982) (lf 104465954168982)) (lf 1876133) (lf 6715371526736136437776)) (node (node (lf 87421443301511) (lf 909835987185123398) (lf 87421443301511) (lf 87421443301511)) (node (lf 2105535) (lf 1062939679261081636) (lf 2105535) (lf 2105535)) (lf 9372026984762366017710) (lf 6641584558137745408030)) (node (node (lf 125905424130181) (lf 7231871349203642138632) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893214411) (lf 127551268519986) (lf 13893214411) (lf 13893214411)) (lf 3260675) (lf 9298086850338686091310))) (node (node (node (lf 13221798021) (lf 1062938032141598732) (lf 13221798021) (lf 13221798021)) (node (lf 16040452239) (lf 675618017350172686) (lf 16040452239) (lf 16040452239)) (lf 16711884953) (lf 3342667)) (node (node (lf 918828892453732493) (lf 1062939682818326564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 891795197510860822) (lf 12416524441) (lf 12416524441)) (lf 136905372803303) (lf 6715326495137909162008)) (node (node (lf 17044376608779) (lf 1157562556744679498) (lf 17044376608779) (lf 17044376608779)) (node (lf 125907840344261) (lf 1044925281423130660) (lf 125907840344261) (lf 125907840344261)) (lf 1007667) (lf 9298239963929923944478)) (node (node (lf 127004935774343) (lf 882780301674709000) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886871693) (lf 1044942873609175108) (lf 130305886871693) (lf 130305886871693)) (lf 3244301) (lf 9372026953419035902006))) (node (node (node (lf 22541666230281) (lf 1157536164438687758) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 909805195020877838) (lf 16174686381) (lf 16174686381)) (lf 2072797) (lf 3342697)) (node (node (lf 113811198828687) (lf 1157554857747251238) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 9224119719063502241818) (lf 4094009373) (lf 4094009373)) (lf 16846282987) (lf 9297915701458217795608)) (node (node (lf 10537361549) (lf 7231754255613330292744) (lf 10537361549) (lf 10537361549)) (node (lf 13893165191) (lf 8781532975879558823974) (lf 13893165191) (lf 13893165191)) (lf 8523849851) (lf 9150404808059149271080)) (node (node (lf 92919941079177) (lf 6051171644292049518604) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 9224444004624952574026) (lf 61028197523471) (lf 61028197523471)) (lf 3293467) (lf 9372026965513663807564))) (node (node (node (lf 92919001391241) (lf 909815645481811990) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 8707908115977032499214) (lf 1499191) (lf 1499191)) (lf 1777825) (lf 3506553)) (node (node (lf 7674638256168252833928) (lf 129753177489458) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 1044919783864991770) (lf 8523341879) (lf 8523341879)) (lf 139104127393965) (lf 9298086838244058185752)) (node (node (lf 270365) (lf 7453160220494521352200) (lf 270365) (lf 270365)) (node (lf 119310502109321) (lf 1071964470836232242) (lf 119310502109321) (lf 119310502109321)) (lf 140754603065534) (lf 9150512894450206359592)) (node (node (lf 12483674284) (lf 7231862344203410636812) (lf 12483674284) (lf 12483674284)) (lf 7583965263) (lf 3457321) (lf 725164211529007112)))) (node (node (node (node (lf 2483134469) (lf 725164211797442572) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7453376395475658784780) (lf 1433647) (lf 1433647)) (lf 1777815) (lf 3293509)) (node (node (lf 42334217805837) (lf 141297579900954) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 1044917583901769750) (lf 3825655861) (lf 3825655861)) (lf 15638257831) (lf 7379517363785671557136)) (node (node (lf 12282175639) (lf 1157555959406379078) (lf 12282175639) (lf 12282175639)) (node (lf 2105533) (lf 7305793448880598712356) (lf 2105533) (lf 2105533)) (lf 9372022478413690945710) (lf 7600815249972386922526)) (node (node (lf 1026915284316102788) (lf 882780298319118344) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 42336231399437) (lf 1126029657402867762) (lf 42336231399437) (lf 42336231399437)) (lf 3326211) (lf 9372080992216517935150))) (node (node (node (lf 13355786375) (lf 1125988426924900364) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 9224065669270903930894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056395) (lf 3424597)) (node (node (lf 43432789811215) (lf 141298250989604) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 8781695096670051434518) (lf 67623924949019) (lf 67623924949019)) (lf 132506789159081) (lf 7600770210677578252312)) (node (node (lf 1270046982634954762) (lf 141302814392424) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 1026932878649892996) (lf 1125990074984349732) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16644866228) (lf 7527046293573482151976)) (node (node (lf 1035927981531660455) (lf 8707754990291166740488) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 130305886822541) (lf 8560199086184591867974) (lf 130305886822541) (lf 130305886822541)) (lf 3440913) (lf 9371846811632964010042))) (node (node (node (lf 9740205152083120300036) (lf 1157554856136638478) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 32439284441139) (lf 78073244827662) (lf 32439284441139) (lf 32439284441139)) (lf 16980353181) (lf 3244399)) (node (node (lf 927837191354318991) (lf 1125991177113255974) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 1044919782925025306) (lf 12685107373) (lf 12685107373)) (lf 1925323) (lf 7379508360984463310872)) (node (node (lf 17044242358287) (lf 6051171642093026263048) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964805) (lf 909818392113397798) (lf 48933166964805) (lf 48933166964805)) (lf 17114816699) (lf 7527172394363048755240)) (node (node (lf 101716168335497) (lf 639588120819515404) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300559) (lf 1071986461606002796) (lf 114912858300559) (lf 114912858300559)) (lf 3490077) (lf 9150666037728258162766))) (node (node (node (lf 6198790635083801870468) (lf 88520753332246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34638307680279) (lf 9224434964440348983310) (lf 34638307680279) (lf 34638307680279)) (lf 1892581) (lf 3416479)) (node (node (lf 98966516727940) (lf 141304022384690) (lf 98966516727940) (lf 98966516727940)) (node (lf 17114325179) (lf 9224443978236673507354) (lf 17114325179) (lf 17114325179)) (lf 9298226494919463764140) (lf 9372080980121890029592)) (node (node (lf 1319069) (lf 693629112761401352) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769540) (lf 1044943972181000242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1056889) (lf 9371765739143089799212)) (node (node (lf 1417261) (lf 747674507313201164) (lf 1417261) (lf 1417261)) (lf 5436416017) (lf 3457325) (lf 882794046778015752)))) (node (node (node (node (lf 1122437) (lf 88520081686540) (lf 1122437) (lf 1122437)) (node (lf 11879702671) (lf 909804098462236684) (lf 11879702671) (lf 11879702671)) (lf 8120901717) (lf 3227975)) (node (node (lf 95118293082253) (lf 90170758414372) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 1125982378402398230) (lf 8120639513) (lf 8120639513)) (lf 1071984270166769830) (lf 9372026932528314974224)) (node (node (lf 1253401) (lf 1044946175029739594) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 9224254832549881741348) (lf 1450145) (lf 1450145)) (lf 111225898279995991730552880) (lf 7527046288075924013086)) (node (node (lf 1324087980348211239) (lf 1062924286098292744) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 100344827939109294114897932) (lf 7453376426261984362564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3482023) (lf 8855337975369133785142))) (node (node (node (lf 11208417415) (lf 747686058359308302) (lf 11208417415) (lf 11208417415)) (node (lf 7583703081) (lf 738668412133474318) (lf 7583703081) (lf 7583703081)) (lf 137453719077018) (lf 3440993)) (node (node (lf 43433863536651) (lf 141298384650278) (lf 43433863536651) (lf 43433863536651)) (node (lf 16845856923) (lf 1062931983351250966) (lf 16845856923) (lf 16845856923)) (lf 8855486620552901755048) (lf 9297870665461944008728)) (node (node (lf 12550643867) (lf 1157562559026380908) (lf 12550643867) (lf 12550643867)) (node (lf 179225630408775) (lf 1044926379994791974) (lf 179225630408775) (lf 179225630408775)) (lf 69827109511223) (lf 8855220874082240544808)) (node (node (lf 1384489) (lf 8781559980984648679432) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 1062958371630317638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3277079) (lf 8855365006862502707272))) (node (node (node (lf 110510650499207) (lf 1157562552718147598) (lf 110510650499207) (lf 110510650499207)) (node (lf 11363464596172608782372) (lf 8781532962685419290638) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1056861) (lf 3441009)) (node (node (lf 26939175854089) (lf 108862456250418) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091061) (lf 1125984577425653786) (lf 16980091061) (lf 16980091061)) (lf 62129722466349) (lf 9371765728147973521432)) (node (node (lf 87421577519247) (lf 8559928836122088685576) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 9224416963235979001894) (lf 57729259970569) (lf 57729259970569)) (lf 16980599021) (lf 9150485872852442087464)) (node (node (lf 8560118009301034123428) (lf 9224047653772882788364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 131405532717255) (lf 3309861) (lf 9372063014101892137072))) (node (node (node (lf 7379454317793767399556) (lf 747686059164614682) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34638307581975) (lf 693636809342795798) (lf 34638307581975) (lf 34638307581975)) (lf 15906709733) (lf 3383707)) (node (node (lf 12080873604) (lf 1157552660737228868) (lf 12080873604) (lf 12080873604)) (node (lf 12819226783) (lf 7305658340891777351716) (lf 12819226783) (lf 12819226783)) (lf 69826438094895) (lf 7379454319987958022172)) (node (node (lf 29140078370853) (lf 6125057697579801018376) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 1126008766681628722) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2105593) (lf 9371864818334892130348)) (node (node (lf 11879686309) (lf 882782497342373900) (lf 11879686309) (lf 11879686309)) (lf 16174948559) (lf 3424565) (lf 909815644542287880))))) (node (node (node (node (node (lf 17314168836) (lf 1071945231127920648) (lf 17314168836) (lf 17314168836)) (node (lf 15906218149) (lf 76973733199884) (lf 15906218149) (lf 15906218149)) (lf 16174948553) (lf 3440961)) (node (node (lf 5033287691) (lf 891801247240732698) (lf 5033287691) (lf 5033287691)) (node (lf 105015642742935) (lf 7453223278585886048278) (lf 105015642742935) (lf 105015642742935)) (lf 15906676933) (lf 6346391609265000529936)) (node (node (lf 152834129723415) (lf 141300398473284) (lf 152834129723415) (lf 152834129723415)) (node (lf 1564857) (lf 891802890870865956) (lf 1564857) (lf 1564857)) (lf 132507191861423) (lf 9372080982320913285148)) (node (node (lf 95119098552453) (lf 738665113598590984) (lf 95119098552453) (lf 95119098552453)) (node (lf 1486230763086635018) (lf 1126010965704917042) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3219847) (lf 9150485876150976970798))) (node (node (node (lf 13221601413) (lf 909815644810723340) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 7231799294908138962958) (lf 16040452263) (lf 16040452263)) (lf 2040025) (lf 3244363)) (node (node (lf 774704907479523460) (lf 909817295487451172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 9224254824853300346902) (lf 12416622761) (lf 12416622761)) (lf 66527500509225) (lf 6346391613663047041048)) (node (node (lf 14563877001) (lf 111059332415562) (lf 14563877001) (lf 14563877001)) (node (lf 46734412161093) (lf 909817292601770020) (lf 46734412161093) (lf 46734412161093)) (lf 9445818463007429755056) (lf 900806792530427934)) (node (node (lf 96218610196615) (lf 7453367386077380771848) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886871749) (lf 909834884787814468) (lf 130305886871749) (lf 130305886871749)) (lf 3211529) (lf 9371873831031705026614))) (node (node (node (lf 13745036271621) (lf 1157532865903755278) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686383) (lf 747675611388231694) (lf 16174686383) (lf 16174686383)) (lf 6241755165) (lf 3178857)) (node (node (lf 96216999387271) (lf 1044926383820439590) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094074925) (lf 747682203894595610) (lf 4094074925) (lf 4094074925)) (lf 16846266603) (lf 7600815246673852039192)) (node (node (lf 10478164998020239958042) (lf 5239505895649074839560) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113812943986823) (lf 7453367402570055188518) (lf 113812943986823) (lf 113812943986823)) (lf 16712016089) (lf 7527091329569755938856)) (node (node (lf 89464347826477860678565896) (lf 1071931486024613896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197556295) (lf 1044946172144058442) (lf 61028197556295) (lf 61028197556295)) (lf 3490073) (lf 1080976068271833164))) (node (node (node (lf 110510650499205) (lf 88520752775190) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685058213) (lf 8560199055398266290190) (lf 12685058213) (lf 12685058213)) (lf 1810593) (lf 3424633)) (node (node (lf 114908697059465) (lf 141300800766002) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341815) (lf 909811795043631130) (lf 4228341815) (lf 4228341815)) (lf 132507057823917) (lf 927825091759816728)) (node (node (lf 855771900802187414) (lf 6051207670890045292552) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912455614601) (lf 909834881834975282) (lf 114912455614601) (lf 114912455614601)) (lf 115457138711701987074490430) (lf 9371864816135868874792)) (node (node (lf 12550791341) (lf 9224065668171392303116) (lf 12550791341) (lf 12550791341)) (lf 936862535504150670) (lf 3260711) (lf 725157614459142152)))) (node (node (node (node (lf 872488965) (lf 725157614727577612) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 8560172032700990390284) (lf 130304007577741) (lf 130304007577741)) (lf 186923151458389) (lf 3178821)) (node (node (lf 24740957921293) (lf 1062938033081122842) (lf 24740957921293) (lf 24740957921293)) (node (lf 101167352037526) (lf 882787994900512790) (lf 101167352037526) (lf 101167352037526)) (lf 15369543845) (lf 7527028265980833103888)) (node (node (lf 100615985504407) (lf 1157536168196784198) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 1071946878650040356) (lf 1548473) (lf 1548473)) (lf 8855513644349823500462) (lf 6715371534432717832222)) (node (node (lf 99517413499013) (lf 8781397851398063046664) (lf 99517413499013) (lf 99517413499013)) (node (lf 128656686547147) (lf 1126027458379579442) (lf 128656686547147) (lf 128656686547147)) (lf 3285391) (lf 9371873826633658515502))) (node (node (node (lf 9597689991) (lf 1157554856002420748) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 693632411296284686) (lf 105015105872015) (lf 105015105872015)) (lf 1810635) (lf 3391821)) (node (node (lf 918828892453707908) (lf 1157554857613033508) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 8560199059796312801302) (lf 16711622825) (lf 16711622825)) (lf 136904835915945) (lf 6862900447727854010392)) (node (node (lf 32437673631771) (lf 1062977066213671016) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907571875973) (lf 1062939679932645412) (lf 125907571875973) (lf 125907571875973)) (lf 16913465572) (lf 9372026940224896368670)) (node (node (lf 127005875364007) (lf 9224254817156718952456) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 1071964471373447236) (lf 130306155323589) (lf 130306155323589)) (lf 3326221) (lf 9372062982216054931510))) (node (node (node (lf 40133852274697) (lf 1044923633766301710) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 1044913185855258638) (lf 11879653521) (lf 11879653521)) (lf 1810589) (lf 3178861)) (node (node (lf 783713206245908614) (lf 1071947981584711718) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107757) (lf 882790193923768346) (lf 8389107757) (lf 8389107757)) (lf 16040943819) (lf 7600833261072361553944)) (node (node (lf 12684861581) (lf 7453115184498247565320) (lf 12684861581) (lf 12684861581)) (node (lf 15503777927) (lf 882796794349125670) (lf 15503777927) (lf 15503777927)) (lf 8389615675) (lf 9371765736944066543656)) (node (node (lf 128104447402149) (lf 6124958620587021942796) (lf 128104447402149) (lf 128104447402149)) (node (lf 61029271330831) (lf 1126010965705277514) (lf 61029271330831) (lf 61029271330831)) (lf 3391773) (lf 9298276018015710412876))) (node (node (node (lf 110511187435657) (lf 1044923634303172630) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772698647) (lf 1044913186795225102) (lf 31339772698647) (lf 31339772698647)) (lf 2105553) (lf 3187075)) (node (node (lf 12147990681) (lf 141303082745906) (lf 12147990681) (lf 12147990681)) (node (lf 12819325111) (lf 9224416956638909235226) (lf 12819325111) (lf 12819325111)) (lf 9298240007368016167116) (lf 9371873814539030609944)) (node (node (lf 270361) (lf 8781325793804024987656) (lf 270361) (lf 270361)) (node (lf 128106595131529) (lf 107760058925106) (lf 128106595131529) (lf 128106595131529)) (lf 2105473) (lf 9372026945722454507560)) (node (node (lf 15704899756) (lf 7453223273088327909388) (lf 15704899756) (lf 15704899756)) (lf 5436465169) (lf 3375405) (lf 738678858701897736)))) (node (node (node (node (lf 4630618117) (lf 738678858970333196) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 891789699952721932) (lf 61026049777679) (lf 61026049777679)) (lf 1630359) (lf 3342661)) (node (node (lf 81000834017446539126980612) (lf 1125988427864424474) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639543) (lf 1062931982679687190) (lf 8120639543) (lf 8120639543)) (lf 16040911047) (lf 9371765723749927010320)) (node (node (lf 12282224791) (lf 108862456643654) (lf 12282224791) (lf 12282224791)) (node (lf 1515697) (lf 7453367401470543560740) (lf 1515697) (lf 1515697)) (lf 1974385) (lf 756691604454309918)) (node (node (lf 1026919682362613892) (lf 891787497708077064) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 59928551710733) (lf 130849803452466) (lf 59928551710733) (lf 59928551710733)) (lf 3350935) (lf 9371765743541136310324))) (node (node (node (lf 10134610055) (lf 1157562552583929868) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 738668407570071566) (lf 3288719377) (lf 3288719377)) (lf 1663131) (lf 3318163)) (node (node (lf 43433863553039) (lf 1125990077601628196) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107355) (lf 1044917584841736214) (lf 12685107355) (lf 12685107355)) (lf 136904835670185) (lf 711652309645639704)) (node (node (lf 1270046982769172490) (lf 1157562558757945448) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 125357748953220) (lf 882796790993535014) (lf 125357748953220) (lf 125357748953220)) (lf 16913301684) (lf 7600833269868454576168)) (node (node (lf 1035923583082487942) (lf 8781541966586139164680) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898132676) (lf 909835984299442246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3162391) (lf 9371864826031473524794))) (node (node (node (lf 9740205152083657170948) (lf 88520216461326) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3691421747) (lf 1125977980355887118) (lf 3691421747) (lf 3691421747)) (lf 8523604047) (lf 3285391)) (node (node (lf 927837191354310790) (lf 1157562554328760358) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16980091067) (lf 1062934181702942746) (lf 16980091067) (lf 16980091067)) (lf 1941613) (lf 7600869289869380583448)) (node (node (lf 52228882915343) (lf 639585917232857096) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 9224281855247157641254) (lf 57729259987013) (lf 57729259987013)) (lf 1144052860663447738) (lf 7600959370658021179432)) (node (node (lf 128105521160359) (lf 9224011624975863758860) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 1126029657402949740) (lf 131405666967751) (lf 131405666967751)) (lf 3178789) (lf 9372026966613175435342))) (node (node (node (lf 7379382255801213173892) (lf 141297311465494) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239992635415) (lf 1071934784559497230) (lf 30239992635415) (lf 30239992635415)) (lf 1925349) (lf 3441021)) (node (node (lf 10470228100) (lf 891820489163980868) (lf 10470228100) (lf 10470228100)) (node (lf 12819292335) (lf 1125984577426210842) (lf 12819292335) (lf 12819292335)) (lf 1957999) (lf 6346391615862070296604)) (node (node (lf 1319065) (lf 8781343808202534502408) (lf 1319065) (lf 1319065)) (node (lf 7969930299079227113608) (lf 1062958370958917682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1056881) (lf 8855355984270085161004)) (node (node (lf 59926403915789) (lf 7231871351402665394188) (lf 59926403915789) (lf 59926403915789)) (lf 7583965201) (lf 3506477) (lf 1157532865501102088)))) (node (node (node (node (lf 11074084997) (lf 141296639819788) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 8707908114877520871436) (lf 16040468655) (lf 16040468655)) (lf 5973385241) (lf 3293511)) (node (node (lf 112710479126669) (lf 90168610930724) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 7453367393773962166294) (lf 12416639157) (lf 12416639157)) (lf 1908841) (lf 9372080975723843518480)) (node (node (lf 10330573028833030774806) (lf 1062960573539254346) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105521) (lf 891802894092255268) (lf 2105521) (lf 2105521)) (lf 111225898279994892218925104) (lf 7379481342685233922078)) (node (node (lf 161631296618535) (lf 1071931485487251464) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912724082885) (lf 8560181070686570725444) (lf 114912724082885) (lf 114912724082885)) (lf 3514795) (lf 9150485880549023481910))) (node (node (node (lf 13355901063) (lf 1157516373229092878) (lf 13355901063) (lf 13355901063)) (node (lf 7583703057) (lf 9224110705267177717774) (lf 7583703057) (lf 7583703057)) (lf 6241820749) (lf 3473761)) (node (node (lf 43433863667727) (lf 882796797234806822) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 9224443976037650251798) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9150634525732254580904) (lf 9371657641756916432920)) (node (node (lf 12550660251) (lf 141303217045614) (lf 12550660251) (lf 12550660251)) (node (lf 179225630408775) (lf 1062940778772709414) (lf 179225630408775) (lf 179225630408775)) (lf 2039929) (lf 9150368779262130241576)) (node (node (lf 22542605918217) (lf 909801899438981128) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1071965570885075014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293463) (lf 9150512912042392404040))) (node (node (node (lf 92919001325703) (lf 738678859641421846) (lf 92919001325703) (lf 92919001325703)) (node (lf 1387141674337476644) (lf 882783600209592334) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 106390194915959185433296928) (lf 3457393)) (node (node (lf 44531361898505) (lf 141300532297778) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684992669) (lf 8781532969282489057306) (lf 12684992669) (lf 12684992669)) (lf 68726792233005) (lf 7600896311467144855576)) (node (node (lf 105014032031887) (lf 8707502788712033533960) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455614661) (lf 1062940779444273190) (lf 114912455614661) (lf 114912455614661)) (lf 16980598973) (lf 9298059825442386935848)) (node (node (lf 8560081976655523119240) (lf 6125012663782550487052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113813078204559) (lf 3326245) (lf 9372081028500401651824))) (node (node (node (lf 1006739467) (lf 1157516374034399258) (lf 1006739467) (lf 1006739467)) (node (lf 65425170161687) (lf 693636813906198550) (lf 65425170161687) (lf 65425170161687)) (lf 1908965) (lf 5829855753602429288464)) (node (node (lf 98966516727940) (lf 1062957275004371012) (lf 98966516727940) (lf 98966516727940)) (node (lf 17114325167) (lf 7453232293481722200100) (lf 17114325167) (lf 17114325167)) (lf 1648379043718479918) (lf 7600842270470639566876)) (node (node (lf 1315075283132653572) (lf 738665109035188232) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8560262142083443753096) (lf 1044946171204288562) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2105585) (lf 9372026947921477763116)) (node (node (lf 11879686285) (lf 891789696731332620) (lf 11879686285) (lf 11879686285)) (lf 14027448465) (lf 3506487) (lf 1044923633363648520))))) (node (node (node (node (node (lf 1106053) (lf 88519813808136) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 1125976880844259340) (lf 12684992653) (lf 12684992653)) (lf 14027399313) (lf 3473729)) (node (node (lf 5033385995) (lf 909815645750247450) (lf 5033385995) (lf 5033385995)) (node (lf 855785096552431766) (lf 738672810179985430) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906676901) (lf 7379409277394614468624)) (node (node (lf 152835740336151) (lf 1126007669787672644) (lf 152835740336151) (lf 152835740336151)) (node (lf 1564849) (lf 909817289648783396) (lf 1564849) (lf 1564849)) (lf 131407143362735) (lf 6346436652957855711262)) (node (node (lf 125905692598437) (lf 9224110701968642834440) (lf 125905692598437) (lf 125905692598437)) (node (lf 181424519471114) (lf 1062977062656868402) (lf 181424519471114) (lf 181424519471114)) (lf 3227907) (lf 8855355985369596788782))) (node (node (node (lf 1351813) (lf 1044923633632083980) (lf 1351813) (lf 1351813)) (node (lf 12819226767) (lf 7453160223793056235534) (lf 12819226767) (lf 12819226767)) (lf 1777817) (lf 3260747)) (node (node (lf 918820095555379332) (lf 1044925284308811812) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 7453376400973216923670) (lf 12416622745) (lf 12416622745)) (lf 1621357445551554600) (lf 6420178589958019465240)) (node (node (lf 7969822190145161576584) (lf 141300801126474) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1459208065542299652) (lf 9224281854147646013476) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1007735) (lf 9371864810638310735902)) (node (node (lf 127005338443943) (lf 8560172030501967134728) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 9224281871739832057924) (lf 112713566560397) (lf 112713566560397)) (lf 3293449) (lf 1144014369366638646))) (node (node (node (lf 22541129293829) (lf 891801246435426318) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879686313) (lf 882783596854001678) (lf 11879686313) (lf 11879686313)) (lf 8389369885) (lf 3211625)) (node (node (lf 113809185431687) (lf 1157552658723962918) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094074909) (lf 8781397861293667696666) (lf 4094074909) (lf 4094074909)) (lf 15906726091) (lf 756688305919426584)) (node (node (lf 85837127663781805736280076) (lf 6051162634893771505672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503794375) (lf 8560172046994641551398) (lf 15503794375) (lf 15503794375)) (lf 1153058409375531192) (lf 7600878305864728363048)) (node (node (lf 97318121824421) (lf 9224443968341068857352) (lf 97318121824421) (lf 97318121824421)) (node (lf 43435743043599) (lf 1062960570653573194) (lf 43435743043599) (lf 43435743043599)) (lf 3195163) (lf 9150666036628746534988))) (node (node (node (lf 92919001325701) (lf 141297310908438) (lf 92919001325701) (lf 92919001325701)) (node (lf 1548469) (lf 8707773007988211138574) (lf 1548469) (lf 1548469)) (lf 1777873) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 127554154201138) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 8707908122574102265882) (lf 4228309039) (lf 4228309039)) (lf 132507057627309) (lf 8855364980474223640600)) (node (node (lf 855771900802187406) (lf 675614714251886600) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128106595147913) (lf 1044942872669356082) (lf 128106595147913) (lf 128106595147913)) (lf 140754603163838) (lf 927833887852838952)) (node (node (lf 15772115117) (lf 6125057699778824273932) (lf 15772115117) (lf 15772115117)) (lf 1071971074416656526) (lf 3309863) (lf 1157503178686709768)))) (node (node (node (node (lf 2483101701) (lf 725162012774154252) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 882782500697964556) (lf 130303739076749) (lf 130303739076749)) (lf 1531274456747122756) (lf 3195205)) (node (node (lf 42333143965709) (lf 1071945232335880218) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465886920854) (lf 891795194289471510) (lf 104465886920854) (lf 104465886920854)) (lf 16040927463) (lf 7379481334988652527632)) (node (node (lf 10671562903) (lf 1044943976006484038) (lf 10671562903) (lf 10671562903)) (node (lf 1548465) (lf 90167872733220) (lf 1548465) (lf 1548465)) (lf 9372026984762365821102) (lf 6862945487022662680606)) (node (node (lf 810742502202318980) (lf 747672312853348360) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1679437) (lf 1071986461069115442) (lf 1679437) (lf 1679437)) (lf 3293443) (lf 9150666020136072118318))) (node (node (node (lf 10134560903) (lf 1071945231396356108) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 7305604285601620901902) (lf 131404458746023) (lf 131404458746023)) (lf 2056413) (lf 3490125)) (node (node (lf 1171471) (lf 1071946882073083940) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 909809596020375574) (lf 16711622809) (lf 16711622809)) (lf 128108608430249) (lf 7379409281792660979736)) (node (node (lf 10404224882845128286218) (lf 1157554862176436328) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125358017413317) (lf 1071946879187402788) (lf 125358017413317) (lf 125358017413317)) (lf 138555109966004) (lf 9372080983420424912926)) (node (node (lf 127005338427527) (lf 7453376393276635529224) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912724033677) (lf 9224444001326417690692) (lf 114912724033677) (lf 114912724033677)) (lf 3211535) (lf 9372080996614564446262))) (node (node (node (lf 40134926016521) (lf 1157552657113350158) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 1062927584633176078) (lf 16174686377) (lf 16174686377)) (lf 16980353229) (lf 3244397)) (node (node (lf 927828394321764486) (lf 91270270599206) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8389107741) (lf 891797393312727066) (lf 8389107741) (lf 8389107741)) (lf 1958123) (lf 7379481339386699038744)) (node (node (lf 14832345229) (lf 630578722541502472) (lf 14832345229) (lf 14832345229)) (node (lf 1035941177416278150) (lf 9224254833649393369126) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16980599019) (lf 7379535391378320605224)) (node (node (lf 97318121824393) (lf 639588116256112652) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858300615) (lf 1062977063327989864) (lf 114912858300615) (lf 114912858300615)) (lf 3440925) (lf 9372062994310682837068))) (node (node (node (lf 110512261177481) (lf 1157552657650221078) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508503) (lf 8781713106670514438158) (lf 65424767508503) (lf 65424767508503)) (lf 1712289) (lf 3219847)) (node (node (lf 12147957893) (lf 141303216980018) (lf 12147957893) (lf 12147957893)) (node (lf 12819325103) (lf 1062934182374506522) (lf 12819325103) (lf 12819325103)) (lf 9298240007368016167084) (lf 9372026936926361485336)) (node (node (lf 270353) (lf 675614718815289352) (lf 270353) (lf 270353)) (node (lf 128107132035209) (lf 1126007667169984562) (lf 128107132035209) (lf 128107132035209)) (lf 1056895) (lf 9372062974519473537064)) (node (node (lf 15704998060) (lf 738667312621846540) (lf 15704998060) (lf 15704998060)) (lf 7583965261) (lf 3391789) (lf 747686057956655112)))) (node (node (node (node (lf 4630814725) (lf 1157515273583230988) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567662002214) (lf 8707773006888699510796) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14497136790) (lf 3162439)) (node (node (lf 86321394720901) (lf 1157562553523453978) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639541) (lf 1071939182068645910) (lf 8120639541) (lf 8120639541)) (lf 16040911015) (lf 7600959357463881646096)) (node (node (lf 12282159239) (lf 141300532691014) (lf 12282159239) (lf 12282159239)) (node (lf 1515681) (lf 8560172045895129923620) (lf 1515681) (lf 1515681)) (lf 62129856946281) (lf 9150341752166807830558)) (node (node (lf 1026919682631049348) (lf 909801896485994504) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 59928551661581) (lf 1126030756914511922) (lf 59928551661581) (lf 59928551661581)) (lf 3416479) (lf 9371864822732938641460))) (node (node (node (lf 11208351879) (lf 725164211931660302) (lf 11208351879) (lf 11208351879)) (node (lf 3288702993) (lf 7231862345302922264590) (lf 3288702993) (lf 3288702993)) (lf 2056347) (lf 3375457)) (node (node (lf 25840603750411) (lf 1157562554194542628) (lf 25840603750411) (lf 25840603750411)) (node (lf 16845873339) (lf 9224416954439885979670) (lf 16845873339) (lf 16845873339)) (lf 9150666052579048063176) (lf 8855148807692109463576)) (node (node (lf 102815008792731) (lf 141303082827884) (lf 102815008792731) (lf 102815008792731)) (node (lf 125358017388676) (lf 891803990382493734) (lf 125358017388676) (lf 125358017388676)) (lf 138555109966004) (lf 7379481348182792060968)) (node (node (lf 1035927981128999046) (lf 891787500929466376) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8117504253868195217548) (lf 8707908146763358076998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211543) (lf 9372026955618059157562))) (node (node (node (lf 84122371432583) (lf 141296774594574) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 7453367389375915655182) (lf 1482805) (lf 1482805)) (lf 6375989279) (lf 3309935)) (node (node (lf 1187857) (lf 107762944606258) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 1071941381091901466) (lf 12685058221) (lf 12685058221)) (lf 68727060930637) (lf 7379517368183718068248)) (node (node (lf 34636696838159) (lf 7231763262812585050120) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 8707908129171172032550) (lf 40136939708425) (lf 40136939708425)) (lf 14020102025499227422780) (lf 900812290088566824)) (node (node (lf 128104447402121) (lf 675616913275142156) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 1126030756914577518) (lf 114912858267791) (lf 114912858267791)) (lf 3195173) (lf 9372081009808703979598))) (node (node (node (lf 7379454317793297612932) (lf 1157562553255018518) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 65424633258023) (lf 1125977980356444174) (lf 65424633258023) (lf 65424633258023)) (lf 1925351) (lf 3506557)) (node (node (lf 12080873624) (lf 1157533969039278148) (lf 12080873624) (lf 12080873624)) (node (lf 12819292319) (lf 747687701452734500) (lf 12819292319) (lf 12819292319)) (lf 69826572574799) (lf 7526983236581629083676)) (node (node (lf 1319057) (lf 693629117324804104) (lf 1319057) (lf 1319057)) (node (lf 8560226109437932765320) (lf 1071965570347876402) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2105599) (lf 9150503889449974857772)) (node (node (lf 11068316686594672459788) (lf 8707610877302113878028) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14027448525) (lf 3359023) (lf 891801246032773128)))) (node (node (node (node (lf 13221568645) (lf 882794047046451212) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 1044912087283597324) (lf 131403519221927) (lf 131403519221927)) (lf 8120901705) (lf 3342663)) (node (node (lf 112711552868493) (lf 882795697723179044) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 8560172038198548529174) (lf 12416639145) (lf 12416639145)) (lf 66528037642313) (lf 5829873772398985314328)) (node (node (lf 10330573028833030774792) (lf 1157555959674814538) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105505) (lf 9224263839749136498724) (lf 2105505) (lf 2105505)) (lf 9445818464107210014928) (lf 7527091324072197799966)) (node (node (lf 161631833489447) (lf 74774709944328) (lf 161631833489447) (lf 161631833489447)) (node (lf 130306155323595) (lf 891820486278299716) (lf 130306155323595) (lf 130306155323595)) (lf 3547567) (lf 9371846809433940754486))) (node (node (node (lf 13356032135) (lf 88520215904270) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 747675606824828942) (lf 11879702701) (lf 11879702701)) (lf 8389369941) (lf 3490145)) (node (node (lf 9961448981879765196810) (lf 1157532867514368038) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094124085) (lf 1125982378402955286) (lf 4094124085) (lf 4094124085)) (lf 9150666052579047833768) (lf 6715371531134182948888)) (node (node (lf 102265185861787) (lf 1157562559160598638) (lf 102265185861787) (lf 102265185861787)) (node (lf 21878079559) (lf 1071947978161668134) (lf 21878079559) (lf 21878079559)) (lf 13872528070710259286072) (lf 7379508369780556333096)) (node (node (lf 57727112241189) (lf 8707908112678497615880) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1126008766682021958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326231) (lf 9372026963314640552008))) (node (node (node (lf 110511187370119) (lf 1157515274254319638) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416622757) (lf 9224254820455253835790) (lf 12416622757) (lf 12416622757)) (lf 1810649) (lf 3482023)) (node (node (lf 82209907429036952849072140) (lf 111055640870945) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091053) (lf 882790197279359002) (lf 16980091053) (lf 16980091053)) (lf 1639371844329504812) (lf 7600959361861928157208)) (node (node (lf 105014031999119) (lf 8781289765007005958152) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595147973) (lf 1071947978699030566) (lf 128106595147973) (lf 128106595147973)) (lf 9445872513899808129212) (lf 9371846801737359360040)) (node (node (lf 8560118005452542083208) (lf 693631311784656908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 131405532717199) (lf 3162407) (lf 9372081032898448162936))) (node (node (node (lf 1812045835) (lf 88521021210650) (lf 1812045835) (lf 1812045835)) (node (lf 65424633159703) (lf 9224065673668950442006) (lf 65424633159703) (lf 65424633159703)) (lf 15638241477) (lf 7526956208386795044880)) (node (node (lf 1237015) (lf 1157554859760517188) (lf 1237015) (lf 1237015)) (node (lf 499761) (lf 8707610890496253411364) (lf 499761) (lf 499761)) (lf 1648386740299874350) (lf 9371765730346996776988)) (node (node (lf 1315079681179164676) (lf 7231862342004387381256) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1663051) (lf 1062960569982206002) (lf 1663051) (lf 1663051)) (lf 3162371) (lf 9372080991117006307372)) (node (node (lf 15906250925) (lf 909804095509250060) (lf 15906250925) (lf 15906250925)) (lf 14027432137) (lf 3350935) (lf 1157552656710696968))))) (node (node (node (node (node (lf 1097860) (lf 141296371941384) (lf 1097860) (lf 1097860)) (node (lf 15906349229) (lf 7305793435686459179020) (lf 15906349229) (lf 15906349229)) (lf 16174948497) (lf 3506497)) (node (node (lf 1155085) (lf 1044923634571608090) (lf 1155085) (lf 1155085)) (node (lf 104465954168998) (lf 7453232285785140805654) (lf 104465954168998) (lf 104465954168998)) (lf 1876165) (lf 7526983229984559317008)) (node (node (lf 152835740385303) (lf 1157562556342026308) (lf 152835740385303) (lf 152835740385303)) (node (lf 1564833) (lf 1044925280483164196) (lf 1564833) (lf 1564833)) (lf 9372026984762366017742) (lf 6420223629252828135454)) (node (node (lf 99517145063557) (lf 747672308289945608) (lf 99517145063557) (lf 99517145063557)) (node (lf 181424653688842) (lf 1071984262045827122) (lf 181424653688842) (lf 181424653688842)) (lf 3252619) (lf 8855364992568851546158))) (node (node (node (lf 1613957) (lf 1157552656979132428) (lf 1613957) (lf 1613957)) (node (lf 16040583343) (lf 8707538820807587446798) (lf 16040583343) (lf 16040583343)) (lf 14564270233) (lf 3293515)) (node (node (lf 918828891648401540) (lf 1157552658589745188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 8560181045397803286550) (lf 16711622837) (lf 16711622837)) (lf 1621361843598065704) (lf 6641539518842936737816)) (node (node (lf 1269787) (lf 1126010968322555978) (lf 1269787) (lf 1269787)) (node (lf 1459212463588810756) (lf 8707908128071660404772) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 974899) (lf 9150666011339979096094)) (node (node (lf 100616656707719) (lf 8781532959386884407304) (lf 100616656707719) (lf 100616656707719)) (node (lf 121509793849485) (lf 8707908145663846449220) (lf 121509793849485) (lf 121509793849485)) (lf 3326217) (lf 9150666024534118629430))) (node (node (node (lf 40133315338245) (lf 909815644944941070) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686289) (lf 891790796242960398) (lf 11879686289) (lf 11879686289)) (lf 1810637) (lf 3309929)) (node (node (lf 113811198713999) (lf 1062940782329954342) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 747682208457998362) (lf 8389107765) (lf 8389107765)) (lf 1941739) (lf 9150341748868272947224)) (node (node (lf 10478164998020239958028) (lf 630578717978099720) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13490512007) (lf 8707745999584586399782) (lf 13490512007) (lf 13490512007)) (lf 2056315) (lf 8855256902879259574312)) (node (node (lf 101716168335525) (lf 1125974681821560840) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556239) (lf 1071967769908330570) (lf 61028197556239) (lf 61028197556239)) (lf 3277083) (lf 9298239989218691383372))) (node (node (node (lf 110512261111941) (lf 891801246972297238) (lf 110512261111941) (lf 110512261111941)) (node (lf 1482917) (lf 909805197973864462) (lf 1482917) (lf 1482917)) (lf 2105561) (lf 3473785)) (node (node (lf 7674638256168252850312) (lf 141302814277682) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 8781695098869074690074) (lf 4228309023) (lf 4228309023)) (lf 130307497500845) (lf 9150512885654113337368)) (node (node (lf 855771900802154638) (lf 7231799291609604079624) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 114912455598217) (lf 1062957271447273522) (lf 114912455598217) (lf 114912455598217)) (lf 1153061709118554302) (lf 8855364989270316662824)) (node (node (lf 15772115119) (lf 738667308058443788) (lf 15772115119) (lf 15772115119)) (lf 1071971074416623758) (lf 3326247) (lf 725162012505718792)))) (node (node (node (node (lf 4630585349) (lf 1157507577001721868) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 9224254819355742208012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1777863) (lf 3227973)) (node (node (lf 42334217707533) (lf 88521021767706) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 909809593067388950) (lf 1515577) (lf 1515577)) (lf 15638257863) (lf 7600842263873569800208)) (node (node (lf 10268893319) (lf 1157552660871446598) (lf 10268893319) (lf 10268893319)) (node (lf 1548449) (lf 1125990074983792676) (lf 1548449) (lf 1548449)) (lf 9372026984762097385646) (lf 7379454321087469649950)) (node (node (lf 1026919682631073957) (lf 9224119709167897591816) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 59928551710789) (lf 129750291808306) (lf 59928551710789) (lf 59928551710789)) (lf 3318163) (lf 9372026949020989390894))) (node (node (node (lf 11208302727) (lf 88520082243596) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 693632415859687438) (lf 131403384938639) (lf 131403384938639)) (lf 1810587) (lf 3391829)) (node (node (lf 25840603766799) (lf 90170758971428) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 8707908120375079010326) (lf 1531963) (lf 1531963)) (lf 128108474212521) (lf 7526983234382605828120)) (node (node (lf 1270031589472165898) (lf 1157555961688080488) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 112163609419908) (lf 9224443983734231646244) (lf 112163609419908) (lf 112163609419908)) (lf 16913465524) (lf 7379472340983537303592)) (node (node (lf 819750800968704134) (lf 8560181037701221892104) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793800333) (lf 1126007667170394180) (lf 121509793800333) (lf 121509793800333)) (lf 3244303) (lf 7600959380553625829434))) (node (node (node (lf 40134926082057) (lf 1062938032275816462) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 1071934784022134798) (lf 16174686353) (lf 16174686353)) (lf 14832738461) (lf 3309933)) (node (node (lf 927837190414786694) (lf 141298385207334) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685107381) (lf 909811792090644506) (lf 12685107381) (lf 12685107381)) (lf 2056427) (lf 7600842268271616311320)) (node (node (lf 8117414157133615939724) (lf 9224002615577585745928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 891803993603883046) (lf 1646665) (lf 1646665)) (lf 16980598971) (lf 7600896320263237877800)) (node (node (lf 128104984289447) (lf 7453124193896525578252) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967755) (lf 1126027458379694184) (lf 131405666967755) (lf 131405666967755)) (lf 3473693) (lf 9372081008709192351820))) (node (node (node (lf 110512261243017) (lf 1157554856673509398) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307680295) (lf 1062927585304739854) (lf 34638307680295) (lf 34638307680295)) (lf 1153042465383121056) (lf 3391869)) (node (node (lf 12147990661) (lf 17247944754) (lf 12147990661) (lf 12147990661)) (node (lf 12819325087) (lf 1071941381629263898) (lf 12819325087) (lf 12819325087)) (lf 8855504637150434525356) (lf 9372062965723380514840)) (node (node (lf 1319071) (lf 9224047651573859532808) (lf 1319071) (lf 1319071)) (node (lf 128107668906121) (lf 909835981346619442) (lf 128107668906121) (lf 128107668906121)) (lf 1056893) (lf 9372080988917983051816)) (node (node (lf 15704998062) (lf 9224110704167666089996) (lf 15704998062) (lf 15704998062)) (lf 5436448785) (lf 3440941) (lf 88519813251080)))) (node (node (node (node (lf 9463472261) (lf 747686058225090572) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 8781559983183671934988) (lf 11879702695) (lf 11879702695)) (lf 1777753) (lf 3211591)) (node (node (lf 95117487743109) (lf 747687708901818404) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639529) (lf 82471291338774) (lf 8120639529) (lf 8120639529)) (lf 15503777959) (lf 9371864802941729341456)) (node (node (lf 819742003801809030) (lf 1157562556476244038) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 2105529) (lf 882795694837497892) (lf 2105529) (lf 2105529)) (lf 111225898279995991999184944) (lf 7379472335485979164702)) (node (node (lf 1368103) (lf 1044909887320375304) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 137447141720114) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3449251) (lf 9372026952319524274228))) (node (node (node (lf 13355835527) (lf 738678859104550926) (lf 13355835527) (lf 13355835527)) (node (lf 3288670225) (lf 7453223274187839537166) (lf 3288670225) (lf 3288670225)) (lf 16845987995) (lf 3408225)) (node (node (lf 43432789794827) (lf 91270270042150) (lf 43432789794827) (lf 43432789794827)) (node (lf 16845889723) (lf 8781713111068560949270) (lf 16845889723) (lf 16845889723)) (lf 9150666052579048063144) (lf 9150296712871999160344)) (node (node (lf 10671595675) (lf 1126029660020228204) (lf 10671595675) (lf 10671595675)) (node (lf 1630279) (lf 909818389160411174) (lf 1630279) (lf 1630279)) (lf 8523817079) (lf 7600842277067709333544)) (node (node (lf 1035927981531652230) (lf 8560199052099731406856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 1044943973120802886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227927) (lf 9371864833728054919240))) (node (node (node (lf 92918464454791) (lf 1125988427059118094) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538661834789) (lf 8560172033800502018062) (lf 33538661834789) (lf 33538661834789)) (lf 761937) (lf 3375473)) (node (node (lf 9346855575561) (lf 141300398063666) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 84670314594330) (lf 12685058205) (lf 12685058205)) (lf 68727060930605) (lf 7600878297068635340824)) (node (node (lf 52228882882575) (lf 7453124191697502322696) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259986953) (lf 1044926380934758438) (lf 57729259986953) (lf 57729259986953)) (lf 14020102025498287898684) (lf 8855337967672552390696)) (node (node (lf 6789194545579406164104) (lf 7453160222693544607756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 131405666967695) (lf 3227941) (lf 1144046255204073556))) (node (node (node (lf 7379454317793767399558) (lf 738678859909857306) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 65424633258007) (lf 6125012669280108625942) (lf 65424633258007) (lf 65424633258007)) (lf 15705358564) (lf 3359103)) (node (node (lf 12080840836) (lf 909834887673495620) (lf 12080840836) (lf 12080840836)) (node (lf 17114325175) (lf 7231871364596804927524) (lf 17114325175) (lf 17114325175)) (lf 62129856700463) (lf 6715371533333206204444)) (node (node (lf 1351717) (lf 9224065665972369047560) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 108859570569266) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2105597) (lf 9298077842039919706156)) (node (node (lf 90673421238059478307602444) (lf 8781397853597086302220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14027448521) (lf 3391797) (lf 1157533965012746248)))) (node (node (node (node (lf 1155205) (lf 1157532865769537548) (lf 1155205) (lf 1155205)) (node (lf 12819226791) (lf 1125976880844816396) (lf 12819226791) (lf 12819226791)) (lf 8120901657) (lf 3162443)) (node (node (lf 112711552835717) (lf 1157532867380150308) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 8781532967083465801750) (lf 12416639129) (lf 12416639129)) (lf 66528037642281) (lf 7379400274593406222360)) (node (node (lf 10268893321) (lf 111058593857569) (lf 10268893321) (lf 10268893321)) (node (lf 9445588753034933305504) (lf 8560199067492894195748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9445818464107209818288) (lf 9371765731446508404766)) (node (node (lf 161631833538599) (lf 1125974681821003784) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082829) (lf 9224263857341322543172) (lf 114912724082829) (lf 114912724082829)) (lf 3383707) (lf 8855355989767643299894))) (node (node (node (lf 7305658333200028598407) (lf 141296774037518) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702697) (lf 7453232281387094294542) (lf 11879702697) (lf 11879702697)) (lf 6241820701) (lf 3514795)) (node (node (lf 9961593097067841052682) (lf 891803996489564198) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124077) (lf 738675004639838234) (lf 4094124077) (lf 4094124077)) (lf 9150666052578913616040) (lf 7379454317788934766616)) (node (node (lf 1286173) (lf 137449758998646) (lf 1286173) (lf 1286173)) (node (lf 21878128711) (lf 91267384360998) (lf 21878128711) (lf 21878128711)) (lf 113643749955258445145505848) (lf 7600869298665473605672)) (node (node (lf 57727112241161) (lf 1044909888260341768) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 8707908148962381332554) (lf 1695823) (lf 1695823)) (lf 3408153) (lf 9372062992111659581512))) (node (node (node (lf 110512261111943) (lf 747686058896179222) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416622757) (lf 7453376396575170412558) (lf 12416622757) (lf 12416622757)) (lf 1810641) (lf 3252619)) (node (node (lf 82209907429036952849055752) (lf 111061479538738) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 9224254827052323602458) (lf 16980091037) (lf 16980091037)) (lf 1639378441399271468) (lf 9150485864056349065240)) (node (node (lf 7010483411371519295630) (lf 639585921796259848) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 110514274869385) (lf 1125991174495977510) (lf 110514274869385) (lf 110514274869385)) (lf 69827243729007) (lf 8855355982071061905448)) (node (node (lf 8560118009301034123400) (lf 8781343810401557757964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 131405532684431) (lf 3211559) (lf 141302814277665))) (node (node (node (lf 5033271307) (lf 141297579343898) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855654) (lf 738672805616582678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638241445) (lf 5829873768000938803216)) (node (node (lf 30238650343447) (lf 1071964474259128388) (lf 30238650343447) (lf 30238650343447)) (node (lf 96718788214909369626001440) (lf 9224119724561060380708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132507192058063) (lf 9371864809538799108124)) (node (node (lf 1315079681447600132) (lf 7305649318299359805448) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181424653697099) (lf 1071967769371164722) (lf 181424653697099) (lf 181424653697099)) (lf 3187075) (lf 7600959373956556062766)) (node (node (lf 12684992677) (lf 1044912086343630860) (lf 12684992677) (lf 12684992677)) (lf 16174948557) (lf 3375425) (lf 1062938031873163272))))))
set_option maxRecDepth 524288 in
private def p20881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b4007800b001a00240d3815f060630b40c686a10546105a0c6c2a505520a7c160870d0e161c5c0c687228e2f1c5c391c9e704ee27b238bc19308e2122c4f981e3036110fe24b84768593130c278415f808203f40af8151008a0024006800b001e05b402381a7186a0b2460c4417827e03c2164c13f01fa066420b842701f21c3c391843f187a1c5c16488b4987b0c14180818113d2083c19984e7065d30d60a88c35183130ee12282d50302205640a8813063d30d609f80fd033230d420b84270e2e1c8c164843f116b051c2e685970c6210223adc8b3116a0c7a302c1730332119c18f41a7827e054409380fd008e010c02280d9015a002c0208009034e0c0c61686050d420a8c0784605827e0b9615280f8834f04fc06a80a30402081410481fb014a049c0b680ad02be0b9417083090c0a1a84356800703ae078425784b3034e06a435b86a9052609e461d86b88c0b04fc0518201040a08240fd819908ba109c214870f000e075c0f0847b0a5606a43ad42e5827e18140eb81e1092230d43568007095e12cc0d381a30d6e1aa42f6829305ca09e435c8577187711343adc55d0bf3133c23b415f824e02b40b7815f024e1d6a160c2c1051e0a94154829f0e121c2c12882e30bf2096261cc49108ed30de23c8476986b05cc0cc8467084e03e43878c3185aa091418f4c2f890a122c1d94c2d82de057a44dc4c308ed1d6e18380ad02c11b2638682a90d5519761e2833a8c0f174417f859b0c0d192e36481250eb518162f8815f063e1a8423381988be305bc0b986a08bbf13242ef45ed8e36049435245e3892e06da22cc48708ed04960b98427024906660b98124820305440218045001604040cc84591405177e249847684f30b3413c45cf8bc216e632f85ae8b17122c23b410184fa04022bfc4c908ed158e2b6856284f315bc22282ff028e180433885ca84d715cc28c82ff0cb61974302419982a2010c02280d904f20664059826b08b309cc080426b827e010c022816d01aa09ac1668009001a003c06a85cf08b20004052838d070630b430f4459814602941008b01074a2c12135c009001a04fc2e785b90202002c13586010b2a172c0a38443088a162a0ccc15104f204fc021804501aa0034004819904e616e422c82cd0afe173e051820104122c222bfc0450336002406a85dd0afe192c052838d09bd16e644d85b38402028a22cc045008605440cc827304f204fc06c816d001609ac30085950b96051c221844508b2066a2c5c4df0206192c33585b288b30354007800d001200042ee85df0afe160c325862109be30c41c28c2f014509e6021804501b205b4005800d059207d42f685f10b2a166430085cf028e11641358101820216e42c585e3033909ae135827905fd30ce2448476986302941d283a916cd30be5be820d160930b62bf864b09bd17e62fb85f90b2a165c30085cd05fe11640a3419983320404610c5e31837194c2dc4c1388d611840168007003a005c1de4c0986360c440148023041d238e610833a8c3718cc30d487f98120e1a2c2c585000520fe01580cc900f174c2ee458f800616362c7858c820b201c43f8309020a13242ba81970af611ac230831d062e0a1c477843111c60214609822902ca20fc606850708ee308c240848710ca23ac46b83b302a209f41c7871c982715ec2ba85090a1a124c60d4807820a13242ba857b0a4e304c11485090a1a11c4249848d077e0f74448891512622494403808518570e1c5f8cbf10675304e08284c90aea15ec2358c130a121434249843107c5304e08282110a4e224442a8527099215dc2ba8431124a15ec2bc80811826141c238852a98270efc6118387182618a40cf85938b26179a614c5e7067e309e2c9861c984b054409980c10b8a16b633685ac984711ac218841307c5308630d86330bc9307e0128006900f0d3c1a983571206201c00e83328f4f15ec2bc84a109461e9a60dc8db11c60efc5fa46238cbe188a2edc5930bb52f8e2bd8577183505fe0018be302fd307601680069837080c276479f8426067a082c4cf032e15ec2bb857508d6118418b83090862154c1578c0d08ee0a1c0828c1b0826304c293893b124a11ec2408487126224d41d989030a2a0e3c3cf4c1b9836149c4924c1b9836149c4484c1b810a306c1c3852712760f0c48a4c1b8c42160c30b85271276245423d8487078624c44818bd786a60cea082c47711da238c24088eb020a104c5eb88db103718841e186258b06185c19f410591de23b4471887f10ca09f4432808508ce105408283850726206c1c38385078e0e3c41f88d7006e161e0118006820b188431186250b06161c2c585b50b0a171c0828003026204640048c19827e03ca60bc66d0bbe067260ac4710af615e42358467091e0dcc25f4c138a4e304613988728ba719ac2e94c0f80520cd2606c471181715e42bb852a9813000c3118c078cbe1612602c0e10056033a601cbdd0335300600a817a97ff0e3c00a838517fb2fbc19246278c66189a5fdc085070d2fe601b800697ef0f0c5fac38717e70cfc5f8cbdf0c412fbe30f860b8cd6182a5f6c9250a4e238a5f5c27d03392fa6019800697cf05f45f2c00317c7174c335857c97c300ac0034bdf8cda185a5eec66d0bbd2f6e1e1833e97b315ec2ba82230a112f5e476887f11c6236c04283c3070d) (ReplayFast.packedGroup 6 0x1204295429f88e60a3e2bc857704ce14b212dc50f08ea1432128c3110612041415d421581060e0a0fbc49f0e61069e23584670046005c1bd41378cd6168207dc4350209036e2f38c270679035629488ea815f24f429488ec808f12042bd8577098e13aa022c2450302075a021c30902c900fe0238043008a03640068041001204dc06a80db062e069c01f86a10d7e02c416286c2807f069c07e816d015a02bc07d80b1007e03f42f982ab053a0a8c14786d30dae1b9c3718571083209440fb86db0586078c36540fb85560a74151828f02da1a9c35486b70ae2094436486b3083207dc16181e30d4502be0d380fd0bea0b8c07d80af0be61b3207dc1a70bea0b8c18b86ad084203ea0d3c317051e05b415282a9053e0ab40d382150162096c39e87410eb215c4128874d0eaa10640fb82c303c61cba12dc2ad053e0aa41528317084e0af414787690e7e1d143b28571083209440fb874f0586078c3994215855a0a7c15482a5051e1c2438587150ae209443648713083207dc16181e30e09069e0d3870f015e1cd20d3c1a7084e0af20d3c1a7015e02c439b41a78e0e02cc38840db81aa04dc07e80470086011406d816d001e010410a81a70d421afc0ab80b10d860b142b585770af2192c363825b0d890b1621082bd87ee113a10ac13701fa011c02180ad008200240d382150d5a02bc05886cd007f1b740038349034600fa10ac0410016003c06d80d90086011c09b80d5034e03f444f82bd084202c40ab815501fa05b417282150ad615dc2bc85ef0dce1ba4371825b88320b8210ac23f05ae05c407e831f05f60bcc10a825b0bde1bac36b86e70a720a4c3718419089611bc1fe84030dc21b9421d845b0c6a18dc31c859f0b2a165c33b862b0cc6158c162839885cb03f42f785c485c310f420442bd82da02b429f8421057a17bc35842bd857a1aa411f82e10ad615d42bb85790af61aec35c86b70d6a114c17482930a7213d42b186770b3e17fc32b82ff0a320b2c24d82bf0d450b8615e86a9047e0b5c0b8831f05c20bec35d82150d6e14e4359841905ca114c2b683fd08061abc35a843b09ea116c2b186790c6914fe2f985c4889f05c4172c44b08dd0af617982bc858b145429f42bd847e068411881df091a13342f540fb87ee05c41a0846f06f20dcc227862c81ab04dc06a80470086011406c816d00160af414780fb05ca1afc38786f9054a0ab40aa873d058a1d62172c28f05460aa415586d10d5a1a7c2fb86de81f70af409b80fd0086011400480fb05ca1a8405885f30d85181e23f81928bef0554162c2c50ae204022fac0b301621a9207dc2bd05520a8c07d45f3884217be1a084148b8b171417145ed903a207c18f45eb895e11da291c57b0a45171605980b10bd916761c483e285c71ac405786ce857b0b8c15e44b18a2a13ea171c0fd008206320b0c161016602c438d41618e4202bc3bf4141892206da09bc14102de03f4056813702c10afe0c081e08283050415ec00901e509ae13381e084b715b42b886ee84b316743204215896615120a0c16f01fa02b402081a70606059a096c5970cc50406303814081ab03f4021804501b205b4056800d0002049c0a8810101aa0c0c61682150d420a8c14e82ab0d4e1aa435b8571025a09461718250842b0a3c0068001054a0aa414f82ad0e161c2438a871308320af40fbc57104b617dc2ca86010cc20bfc13d853c83eb11ec19a40d5913e07dc1848305060205440218041001a002c00780db01b2011402381270202069c12c869d02e21ab435080090d66171435181f50d5e085416580d50d7211440a74215887622d435a84030962148c26985f281ab03540fa80090082010c023804502a2069c12c86a103ee0c1444f85c5014d07d60a880430082003400580db01b2011402381a704b2002435081f7060a227c2e286a305c21ab407e80ad07fa001c15f826b0d620d0c31f8197034617b40fa85eb07ce167c27985f5042909ae18282e10d5a05b405985ed05e60bec0d186a90d76077c24d84b109661ad435b84f5052609aa15fc041008a010c02381510202069c12c889f001207dc35083050b8a1a8c00082bf025917160a886ad01fa02b40c081d703c212b42578007007a068c2f680b30d620fdc1f183e70b6b132c23b458382e2113c050814e8813116c20486370ce218ba20bc59b0c7a116a15ec2bd025b04b42e285830b6a040a0fbc15100860104006800b001e036c06c8045008e049c08081a704b21a7444f82d702e21ab435080fd015a002435984170d4607dc18f824d047e1ad42f680b30d6217bc45a86af089e1aac0a748b5887613642f946ab87ee001c1a1863f039e0dd41d283e28c7f0d0c01f45ef8082010c02380450d421a7416b8171063e08fc004800d0016003c35684170d46049c15f86ab0576133c0f541f78aee15e42bd86b90d6e1ad421e82cb0832135c20681f70c6219942f7441785ae091461d81810142105c0f0862d895e0cd22f9c1f7073217cc31f862c913f01040d3800901ed19e633c86768e2f19b42da4259824e03f4056816f02c1094615e829104a20bfc38b82588e47077c01e83788e2f17dc33886008e1b0bac17685e3807a178a20bc89f113a0c7a07dc00901f50b0610280a2834f03f40c6c4250331057e23e8332820304040a8812701fa010c02280d902da)) (q (ReplayFast.packedGroup 6 0xc6c18b823b00ae04b40bc814506f603ac15e81a9007a077c14784d5125a23f440088c9037e0d643ae41a980ae0af40758145047604b40bc810106360c5c0d4826b05c106a611d812d028a015c075817902020c6c18b84bd05c207840ef81a9053e30ca221c903071e2492170c46b08ce0dec2ba828f05c2135426b892d07db127c3ae40eb8af215dc075852e82f315dc2ba846b08ce0c7418d831702f200dc01d80e703321a6c37881450aee15d42bc87dd0af61f6c235846706f61f0424e804b0ff905e62bb85750af21f742bd87db08d6119c1b9814509ae1f020abc02d082904b6016803108ce105202bc23b020215ec2bc85770aea136c3ed87dd0e060fb40b4844300ae00c4016802b0ada1dbc14b849f025a11ec0bc412d8aee15d4184831d02ce1cb42bc87dd0ad611ac2338371109a23e4487886d0f82055c1a8845b0a8204b431c41798ada015c2b185770aea15ec26d87db000a04042bc831b06220a5425b805908ea0294275820f02f2166626c877c8adb015c2b1802f06360c5c0a281d88ac70014133848901e2016c0c9405789b608ec2bc857700ae14e613380c5891214b202bc0050202015c05280470a71015e2bb85750af21f742bd87db08d6119c18e831b00ae039c3b780370186031424f83730f22096c3ea829509ee24ba29cc5770aea15ec3ed846b063a0c6c18880e9041e1a6c3be808f09b220aa26dc00506360c5c188830901e603e413384db021e181226dc00502020c6c1888055014a011c1078179038715ec2ba81c289af127403788f907330d5448742e18af615e4233846b06e60a542ba87bf0dde1db4027806e851f15ec2bc82950aea1f64376876b0f7a128c137c04f0ff909464778c11119d070e26a84db0ef504062bc85770386040211cc57b0af211ac233831b062e075c1b984910969015e235831d06360c5c02b839903ad04d619282e102f9039609a828f008e15d42bb87cf0af61f2418d8311041e1de426b800702f204d414780470af615d43e485770f9e0c4418d820f0ef2135c0728697000e20ac45583171002035c428803503ae23240dd876282f323ac18b8309005e00b4464828510de09cc03640e5863604d4235831d01d22f840724153844206ca09ac28f008e15d42bb87cf0af61f2418d8311026a007c107877909ae00644004135803e010418b831b051e15d40a9876303ae001402385770f9e15ec3e4846b08c20c74188820f01d21de434b84d71056022c06b86ff10a2053c11081e9026a032a0a9c041051e011c2ba85770f9e15ec3e4846b063a0c6c1888153041e03a43bc869709ae22ac415817901161e5407786fe82a715e40dc8041020215ec011815282030a3c02385390aea0c4418d820f003e001c2bc87cd0af61f242b18763093e1f7c4538239052e021c2bb87cf0ad611ac18e8251024e052437f80a5059a0404137802f073109be4738317061223140dd826f0ffa01b4016828484a315e42ba87cd0af61f242b18763093e239c444856d118a0414128893305621eca2b6c5790aea1f342bd87c90ac61d8c24f8889063a0c2401c803510da058c42681510e49158e147853906360c5c0f081d9005e011c188820f0a7f005c0034539851e011c2ba85790f9a15dc3e7857b0f920c6c18b877909ae24b424e849f0f6e1d8c1f4c05f07d2078229ac8cf0a4e22e228dc8e70a4e24c228cc4890325145e2668bd880bf11ac233831b062e017c391450f8912099c01281948a1b09d407d8940851f122414744bf864a0b840bd44bd8af215dc240852c88a7166432d4399806a039a14ac4bf08e212f2037c7f70fe60d4c3fe406d8aea15ec3d485790f5601b43ce849d057a15dc3d6806f052a30243b8814509ae24b214ac487066501be2ba87a5028a118423582bd0aea15dc3d6857b0f5201b43ce83990f420ef404385790f56127418d8317125a135c3b8809d013e028434986fd00de0a5c14c82950e961b643c9818103c2113e02d80068733135419188fc80db15e42bb846b08ce01b4020823b03860dea11dc5790aee121c2954153982a11ec25b414588f6302a037c5770aea1eb416684450af61ea41f9823b02da15e43d5856b063a10642a086610cc616542cb85cb0b6218e40a280dd08b6049c0a980ad00861c7a036c2bd0aea15e43d5857b0f5215dc3d6846b08ce0c6c18b806d0936127c3a5839910020dec0f084d7091601bc3b843e980ce001a1ccc5750af61ea42bc87ab00da127c3a5806700be001a037c1810a6901b61f4806d0aea15ec3d485770f5a135c3b885790f56119c18b829705320a54037874b0db21e4c022819901da0ca601c800680db15e42bb806d0ffa070e23d852a80db15d42bc87ab0f4a10642bb87ad0ad6150433385990bd2198c2cb85b10af61ea41f484d50f42135c3b882bd08d6118418d831100da0e641de820f065205dc0e1853503021d2a1ccc087013a1a4c0b6839887d30af42ba85790f5615ec3d4856b100224b41b2836b00da0fa432c85970cc601bc3d284190a81109e305861480df0a5c14c874b00de1b621f4c2bd0aea15ec3d4856b08d6118428d851707da0fa41f984f30f421e8c34983bd01c20f9a036c23904761d2c0368692881300ec003439987e6037a174c23b07e6146a172c6610ce219ba171c80703390b862ec82c58c66184215ec5790aee) (q (ReplayFast.packedGroup 6 0x51e019815901a50516614819e828708ec481412d824204ae4a0852711e10486292811d8a5223ba08dc525126104561a98324822313e427b8042821b058434a407982a203040018c070b5d01de03c800500ed03fe27d83830c4e1952077c12101ed03b61ba846506ed03ae16f855c81cb0fd42ce40df87fa111c23740dd89060cd206dc42107ee11ba058c0330195028601286068137036c0ce406d844207ba035c48517c501a61d280a480bf134423b405980b2079423b405986360c4402bc4890902083a022c4930a0d010e0218019008a011e0188006808b010c00c80070086119c0ab40438aea15ec023870100b203ac02180070aea15ec02286ec808715ec2ba804308c2011c38087d700be01642bc87d901d61bb414c841f00ae15ac2358467057a0ef41908487081a0ccc31783790b2a126c330854080b315e42bb80ef0a5d011e2ba857b0fae011c2bb85750af61f6c16684450af21f642b584610832016409384390a8e1554034867280b315d42bc857b0fb210642bb87db008e0b342228169008611ac23081430b9a165c318840d06420ed402b4047886615dc2ba857b0fb60b342228169008615ac2358461008e050c2e880570b3619d402c855680d3165c318840a808f15d42bd8309008e03f418e81630e5604ac3da831108620aea02cc4d304760ef2023c5770aea15ec3ed82cd088a15ac03485950cde0a7c02380690b2a010c2bd857500b2203c609806a80b301b42ba857b00860c4418d8059041e1dec2358047063a022c0f9869910ba304c074406d8aea15ec03485950cde15dc3ed82cd088a15ac2ab404780b2010c2bd857506360c440808047041e1dec09680911055016603485950cde15dc2ba857b0fb60b34222856b053e01a42ca862f0aee15d42bd87db088a010c2bc87d908d6118402c83bd06421f5c20c840c80b3026c036801b02020164036801b0086307440740598af615d4046869900b2001a04dc06d003601a42ca866f0c5e15dc2ba857b0fb60b3422280430af21f642b5846b08c21ef420e87d70aae134c04c83bd02020c8c206409989160cca036c57b0aea01a42ca806b8fae15d42bd846b06360c7402180e90d3219bc31785cb0aee1f6c166844502d215e43ec856b08c210642ab84d3028e10340468321077a0392034c5750af605a42bc87d90b7e01a4376841f0532046a034c5750af602643cb86610af21f6418d831706220c24035860500321f5c133841900d20a5c227876a80d30c5c02b8043101e0c6c18483110c0a15d42bc857b0fb215ac2a080690d32022c3bd820f09ce302a035c5750af602643cb86610c0215dc3ed82cd02d2010c2bc87d90ad611ac18e831b021a0444395806d05260b9c17f811f01d21f5c34c8419046e08d42a0876b0ef6126c137406980d201ac0bc40998aee15e412a852e80df007c100819080bf15dc2ba857b0fb610f43eb405588d60c7418d80c701cd010e0218108808b15ec2ba831d061200ec01b816701621caa021c5750af215ec3ec80550dda0a6420f80870aee1f6c18b831100860bf416682c705961c043cb877b0292160c04c81010d320fbc06f8041009601243de876b00be01140c080ed095e00f411c40438aea15e42bd87d900aa1bb414c841f010e15dc3ed856b063a01bc22b844508821c0408081490142026c3bd8699046a03fc021872b01ba150424d80df009601243de805f0ed5037e0b5811d01be170433285b081bb05ac33186690b2e166c2d886030b86037417f8155023503fe01b802b006a051413c406f8aea15e42bd87d900aa1bb414c841f0ad601bc08a8037005600d413c849b0a8215d42bc857b0fb201543768299083e05ac04385770fb60c7418b83090cc219a42ca859b0b96170c0a3811b0e0205240b1872b01fe0a14036427988d6119c18d831703be0de41474233890e0eca08ac06f0aea15ec184831d02ce1cac02a86ed08ce1054058c57b0aea11ac18e831b069200c41a387d301ce1ef434c804b01621f92037c5750af215ec3ec80550dda0a6420f816b010e15dc3ed856b08d6119c18e831b062e03f401c802d006600ec08d80e70b7e170434c85950b2e172c31586030c72051c380814900861cac13c845b08aa1f4c1f183e7071204541be810100da0e5c173832105fe0dcc11987bd051e1e3c03781d70a0a11fc25a42798aea15ec235831b063a039c34c846707d60fc41f787d30f7a04041f183a506e5015602a810f0213007c003405586360c5c18883090c0a005c043857b0aea15dc3ed85790fb2001c02d805d02120154015876b052a05e43958699052e1f7c436884d046e05540a8827911120524380429f89a6155a0d4c035000d051e166814680df06a403788f506ae23e20bcc57b0aea0a7c24e8178853f15ec2ba83ed0f7909be18d8317057d07d624084ec8213119c18e8317061204240cc802b02cd03b601381f480af015c11d81c301d909ae2bd85770aea1cb426a872a8387006400341a980de0d641cc40ed828a03b2096c57b0aee15d40e185990fb503b602b8101008e04b40d480ed000d06a62bc85770a5d05e6251876a825b15e42bb831b062e04b429c81e0825b11ac233837b0af215dc2ba828f025a13543ee87c10de21dbc24e826e825b11ac233837b0af215d449688fd10020d641f687be80af04042ba846b08ce) (ReplayFast.packedGroup 6 0x7bc1c5806b0c0e11cc15e831b062207b41c58143041d19363d784f50f610e961d2838a8c97104c02c4649878a2fc410a4645857a24d429388ea8c8711ac11d822107c918de00d86368c8324a41c789068c7f30342fc463d8a92010a06ac2bd01a918ee11d81d88c7306f40cd46378392064225fc015097d05e610483b482d70c5c1848287068600ec0bc816a8c6b201c0cd46338b261922318c2b906f118be000817a8c5b00c429f462b898e11da30bc1b918011846606857b0aea0f642834609851206d2303c31b061200dc01e82308c0b06f40ce46038426066a0e1c0310385180626385fc8bff131c10481ea8bfb120423b4095827a025406545f7858a0c92049c07b0125145e03d85168beb00f40eb45f3851e06722f7c00b0b1d17ae0e482388bd313141d4838a847300bc0d94157847204440ab45e7884e0cea2e8c31b062e07840ec85cd805e14fa2e5c4c507150b5e0a782d701ed172601483308b8f090c1cb45c5807a06da2e1c841108611ba11ac2350675170612080e88a3b084428e45bf87860e0a2dec86d10d60c7a2ddc38f070916ce2468476825f0b7c227812e8b63058c06945af85aa08f418f45ab89260d322d4c393071e27ca2d1c4910b45169e522835512a516961fc834c8b47072c0d9453d86b214f22d0c6230709167e00789788b3b123c1a6456986d615a22cdc5850aae188c27e4599842201e22c5c40f0b15165e1e9856e8b1b1634197428d871a0cba145c28d06060a2a2cac48706691646197840f06b6162a27ec34f09f9163621084148b1710b423745898ba6147a2abc5570649160e18283130511116626484588b031454252457d84fa067a2b8c01d06be0cca2b7c35b069915b6247835d069915ae1fd83e08a3f06ec28f4569803a057a2b3c00d0b1d159623e847680eb047c00c80748ac72fbc1c1455d802a00344c445578c16000a2aac3570679151e14e82888a8b097c0e3851889f7122c27d4541885203da131c26303290ebe1d783348a7b0e3c00783248127035c049453984aa14c229ac963001e2a02297c3f90a5d13f627e834c8a5f093429145218382147e006817a8a3b09a40db451781ae002c2c28437012514362648493186514162458c0e89fb0efc1c144fb8052065227cc3ef09ef2f7c19e44db806201ca229c3c5067d102e229840a81df006407744d7854630c226ac5710a7912f62b7855487e317f41f844a18bfa16f224ec5fd0b55120e2fe85a688b718cc2e444578c6616ea22ac6330b49113e32985c68883197c32644378cbe16a220fc66d0c89107633685a2881b19ac321440b8c76116a001c57d00050fc62c8800287df160400143ed8af630342ba850681d715dc0754069804601a204cc02901310ba62b982e887d700842d940e982ea03a2073c17501cd053e0b8814e82cf05bc0b3416382de058a1ccc57b0a410e5e2bd851e86ef15ec28e43498aea15a2195c5790a890c762ba856685ff15d42b242e78aee157212cc2db0b0508ee24a851683130bfc22d82590c11059607080ca8287027c0034079810201e202cc5790aee0164095c4730a5504865ef85d480b30164606834680b3016446d852712290476013800681f7088401a80d280cb04ec069405980b210c402c84d1024203ec08e846b06360c5c1888309127a234c2198895057607bc0f6822107ce21641c583c901020e5c483806b0eb6005411b4059824203ec08e8c0d0aee15d418e846b08ce0c241f0853507d60d2411d812b099e11dc2a9843502ca050c20a806505ce00e4606847708d6119c00380590342055c195837080b300e460681b3181a11dc18d8317000e07ac0c481e1002e0162032c039181a0c6c18b81b5022e019400341439262249442a8083070e1884336861717ae050a1a4cc0d06220c241bb83490576133c1cc847687d704740f24399981a0c6c18b8221006a033c0f581b3030a001c03081e0872f303418d831107460e942c5820e80cb06240324379898e08240f6423b84760f0c4244377981a0c5c184825105c20a221bac1e100c2032a1a4cc0d063a11ac18d8221006a033c0f481b3000e025c03080e885c308840a342df8b12000a128c221006a06da07dc12101f604aa0b4c2b903dd047660685170a6a13342358575181a15ec283850904520f8c1708169099a11ac2ba8c0d0af6141c284822907c60b8460685750af6133428482110a0e0efc0a28251023a0b7a1a3c47b08ed094660685750af6133428482110a0e0efc12881448647195430d833e82af15ec0ab83230946127c3dc43238af615e43e884a10f750bf60df819c80d711ac230806b04020ef2173c52711cd0b8621b810480cb01940f042398af208e20abc57b0af2055a16fc50d11e10b3600e8c1c84770b7c1668910847308e411d873b093a1cd216fc3c70792242a166c3c5123907960f2893a858f025c10742bf91c6067a14fcbdd0c190a6626a810082d305a448b42398af615e411c4293833e0a3e001858d0bc909e6008817a84df157c32f865109f9094613a812111e105e60bc886104a209dc45c423b893e12843c142398f1a1ce42518780846f0cfc11ac0030c2e19b42c041e58a4e23b20b5c57b0af205ac3d38799093e1e6a0bcc25104ea09f4432416b8af615e43a38749093a1d020b4c52911b5055e3b38769093a1d4a0aac55f09f9)))) (q (q (ReplayFast.packedGroup 6 0x17461ac83248b970804010806f054606521f4c03d07d1170e06b80508b17006c0e4858a8b5f00d424a822f036d16465b8835516c9162e0c882d5032516260e58491032200140da43bb87ea0f921dbc3bb08be0eda2bdc4830c2515e61aa8324894f00bc0e881ae87db0fb425344d5844200d4266849509aa01b22bbc491068d15d60f782d103d5152611181ea8a6f075411c452f899a125428840df8842037a28dc3c7070d081e10382b503d9141e104801f014d13d626884d7892e00f40f784d5836612f60f582eb053a1282257c1ef094207aa251c4d103d9128612282d10235127e0d981af08ea11be17581ee888700d4221446b82ea05cc017801b039201c2230c17502de110e11080ca86d70dac41e808311be0204237436b82ea05c41b5846b08850dae0ba817108c20dac235c3eb103201f403f887d0866237a230c221116e078c108838d08c2237c235881900fa11be219887c88d707c40ba81710402029444c801708d511860b7817108c1110e0f8817502de03441df844286d707c444c817502de0dac1df80fb01a2033445b8211005611ae3f784678376066c2c485dc86d707c444c817502e6110c108822103c622dc1b585d517be2f740cd8639037206ec47287ef00ee0d3c1b2833b11b10dae0f8817502de05c41b588d9006e03341ed88df08c3021409e887c86d722dc0ba81730c5e06e40de81bb11ca1fbc03b834f06d60cec46a86150c160b2a221c89902ea05bc0658037005600d446c87ef116e10f631285d50a3d090e1fc850304860e6220cc353094a0cec1f6c61b0c8d0fa624b834c86ef13b41ff83988687041c19f84a10c390c7e28485110a5e06ca18dc2ef0276058a163c247058d0c5e13985f2862303a412081ea8613108c19542e5899212341a342dd85ee0bfa15ec3a30b950a6616e84e905cd0a5e23f818e8477088c2ff423383d60bb40f641f7898630da021c0430b5d0796021859082d7010c2c540df8086037a06dc04301b5055e02184d6825b010c237411b80860c7a088c39906ee090c082c1fd03d5040602181eb036606dc0fe829d063d026e1c683bf0715010e09680430c7d01ae26782b903d9016613e809a80ab133c0b440438ca211cc2bd8575181a010c284806b02020164114811b02ae041402a88590012001401180830222166c4834157823611cc2ba85770aa618f408d84730af615d460680430a1208a442c823b11a6055c18d831706220c243ad82110a0e0efc03586390bca189c24381110429015603582bd08d61184119805482af0404035847308d611840ab411b820201ac239846b08c2046c0abcc2f0042080402a81ec823711cc2bd8575181a010c02c85070af205ac00283430bea0a540ab811a82d704240804157808608ec02c857508e630342bd850702d6001a02ac10100b211cc2bd8575181a010c284850703c6029c023805482230af43208938820311cc2ba81010aee154c082c2b90aea15dc23981050aa60abc2bd8c0d008614241088507077e08ec114887b10760fb46118860820304042438110820301ac15e846b08c20ee4080831106361224107857702ae18f423d892d114e209c0f985490eed055e15e831106361224107806b08d611841dc80430af615e418b8309093607940ab89390eb620cc0f9823b0ee61dd40ec81f683cb126c18d83170c76127a0abc06b057a11ac23083b90a920402088c31b062e0c441848111072617b41c78110808712240214111857a23f41c8882a8087010c08884af062e0c6c1f44111808604440c2847b02ad044602c806b008611cc606848903ca17d4088834c83cb0c6c18b847b03b1069e31385d882af010c15e83110636174410741118c8607aa021c64503ca11ec02185150a35010e23d865108d601ac23082bd090e0ecc08886450912010c1c784430a4e235a021c0430af615e43e2875f06fe187c30585371262240c45884a30595044624381e500d60af42bd857708d611841d981570202044427a87c682af11ec235846103ca19441e383bf00b21914233831b062e0c44184838f0726170c47c85ed006e055c0d3800682230794322846b00d6118415e83b30532010c244847b0ca20f1c08883bf00b230342bd85790ebe1f143c28607069a0d3c32982970a6e22c214bc46b00d6118415e83b30af615e43e2804308ce06f414b82cb0b86088445e42cb802a0c9214bc2970c1e110426e85490a6e0b2c3e1843d083212f417284d48ca711ac0358461057a0ecc2bd85790f8a010c29b893082af30341a6860702ad0a6627a82988ca301ac5f6464b807a06d224fc57b0af215dc3e38761093e1f2a2fac31b062e00c42fa455f97be0cea135c01f029203e206ac44109b902be0dd809a80d702bc035864b086215ec2bc830900b20f6c0b3855f0866035443a8941112a054413586510a6e1c9a328c2bd1272145431ec47b126509ae21880af00b201ac1ed855f0c96035443a8433112a054415e89390612059c13583890201035606a8525086202bc02c806b07b6157c3258873086622440a8830902ce15ec2bb847b0c7a24c428a87288c7b02bc23d85251262145431e455f857a214442c88550abe010c28a847b10991846017800687db020461240af88e610c402c8611015d01ae2188311061210cc15d806a828702042ab406b890e11cc1f6805903da) (ReplayFast.packedGroup 6 0x4fc09846b385aa0b3c25146b18882175a0a6c121067502ae0a680aa8583007c0a582c08d5b0e3c304c3550aad073e1828313039e18221d3c2eb02350e7e1cf83a68d570d5419e46a9836e151c0d940f182e605c407840e78482039a353c2230ae91a9611d850707f60f9a1bfc38f06fd1a8e1a9833c8d43007c07b43cf879e0e7c1c5469f8c2a0cf2317c1f10c5d198e04284f8874f0e9c0964573871a0d3c2ab4101898e0402174c57305d1178e17582888b13020c2e24095800a02520f3c1e70b1101be176806e89af135c2f141e5804e0792049c00b0125127e10f849e8623091c18844f589ea178a0a9c03502a517d624381dd804e0cca0edc1dd0626076a2d7c2030be9135626a85ae840f133c103452f844614ba106c4850419044e17a81128c83123c33142f185e2190214cc44d0531172626881ee88a3122c2e440eb88a203aa34ec35309ed102e1a982ca828b0f241098144841b0084106819087e70fdc1c54349860e12341a442e987e6102c17445fd898217f234dc48d0ac9198626086608d33223c293887c8d2f08f41074695899a142a0a7c44b029d044e08981628d2713441c54247848e03a2348c08107e119d6266822903dd19ce00e832e8cdf0d640e08521094a107c2ea44ff89fe0fe41cc4579801e15e2326c3c710fd0e1e3148386844b006c5f04219844a086408d43af80460eba2fac4c7090a17d231ac0191839188600b8be08a9700dc066427983e609e2233c31502de0c1c0b9803b050e045a1b8c03301990c8e23684630aca11dc23c83bc82d3080c0f5415582ea05bc41f407188d205d4236817300e201dc00e837080d301a40b4817502de119c040807d1016137c218883102aa20b411483dd01a10556410882f08d20554019841482ab05d40b780cb019a08441df832302a9137e0ba816f006e0f6c06641a7806211a40ba846d02e60dc4339807680d301a40b4843108ce02040d3446782d210f6219843111261494447431d88f612e215cc433110501a60b4866f02ea05c41f5806902de19d415c8211044208a40f881e308621a2c1c68389013e03345f080370c6a0c7445f87f508ce228218ec46908da0dcc0f886210d2e0d54183831d000210f445488ad11660c94307844109ba137c2a5864c8d1705d40b880870ce2029231ac7f1113a119c45d4625900e05ea310c8090a4a201221ec1bb097d0dae44183550fd10ae60ba816f02e2028c0548005071203320b4c1690572211c0408624857302140418835086a069e42b8529107905a60ba816f02e2069c15c84cd0452032c0f58005014a10f403f8085102205a41b58830887b07ac0ba816f019600dc0158035000a07bc21e8169124e0dae294836a8573069c0ba816f02e211b431083e101a2033400280a50c6a05bc0b8807f010a204415c813c8c43069c0ba816f006e032c230869100fe02143108811086a19da310c31502ea05bc0b8831902e60fac05480a50a0e07c40f18017004604f43f481d7110221e443b888b03760e3c34586c1009612fa0d3c17502de069c06683bf019608441c6846d08c208a41f086910d26104c0ba808502de118406683bf071a0dfc3108bdd0d2a21e421a869791a214a445b469582ea05bc0658211033e066c0ba817107d6001c00b869704e61a5234bc7e70376216a34ac7ef03762262349c07f102e104c406837f0c4220645ee8273033d1a460848635904601f4312c885086a19e20d3c38d02ea05c42318001000a00d40158037034e10e434884cf03da07bc0f882110452189444288c10ff201f441183eb114606ec31a817a8c4b0214441888d07861892348c17502de05c421e807f010a204444180a303c603441df86258c4a18841bf443d82ea05bc0b8888500fa208c05183eb03e2078c06883bf08790ae615c817502e2078c0518676834f05c40b7813d034e0ae433b807f0cf3249c29488de8cef20c42948818887b242433c8676834f00d401b817102de04f4002802b02ea028c0f8838d07d60dac15c81e301a20efc21e8909114222fc3fa851f034e0dfa21ec43d0a52234221ec529116610f440446798c4a175233bc8c10ff2147c451467582ea05bc0b880cb01a200141c480a48ce70c5418c81e1005e0762338c01f0cd119be0ba83a90a0d19b609b80028cd7235429389008cd32064293882e809305d40b987410daa0124348466786b20d4c3fa466585460a6c0da405986aa0162331c36500620d32330c4790b6517161e2823688bf117c1f2422b892e00f411580cb05ea1712323c2c50c8d197e1ed838a8cb7132c1ee838a8cb304dc02846578cae0f1c1e48b6e8caf2dfc1e28b748ca711241734187800a061c0d9431f892a0c7a328c2e70a65168e0fc85a28b13085c0f185888c7707b40f781ff03f2087c08d45a383fe12440e5847f03c6168c0d8800505d6064c14d811a8b13072c23f81eb03da162414b821f053618ea322c2010c89090e1fc824303d607e410185228c8b07ac0f6823300dd190e1008203077919062a882fe8c7f134417d82f103dd18f626882f308dd17ce268838b01be0d322e5c51509b90656101848509e101be010820100de172c2f981948c770b3c08d462f842207aa2fac00503da07ac0c881950bda0b3c2fa45f3859e17ca30fc4cd03d5181e249850a8beb0bb42f9c23f023517b60ca82a30321)) (q (ReplayFast.packedGroup 6 0xe43f384330fd207140998803055e0f242cc81ee834701a400781a3024e155c1aa82b88347068c43c8883106a0dac0e28579111a18341e4855e8347003c236800700d20c641d98039038a0e5c0d185c9055e1824422813310cd068e007846d064211a41b98069034606b42ab831d02c1071611181c48767003c30488be838b134423683190b920bc40e24179864211b42318179076520260e081bf112d1a36012868c900f004c2ab410d82ea05bc086468d84ce03c2333c0690aad058633387fb06aa2432086c161021a1a3405d8684821b05d40b7810c845f05d40b7846d006a032c066822f07c10916155824503bd02860e580a09003092c07441858302061429947fd805a045a3fcc47108ea13aa3fbc3ff07691fce18282888fcb10041da45cf8b9e02f21cfc20103d106d624b81b48157028c096839f01550e9e14d83a6844f1154029811901ed086e113821a8b8f0fe428185c6832b131c0ca47df888e0e2421c452389a207aa16dc4470871061e10b8186827b0b6c09e41c58a22096c2468522830f07140c3416382c6032a3eec20f098e07ba3edc035035d101e2038398830f07e43ed847508e6061a3edc1f9042e07aa3ecc005090e037e06f83328a831504298438580fe0e441c2433585360a8429640df81be0cd22d2c3610b4a12d23ebc07b0f691c9e24783468c5f06ec28f862f033514661338518815f0d5405742e981061c9a0e7c491039d05b60b682e889e3120427841b5805e06d23b5c79b0ed51aee240889a84c7009413146a7892a1aea26ac4cd0d4d0f3e26583ce88c3135401a84608fab05cc0b880f28fa7088c24a81b28a8f09440a9806d05d6151a121c2430a11086e10d811a80c3018436c47d18986120421f477f807a11843bf42dd85ba0c7a2e1c3590382170a3e7c08f00a11f360de82e28f97080c287440d881a12920c3c18f030e064225ec03509791f0e26784910f851f265f2851e8f8f00645f046ff87b600dc37f42c98ab20b22278c4cf0ab208242784781899e1e023e2c2030ab213b23e1c461044201b40a981eb056e074c25044a78502129a106c20d14051f0625d824d072d1c0e00987028dc717642f286e28f7f164c37147bd8bca180a3dbc4c70f6d1eee0dd87b998060fba3dbc209075213ba3dac28f0f3d1ece2ac85328f6309d43cf4549872227d2260c4c1040615223d7c00f0b1d08360dc820c8f5b020c32642e385c605ea3d5c0810e791ea63a38b368d631ac40bd47a783e2084431246e3837a1b8a27ec6130c5213f23bdc2770ef51e7604081510f4e0b7a37fc79d069904ce040815102660b7a29dc0130dfd14e629d85388f4f306c08347a5907219144e5426383fe098a3d1c07f13b506d623581b48f43088c26684d68f3b137c06f865e8c6f0abc2e445eb8402143a2c5c4cf03dd08f61b08396840b0acc10281e88393133c1a341b58b1617ac0e48637036a064c11e82f30cca046a3cdc5270a522f523ccc52716591e5e2928b8a8f2b149c55944fd871e021427e47938ede149c3c8c52915e51e3e5c5852517111e362938ae88f0b133c6194783970614945c047818c8a0804051477f8442135a3bec5330a560a9c18444fd89fa0c923bdca7b04e62b1a3bccb0d0eef14945874775952e149454c477396821dc62928b3e8edf2b5c3b6c52515b11dae5c9852517291da613982928ecf0efc1c686928e7b06f439e47658a4e2ab2387c70f157d030610980c08ec3003c3b047638a4e260a3b0c3590aad1d7e582875d8a4e2c8a3adcb030eb3149c58d47558a4e28e20a1c38d02851d3e2938bd28e9b149c5ad474b8a4e29ba3a4c48108f629a22b1c56305951ce61c787388e8f149c5a847458a4e290a3a0c52714e51cfe0f8808b03d6084405e473389021cca39ec28f0c051ade04286b687ab0f54096473b9586149c5634739858a189c27e82ca8e6f2b342938ae08e6b18bc600473388f62ed2398c48116e51b6e03e89ce8c8f191c36d4133889e04ca396c2730f3d1cae0df819a870f02141e28691070d1ca617781628e4f0f145fa47258a4e2c5a391c481168d1b9624386e48e131204384471f89021c7a38dc4810e351c86041858e8e131224384471f88f62aba38dc47b16a91c5623d8481177d0e0e5f883828e271a441e2862904291c4600a801313d51c3e2938ac08e1311ec593470782a2041a382c48108f62e1231cc47b09022b92312c1bd0c4a18e2381c07d07e10b6e16d81ec80cb19d411483dd00c91c0612485228dff01f42c746fd84ee0d0a378c211077e01e2377c3c9042601e2376c52713191bae171817c8bcf0d542f342bf84220afa374c3530c3a184c19d809b08151b9e1e482368dcb11ec2408ba68dc705ec31786388dc309cc30246df836e0a740d946dd810208d236dc1bd0b0112f6230847308e208841288153097a01b22f3c5e70af11b660d981b7053a078236bc5270a522cc236acb07037e2bd2369ca470a4e2982368c359038212fa358c6b109b91b3e52286cd8a4e296a365c52714d51b2636286c78a4e14a453a46c594a6149452846c386aa0cea06ac0d50c1d1b061a985e708151afe17c81628c170d4c2e9860b081a300420584d909491aee11181b68d7306f40dd89588293052407946b7871e166a352c3530cc50a961d486a50bd10636152818c814705c40ba80a28d6b) (q (ReplayFast.packedGroup 6 0x28c33b40a9850e04a40d5838f0cee05d40b880a9041223a42948936850f04a40efc01303b30e440d5c5a10b0905b60b68129825223520b6c307061e0aec23184390b92084434983bf00d205840ba816f02e605b443e81ab002601e441e844309be22dc46c82350f720d3c1aa81b900ee1fba0d5c68b103105b6183830f0576118c21c85c9042201a4294816c80af0c3c18c805682db058434983bf02ea05bc449868b1062004c03c885708861da4468415580321842094c52912090436111861e814705d40b880a281ff11e431540a3814a027c0514073803201ca078c31502ea0c640b981df03b200c400d80728093012401580f108620a1a078c31502ea05bc2218173009203c40aa8319044a07641a0807681e30c74026c4cf0e4d0126267831d0e4e05d40b78443021a05d40b7844302da0c7401b84df01e2032c06683bf009a06ac18a831903be0844094834900922264006817502e2239446f88990c4a07c405180a901fe008c1c680850ec22352024c017062a05d4183817304e60a1435e868900960d040244349802e0c541878319060e16f442d800d0c4a07c400f80a28253133c00b8315061e0c64183812910d216f4406885b00fe002c19cc58f0dc504a60d58211025224641a488248253084400b831502de05c418383391026003431281f1050a20640358273062e204438581290ded0ce6108800b0672228c31281f100d6221403e87ba8673002c108833881ff01ac43e404d88da0c641cc831503be0844267817502e2118c1f5835106e60ee41c4836b069e1144026892b06b223ea026c34f08a205d40b980ff1232209403f800b07260dc4026804f0cf903fe1ac88f7103a23fc03f80fe8713232c4618817118201fc46380ff8a2a0e4c07f437382ea05c41f5846d08c6080c24284ef032200a41da436b82ea05c41f5821106d62464412807f0016163c2f2819f04e623921b8c31711c90dae0df819b0bca11540ba817107d611a4236846306d60dec1da86f90ea20dc4338800686e3002c046805086d705d40b883eb08da118c014848b0322080c1dc850486a3005c18a830f06320c1c42f88690b7a20340df834980160ce603f87b8863b005c234841482c3005c0b0428782ea05bc23680cd063a032a0b6c7ef0a4e201208bc66d00a101c61df8338802f05b400b87ef082601c4268817502de0c3c236830702f223540078069086610c408b83ef057609a45ee81ef03da084404f819f071622dc221822307cd045e0b7817102e6045c00280f283af006c0034017882605cc0b7802d0ffa01c418a830f060e10cc21882bb002e0a1a038c16d02ea05bc038883d0886119c0eb407182da01c446f41d782ea05bc23681d701620c7611483e0857312342bf41ab8356202446141ab837606fc45241a1802a05f2038c16d08260ba446c401788d60c3c18c84d1000e17242518017034206ac1078c3700e105e60b8817302f108be2488564835b0f0c1c1415f86ba057a0d3c4870bf105b6294852702da24fc209831502de0c1c0b9843112420ba44298033022e08bc1434179804e03ca0b6c41312250586431852710e1043645b8527119903c60ba816f07be152a04fc0f103e20e34034809f002a05d40b9855700060d3c2e9861700ed027e04f817909a2043423b409f864211b4231864301e20c3c18c84e7041e027c003847b034d0436190846d08c6190c07881790712055441b8161112e0c3c18c88af021a083c04f8007005a069c018885b091a228413e814511590436190846d08c6190c45780f102f20e240aa8161071a0c540ba830f06320c1c0b983a909d2139440a8013021a01dc1a78666821b134c41b8897062a05d40b88319060e0764256849b0cc20d2424788ad04622284109810d07921e2c3c487870d1e1bec1a88561088a05b20b0c32108da118c321830f063203c40bc8611002e083c2738160834705d40b7844308da18ac21f849507cd058618783190c22005c107843d024e1344017830f060e10c415d81ef0c5610fc24881a500e103c60bc84d1064211b4231864303e20e340ba816f061e0c64034838901e2083c27381ad05720dac22181a302ea05bc221862b087e12440b084bf0596070430784370639068e18a830f06320c1c0d1881486d7226400781f100d21f2445b431d904a024c42542b983e20c8423684630c8605e4034838901e206b43f741d782ea05bc1b841ad835a1fac00a817102e607160bf825501e906b6268838d001e06b40e287af0bb2148428f81d70572124419142b9904a145c42541d79072145c40b41c582ea05bc06680050fa906b618a817502de0c3c18c8307102a145c41b8443019a00cc068889710b608443b441a38a2e20da078c179071201a4268832108da118c32181f1071a027c00381a3007a00dc01d80f10572001c01e800f035a2f9428f843310f106b6219887681e30c6418a81d700d203c400781ad106e216c0998151055e155c2c281ef0b72084405e804b009a17c20d6c00f02ea05bc0b985570006174c28f8c011072217c026804f02a219ea078c06901e1068e104806903e205d40b781a3088603c400781c50765068e0d681a2857310cc3f441ad80d207c40d6800f038b071400787c8838b182445041ad80d207c4078c7eb002a05fc12a80f08347001c26881a30fd61f8c3fa87ed002a) (ReplayFast.packedGroup 6 0xb4c1cc43b1892214da06ec3b1005203720ebc03103ad0e9626883a4848307cc28f4233848208cc11843b98e9629321dac421080a021a1c4c527137d0bee293895e849f093c20342d58a4e2e7212cc015062d04d600a813483fb29dc13a8a7a8273257c2938952822304e412c40438ab20e24240852b054e044416a84c303fa01cc15b85530b160bec02143b3888e021a088c4c309021564276852b022212a40fb41118d7606ac26184810ab213b41ff81110a0207aa1bcc27f134a06f44c442f9882a117421c423586aa0f0c11a406f890a0de403785fe83cf08a40f58057019d051601b85aa826f09d40ce411984fa0512029c00f026e174c029811903cd07d62ac81f4819b033435f80ce802f121c00b409383e60e4c049416785f2059a13fc97d162a06fc57b4257882e06242fd825704fd0e9e22684e105cd0e662a78652822b045421386a287032fcc1c043978736021a1c4c4810f650dee0de86ea80d30f34034424584ce143c18a82450a610dce23e817286e3153c299436b88e614c20afc02902bd0d46238853086930d3c2fa43418066161a063c3fb018d0c7e00a800f00120d0417b897f12f6001c01a89510a520ba44c2843113010bde01e8006845b08b418f82f7036d0d06004833b007212241338531024a03da19dc009000d0c4e13e8170859f020c28d4105898e04120a1c2cf028508f624784bb047a12da11fc23f06260c1426780a8864711fc61c41dd8722158a073c35d03b9031e06380e6863b0f1c1c8821483370a6c2e484a30c7a010a028c05103350c6624b864a862b009428c41618bda058430f414d86ae0534290406b80d61e9c02a4287816207940694075805a01d2022c50b050e011209ac355037604d2187c1bd0341026e30d82c50676026c19243078a520bfe2938bae85af2ab42098bb281e70b5c07942dd84460b7435342c9831a03ca059c3590382182c34f405181660142072c00501ca0cbc1fb83e30856022a159c2bb05da07aa156c08310fd0a1e17d82fe814b0bac052428585a601ca10dc2d1056e01ca092c2ad0852066202ec05d024908661fe808680af100402b4217802207cc1c981fb8a2a1ac20f3c00502fa095407b41e587f620020e8c00f00262512064c15d02b203240f785750575073613e899c838b1b540dd81c11671068e4c88353132505fe2c8817986ae0d645b0417587a6021a0b9c027002d05c60cf816f9842041a09ec2b3027905b60fd821703d105ae0e681d100e5037e15180f6802f005c06f4161802e086a0abc0170fb1050e00b83a6825f005c3d0412d802e191208dc01707a9040600b863a81e3005c2d740db802e086205fc0170b4502ae00b81e68153005c25740a5802e1282037c01700dd028e00b85f2813f005c27a409d802e135a048c0170201010e00b8042811f005c0f2408d802e05aa045c01701b5022600b8156810f005c0964073802e046a034c39b0715015e04e8246809f123c3004049803a2f8200bc179009210cc0248017063a021c1d484c5009e123c191404f80e6012400b808707520c7426f866b00ae20944258013009e01a400c834f011101a63358143002d013e034866b02c201cc024831d09be015c4258017010e0ea441280130b0a16e40a8846902ea05bc236817306f61fec06b86850cf602fc02783bf0d020fa4078405780ae1f52044c17502e6136a02bc16100e619ac00b838d00d21d840248087098a0ea418e84df02e205cc00480890fc21f8c2c2815100ae16e401280f50fd6095439f817e811302241a7831d02ea05cc03b80f107d2012404384c50902068a044c66b002e0c74034838d011200c400380090aad02263358017071a01a43b08049010e0ea440387e080e70c740ba817301121fa401880730cd6012400b80870752204400980690ae5022618e866b002e0e340348761110e123c02480870752131419140878092005c335809f08d211b423183bd003e02aa025c48f0b35012600b866b08c611b405183b4802f021c0548435002e22040b080a900960124420817502a205bc04586870d1620740b886f501121a4431481f10a2e1fc447b807f07020f140e188f28117058400b80a900960124420888102a2133c47b868b103a01fc1c988fb0406227400883ef0b5a015c04680bd017e08441df83c7078a23fc47986070926138c2fc405782520582025c0170d16207402b801701520584024806b1082054444040178152058400b831502de0c1c0258009002a004c00780870116208c40987e1103211ac40b828504e6143c10180491052202c1c7871d02a210d4408408b82ea05c40524087886202a2025c0a90862012a02bc057025d012e054804b086a1a62025c0a9009605b202bc17502de05c402b86f501161a1a02bc17502de05c4048808f0cfd012e02481610096211c0a880570356143c097891b03e6228a02bc07d0d1a07c40b88173038a228a025c049099e021c2348315061e0c6402580570d1a083c2ac84eb0bf214ac254832a80970e4429d85d90e0618a403e817102e606ac287855701ea095402585bb1151012e1a7807d02c205d40b7817302fe05f40f981b9109e01dc0a887ff0d5e012c34341ab89020b220b6c6690147007c051412f82ea05bc0b887190de60234341412982a204ba054c16d015210cc33c40a980d204a414380a90012))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c05441a7834e09221c1c34f071a0e0a234c48702e50ece01a8586824304842904091898e00d411082510bfe15d4175809083ab07541d883650c8211ec2e384b884970f0c360424984920ecc2714061888608840a9824b00c2001a16ec4cd05b90d9e240836687671154124c3b307da092456086bb15da2b7400a85f9097a14ac517424987660fb435d85f90e1e12f4124846886c700f4111836308c5092627485271456020c124452b810608e228dc08706c2046a28ccad30a2a2b52285c52914611416015858689f72bac2948ad089eb25dc294897089df2bc42948ad489db007c5fc4449837a0a4e2c78be70bca0a4a1d9c44909da138a198c331096a103c1d944ed8892115216dc2db06590d761ae847d02ae15b43ef832c89d70ebc21c4449834e1122274c52715a5139e1fa808c89b72b742928ade8893112426d84e395e614a456b44e180fe08e2113c3c50d8505f600a835902fa070412a822689bf2b4434e8acc89b7112422a44c584ea09f453c44558a4e1db2137c26f0bc1046e01b811a88930fb422a844915c22b045638add03922ba40de8ad70d762bb41c7860b0816177430986050bb6094c187444988aa131422444d7871a0e4427889dc898b11a40e4870f099e12fc00a84c506370d4c18d86e2898b149c56844bf8a4e2b3225dc971145618844ee445583920fb422a8ac1158e2b745748ad7082629ec37085e50d760b140e18aed0a7a25d222ac45508d3149c565445583921aec2348449002a0fb42938ad115a6104c53c827d0c0a1f342f281f3058a277429e862d12e111262938ac2880b2bbc2938ad4867b164c1ec4313862614e419e43678efa010c1b3434d881e121c1d783f5010d046e08d834c87db11545674369890e14cc1b88367889210e216cc35905b10d8e018808702ea0d8c2d5435f86d20d9a1adc27504e62ab208dc40f02350d462948aba861b12542fe4231861a08c2045c02701160cba198c027065e0d7c013840f08260cbc1ad808708960b22153c2e706560c2c153865085cf0d44198852a85b314541f6429985320b9c16c84fa86630b641734069881e0f34034847306610f3620783cc8663103c1cb806908ea0ffc1ad83310add01a60348404896f0d8420243b5806e03341da834c8663001419843af890e11243be42198046121c2ca83af04320cca1f6c72b0c660fb21fac35b06660cb400283f4896b0d6c01885710ce611c41fac3f50add0d9e1b38086895f2a345238151159912b634b858a8743033407485c1060a16c21cbc3a1072d12a624781f687e70fcc1964447888e197a203c81b0b7d0f6631485ba86f300343e4427f86f209fc20381c1168903561ca80d506490a7e007829f0ba1011621883d90926132c1ff804507150ffe215840f010d01161ff8044894309f43ce446b88d60044005897c88d727a40068948880f06ec13f43ed837e1292175c2f305d60c1418087dd03d10f3e24b84bd0c550cf60be81218242155218dc61b06790c4e0e0835707da155200dc01b0c210a4e129819c84b3054418940718e121b9400a80710e2a0a143a4808304b2171439942598e0a1c24149803d0e3600c423581bb00761c7c0388715050a1d2404182590dc90a4e18d810905250c6e18d840700e21c541428749010600c401e803b08d61c6c1e7871e880f101c18dc31b0e65101e37280710e2a0e4438486e5002a01c438a82850e92020c238859a863701c438a82850e921c2437280150b110a1614284bd0e350a1603887150e121b9400a828508d61884149807f03b10a161428733006e0c6a1e7c70903761b9400a83170e090c6e0388715000e007c149807f09421c22142c2850dca18743554071886601c418d87c70e910c6e31c80710e121b9400a831b0c6a1c7c3ce82730e090c6e03881550e3501c623584a90e360f3c18d861d0dca01c4399803d081e101a038c35503460e340388692895311ac38483cf09431b9400a847308f3000c1f785d317ba18ba236c5d90bca18ba1e7c31b0c261874372870908e611c42198639010201f43a482930dfe1884399846b06aa0b2c3b386c286371c2423985db0b2611b438d831b0c5e11aa18dc31b0e921884149847900fa0f3a23cc7090dca00541f8446d863612f43a4446b88f612044de431b86360f3e219863886371c2437280150d210a4e240847b14350a162c985db0e1211cc25e862f0e35092600a82398b0a188c2dd4171884a0eca068c2ed050902ee01980d280af196c1ee867504520c6c30f805701a102e60b58238816f11cc0f5857509c6092438083cf041d02d605a8171020e0d0c60d80b905bd02d605a861d067e02ec05b8292816b164c1f880b5033d11a62938abe88cf0034008894688c706dc36f87f30db111562938ae288a309dc3ce44458422027221fc4890e4910f62938ba2886f00344b344298bb61efa213c4d101f60c6c03644218f8212d220bc2b303d90b2616480f8880f11c405183cd879a1016215808687fb0d5c27b43eb8396192a1eac07f07221d820bec1c1001a05f2143c033050d04a6040812883fb0f540fe41e7899a079a116c4950459077603f81dc8347003c304417982f2068a1f1c4c30f890f5607e877a81cf11f407341d1802a07420dac01b03690f4e2498596873300d43e1402180421e02052c29d014905161ef814485a7) (ReplayFast.packedGroup 6 0x291c042800d039904e60168139005a070c36942d79442149c5144293944a298c1a58a48851b00b426787270da5041e01684310abd01462938a48805b10c40168051002a003408382e9023d07265fb816f85ca269a08fc4691345041e028802d020e11a4006801508d626844d28991021200ec29b8966820f00540068373009a2682060c9ad1346252c047c08f075a0232028c02d010210c41f8861d0182041c028845307de2f7408f81bb026e0fc430e85551785047e2e283ef17ba26dc0de81371375014604083ef17ba10741f8861d08620dcc08f81bb00a204dc2e28ba2823f020421885c501020fbc5ee82e513721ec44dd4107818200b4083811f0102073208fc08107de2f7408f8413071206f4370813712d9047e04083ef17ba26bc0de81371369041e0608081005a10c4083804d07de2f740dd813706e212340e4410786e6020408f804d07de2f744d08239136219844d987b1020d047e4d68413020a25a2060c08107e218740168431018205bc229811e82df02041f78bdd083a0fc430e837302de01442e28b6282df02042e28994818302041f78bdd005a10c4146816f037603042678413062606765488beb17110306060819d16e105be218802d051a02041f78bdd02dd0a3604083ef17ba0dcc146829303760b5c2548413065e08e45b58beb15150cbe5498beb171d0b5e0608b610cc212ba149c373051a02044c98991095208e44cc428d81020fbc5ee899503762dbc2098a8f17d62e020e6c1bb05250676264831282df264c4cb81bd082606740e68964823f02041f7899507fa2dea08cc48f08fa139a083c9b506e22eea060c4c516e900b604080c102320064216811f002a00b41e286350a4e041c1c0835f0519041e1e28343154100b60608119023e00b400a842d0032020431a852702de0d7c198832f071a2aa40a88273020e16842db416f954205440e1827302de2e6a016c015024e0b5c1e2802d0a4e0e1c1a1c15104e60d0a1c3c37315410b5e00a852703860b5a08fc119010217140608119023e149c31a81c301020fbc5ee84cf070e1b845db438786262a9a08fc0810b8a149c1b98081024e00b408f8239020a2a8216bc3731739047e29381c3099e0b5c08f848c85af126c39985f8823f02041f78bdd0f621cb43938aa882330304218811f002a004431a81190eca09cc2bd86050bca115c383411980820dcc2c3863515362e8c08c82e51741047e21880c1023e18d404083ef17ba0b5c25086e117850b5e55585711559047e060843105ae047c1c342d78862041416b43878eca1bbc250838685af149c16b438785ca2f1a060c08101820cdc00c8585078a0e1c00a86350b2e16341c683808b2f2a2c0a8859716d50e1e2c28387018100b62168019005916162188585002a11a45b145858862030426780810b1e16142d1811f885a0064093802d805a047c08480f28b472a3c37782e516fd165e13e83428ad3020437340c18182002400a804708d22d82060c0c10ad2104c2678313152212845c4456981822dc42678312818315a406044af84722dca060c4cf0e4e10c42cb8081024e2d8431a84af07de08e42d68b730cc2195c0608b748b2f2dbc2098a8f09422e022c8c9910c5a27e22c3cb99141218b44d145858dc62dea2bdc527178515e62938bb28ae7149c5dc4571837a04da2b7c527178d15964ca85271375158e5d9852716dd10f621e8b628ac3170c2bd85d08abf29242a9c52714cd081e04280810db50416139879c805700ac02bc057006604120f3c6590c2904161ee81e70cb5036e103807301b604122a5c5271509151e58b801313d914f630d846c84832f3412089be86f300441f7841d03760d541bc87cf034514e60dd89be8a6f0544139816f82de1b8227fc2e514b1026e1aa809b08d913c64cd86611331014600a81bb0d860d5402844e980862e12271c23303d5137e3a08a4e891b12345dd44d78a4e2eda262ca4713260bc6040837084b70bc412d44bf9326149c4da44bb80fa0ce20fdc01103e607ea202c0810f69082e2ac81ab0ff2082c27f427584ea1f5a1b8c1bb0ace1ef21a5c1bd062d0c4e0408338834f08a430f401d8f260fb40d381fd0e1e12d41a58471097612fc565815708e2001c00e831312e10d2e1a584950e750d2e25d840506a60f0c12581dd071a0e3c262852713c213c457641fd834e11c41a581a707da02bc38784b503fa124c00a84d70a4e2b841b88253061e1a742ea44d7802a2b3426f83530c1a0c94262c38f098907f623881fd06970d2c25fc52702e62b721a5c47102e62b2a0fec197093200541a581fd06e311d4238837b0f9a09540f8837103d907f60cb841303f90d2e0cb849915ae12fc0de819d0bca189c1a544c589ae2b4a1a5c34b02120e144ee44bf8826131225ac0af096912ee39d84970e6d12d63c68ad088df007c5f4445586b2191c29e4407896a0232057c793034e124439d81a708e202bc0b9848f15c20fb42468aef15ba0f0c0218bdb15da1864311837e815f069c238817307da069c246848f0e1e12fc2938ad50a4e2b2c00a85270492020c03f89dd1456042425d8033098a02ba14ec391080d09261e1823682cb00d40a9825104420a74231828905ea059417541a78492069c3c881a708a90a0e26682230d4e1b7c23782888493069c3b740a982a6151c12882210502)) (q (ReplayFast.packedGroup 6 0x74c09e80728697149451c434381fe2ada18bcb4d0a4a2d2a16cc52514b50b162948ab48527149c53a42618a4e2cc2120c5290a4e2f3a0e4c5290a4e2af20cec42f010d05f629481718a4e2d7a0b7c56d07ea0f920a2ca050a4a280a09cc99f0a4a267208fcb6b022314945b640c3807a15b422f83bb0115029e24984971679018e2498bf907be051411480370d2a033c0f5840300c6025c123406b814e01ac0b7802d001a0054008846906f1029e218802d00d6005400680a70f8e047a053c435014d0176130805c814f01ac0068015001204440168431003a2f840038033014e055c4b340a78012001c0198be1001a005400086e10bca116c00b836d17ee269c164835f0ce901ae035816f0862029c21a80c3022201ac0b7802d0a4e1f1c09c8795006604742378a1d175207244df4139805a05bc03581110862007404287c70a4e14e418b40c380d604440b7802d0862085426b80850b1e176429384ed143a010c0e18240814f15ec088406b886a00b421880a700d6030c09c846f003a05c426783390c6a01f44a541718862007401680a700d6030c09c8033099e0ce408e834300fa11e209cc4cf08521f1c30e855512d1030e0618413005a030c237806b02de10c45088293099e1072061c06b014e00b42188aa509da133c21a841d13ad029e0de8111005a10c413983170dc21f341bd85e50bba07c412a85d300d610d400e807d014e1f1c26781ed03d6010c1b4894b042208a450a8a0905b2285a053c621058a13b400f8007099e07ac06180a7071a05c409c89ad0816268a09cc61b02fa04e20b8c3ad02e21a8209cc1570aaa0dca088c13901fa00b42188367033a00040048015002200341a5828d085a05cc5fb84cf17c211c4164899b045219d40f585510222022c288428d93f218844c8419d86ce0e04146838107fa0674016843100d60d2a1c0c19d02de00b4218838116f6133c21a801d010a159c23643fd833a0d9c0b7802d086212340358381099e0d0a0cec4a907fa04e407e816f005a10c45b28b7b00fe01244cb81bb0bde06721fec4a902de10c45bd807f047213a21bcc43d14150d9e016836700120054234837886cf0d9c016843107fa00dc257845709da27f2257c367095310c42678435083b12ec00e43fd86ce10c40358b6e86cf05bc5b8843102de2dec01684ed13fe01fc09c80fd0386265c0dd8567033b17940ce413982de04e45488431151e00b41b389d50c422594006806a86cf05bc09c8a9108621074547413987fa0d9c09c802d006610c4254845716c60d044fe44a9805a10c400a806b091b27f426783430c42265209cc431042a01f4008813886cf05bc0168431086a0074019800700120d9c08e8b6486cf2dec042843504720d9c5c2447988de282220ec01100d50ff6016841d07fa00dc2098a9507be10d411486750e52034a1fec3fd151a00b4019816f16e2115e2188435000e00740048478883b00b41fe8457083911e6042813888af115c23c8a8d09da275223cc46f082627ea22bc1bd042e115c0218a9288af104c0198011099e1f1c08e899316c205e423683910bed10760b7841c887b18844d2441d9522104c5b843fd88622a3c2098b6e80d7133c218833900d60ee6042801c87130b14236438193fe18844cb437997f22d821b9cbf9173105be21a816e86cb123c28d42b980fe0a161c8859a839301fc1bc416f86e600b40b7800908622f840068011002a000414281c913450a161b68621140e046e2478365023505be1b98431003a00b41c08285099e10f404282490b1e1f1c236816e850b0e04218801d005a0e2404284cf0686126c12482390f8e13c429382850572270a1c4c4cf06861f1c2b24381809a0e24218801d0702133c0428479097d0e263e3802c870f176c1ec411b885a046a1c0c4cf070210c43938578870310c4267872716dd0db60048bf913410d7e15786b486972d8c4fe850513290d0e29e86aa865f265431089fc862729bc31889d0852701ac5d8402d886200b410ac435003904e62678338820f13f45c64075878e0852016c431005a04e403a81070526021410c8469001a295c1ab84f885270a4c53142e58046005a149c00d051b133c214861d0aa9086604281cd86aa003427c4107820e021403a800d027200b40e64137826e292203ac02d00ea005423486ce80eb01d409c802d08620a3414980850b1e1794172846904310b96021808504720c842c785e5149a0c4c3708a6885270a344ab8a2514c600640de8a490dc2001c2ee804302ae29943058a54851b0dcc2af8085049213fc124823900860a3210cc34b144504de218855280eb00b42088075002a004431a89550432250a03ac139005a10c403a8293010a163c2f28635026d0a4e218802d05c901d6172808506e6092427f858f0bb210b4208808705260db4267807503721cd43dc42e58c6a255a149c24904722574330895a826f257c4a986b9026d073612481cd09be132434d86ce839b092411c81cc851b0b9453641cd89be19841dc4139805a10c409c81bb001a07341468413052602142c7832f0bca0d0c234834b948a1b8452b4343944204dc514432f8642021400681bb0b1e08e42f2832f17d6010c537432f80860c4a149c00d144a298c1498a49040e1b8400f85e50bba04242e9815702fa2952189c085144608e451341cd94be) (q (ReplayFast.packedGroup 6 0x11c037800906fa00a44cf800b001e28145b6816902be13aa014c04706fa063401480dd00de14940cecb6b001e26720c6c0dd00de14944ce800b140505ce4c3800f166504964c3800b13e1041e4c8800b13f103760e1804700de0df42948107024a00a606e8028824b04940078306824b149c4e34107820e122c0b94107820e26ac009894e820f002c0078a0e805303c401440f981f226a4009894c81f3002c0078a0c808f01bc02381c914fe00540068a8b06622592023c06f01f20494023810716162c3c58683c7042609bc2be4107808e00540068107033e2db2083c00d008e041c292819c820f00540834047808e1b5a0b4c26b031a0522023c009001a14a42938047138d0496092877900de04940b4800d033a14940cfc331133d0676198899c82d306745808169002604244f3419d802a00340088590824b1b5c0378125001a14a42938331138d049609281690a522bfc58c831f002614fc4f74169807a00c40a5c59f15ed049600a830681f303c407c811f860e047a07cc06f002a003c00980f912f618b44f340f9801e005429385470c5a260a03ac14b01f101be209807505ae01bc03a819d043a07f4261816914a20a6413e828f024a067a0b4c4c302d2134c03f80850a4e0c4c51741fd83fa087403a819d06fa08d414c809904190a660428435145508d603a81fd043a06741be852714de026452d8239086a021451740298052122c2ca813d046a1df210ec0750d8a01d4363420d80ea291411c8a4c80eb0874021807482d31da4092c21102d101d6156819d06fa049404c820d01060fc414c8629082601d455c838f15410836156819d00de020c39085e505321cb41068b6a824b0ab40ce837d0132049420980830551026614b834501310496156806f04fa149c09242ad843a14340ce42a98a4e2a2c11c8a92843b07f4154420d81060fc431487210bca0874156827d17260c741068602855b067c10884c702d1087604182390642049413e8b8e81e3124c078834c83fb067424984cd186506760ce806f00d603fc037819d00d6104c0fe837d020907f62a58a7e820b01ac21a81fd020a1284586419d843a1b140ce82a9810619343b5423d84fa1ed2078c35d02ae103c078419d843a1de410e84930bfa104c279808300de067424d81bd069a08f414dc52515322e445b6833d17d5067610e829b033a2e2214dc525033a2e2a10ec21d0d8d0a5e09e834c843b01bc10e808308921b5a10ec08300de104c10e81c90f36084c3b4421d848206762668726824b020c3da8b8d04722da205cc073043a02e2078c3d30339029e1d5832c813b0094619854504ce0c241b5406f814e125c0788785014e125c078803d00de0df409287d1069a027414b8a4d148a10d435b801c852f027424b834d0fa200f41be82970e96149c51c8a7314b614541c78435003a021439c87610c9e257c26e853f03e6274204ec497069a1f44209808305360a5c154809d04722a2a04ec08306fa08e404e8b688553104c1be8a93171a02761e384cf086a00742cc809c847b08f411c8b6a8537125c1a682970a4e020c3908655053608e45d583c70962133c222429b8fa2149c3d68bd085332eac11c8bd0852f125c209840f085a0d8a046c3d301190496053849701e201bc3e8834d024a292c5c2852b16c904963658497069a104c1be84350bf2007403881251752114454e412581060492078c0f10d910a5620987748527104c0e440f1814e125c03780f105260d3408f429381e2029c0378497069a0c1a078c083014e125c11c80f10c020a165c88525171d08f65c985fd171d03c60418239092e149c294860117a5029e0e7806f01e208f4599834d0f5a029a11ec52703a711a45a540f181e2073e3a28a3c81e303d407880830472010c59d40f181ea020c11c80430e9903ae293877280df03ac0e580eb08fe123c2fc80eb00de057c18b406f839e01bc11c8083147901be0e780eb08fe123c1498b3b00de03c414289f0839f03ac14a81cb882600f40e9848f039606cc179847f039e0a2414d82a1052e080c111823c852b03ac23f848f0bf205f2149c083148201fc04184c70f4903ae24d804d01d50a4600985608507121c16d425788e20b9a06ac01301a9037e15480de84ab004c2e1424587360fca11ac44d0531087e24083e283a3074423541f5898607d20eac00f0ba1074e24883ea80d705dc03541a18522095a0bac489048905c6007823482df10bc207836480c713340314167892e0d3209ec47d091e055c0b740eb81d603d607a8171168103d6294877281d70df401e840f01d6030c2b68175085e0d72075c37d01d612d420980f4820f14945b540ff8eaa28ca07ac10701ea123c07f8167027a0a4c529413d810a149411c8a6e820f00f4247828281eb00f424780ff091e03d4083813d0d2213f43a7413d810a04945c84107891e041c15881330f5a02142478343024b1a441ec41078d221eb408340f581ea0bfc5b640f581ea0ac409987ad153d03d63d68b6881d7103c0ce836107d20efc07582ad069628ea075c0f5007a104c0e7840f091e03fc0ea819d06c204f41f48125077e0fe423d84b90372059c07585d90c4e0dfc537852514e1059e16c8a5c81eb103c0ce836107d20efc15640eb8342095429980eb01e904f601e848f06c216941f4847307f2027414a821f02ce) (ReplayFast.packedGroup 6 0xee0378029008a00ec1068b94811f134429184a305da08c4159403b80f20144037808f15322e5c5a0803b001e070c4cf408f80de149c5af8abd04e6101400781c3138d01e608f806f886200a2028c02909a200b424b8c32807b07243ba40318a4a2812014c0310052299c018802900a100c60188029013a01bc018c02d0062122c2ef8031013200b2018c03d0062027a01ec031007a00a40d0403d805a1434014843507da03f40408031007a2e8c5c08bc706b61ed40078013137618b450c403180de01e401480670052023c2938030811f023c01e802904fa149c5bf879f0bca10d41f680810a761ebc4fe862d1329023e014852716c500f601e808f013f00a404ecbcb0a522e02047c03d00522d4424b8785005901e6286802c807b01bc01680290a4e2cdc24b8784805b00b403480290abe00b4034803d00522c8c0148079007b00b4034803d00d600b4078802d027a00f4016806b011b121c1a683af081e0d1404380a7054d00f6016803d011a01a40148b22811b00b4034803d005201e62938b04807b00b4034803d005a00a45a880e700f100f60168069007901e60b3802c80df00a4033403d807a00a421a80678a4a149c5c1403d8a4a00b40148067007a03c45e4403d805a00a407c803d011a149c5bf4067805a00a427980670232030c5a94067805a13ac279801d010200b4014841300ce01bc0b9808e80df00b42798497052d019e1908337001a004419880c08077020411e402d805200b4022803b170200ec016804500522c140338b3700d602f2033c12f005900ee01680450052154c01d802d008a084a01dc03b005a14a40148045086a04da01dc02d008a00a401d81d1005200b4022803b003a019c57d8b13020a02740a74067808a2c4c0228b2304ee1e740e1831e807700b401d852900d601140ce403b805a011400e8529005a0114014803b007a041c5a9403b80761e74022826904ee1a9c5a8403b808a005400681c3134500b6037802d00520854524402d807601bc218802d052900ee016806f005200c62098a8e805b01bc014802d043a2dfa016c06f005a10c43bc8031005a10c4037800900ce10cc01d852500f22b5a01dc03b15b1019e2198431013e1dc4292806715ad027e5a08ad900cf125c0028009013e028a016c06f00522e045828067166e00b405e4067805201bc5828b6300622e04033801d086a02f62928b8280cf125c46e88e117020014004808102a21a441f780030c2616b438b85d30f3a0374081826904f609b41df83cb07820c640db83e9037208441a7806717ce05ec05e82cb064e265416180d90876106c0c4406f80de063410ec4310ed5063603780290add01be037818d042b10c4364418d80de00a42a9406f80de0634294843104c10636014875c80df01bc016829300de00c4016818d04e6002420285290a4e10cc579418d80de00b40c6406f842a10c40378292842b01bc109c0290a4e06862098aac80df00a40378747086205f2037c03100de125c00283cd014501be018806f03190676014813680df00a42188215092e0014004808102a21a4406e879d07de184c1df83cb078209a413b82710b5a1c5c1f48319036e2e8c491891f02060d3c0dc806704220c9c1658be7137602f421d841b01b20682018c06f0ed601bc364803100de1de401882f7033a01bc10e8773042614942048a96842714945b580150a4a01e42198ad680f3084c04087ab00f20dc41df8b890c82267210ecb4116da08742048a98843b005401d843315b100ee109808100f20dc439e83bf133e19045c5403180de1b5c037876b00de1b1c29482f7033a01bc183821d0866001c01d8031151229f4178896e843b10cc00a80070062134410e807b01022b244f1897704e606ec17181f10946138c16082b2843b00c400a800307de2f74396898f0e4e2d64029c1c106b2014a04fc6f1013d08362938bd483fb2c140e8c52916490636014818c839714a45e5419d80de00a40ccc783031b14a409bc527179501be218802900de053c17b8137031a2c845828b2313d609d457d418d805200b43d44173826e163c2f28107160a2bec3968b20829f1c4450480111625041e03587a881f3149c59b408f950601ac543406f882600a421882f7011e10d4037408f947e00b451b406f88620074014808f05ee01bc541802d150d01be3ce806f16a209dc59b40dd8f3a147403c408f805210c417b808f00d62c4c04ec00f0c5a2602047cafb002a2d0a037c06b16422c8c541821304b100fe5968525165d00a60378029007e023c2038009082610b421a82c901e6103c0a7830b0331023e014808f007f070c037803f01ba01bc366800f05f500fe0c6841300de07440fe80f9151606745658151013a264401f810702e6072c108821316d2080430f41cb8002173c2be40f983fa0634014820d01f1027624b81cb013908360bb843f004103e607c806e83fb063403781fd0026003c2f5894683fb17ac07cc52701f1074621a8028831b00a403781d102be06340a5803d0211067e21b8534831b06340358724831b0054007876282d32c6400689aa805301bc00484090051057e0af8015001e25ea0afcb01001a26420a5c55d029500a601486c881bb29140078952808f011c4a8801512a9011e006800f1469002e005800d0022250a005c95100162722014c1c301ba)))) (q (q (ReplayFast.packedGroup 6 0x1860d4803501ca01840898250813b2fdc5d64087810e02240cc8431086602a204ac4950afd021e04a84310052021c04e8b6f16fa11a45b18461099e0e6411081eb16fe2dec0f883530a2a19bc06a832e813b025421880290a4e2ecc5e284691746133c1cc822103d62f0c0f88353013a118428a8bc6813b19bc06a8a190c421592043c087012b029c0cc4051806a001c11086df04a200a403c80cb0bc60252019c153044211ec23b8029006a01440198283013a1aa42598023060204ac1d3859481131f1c11084cf00da0adc06d80d3097a0e642ac83350a5a02243ed40ef871e092a073c49508b1032e07381590195036611080fb08860fec06c40eb8cca03ba073c035036e1aa417a80ca81a70aac15087da819700d406980cb03ca06ca072c221006a11d4248806d0aea0392054c221006a13440d485c9015215d424880e585760c0c182849f05de0dd2071ca1307662e7206ec5291779018e23d806281b300d406581e501d2160c3ed408985460784044824d03e902561108205006a01b404a816d08ea056c36f8072818714a458e40678186019a01fc03f018701a4061843506fa0074066c08517ed030e043806881830e4403f81ac817b01fc5fb40af82ba0aea046c009002d021e218875e806708840ab82cd068200cc27581130281013e268804f010e02ba019c033044203ec221828707f606cc23a831080a301e40464027804e047421580e5074a0142057c337090e10ac02f84150846095a043c487085609142088086814f134401a806d044202a429185750866124415d8303060a127c17781e1041e038422140a389a208241d485ff0466141a04fc38f0bcd01de08583e107ee01da04cc4cf00da088415b84a701b5023e34b820f0b920c1415d408d876600d404e407984420b840ac856b016101be24881f680d31b5c3bc40678f322c2a031c5430841013e1d1842b009d014634980f3084a0e5a027c08b057901361e486dc80972c14022c4310ef100ee1c88290806f020c03f89cc8053104c01440318b521522016c013005900a60148037183e00ec0188b0d008a2cfc035804b007600c45868051140600440148037009a2e24247807905722e02026c03b00622c340288a03008a2cfc0148063172601344ce8099170211541c88b8f03aa131c1c4404d807600c40288a0300522c340228b3f006e01345c084d100d2013a026c01100fe0e4419c84750b35012e0338b6a808b012c0144031807600a401b8045009a131c03481c300a200c453f8b0512f6279c13e811d16020e440378727160d01be14f82fc8063013426387270076070c0288467008a013426380690061019e073808c806301ac033806b006201fc19c8796806301ac018404d808a00ec028804d011e01bc04cc029006e0f6c268865f08660e8420080cc811f01bc027c029066200dc1ed84d10cbe111c21983bd01c60332026c029006e0474014806300760114028808f009a123c0af8037009e2c0458489e7071e029a027c03b00d6013c0dd8525053601fc502404d86fa0edc0cb828b013e013454a8a7f15262a4422a8964809b065c0ed827d009a2c1c584897b037e0e3c3a1408f813200a401b805106620cec022803b0146023c3bb40a3891e00dc035811101460e3c2928a05014f01fc2cd40a38a4a2e4204cc029006e0144198833b008a00ec031809f01462a5453f8a93152202644ea40a381462c2427089e6814701ac051879700d609f43e681f30061028e0358284813f2c045b38b6913f22d9404cc1bd042d01be582806b00cd013e292899e809b01ac292876b17222e2c22a899e80970f3c0274045807600a402283cf00861dca022c03b0052070c028804513e204944c3804d00762cec57a81f30052018c59e807f0726012c0738b39038a07ea025c03b15ea00a401b8b330da2012c59c404f809e0262028c4ed0051013e24780370442094436f828917f20c04386822b058e07a2026cb37086203aa022c037092e027201dc09f009a149c01d804f017a131c0348045164601ac0e540458052131c0348037023a14a4263833b008a0904598833900fe042450f404584e610d4035801d16522c5c042806f03b2260c31089ec80770134293803b00f200a401b833b0a52029c29480e701460c1c5e9804504720214057403b80a200ea05eca8500d6072201dc029009a149c01b811d0a5200ec053cb2300d62f2a01dc529005200dc0e181090676028c01d8306814710d4035801d16562c5c0428238809b013404fc029006e307a026c09f009a00a401b848f02120272026c09f009a05f204fc5270052026404f80518866014204fc029006e04745ab809f16b6010c0be409f96962d441c7817d086a007404287610386263204ec22104a21b7c17582888133026404e406980520f6c034409981321dfa04ec49702c902662398475006e08840a98251036a1b7c144870d05ea0e7c06981e50195023e08d802880f300a401b840f07b612dc2ce406f85fa1ebc2f2406987160e741ff405180a211d4014803707b60e2c066840107fd014601483db08560ed2022c16f005100ee5e58bcf143e0f544e3402d87222ff41c24029805201bc3644029805201a4016806f0f2610cc014402d882600b4014804500de049c028808f040608040f88079007614a42928a03171e0e540eb85171339) (q (ReplayFast.packedGroup 6 0x14519800b160a0f14041800100462c1c03782391611008e1a98c2a8017000c00280448003000c0028a33002e2c040058b05078a00042c48b048017000c0028b010016005a002c00500061d52002c0030dae005c0018067099215dc00b800300ce10c4011800505d20c7c00484c90e22010c017826500e90016033809500a202043488005004e08e458f40238046000c39240278c3a1a8a011c04f0046005c00182e903f9002e00580668047005c00180e700cd00060048001090e16541c18332800b01c41a984f8800705540118009000600140af846702120ca402e4005804600540018027086a0012013c08d0047008c00184350d91008e00b8589000610d421981988017121c00540038006008c234815e8047000c00b8337004628ac4b8801d09a200ec2bb8acb15a2011c0e086e915aa120c1e482550832277415285188047000c00b802312a608545248085004e055c0368249149d009e2d38a450aae05c41c78391149e293411d89cc8047000c00b8023004e02042c48995039a2d8a013c15700da1a442b4862900922dfa011c01700060cdc268804f0aee008c0bf80470d2201340134047886201ea011c4d10006005c0118990804f2da43748b8680471a443748996801712542da40038006008c00582e5008d008e001800d002a008c01c8017004e007403c819f134605441e286fd1351009e0018015002e0cdc0138431000b14a40b4400380c2000c028850a800701840118039000a005c044846900ee0b242258439099e010c2bb80870116021411c800312b6014c534408b8116255a03bc46900720014164844b0872133c021857700ee02144ab8a55011729940598a6280ef2fdc03b408980c2085203dc4d100f5021e52c895514ae043403ec1f1024101860438061003a1344028807d09dd018603c8087004600e4002801701020b7c2278061059204fc2258129026210e415784cf03de07b42bb822303e225ac0908ab080c31a4401c800509a2020416f844f059215dc09f81290262018454f86e91561021e0118017010e15a400e805109a215dc1e4833f0c2a136c27d805309e9021e19b8087004e007203ec495044613542e482bb06060c1431e81b10aee078203dc4950446135423b85c9057602dc31f850880f3055c011404f802e00ee218804e80470cec00b8023003a00ec03c84310a1501e603d8431021214a44f1403b8862142c19b8027021201b426886e712e62b6c4ef803b0aee2b9a011c02300f204241034079804601f40408431021214a44e940238a52008c00b811d05f6149c0e68a5a80ef255c0e68a54804701e400b86910c3a008c373811d00ee27145e48227013901de24a84cd068e01da011c0170112133c036811d0aee022c2e280231371022e2c48ba081131b9c00b40878692013203cc01700f210c44b0811d039a297203cc017086201b437389c5023a07345d64049878a2fea00bc0290092005c048405d803e17d4135805d029101de18682dc80db133411187d30d4e043405281ee80c3088c31b403f8a5200fa024c5290052005c01fc527177900ee03d801100c1008e00a8bc106b207040848a1700f6008a017c495005e03ac11680b88047035c08b4017804600a45238b03002e2d84218805116de020401d8993005e17344fd804916ea02543e98731037200fa024c015063a1a44314403b810210c45b78015007627ec348862907b22dcc11d82cf16e900ee01d8b7100de2dcc1ec849d0125008e02480290eb1005e00b8023099e08bc24380430efa156c2a784ad03d90186336825480a310d4218801c8093012401484310af1012623480490052020c04284351459012601482d5008600a400a82390ae500fe1c38278806700cc043837d005200d423084cf073208840d4857503d607c4024803f00a22c0c5ba8b71132614840e085d50bae107c2208089085a2dcc16385cb0b02033c1c6808b02fd0146019808900ee1184033803f010e0df401980490442133c0f581f1086a0074042839900a201e4030806d132d01de019804300661184043837d0442133c0f581a90aea00a401a82c7019e0f841fb85f4807f021c1be80330092088426781eb03e210d400e808507321184014803f0a4e2c6c4da8bbb176e02240e085211772085c2ed83d901c50126110858b056e133c0f585750352118421a8029006a05ac3ed8049058e110c0b18077019d012602486210442162c15b84bd0bf20e642308435006a02640b1842d0a9e093c3f287f8807f021c1be8033086a00742308067010a027c2938089007d027e1be8435003a06a40048221099e07ac0428575006a134c16380cf077e08da03cc99b039a2da2036c0ef132101861e18171029a2d92028cb8d133205c45b3403f97a227041e1800d046d00ce01480330122118401f82210066021c3b580510c4201241d8806080a311843b5808706fa2fdc1dc81a904421184043837d005200d403c805108c611d403681eb0276110c04b80d880a31184248805081232de42928b7680c302442928b8916d601845014091971628145b680618722092a019c22108c21b5c043837d0052149c294879b177a0f0c0198061048201e40b2847503d607c40a689c7009218841838a1f06a60772019c0290a4e14a45de808708c21e6c1e1822106fa12441d880330122271c183809f17a5) (ReplayFast.packedGroup 6 0x34000808307e2008c01f400d8016001403586c9001600140358029001a0242008c03300390036174800e801311a400280150012002c007837d001a14a403c8be10049003600c80050022003400a800f051a0ba45224019800a0054005802900ee14a402d4013828e02bc05d4005800a002c01d801308d22c02009c0050026003c005803b008614a42348b18800b002c007837d00d2002c01d80050f8e0064009800f12f6279c1aa802c8033002c01d80050f8e0c8400980670452003c1be85ff000e0074042801912f6057c3568b088033002c1be80688027002c01d800f00522c0c02a80c2801f002c01d8013006a003c002802b00cd003e007803509a2002c2188013005e005403a801f02721e3c23d804f003100be01a843108d2047a007c0350862003c23483068033017c31a8433001610c40cb80290932024c00c836f007200ba007c00b006a10c4009801500ea14a429389c70866003c31a80190125003e01a80130016005403a84310a52149c00780410c6a271a020c5270a5200f413980b514e900be22e802f0a86095a013c00b004e176c2c9830f04a6181201ac00b006a01ac0cc4035801600ec0348b04802700a400985628067001c4fd402b801610c401d81a70cea08a401583dd00ae0b440408c05011d00c6003801c804b002c045802900ee29741748ba480471874229402180fe0a7200fc31b0015006e035811e802f149c2948a750c42012a009c02908620244293843101b9003e2948621138d002e007800b0026028401284890a8a14c42a0832a8027099c005c00b001f003c0148016801f11a40118041001e004c014801b0f52007c238847b09121c8c5a280ed15ee052c0ed827f06ae00840f8817b029a17541df83c5083e073c25282290065008600d87a9034e1cbc0e7865d0c92185426c840c803f11a40118041001e004c266802900361ea40298477168a03b41ab801f15ee052c0ed827f024207c40d381cf00420f1432480310ea60e344f9820b01e900860f88357168e008426c861f0a021d5a010c35700361ea432481cf00fa069a00fc023001e11a40098053168a0d5c266801b0f5204b400f8b470b5219240e78675008e0c5a00fc01b009a03d2007c02306aa004c00f81cf034e006c3d4802d001e00840bb80f504320142007c355001e0c9427b860c8047007c0e787c70dda261a010c01b0f520e3c01089e50406008a010c20104122bf200fc01b05d21ea2009c013086a03d2009c01f002600d456180350912006c3d48bf700361ea42948020806b006c06687a88027007c56280130bd627da009c01b0f5202142348b490722004c38981cf044a262c1aa84f8803f00a4024401b80de018c26880870862007c219801b0d91007e0058433003d006e268800b0036061c01a40638912002a01ac03503520224110818303fe127c3ed80730502109c0b183d101d10136234806280330064026402186fa2b2400e8021011901d6268809a80d300ec293806900aa2c8a001c06b000501b6014809080bb01ac18340398bfe1edc2f4850300d9007e2188469015a02542688489025a01ec02e801f038e040401482d3085601d42328c330656069406281810a45007e244801f004a064a00fc09909a211a400f801b030e062c04e80390a8a040201cc31f055e078c0d780390f2604cc01e409d8286066a04cc48909a2105c359818e812b1344191401f8862047a00bcb4f0a4e2cd2003c01f000e005c0878425012700a420a408d810a1e8a038c47b00a50126038806715f100de0dd838f06aa0b2c09a860d04a6305a000c6c9000200a43694001812610c404680010912157c0248a4f17ee008401b40498862157c04680010912024c2938a7317ee00840244093811a00042648495186502360e7808b807601ac0024089844207aa043c12d001502060f1869309ca096a03ac3bd00e901ee11184d500f6172431f82ba80f7002c086822303de02fc24a82430a5d01760c384c10406121429184a30156017406881c704be063a02ec48504060ddc0ca4047804a0ad40b0805d008e086a02ac07b0087010c01d837d00d6019c002822900aa00740428527165602042348b16810300141c781a30f8e260a03dc02900d600ec3ac407980d600540068469135501de01d8b1100d62e7a03ac3e7071501c60148177001601c403a8b37167a2cd403b800b086a033439d407782ee002c07a4075805205dc0058527169e074c0bb800b16ba01c45a880f505d20144521808502e21f1c4c6407182ee002c037c43101e901b62ff83a90bd2141c05180e1018d019628f85d517be1aaa027c47b009d018e101821f085a1fdc0d540618a52287a02ec1f9047e0642015c02b00c9016e0148b6080a713342d9404f899616ca001c5290a4e000a025c5290a4e287a01dc03b0912012a026c1230099012e13187cb0ca6012a026c45d01e5012e13385328093020c03f89d0808f009412e80df032500ee2448197004a0c54133803b02ea03dc02d8c1e808b01fc0ef403b8a1e0c5413381850a62153425584768067144c34a403181ae079c32e402f88ca018a011c3210061005e00f8148801700cc000400581fe00a43ad800b08621b5c002400b800a149c1748b22800b0ba4025400380522ef2000c003000a0004005831f002617344f3400b800600143bc80170006))) (q (ReplayFast.packedGroup 4 0x1ac013800700e20b12003c005001a0024005806b06a20034002800b00060024035800f06fa00ec5fb8021010a0074294800713b10036004800b000a01ac01e800d08d2000c007846f00222da405e89f880230034007800b0f8e000c237800500d604e41aa876b01820512006c00b000a01ac26681a7045219d40f88575001a2fa400980c907ae02c404b8635048d00360018009000a002c23487c7151601944b24003800a0034001800a801b00440054009801603f4002806b001e0df4014800d002e0064004847b00a61f1c17c876b012204e40038021037601645014011800a01ac03640098032005c0068009001e0df4005803b00521f1c0088b71132e0d540168663006227fa008c00d0f8e006400b846900120014007837d001600ec0148179005a006c00f838f17fe04540428010803f0024007837d001600ec0148b7314021a94018401b803200a400b80090016001403584c7003e024200cc4690016006c002401788d2002c002806b023e002c13985270a520034056800500d6003c01480450032008c23d80530ed6005c0258bbd17a60f0c4e385ff06aa0afa011c00b0a4e14a4002806b00522ef4005800500d6009c5e740198016003c022800d015a001401485270a5201ac00b8bbd006e271a006c00900160014035800f0052) (q (ReplayFast.packedGroup 1 0x14006800b00d6149c0228060800f11bc003400988d20034005805d0009001e00680070012002c002806b0a5211a45514007800a003400180090016) (ReplayFast.packedGroup 0 0x6001400780010106006400a85c480030004004800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20881 : (runProg 6 (evenMask 217) (s20881,get4 s20881 0) p20881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h74 h85 h89 h105 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u106 := (R u122 (R u105 (R u74 Z2172 74) 105) 122)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u107 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106) u121 121)
  have u109 := (R (R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106) u121 121)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u111 := (R u112 (R u109 (R u107 Z2428 107) 109) 112)
  have good : Claims4 f s20881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6012,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1127 85),(R Z6987 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2071 112),Z3615⟩,⟨⟨(R u1 Z205 1),Z6310,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1394,Z7310,Z1394,Z1394⟩,(R u122 (R u113 Z2553 113) 122),Z4768⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6562 u123 123),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),(R Z7512 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2820,Z5189⟩,⟨⟨Z920,Z6798,Z920,Z920⟩,⟨(R (R Z1893 u33 33) u45 45),(R (R Z7710 u89 89) u123 123),(R (R Z1893 u33 33) u45 45),(R (R Z1893 u33 33) u45 45)⟩,Z3319,Z5547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6066,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1186 85),(R Z7057 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 (R u107 Z2273 107) 112),Z3663⟩,⟨⟨Z293,Z6366,Z293,Z293⟩,⟨(R u96 Z1446 96),(R Z7360 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2647,Z4921⟩,⟨⟨(R u74 Z605 74),(R Z6622 u123 123),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1712,Z7542,Z1712,Z1712⟩,Z2891,Z5269⟩,⟨⟨Z967,Z6839,Z967,Z967⟩,⟨Z1955,Z7744,Z1955,Z1955⟩,Z3351,Z5679⟩⟩,⟨⟨⟨Z141,Z6130,Z141,Z141⟩,⟨(R u96 Z1235 96),Z7102,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2362 48),Z3764⟩,⟨⟨(R Z326 u3 3),Z6418,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1522 32),(R Z7409 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2708 113),Z4943⟩,⟨⟨(R Z692 u10 10),(R Z6712 u123 123),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u107 Z1796 107),(R Z7587 u89 89),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z3078 u58 58),Z5353⟩,⟨⟨Z1005,(R Z6876 u123 123),Z1005,Z1005⟩,⟨Z1987,Z7804,Z1987,Z1987⟩,Z3434,Z5788⟩⟩,⟨⟨⟨Z179,Z6244,Z179,Z179⟩,⟨(R u122 (R u74 Z1349 74) 122),(R Z7143 u123 123),(R u122 (R u74 Z1349 74) 122),(R u122 (R u74 Z1349 74) 122)⟩,(R u112 Z2479 112),Z3859⟩,⟨⟨Z380,(R Z6503 u89 89),Z380,Z380⟩,⟨Z1572,(R Z7459 u123 123),Z1572,Z1572⟩,Z2768,Z5021⟩,⟨⟨(R Z772 u111 111),Z6747,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1850,(R Z7688 u89 89),Z1850,Z1850⟩,Z3228,Z5388⟩,⟨⟨Z1041,(R Z6944 u123 123),Z1041,Z1041⟩,(R Z2024 u111 111),Z3501,Z5954⟩⟩⟩,⟨⟨⟨⟨Z35,Z6026,Z35,Z35⟩,⟨(R u85 Z1131 85),Z6993,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R Z2158 u10 10) u41 41),Z3619⟩,⟨⟨Z258,Z6328,Z258,Z258⟩,⟨(R (R Z1409 u89 89) u123 123),Z7331,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u122 (R u113 Z2557 113) 122),Z4787⟩,⟨⟨Z543,Z6570,Z543,Z543⟩,⟨(R u96 Z1647 96),(R Z7517 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2835,Z5195⟩,⟨⟨Z925,Z6808,Z925,Z925⟩,⟨(R u109 Z1899 109),(R (R Z7721 u89 89) u123 123),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3323,Z5564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1190 85),(R Z7066 u123 123),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u112 Z2287 112),Z3670⟩,⟨⟨(R Z297 u69 69),Z6382,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),(R Z7368 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2659,Z4925⟩,⟨⟨Z620,Z6628,Z620,Z620⟩,⟨Z1750,(R Z7555 u123 123),Z1750,Z1750⟩,(R u57 (R u49 Z2911 49) 57),Z5308⟩,⟨⟨Z972,(R Z6846 u123 123),Z972,Z972⟩,⟨Z1960,(R Z7757 u123 123),Z1960,Z1960⟩,Z3375,Z5704⟩⟩,⟨⟨⟨Z158,Z6140,Z158,Z158⟩,⟨(R u96 Z1242 96),(R Z7120 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u109 Z2377 109) 112),Z3800⟩,⟨⟨Z346,Z6432,Z346,Z346⟩,⟨(R u32 Z1533 32),Z7422,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2718 113),Z4950⟩,⟨⟨(R u74 Z702 74),Z6721,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u107 Z1809 107),Z7593,(R u107 Z1809 107),(R u107 Z1809 107)⟩,(R u57 Z3106 57),Z5360⟩,⟨⟨Z1018,Z6887,Z1018,Z1018⟩,⟨Z1996,Z7814,Z1996,Z1996⟩,Z3447,Z5813⟩⟩,⟨⟨⟨Z184,Z6262,Z184,Z184⟩,⟨Z1360,Z7158,Z1360,Z1360⟩,(R u112 Z2483 112),Z3863⟩,⟨⟨Z405,(R Z6514 u89 89),Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z7477 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2780,Z5034⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6771,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1859,(R Z7693 u89 89),Z1859,Z1859⟩,(R (R Z3262 u111 111) u123 123),Z5394⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6949,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2038 48),Z3512,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z7001,Z1148,Z1148⟩,(R u107 (R u105 Z2219 105) 107),Z3639⟩,⟨⟨Z267,(R Z6344 u123 123),Z267,Z267⟩,⟨(R u32 Z1414 32),(R Z7347 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2605 113),Z4839⟩,⟨⟨(R u107 Z548 107),Z6588,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1651 96),Z7522,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2839,Z5200⟩,⟨⟨(R Z932 u81 81),(R Z6829 u89 89),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1931,(R Z7726 u89 89),Z1931,Z1931⟩,Z3327,Z5586⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6098,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z7081,Z1199,Z1199⟩,(R u109 (R u105 Z2338 105) 109),Z3710⟩,⟨⟨Z309,(R Z6396 u123 123),Z309,Z309⟩,⟨Z1485,Z7384,Z1485,Z1485⟩,Z2673,Z4929⟩,⟨⟨(R (R Z643 u9 9) u45 45),(R Z6668 u123 123),(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R Z1761 u97 97),(R Z7566 u123 123),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u122 (R (R Z2996 u106 106) u121 121) 122),Z5318⟩,⟨⟨(R Z984 u81 81),Z6851,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1969,Z7770,Z1969,Z1969⟩,Z3394,Z5716⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6152,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1255,(R (R Z7126 u89 89) u123 123),Z1255,Z1255⟩,(R u112 Z2390 112),Z3821⟩,⟨⟨(R Z350 u69 69),Z6446,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1547 96),(R Z7438 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 (R u85 Z2726 85) 113),Z4981⟩,⟨⟨Z735,Z6734,Z735,Z735⟩,⟨Z1820,(R Z7610 u123 123),Z1820,Z1820⟩,(R u109 Z3147 109),Z5373⟩,⟨⟨Z1023,(R Z6899 u123 123),Z1023,Z1023⟩,⟨Z2007,(R Z7844 u123 123),Z2007,Z2007⟩,Z3456,Z5832⟩⟩,⟨⟨⟨Z188,(R Z6286 u123 123),Z188,Z188⟩,⟨Z1372,Z7166,Z1372,Z1372⟩,(R u113 Z2506 113),Z3875⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z6532 u89 89),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1602 96),Z7485,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2785,Z5056⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6782 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1865,(R Z7699 u89 89),Z1865,Z1865⟩,(R u48 (R u32 Z3283 32) 48),Z5453⟩,⟨⟨Z1095,(R Z6960 u89 89),Z1095,Z1095⟩,(R u48 Z2048 48),Z3531,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6058 u89 89),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1177 85),(R Z7014 u123 123),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2254 48),Z3645⟩,⟨⟨Z287,(R Z6358 u89 89),Z287,Z287⟩,⟨(R u32 Z1432 32),(R Z7352 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2626 u123 123),Z4900⟩,⟨⟨Z565,Z6606,Z565,Z565⟩,⟨(R u96 Z1655 96),Z7530,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2865,Z5213⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6834 u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1950,Z7733,Z1950,Z1950⟩,Z3335,Z5668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6118,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1219 32),(R Z7093 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R u109 Z2345 109) u111 111),Z3760⟩,⟨⟨Z316,(R Z6408 u89 89),Z316,Z316⟩,⟨(R u85 Z1512 85),(R Z7390 u123 123),(R u85 Z1512 85),(R u85 Z1512 85)⟩,Z2677,Z4935⟩,⟨⟨(R u109 Z654 109),Z6688,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u43 43),(R Z7582 u89 89),(R (R (R Z1787 u3 3) u33 33) u43 43),(R (R (R Z1787 u3 3) u33 33) u43 43)⟩,Z3006,Z5336⟩,⟨⟨Z989,Z6859,Z989,Z989⟩,⟨Z1974,(R Z7789 u123 123),Z1974,Z1974⟩,Z3427,Z5764⟩⟩,⟨⟨⟨Z174,Z6168,Z174,Z174⟩,⟨(R Z1328 u10 10),Z7133,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u48 Z2463 48),Z3828⟩,⟨⟨Z359,(R Z6498 u89 89),Z359,Z359⟩,⟨(R u96 Z1558 96),(R Z7443 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2750,Z5001⟩,⟨⟨Z761,Z6742,Z761,Z761⟩,⟨Z1834,Z7622,Z1834,Z1834⟩,(R u122 Z3189 122),Z5379⟩,⟨⟨Z1037,Z6931,Z1037,Z1037⟩,Z2015,Z3495,Z5870⟩⟩,⟨⟨⟨Z193,Z6298,Z193,Z193⟩,⟨Z1377,(R Z7296 u89 89),Z1377,Z1377⟩,(R u113 Z2549 113),Z3881⟩,⟨⟨(R (R u74 (R Z510 u73 73) 74) u106 106),Z6548,(R (R u74 (R Z510 u73 73) 74) u106 106),(R (R u74 (R Z510 u73 73) 74) u106 106)⟩,⟨(R u96 Z1606 96),Z7492,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2807,Z5078⟩,⟨⟨Z894,Z6793,Z894,Z894⟩,⟨Z1869,(R Z7704 u89 89),Z1869,Z1869⟩,(R u112 (R u96 Z3309 96) 112),Z5480⟩,⟨⟨(R u85 Z1122 85),(R Z6982 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2064 112),Z3566,Z5998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z6014,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u85 Z1128 85),(R (R Z6990 u89 89) u123 123),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u112 Z2073 112),Z3616⟩,⟨⟨(R u1 Z207 1),Z6314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1403,Z7312,Z1403,Z1403⟩,(R u113 Z2554 113),Z4769⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R Z6564 u123 123),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨(R u96 Z1644 96),(R Z7513 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2823,Z5192⟩,⟨⟨Z921,(R Z6804 u123 123),Z921,Z921⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7711 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3320,Z5548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1187 85),Z7058,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 (R u107 Z2274 107) 112),Z3665⟩,⟨⟨(R Z294 u69 69),Z6370,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),Z7361,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2648,Z4922⟩,⟨⟨(R u74 Z606 74),(R Z6623 u123 123),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1723,(R Z7544 u123 123),Z1723,Z1723⟩,Z2892,(R Z5270 u106 106)⟩,⟨⟨Z968,Z6840,Z968,Z968⟩,⟨Z1956,(R Z7746 u123 123),Z1956,Z1956⟩,Z3352,Z5686⟩⟩,⟨⟨⟨Z152,Z6132,Z152,Z152⟩,⟨(R u96 Z1236 96),(R Z7105 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2363 48),Z3793⟩,⟨⟨Z332,Z6426,Z332,Z332⟩,⟨(R u32 Z1530 32),(R Z7412 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2712 113),Z4944⟩,⟨⟨(R Z694 u10 10),Z6713,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1798,Z7589,Z1798,Z1798⟩,(R u122 Z3092 122),Z5354⟩,⟨⟨Z1015,(R Z6879 u123 123),Z1015,Z1015⟩,⟨Z1989,(R Z7806 u123 123),Z1989,Z1989⟩,Z3437,(R Z5798 u106 106)⟩⟩,⟨⟨⟨Z180,(R Z6250 u89 89),Z180,Z180⟩,⟨(R u74 Z1350 74),Z7146,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2480 112),Z3860⟩,⟨⟨Z386,(R Z6504 u89 89),Z386,Z386⟩,⟨(R u32 Z1573 32),(R Z7466 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2773,(R Z5029 u106 106)⟩,⟨⟨(R Z773 u111 111),Z6765,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1851,(R Z7689 u89 89),Z1851,Z1851⟩,Z3236,Z5389⟩,⟨⟨(R u85 Z1070 85),Z6945,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2025 u111 111),Z3503,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z6995,Z1137,Z1137⟩,(R (R (R Z2159 u10 10) u41 41) u58 58),Z3632⟩,⟨⟨Z261,Z6330,Z261,Z261⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z7343 u89 89),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,(R u113 Z2558 113),Z4790⟩,⟨⟨Z544,Z6572,Z544,Z544⟩,⟨(R u96 Z1648 96),(R Z7518 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2836,Z5196⟩,⟨⟨Z926,Z6814,Z926,Z926⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7722 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3324,Z5565⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6084,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R Z7071 u89 89),Z1191,Z1191⟩,(R u109 (R u105 Z2326 105) 109),Z3672⟩,⟨⟨(R Z298 u69 69),Z6384,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),Z7371,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2663,Z4926⟩,⟨⟨Z621,Z6654,Z621,Z621⟩,⟨Z1754,(R Z7559 u123 123),Z1754,Z1754⟩,(R u122 (R (R Z2993 u106 106) u121 121) 122),Z5309⟩,⟨⟨Z980,Z6847,Z980,Z980⟩,⟨Z1962,(R Z7764 u123 123),Z1962,Z1962⟩,Z3380,Z5706⟩⟩,⟨⟨⟨Z159,Z6146,Z159,Z159⟩,⟨(R u96 Z1244 96),(R Z7122 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u109 Z2378 109) 112),Z3810⟩,⟨⟨(R Z347 u69 69),Z6434,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1534 32),(R Z7434 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2719 113),Z4958⟩,⟨⟨(R u74 Z714 74),Z6723,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u107 Z1811 107),(R Z7595 u123 123),(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R u57 Z3112 57),Z5362⟩,⟨⟨Z1019,Z6888,Z1019,Z1019⟩,⟨Z1997,(R Z7817 u123 123),Z1997,Z1997⟩,Z3452,Z5814⟩⟩,⟨⟨⟨Z185,Z6270,Z185,Z185⟩,⟨Z1368,(R Z7161 u123 123),Z1368,Z1368⟩,(R u112 Z2484 112),Z3866⟩,⟨⟨(R u74 Z497 74),(R Z6516 u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1599 96),Z7478,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2781,Z5035⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6775,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1860,(R (R Z7695 u89 89) u123 123),Z1860,Z1860⟩,Z3264,Z5414⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6951,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,(R u48 Z2039 48),Z3527,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6046,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z7007 u123 123),Z1167,Z1167⟩,(R u107 (R u105 Z2230 105) 107),Z3641⟩,⟨⟨Z270,Z6346,Z270,Z270⟩,⟨(R u32 Z1420 32),(R Z7348 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2613 113),Z4848⟩,⟨⟨(R u107 Z557 107),(R Z6594 u123 123),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1652 96),Z7523,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2840,(R Z5201 u106 106)⟩,⟨⟨(R Z933 u81 81),(R Z6830 u89 89),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1934,(R (R Z7728 u89 89) u123 123),Z1934,Z1934⟩,Z3328,Z5597⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6100,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1209 32),(R Z7084 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u109 (R u105 Z2339 105) 109),Z3756⟩,⟨⟨Z310,Z6398,Z310,Z310⟩,⟨(R u85 Z1500 85),(R Z7386 u123 123),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2674,(R Z4930 u106 106)⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z6672,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7578 u89 89),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u122 (R (R Z2997 u106 106) u121 121) 122),Z5319⟩,⟨⟨(R Z985 u81 81),Z6852,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1971,(R Z7774 u123 123),Z1971,Z1971⟩,Z3422,Z5724⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6162 u123 123),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u57 Z1258 57),(R Z7127 u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u48 Z2409 48),Z3823⟩,⟨⟨(R Z352 u69 69),Z6448,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1549 96),(R Z7439 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2734,Z4983⟩,⟨⟨Z739,(R Z6737 u89 89),Z739,Z739⟩,⟨Z1821,Z7611,Z1821,Z1821⟩,(R Z3153 u121 121),Z5374⟩,⟨⟨Z1024,Z6900,Z1024,Z1024⟩,⟨Z2009,(R Z7848 u123 123),Z2009,Z2009⟩,Z3488,Z5834⟩⟩,⟨⟨⟨Z189,(R Z6288 u123 123),Z189,Z189⟩,⟨Z1374,(R Z7168 u123 123),Z1374,Z1374⟩,(R u113 Z2507 113),Z3876⟩,⟨⟨(R (R u74 (R Z507 u73 73) 74) u106 106),Z6534,(R (R u74 (R Z507 u73 73) 74) u106 106),(R (R u74 (R Z507 u73 73) 74) u106 106)⟩,⟨(R u96 Z1603 96),(R Z7488 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2787,Z5058⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6789,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1866,(R Z7700 u89 89),Z1866,Z1866⟩,(R u48 (R u32 Z3284 32) 48),Z5477⟩,⟨⟨Z1114,Z6961,Z1114,Z1114⟩,(R u48 Z2050 48),Z3533,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6060 u89 89),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1178 85),Z7022,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u48 Z2255 48),Z3649⟩,⟨⟨Z288,(R Z6359 u89 89),Z288,Z288⟩,⟨(R u96 Z1440 96),Z7354,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2628,Z4903⟩,⟨⟨(R Z588 u10 10),Z6610,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1656 96),(R Z7537 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2866,Z5225⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6835 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1951,Z7735,Z1951,Z1951⟩,Z3337,Z5669⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1221 32),Z7094,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2359 48),Z3761⟩,⟨⟨Z320,Z6410,Z320,Z320⟩,⟨(R Z1515 u89 89),Z7394,(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2678,Z4936⟩,⟨⟨(R u109 Z660 109),(R Z6696 u123 123),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7583 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3052,Z5337⟩,⟨⟨Z992,(R Z6861 u123 123),Z992,Z992⟩,⟨Z1975,(R Z7792 u123 123),Z1975,Z1975⟩,Z3428,Z5765⟩⟩,⟨⟨⟨Z175,Z6238,Z175,Z175⟩,⟨(R (R Z1333 u10 10) u58 58),(R Z7135 u123 123),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,(R u48 Z2471 48),Z3829⟩,⟨⟨Z360,(R Z6500 u89 89),Z360,Z360⟩,⟨(R u96 Z1559 96),Z7449,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2754,Z5004⟩,⟨⟨Z764,Z6743,Z764,Z764⟩,⟨Z1845,(R Z7625 u123 123),Z1845,Z1845⟩,(R u122 Z3191 122),Z5380⟩,⟨⟨Z1038,Z6933,Z1038,Z1038⟩,Z2016,Z3496,Z5871⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6300,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1379,(R Z7305 u123 123),Z1379,Z1379⟩,(R u122 (R u113 Z2550 113) 122),Z4734⟩,⟨⟨(R (R u74 Z511 74) u106 106),Z6550,(R (R u74 Z511 74) u106 106),(R (R u74 Z511 74) u106 106)⟩,⟨(R u96 Z1607 96),Z7493,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2810 u51 51) u53 53),Z5107⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6795 u89 89),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1870,(R Z7706 u89 89),Z1870,Z1870⟩,(R u112 (R u96 Z3310 96) 112),Z5505⟩,⟨⟨(R u85 Z1124 85),(R Z6983 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2065 112),Z3578,Z6006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6022 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1129 85),(R Z6991 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2074 112),Z3617⟩,⟨⟨(R u1 Z212 1),Z6318,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1407 u89 89),(R Z7318 u123 123),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u113 Z2555 113),Z4774⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z6566,(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨(R u96 Z1645 96),(R Z7514 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2832,Z5193⟩,⟨⟨Z922,Z6805,Z922,Z922⟩,⟨(R (R (R Z1896 u33 33) u45 45) u53 53),(R Z7718 u89 89),(R (R (R Z1896 u33 33) u45 45) u53 53),(R (R (R Z1896 u33 33) u45 45) u53 53)⟩,Z3321,Z5555⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6078,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1188 85),Z7060,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 (R u107 Z2275 107) 112),Z3666⟩,⟨⟨(R Z295 u69 69),Z6378,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),Z7362,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2651 u50 50) u51 51),Z4923⟩,⟨⟨Z616,(R Z6624 u123 123),Z616,Z616⟩,⟨(R (R Z1735 u33 33) u50 50),Z7545,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u57 (R u49 Z2904 49) 57),Z5284⟩,⟨⟨Z969,Z6842,Z969,Z969⟩,⟨Z1957,Z7747,Z1957,Z1957⟩,Z3357,(R Z5692 u106 106)⟩⟩,⟨⟨⟨Z153,Z6134,Z153,Z153⟩,⟨(R u96 Z1238 96),(R Z7118 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2364 48),Z3794⟩,⟨⟨Z333,Z6428,Z333,Z333⟩,⟨(R u32 Z1531 32),Z7419,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2713 113),(R Z4945 u106 106)⟩,⟨⟨Z695,Z6717,Z695,Z695⟩,⟨(R u107 Z1799 107),Z7591,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z3103 u123 123),Z5355⟩,⟨⟨Z1016,Z6880,Z1016,Z1016⟩,⟨Z1990,(R Z7810 u123 123),Z1990,Z1990⟩,Z3443,Z5811⟩⟩,⟨⟨⟨Z181,(R Z6252 u89 89),Z181,Z181⟩,⟨(R u122 (R u74 Z1352 74) 122),Z7147,(R u122 (R u74 Z1352 74) 122),(R u122 (R u74 Z1352 74) 122)⟩,(R u112 Z2481 112),Z3861⟩,⟨⟨Z403,(R Z6510 u89 89),Z403,Z403⟩,⟨(R u32 Z1577 32),Z7474,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2776,Z5032⟩,⟨⟨(R Z774 u111 111),(R Z6768 u89 89),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1854,(R Z7691 u89 89),Z1854,Z1854⟩,(R (R Z3260 u111 111) u123 123),(R Z5390 u106 106)⟩,⟨⟨(R u85 Z1077 85),Z6946,(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R Z2027 u111 111),Z3505,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6038,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R Z6999 u123 123),Z1140,Z1140⟩,(R (R Z2162 u10 10) u58 58),Z3633⟩,⟨⟨Z262,Z6334,Z262,Z262⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z7344 u89 89),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,(R u113 Z2602 113),Z4816⟩,⟨⟨(R u107 Z545 107),Z6578,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1649 96),(R (R Z7520 u89 89) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2837,Z5197⟩,⟨⟨(R Z930 u81 81),(R Z6816 u123 123),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1924,(R Z7723 u89 89),Z1924,Z1924⟩,Z3325,Z5581⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6086,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z7073,Z1192,Z1192⟩,(R u109 (R u105 Z2327 105) 109),Z3677⟩,⟨⟨Z300,Z6386,Z300,Z300⟩,⟨(R u96 Z1458 96),(R Z7375 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2664,Z4927⟩,⟨⟨(R Z639 u9 9),Z6656,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z7562 u123 123),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u122 (R Z2994 u121 121) 122),Z5312⟩,⟨⟨Z981,Z6848,Z981,Z981⟩,⟨Z1963,Z7765,Z1963,Z1963⟩,Z3384,Z5707⟩⟩,⟨⟨⟨Z160,Z6148,Z160,Z160⟩,⟨(R u96 Z1245 96),(R Z7123 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2388 112),Z3813⟩,⟨⟨(R Z348 u69 69),(R Z6442 u123 123),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1535 32),(R Z7435 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 (R u85 Z2720 85) 113),Z4969⟩,⟨⟨(R u74 Z715 74),(R Z6729 u123 123),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1814 u97 97),Z7596,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u109 Z3139 109),Z5363⟩,⟨⟨Z1021,(R Z6890 u89 89),Z1021,Z1021⟩,⟨Z2004,(R Z7835 u123 123),Z2004,Z2004⟩,Z3454,Z5815⟩⟩,⟨⟨⟨Z186,Z6272,Z186,Z186⟩,⟨Z1370,Z7163,Z1370,Z1370⟩,(R u112 Z2485 112),Z3868⟩,⟨⟨(R u74 Z499 74),(R Z6520 u89 89),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1600 96),(R Z7481 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2782,Z5053⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6777 u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1863,(R Z7696 u89 89),Z1863,Z1863⟩,(R u48 (R u32 Z3274 32) 48),Z5416⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6957 u123 123),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,(R u48 Z2044 48),Z3528,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1170 u21 21),Z7011,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R (R u107 Z2240 107) u111 111) u123 123),Z3642⟩,⟨⟨Z284,Z6348,Z284,Z284⟩,⟨(R u32 Z1426 32),(R Z7349 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2614 113),Z4860⟩,⟨⟨(R u107 Z558 107),(R Z6596 u123 123),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1653 96),Z7525,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2841,Z5205⟩,⟨⟨(R Z934 u81 81),(R Z6831 u89 89),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1943,(R Z7729 u89 89),Z1943,Z1943⟩,Z3331,Z5624⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6110,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1215 32),Z7085,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u109 (R u105 Z2340 105) 109),Z3758⟩,⟨⟨Z314,Z6400,Z314,Z314⟩,⟨(R u85 Z1501 85),Z7387,(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2675,Z4933⟩,⟨⟨Z647,(R Z6684 u123 123),Z647,Z647⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7579 u89 89),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u122 (R Z2998 u106 106) 122),Z5330⟩,⟨⟨(R Z986 u81 81),(R Z6854 u123 123),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1972,Z7782,Z1972,Z1972⟩,Z3424,Z5749⟩⟩,⟨⟨⟨Z172,(R Z6164 u123 123),Z172,Z172⟩,⟨Z1307,Z7129,Z1307,Z1307⟩,(R u48 Z2410 48),Z3824⟩,⟨⟨Z353,(R Z6494 u89 89),Z353,Z353⟩,⟨(R u96 Z1556 96),(R Z7440 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2748,Z4992⟩,⟨⟨Z741,Z6738,Z741,Z741⟩,⟨Z1822,Z7618,Z1822,Z1822⟩,(R Z3181 u58 58),(R Z5375 u106 106)⟩,⟨⟨Z1025,(R Z6921 u89 89),Z1025,Z1025⟩,⟨Z2010,(R Z7851 u123 123),Z2010,Z2010⟩,Z3489,Z5837⟩⟩,⟨⟨⟨Z191,Z6292,Z191,Z191⟩,⟨Z1375,(R Z7172 u123 123),Z1375,Z1375⟩,(R u113 Z2511 113),Z3878⟩,⟨⟨(R (R u74 (R Z508 u73 73) 74) u106 106),Z6536,(R (R u74 (R Z508 u73 73) 74) u106 106),(R (R u74 (R Z508 u73 73) 74) u106 106)⟩,⟨(R u96 Z1604 96),(R Z7490 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2795,Z5064⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6791 u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1867,(R Z7701 u89 89),Z1867,Z1867⟩,(R u112 (R u96 Z3300 96) 112),Z5478⟩,⟨⟨(R Z1116 u21 21),Z6966,(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u112 Z2058 112),Z3536,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R Z7025 u123 123),Z1181,Z1181⟩,(R u48 Z2259 48),Z3651⟩,⟨⟨Z289,Z6362,Z289,Z289⟩,⟨(R u96 Z1444 96),Z7356,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2645,Z4904⟩,⟨⟨(R Z591 u10 10),Z6616,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1657 96),Z7538,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2887,Z5249⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6837 u89 89) u123 123),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1953,(R Z7739 u123 123),Z1953,Z1953⟩,Z3339,Z5671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6126 u89 89),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1229 96),(R Z7096 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2360 48),Z3762⟩,⟨⟨(R Z321 u3 3),Z6412,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1520 32),(R Z7397 u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2679,Z4940⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6700,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51),(R Z7584 u89 89),(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51)⟩,(R Z3075 u58 58),Z5342⟩,⟨⟨Z993,Z6869,Z993,Z993⟩,⟨Z1976,(R Z7796 u123 123),Z1976,Z1976⟩,Z3430,Z5785⟩⟩,⟨⟨⟨Z176,Z6240,Z176,Z176⟩,⟨(R u74 Z1347 74),Z7136,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2477 112),Z3830⟩,⟨⟨Z377,(R Z6501 u89 89),Z377,Z377⟩,⟨(R u96 Z1560 96),(R Z7451 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2757 u50 50) u53 53),Z5013⟩,⟨⟨Z767,Z6744,Z767,Z767⟩,⟨Z1847,(R Z7628 u123 123),Z1847,Z1847⟩,Z3208,Z5381⟩,⟨⟨Z1039,(R Z6935 u89 89),Z1039,Z1039⟩,Z2019,Z3498,Z5872⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6306 u89 89),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1380,Z7306,Z1380,Z1380⟩,(R u113 Z2551 113),Z4742⟩,⟨⟨Z512,Z6552,Z512,Z512⟩,⟨(R u32 Z1633 32),Z7496,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2813 u51 51) u53 53),Z5137⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6796,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1871,(R Z7707 u89 89),Z1871,Z1871⟩,Z3317,Z5508⟩,⟨⟨(R u85 Z1125 85),(R Z6984 u89 89),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u112 Z2067 112),Z3613,Z6008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R Z6024 u123 123),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1130 85),Z6992,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u112 Z2076 112),Z3618⟩,⟨⟨Z247,Z6326,Z247,Z247⟩,⟨(R (R Z1408 u89 89) u123 123),Z7324,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u122 (R u113 Z2556 113) 122),Z4775⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z6568,(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨(R u96 Z1646 96),(R Z7516 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2834,Z5194⟩,⟨⟨Z923,(R Z6807 u89 89),Z923,Z923⟩,⟨(R (R (R Z1897 u33 33) u45 45) u53 53),(R Z7719 u89 89),(R (R (R Z1897 u33 33) u45 45) u53 53),(R (R (R Z1897 u33 33) u45 45) u53 53)⟩,Z3322,Z5562⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6080,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1189 85),Z7063,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u112 Z2286 112),Z3668⟩,⟨⟨(R Z296 u69 69),Z6380,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),Z7364,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2652 u50 50) u51 51),Z4924⟩,⟨⟨Z618,Z6626,Z618,Z618⟩,⟨(R (R Z1736 u33 33) u50 50),Z7552,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u57 (R u49 Z2908 49) 57),Z5307⟩,⟨⟨Z970,Z6844,Z970,Z970⟩,⟨Z1959,Z7754,Z1959,Z1959⟩,Z3359,Z5702⟩⟩,⟨⟨⟨Z154,Z6138,Z154,Z154⟩,⟨(R u96 Z1241 96),(R Z7119 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u109 Z2376 109) 112),Z3799⟩,⟨⟨Z336,Z6430,Z336,Z336⟩,⟨(R u32 Z1532 32),(R Z7421 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 (R u85 Z2714 85) 113),Z4949⟩,⟨⟨(R Z697 u10 10),(R Z6720 u89 89),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u107 Z1800 107),Z7592,(R u107 Z1800 107),(R u107 Z1800 107)⟩,Z3105,Z5359⟩,⟨⟨Z1017,(R Z6883 u123 123),Z1017,Z1017⟩,⟨Z1993,(R Z7813 u123 123),Z1993,Z1993⟩,Z3446,Z5812⟩⟩,⟨⟨⟨Z183,Z6258,Z183,Z183⟩,⟨(R u122 (R u74 Z1353 74) 122),(R Z7150 u123 123),(R u122 (R u74 Z1353 74) 122),(R u122 (R u74 Z1353 74) 122)⟩,(R u112 Z2482 112),Z3862⟩,⟨⟨Z404,(R Z6512 u89 89),Z404,Z404⟩,⟨(R u32 Z1578 32),Z7475,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2779,Z5033⟩,⟨⟨(R Z775 u111 111),Z6769,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1857,(R Z7692 u89 89),Z1857,Z1857⟩,(R Z3261 u111 111),Z5393⟩,⟨⟨(R u85 Z1083 85),(R Z6948 u89 89),(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R Z2028 u111 111),Z3506,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6040,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,Z7000,Z1147,Z1147⟩,(R u107 (R u105 Z2217 105) 107),Z3635⟩,⟨⟨Z263,(R Z6342 u123 123),Z263,Z263⟩,⟨Z1413,(R Z7345 u89 89),Z1413,Z1413⟩,(R u113 Z2604 113),Z4818⟩,⟨⟨(R u107 Z547 107),Z6580,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 Z1650 96),(R Z7521 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2838,Z5198⟩,⟨⟨(R Z931 u81 81),Z6817,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1930,(R (R Z7725 u89 89) u123 123),Z1930,Z1930⟩,Z3326,Z5583⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6094 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R Z7080 u123 123),Z1193,Z1193⟩,(R u109 (R u105 Z2328 105) 109),Z3708⟩,⟨⟨Z308,(R Z6394 u123 123),Z308,Z308⟩,⟨Z1466,Z7383,Z1466,Z1466⟩,Z2670,Z4928⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z6660,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7563,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u122 (R (R Z2995 u106 106) u121 121) 122),Z5317⟩,⟨⟨(R Z983 u81 81),Z6850,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1968,(R Z7768 u123 123),Z1968,Z1968⟩,Z3385,Z5709⟩⟩,⟨⟨⟨Z161,Z6150,Z161,Z161⟩,⟨(R u96 Z1247 96),(R Z7124 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2389 112),Z3816⟩,⟨⟨(R Z349 u69 69),(R Z6444 u123 123),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1546 96),(R Z7436 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 (R u85 Z2725 85) 113),Z4971⟩,⟨⟨Z721,Z6730,Z721,Z721⟩,⟨Z1818,(R Z7603 u123 123),Z1818,Z1818⟩,(R u109 Z3141 109),Z5365⟩,⟨⟨Z1022,Z6893,Z1022,Z1022⟩,⟨Z2006,(R Z7842 u123 123),Z2006,Z2006⟩,Z3455,Z5816⟩⟩,⟨⟨⟨Z187,Z6276,Z187,Z187⟩,⟨Z1371,(R Z7165 u123 123),Z1371,Z1371⟩,(R u112 (R Z2487 u111 111) 112),Z3874⟩,⟨⟨(R u74 Z502 74),(R (R Z6528 u89 89) u123 123),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1601 96),(R Z7484 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2783,Z5055⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6778,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1864,(R Z7697 u89 89),Z1864,Z1864⟩,(R u48 (R u32 Z3280 32) 48),Z5417⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6958,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,(R u48 Z2045 48),Z3530,(R Z5986 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1175 85),Z7012,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2242,Z3644⟩,⟨⟨Z285,Z6350,Z285,Z285⟩,⟨(R u32 Z1431 32),(R (R Z7351 u89 89) u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2617 113),Z4875⟩,⟨⟨(R Z559 u73 73),Z6600,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1654 96),(R Z7529 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2862,Z5212⟩,⟨⟨Z936,(R Z6833 u89 89),Z936,Z936⟩,⟨Z1946,(R (R Z7732 u89 89) u123 123),Z1946,Z1946⟩,Z3333,Z5649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6114,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1218 32),Z7087,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u109 Z2341 109),Z3759⟩,⟨⟨Z315,(R Z6406 u89 89),Z315,Z315⟩,⟨(R u85 Z1507 85),Z7388,(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2676,Z4934⟩,⟨⟨(R u109 Z648 109),Z6686,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1765,(R Z7580 u89 89),Z1765,Z1765⟩,(R u57 Z3000 57),Z5332⟩,⟨⟨(R Z988 u81 81),Z6857,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1973,(R Z7785 u123 123),Z1973,Z1973⟩,Z3425,Z5760⟩⟩,⟨⟨⟨Z173,Z6166,Z173,Z173⟩,⟨Z1312,Z7131,Z1312,Z1312⟩,(R u48 Z2462 48),Z3826⟩,⟨⟨Z354,(R Z6496 u89 89),Z354,Z354⟩,⟨(R u96 Z1557 96),(R (R Z7442 u89 89) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2749,Z4994⟩,⟨⟨Z742,Z6740,Z742,Z742⟩,⟨Z1828,(R Z7621 u123 123),Z1828,Z1828⟩,(R Z3184 u58 58),Z5378⟩,⟨⟨Z1036,Z6924,Z1036,Z1036⟩,Z2013,Z3491,(R Z5849 u106 106)⟩⟩,⟨⟨⟨Z192,Z6294,Z192,Z192⟩,⟨Z1376,Z7294,Z1376,Z1376⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3880⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u106 106),Z6538,(R (R u74 (R Z509 u73 73) 74) u106 106),(R (R u74 (R Z509 u73 73) 74) u106 106)⟩,⟨(R u96 Z1605 96),Z7491,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2797,Z5076⟩,⟨⟨Z883,Z6792,Z883,Z883⟩,⟨Z1868,(R (R Z7703 u89 89) u123 123),Z1868,Z1868⟩,(R u112 (R u96 Z3306 96) 112),Z5479⟩,⟨⟨Z1121,Z6967,Z1121,Z1121⟩,(R u112 Z2061 112),Z3564,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6064,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1185 85),(R Z7036 u123 123),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2261 48),Z3661⟩,⟨⟨Z292,Z6364,Z292,Z292⟩,⟨(R u96 Z1445 96),Z7358,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2646,Z4911⟩,⟨⟨(R u74 Z593 74),(R Z6621 u123 123),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1658 96),Z7540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2890,Z5257⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6838 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1954,Z7740,Z1954,Z1954⟩,Z3341,Z5676⟩⟩,⟨⟨⟨Z139,(R Z6128 u89 89),Z139,Z139⟩,⟨(R u96 Z1232 96),Z7099,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2361 48),Z3763⟩,⟨⟨(R Z322 u3 3),Z6414,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1521 32),(R Z7400 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2680,Z4942⟩,⟨⟨Z671,(R Z6710 u123 123),Z671,Z671⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),(R (R Z7586 u89 89) u123 123),(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51)⟩,Z3077,Z5344⟩,⟨⟨Z999,(R Z6872 u123 123),Z999,Z999⟩,⟨Z1977,Z7803,Z1977,Z1977⟩,Z3433,Z5787⟩⟩,⟨⟨⟨Z177,Z6242,Z177,Z177⟩,⟨(R u122 Z1348 122),Z7137,(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u112 Z2478 112),Z3854⟩,⟨⟨Z379,(R Z6502 u89 89),Z379,Z379⟩,⟨(R u96 Z1561 96),Z7452,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2759 u50 50) u53 53),Z5018⟩,⟨⟨Z771,(R Z6746 u123 123),Z771,Z771⟩,⟨Z1848,(R Z7632 u123 123),Z1848,Z1848⟩,Z3222,Z5386⟩,⟨⟨Z1040,Z6942,Z1040,Z1040⟩,Z2022,Z3500,Z5930⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6308 u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R Z7309 u89 89),Z1382,Z1382⟩,(R u113 Z2552 113),Z4751⟩,⟨⟨Z518,Z6554,Z518,Z518⟩,⟨(R u32 Z1642 32),Z7500,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2819,Z5164⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6797,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1892 u33 33) u45 45) u53 53),(R Z7708 u89 89),(R (R (R Z1892 u33 33) u45 45) u53 53),(R (R (R Z1892 u33 33) u45 45) u53 53)⟩,Z3318,Z5543⟩,⟨⟨(R u85 Z1126 85),(R Z6986 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2070 112),Z3614,Z6010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20881 ok20881)
