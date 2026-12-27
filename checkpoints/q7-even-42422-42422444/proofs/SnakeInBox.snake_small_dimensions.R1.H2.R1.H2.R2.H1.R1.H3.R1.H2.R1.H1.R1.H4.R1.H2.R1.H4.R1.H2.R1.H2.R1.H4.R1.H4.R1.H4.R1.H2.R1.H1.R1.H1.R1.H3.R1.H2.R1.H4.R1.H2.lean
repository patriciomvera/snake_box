import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s29633 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 9371927866530652176424) (lf 11611234445) (lf 11611234445)) (node (lf 13758980237) (lf 1157540566511796298) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 7748371185964799000602) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 9371864826031473524794) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 8781532961585907662860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 882798996593606698) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 6862900447727854010392) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260044443) (lf 9298239996915272777818) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 1044946173754671178) (lf 138003542139083) (lf 138003542139083)) (node (lf 13946306041455445885018) (lf 9224480037820018114642) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 95119098552453) (lf 9150539909450900865052) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 11409825834) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 90170288537626) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 9371765740242601426990) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065200842) (lf 1157560360137310318) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980418765) (lf 7748515301152875118618) (lf 16980418765) (lf 16980418765))) (node (node (lf 1225023082331373585) (lf 900827138327379996) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1499191) (lf 9372062984415078187066) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 693635716005183508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513108) (lf 1044950573411795026) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618172539944263826) (lf 6198817663272125448220) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091067) (lf 9396297740) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (lf 14020102025499227619388)) (node (node (lf 1333096279248805924) (lf 6862999530218191224862) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 125908377247941) (lf 1157540563290570778) (lf 125908377247941) (lf 125908377247941)) (node (lf 2900074) (lf 127554355527716) (lf 2900074) (lf 2900074)) (lf 3473693))) (node (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 9372026949020989390894) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 9224038646573628030988) (lf 16174948559) (lf 16174948559)) (node (lf 69826438094895) (lf 1071947981786038308) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 9298276015816687157320) (lf 8120639529) (lf 8120639529)) (node (lf 135254830153943) (lf 15973073006) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204444672183) (lf 8560199070791429079082) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386137229) (lf 6862945485923151052828) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 90170759168036) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 7748371182666264117268) (lf 16980353237) (lf 16980353237)) (lf 140204578824415)) (node (node (lf 15637881001) (lf 8043681222930297585694) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035269) (lf 93469629751338) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 115460130095146) (lf 16443547813) (lf 16443547813)) (lf 3195179))) (node (node (node (lf 86321394720907) (lf 3211639) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 8781343810401557757964) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161131920359472) (lf 7748542328248197529636) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117110136283269) (lf 8043492064049366286352) (lf 117110136283269) (lf 117110136283269)) (node (lf 67624193450011) (lf 9372026966613175435342) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885013) (lf 1107975677817045028) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 7748542345840383574084) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 7379535384781250838556) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 91270270844948) (lf 1056825) (lf 1056825)) (node (lf 17114587355) (lf 7748398204264028389396) (lf 17114587355) (lf 17114587355)) (lf 3252619)) (node (node (lf 1053944579064430763) (lf 9297996775047603634216) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8043708269824413548682) (lf 1157532867782803498) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621449384) (lf 135253487173706) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 7600842279266732589100) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 1157560357721391178) (lf 14832738445) (lf 14832738445)) (node (lf 15772246187) (lf 882796796765044762) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387275) (lf 3473789) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622741) (lf 8043735281518988918842) (lf 12416622741) (lf 12416622741)) (node (lf 121510330785989) (lf 8560199054298754662412) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 1107978977962541098) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421711769747) (lf 9150395792063801491480) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124077) (lf 9372081016405773746266) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1126010967047487562) (lf 138003676356811) (lf 138003676356811)) (lf 140204713140467)) (node (node (lf 1026919682631073957) (lf 9298140883638609985564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663171) (lf 17248632906) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 111061009776666) (lf 2105567) (lf 2105567)) (lf 3326229))) (node (node (node (lf 11342651537) (lf 3473761) (lf 11342651537) (lf 11342651537)) (node (lf 131403384971407) (lf 8855337970971087274030) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 1126035157578367094) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063198040268) (lf 8781596019677272358938) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 11879456911) (lf 1080971123422527516) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669479) (lf 9150512912042392404040) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 945837295138390036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1126015366704611410) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 6715326497336932417564) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1157532865769537548) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 130851816718356) (lf 6241869853) (lf 6241869853)) (lf 16980599029)) (node (node (lf 101716168335525) (lf 8043600158137004769310) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 1157560354500165658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 137449960325156) (lf 1990891) (lf 1990891)) (lf 3440927))) (node (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 7583703085) (lf 8043618184630142189620) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 93467883945996) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 7748398213060121411620) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516071190675) (lf 1135024766928781398) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 9371900864724097204300) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 738675010813853722) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 9224281857446180896810) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615939724) (lf 8043555121041219354652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 141300398669892) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 9076536755975767752724) (lf 1826911) (lf 1826911)) (lf 9445881521099197104318)) (node (node (lf 58827026571307) (lf 8855419026968287068190) (lf 58827026571307) (lf 58827026571307)) (node (lf 15638012101) (lf 141300801519690) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 135251339690026) (lf 66528037642281) (lf 66528037642281)) (lf 3391789))) (node (node (node (lf 112710479093899) (lf 3408249) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953269) (lf 9371783759039157452854) (lf 16308953269) (lf 16308953269)) (node (lf 8929188018558074372242) (lf 765703205513674764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175145169) (lf 9076707901557701165092) (lf 16175145169) (lf 16175145169))) (node (node (lf 7822230218758660702340) (lf 7822230214356251344912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845873339) (lf 9371909876321398472788) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 127554490056808) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 9224444001326417690692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319071) (lf 8043618171436002656284) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 1157532866306408468) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 9224137730163476873236) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 1417261) (lf 7896107275837910876200) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1157555957527330858) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 134154512400466) (lf 1925227) (lf 1925227)) (lf 3227973)))) (node (node (node (node (lf 1220741) (lf 3195219) (lf 1220741) (lf 1220741)) (node (lf 61026184060971) (lf 8043618180232095678508) (lf 61026184060971) (lf 61026184060971)) (node (lf 6375989323) (lf 1157559258746617938) (lf 6375989323) (lf 6375989323)) (node (lf 16980467885) (lf 1071947981114949658) (lf 16980467885) (lf 16980467885))) (node (node (lf 783713206245908618) (lf 3383707) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443220149) (lf 9371909862027747311674) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319253) (lf 8560235083095773691916) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 1098986072358944836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407060603019) (lf 7822338305145354944536) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094074909) (lf 88520082333708) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 1108016359747272814) (lf 138003407855771) (lf 138003407855771)) (lf 9372081034555501134010)) (node (node (lf 100617059377319) (lf 9372062967922403770396) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 15973228654) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 134150754304026) (lf 2105565) (lf 2105565)) (lf 3490073))) (node (node (node (lf 92369178460292) (lf 3162467) (lf 92369178460292) (lf 92369178460292)) (node (lf 131404458745999) (lf 7896134300734210031662) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 91268995710988) (lf 5436448841) (lf 5436448841)) (node (lf 1135035764260307116) (lf 9224443978236673507354) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 9150539933640156676168) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667603) (lf 10335928346) (lf 7986667603) (lf 7986667603)) (node (lf 66528440148023) (lf 1126030759867400302) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 1157555955514064908) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 6272586620770541846548) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 128104984289447) (lf 7600896314765679738910) (lf 128104984289447) (lf 128104984289447)) (node (lf 647241) (lf 882795697723179044) (lf 647241) (lf 647241)) (node (lf 1908965) (lf 14094221394) (lf 1908965) (lf 1908965)) (lf 3260709))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 9371864822732938641460) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 127552744914956) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 9224137738959569895460) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283283) (lf 1144050657881211000) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 9372081008709192351820) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 1107970180258906138) (lf 8120901705) (lf 8120901705)) (node (lf 1144050111280234678) (lf 9224317886243199926314) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551960982613844549658) (lf 6862999529118679597084) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325151) (lf 141303217242222) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 945847191145693204) (lf 6376087583) (lf 6376087583)) (lf 1056893)) (node (node (lf 1342130966965354539) (lf 9372026940224896368670) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033081294923) (lf 141301338390610) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 130855037943876) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391797))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308953235) (lf 9371900852629469298742) (lf 16308953235) (lf 16308953235)) (node (lf 64327135158341) (lf 1044926382411153420) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 9002956954059747770404) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774804) (lf 9371864802941729341456) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325099) (lf 9150566962934502342742) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 137450094706810) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 9224416983027188301898) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1157555956050935828) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 9076707892761608142868) (lf 778333) (lf 778333)) (lf 3178765)) (node (node (lf 97318390292645) (lf 9150512894450206359592) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493458444) (lf 1157562554597195818) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255266891) (lf 134155988795496) (lf 8255266891) (lf 8255266891)) (lf 3211591)))) (node (node (node (node (lf 11074117765) (lf 3342675) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221931) (lf 9372026947921477763116) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858300559) (lf 1157559260223012968) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175112365) (lf 8560054946807259938842) (lf 16175112365) (lf 16175112365))) (node (node (lf 927837191354310794) (lf 963877532842246168) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702591025317) (lf 9371927876426256826426) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 9076842996352382992396) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 1044946175365283914) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073901723) (lf 9298113859841822457880) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 134151224172660) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 84672327663636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 12215238823) (lf 6862963501421172195358) (lf 12215238823) (lf 12215238823)) (node (lf 117111747322053) (lf 17248993398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 93469494558756) (lf 1777825) (lf 1777825)) (lf 3293467))) (node (node (node (lf 109962438312080) (lf 3309923) (lf 109962438312080) (lf 109962438312080)) (node (lf 8781505959783715651726) (lf 9298086850338686091310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 747678911399362572) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574799) (lf 882796797436133412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 963880284506996808) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9298122893429356281928) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101266) (lf 13154500676) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684415537855774774) (lf 9002893906963499352106) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736230924) (lf 8855148809891132719132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 1157562552583929868) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9224065672569438814228) (lf 14832853197) (lf 14832853197)) (lf 115457138711704186634616894)) (node (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1157552658589745188) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 16510140534) (lf 2007269) (lf 2007269)) (lf 3424553))) (node (node (node (lf 1206988891270283277) (lf 3277173) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879686313) (lf 8855392017465150701620) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 137448349712396) (lf 185823505580115) (lf 185823505580115)) (node (lf 62129856913489) (lf 8781532974780047196196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 6862891436130552741904) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 9371909873022863589454) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 882795696448110628) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393785) (lf 9076870034442821681194) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 999903581619609754) (lf 9297969746852769595420) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499769) (lf 141304022548602) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 1107976777731325972) (lf 6375989279) (lf 6375989279)) (lf 2105597)) (node (node (lf 102815948431499) (lf 8855220874082240544808) (lf 102815948431499) (lf 102815948431499)) (node (lf 1486246157188972619) (lf 135251071254561) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803241) (lf 115462277578826) (lf 136905372803241) (lf 136905372803241)) (lf 3408193))) (node (node (node (lf 112711552835717) (lf 3244411) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053122248850) (lf 9372062982216054931510) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327672045637) (lf 1125991175703969804) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023667) (lf 9003083054849314373668) (lf 2023667) (lf 2023667))) (node (node (lf 14563877013) (lf 9372080975723843518480) (lf 14563877013) (lf 14563877013)) (node (lf 138001528610971) (lf 9372026971011221946454) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694811) (lf 1071950179332898858) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732002907) (lf 9224480033421971603530) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 160531650773029) (lf 8043708243428550230044) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 17248239642) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 9003056024455457079316) (lf 761937) (lf 761937)) (lf 3375377)) (node (node (lf 95119232770189) (lf 8855401018067335692328) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1157555959272161348) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056427) (lf 137454926381166) (lf 2056427) (lf 2056427)) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 9372026945722454507560) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 1157552661139882058) (lf 14027432133) (lf 14027432133)) (node (lf 16040943787) (lf 8781388854094412939290) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11363716799950966136852) (lf 8855364999165921312826) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530437) (lf 9076680866765797359628) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 945849391376908330) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9372026973210245202010) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139035) (lf 1071967771518943306) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946306041455445884986) (lf 9224444021117626990696) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 125905692598437) (lf 9298113862040845713436) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105505) (lf 17248370730) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 11141333018) (lf 1827037) (lf 1827037)) (lf 3522833))) (node (node (node (lf 11342585989) (lf 3375457) (lf 11342585989) (lf 11342585989)) (node (lf 131403384971431) (lf 7600896323561772761134) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480378728590) (lf 1157562559160598638) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980418733) (lf 8781532969282489057306) (lf 16980418733) (lf 16980418733))) (node (node (lf 10035389090458612408332) (lf 927848736091652124) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 170428463513655) (lf 9371864833728054919240) (lf 170428463513655) (lf 170428463513655)) (node (lf 8117540287063797563540) (lf 91269398380564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618513076) (lf 1071972171176067154) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8043618172539944263818) (lf 6346391615862070296604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685058221) (lf 141298385387532) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 111060607123476) (lf 6241869909) (lf 6241869909)) (lf 114852675792889672658288700)) (node (node (lf 1333122668064800809) (lf 7822230222052832739358) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 117111747289221) (lf 1157552657918656538) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349)) (lf 3490077))) (node (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 9372062977818008420398) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 84671790792716) (lf 14027448465) (lf 14027448465)) (node (lf 13503584176538449985582) (lf 1107976778805067812) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1243039678521868309) (lf 963886881576763476) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639513) (lf 9372062992111659581512) (lf 8120639513) (lf 8120639513)) (node (lf 135254830145746) (lf 16375726196) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775308983) (lf 8781559999676346351658) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6936696433977169445004) (lf 8043537106642709839900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325087) (lf 17248338062) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 8560027921910960783380) (lf 14832803997) (lf 14832803997)) (lf 140204578824383)) (node (node (lf 8560118009301034123428) (lf 8043699237328807100446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 141298654036010) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 127554758180906) (lf 15369543845) (lf 15369543845)) (lf 3244331))) (node (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 9372062981116543303732) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 9224065668171392303116) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 8560199067492894195748) (lf 16175194345) (lf 16175194345))) (node (node (lf 6641530511650192507012) (lf 7822194185559232315408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 67623924883483) (lf 9372062995410194464846) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 107763280756804) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554793) (lf 9224281871739832057924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 7527109337371195686940) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 141298385453076) (lf 1056817) (lf 1056817)) (node (lf 14967070879) (lf 8781415872393642328084) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 1053937981860438154) (lf 9371783751342576058408) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634004080183119200394) (lf 1157536166317735978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992018976014504) (lf 137452510462026) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 8855220876281263800364) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 1157562556744679498) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161549) (lf 909818394529316890) (lf 16175161549) (lf 16175161549))) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443187381) (lf 8043744288718243676218) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785941) (lf 8781559983183671934988) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407239156768820) (lf 945863685028069444) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 102814874558611) (lf 9297969744653746339864) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 9372063014101892137072) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1098993767329726546) (lf 122610245001371) (lf 122610245001371)) (lf 139105067032763)) (node (node (lf 1026915284316102788) (lf 9371927859933582409756) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1728707) (lf 14094180434) (lf 1728707) (lf 1728707)) (node (lf 1826977) (lf 115459056353306) (lf 1826977) (lf 1826977)) (lf 3408153))) (node (node (node (lf 13490135185) (lf 3490145) (lf 13490135185) (lf 13490135185)) (node (lf 105015105872015) (lf 9150485876150976970798) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 1157562559697469558) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063198040236) (lf 9076743924857162055706) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 7674638256168252850316) (lf 878304192522305566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 9371873840927309676616) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834291348) (lf 1044916486940721172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040562678857908) (lf 1108013062823002216) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15944730714125) (lf 6862900449926877265948) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 909815644810723340) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 134150351650836) (lf 6241820749) (lf 6241820749)) (lf 139105067245789)) (node (node (lf 11342766245) (lf 9371765731446508404766) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 1157562553523453978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 11409866794) (lf 1925315) (lf 1925315)) (lf 3490079))) (node (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 3288670225) (lf 7600959377255090946100) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 107761535320076) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 8560054952304818077732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235091) (lf 1144031966183538774) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 9371927886321861476428) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 765696608578125850) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371822294) (lf 8781596028473365381162) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8117414157133615890572) (lf 9297933718055750565916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325175) (lf 141300801323082) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 765703206050545684) (lf 6376087639) (lf 6376087639)) (lf 9445881518900173848766)) (node (node (lf 1342104577880981547) (lf 9150566932148176764958) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15638077641) (lf 115459861659681) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 137450362978346) (lf 62129453998121) (lf 62129453998121)) (lf 3457325))) (node (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840467) (lf 9371846809433940754486) (lf 12550840467) (lf 12550840467)) (node (lf 8929206032956583854226) (lf 882796795825520652) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445818464106941382832) (lf 9224281854147646013476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7822230220957683957892) (lf 9371765723749927010320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916399583387) (lf 9150666041026793046100) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 130853024940142) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 9224480030123436720196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157536164841340948) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 8781532965983954173972) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 24741897609229) (lf 9371846801737359360040) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 1098971778372239402) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255299691) (lf 135254024044626) (lf 8255299691) (lf 8255299691)) (lf 3260741)))) (node (node (node (node (lf 1351813) (lf 3227987) (lf 1351813) (lf 1351813)) (node (lf 61027123585067) (lf 7822338316140471222316) (lf 61027123585067) (lf 61027123585067)) (node (lf 7449731147) (lf 1126015366369067090) (lf 7449731147) (lf 7449731147)) (node (lf 15772262573) (lf 1107976778133979162) (lf 15772262573) (lf 15772262573))) (node (node (lf 927828394321764490) (lf 3473791) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12148056213) (lf 8855419042361449857082) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771141) (lf 8781596011980690964492) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 1107993271613702212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120409073885339) (lf 9371864807339775852568) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107765) (lf 1319041) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 1126030758256787566) (lf 138003407790235) (lf 138003407790235)) (lf 9372081034554964132026)) (node (node (lf 100067236446375) (lf 9372080982320913285148) (lf 100067236446375) (lf 100067236446375)) (node (lf 178125984563269) (lf 17248927854) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 135250265948186) (lf 1810593) (lf 1810593)) (lf 3522841))) (node (node (node (lf 109961364504708) (lf 3195235) (lf 109961364504708) (lf 109961364504708)) (node (lf 7010555477762724118670) (lf 8043708253324154880046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965261) (lf 765690011374141452) (lf 7583965261) (lf 7583965261)) (node (lf 1135039062795190444) (lf 9076897047244492931098) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1269907) (lf 963877534318641198) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 8043744296414825070664) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7986733143) (lf 11007016996) (lf 7986733143) (lf 7986733143)) (node (lf 1684415537923154006) (lf 7453367404769078444074) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 51129237069837) (lf 7822131141761518780444) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 1098966829160628236) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 7453178241490100633620) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 12416524455) (lf 7822257243650597011486) (lf 12416524455) (lf 12416524455)) (node (lf 712777) (lf 1157532867380150308) (lf 712777) (lf 712777)) (node (lf 16443580645) (lf 15570616424) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 7822347327737772490804) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 130851279847436) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 7453367401470543560740) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321931657349) (lf 1144052856904466556) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 8043744299713359953998) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 1125984578768420890) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 8781695107665167712298) (lf 2039929) (lf 2039929))) (node (node (lf 1288081174635479071) (lf 7822230220953321111580) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 516157) (lf 134151224279156) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1044926382948024340) (lf 8523604055) (lf 8523604055)) (lf 1056889)) (node (node (lf 1342130966965370923) (lf 9372062969021915398174) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12175328519692063703115) (lf 141302814785640) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361843598065704) (lf 134153572876356) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424565))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308986003) (lf 9371909859828724056118) (lf 16308986003) (lf 16308986003)) (node (lf 46734814781461) (lf 1071947980175425548) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007283) (lf 9076743930354720194596) (lf 2007283) (lf 2007283))) (node (node (lf 1261056277933719577) (lf 9371873810140984098832) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325083) (lf 9298140915524447191126) (lf 12819325083) (lf 12819325083)) (node (lf 67626341195803) (lf 882798994982993962) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979499) (lf 9076870052035007725642) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29140078370853) (lf 7822338307344378200092) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 1157559254585868308) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 9224281845351552991252) (lf 778329) (lf 778329)) (lf 3244301)) (node (node (lf 97318390292621) (lf 9371873823335123632168) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493409292) (lf 1157536168062566468) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8255266859) (lf 137454523727976) (lf 8255266859) (lf 8255266859)) (lf 3293511)))) (node (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 9372062976718496792620) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491851) (lf 1157560359734657128) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980517069) (lf 9076563780872066908186) (lf 16980517069) (lf 16980517069))) (node (node (lf 1187857) (lf 878288799225069596) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 9298239979323086733370) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 9224416948942327840780) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 1071967773129556042) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073868939) (lf 9372026936926361485336) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 137449759055994) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 90169885884436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727732084829)) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 16778535034) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 107763145932836) (lf 2105553) (lf 2105553)) (lf 3326235))) (node (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 9371873826633658515502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 7453151215494289850380) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574767) (lf 909818395200405540) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 1117002671837872200) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 9371909869724328706120) (lf 3825639449) (lf 3825639449)) (node (lf 122060287959250) (lf 13557153866) (lf 122060287959250) (lf 122060287959250)) (node (lf 140204444672243) (lf 9076680883258471776298) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86322065875085) (lf 9150296715071022415900) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 1319054) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 6272631656766815633428) (lf 16980353243) (lf 16980353243)) (lf 115457138711704186097745982)) (node (node (lf 128104984289445) (lf 9150422816960100646942) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416069) (lf 1157555957124677668) (lf 5436416069) (lf 5436416069)) (node (lf 1876165) (lf 16778575994) (lf 1876165) (lf 1876165)) (lf 3457321))) (node (node (node (lf 1207006483456327693) (lf 3309941) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879686289) (lf 9150539922645040398388) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 747682209934295052) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129856913457) (lf 9002893903664964468772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 7822122127965194256400) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232283) (lf 8855419053356566134862) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 909817294212382756) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943288) (lf 9224443987032766529578) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104910) (lf 6863008536317934354460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 10805739540) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1125991176240840724) (lf 8523603999) (lf 8523603999)) (lf 2105593)) (node (node (lf 102816082649227) (lf 9150368779262130241576) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 135251071344758) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 127556905664586) (lf 132506789159081) (lf 132506789159081)) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3277179) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390684306) (lf 9372080996614564446262) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135043605) (lf 8781415867995595816972) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 9076870031144286797860) (lf 16846315731) (lf 16846315731))) (node (node (lf 972878685320454292) (lf 5829873772398985314328) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12550758555) (lf 9298276023513268551766) (lf 12550758555) (lf 12550758555)) (node (lf 67626072629275) (lf 1098971777097170986) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732002875) (lf 9076843034835289964626) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 160532187643941) (lf 9371873816738053865500) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 11007172644) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 9224416953340374351892) (lf 729169) (lf 729169)) (lf 3408145)) (node (node (lf 11611234469) (lf 9150548923247225389096) (lf 11611234469) (lf 11611234469)) (node (lf 13758980293) (lf 1157559257807093828) (lf 13758980293) (lf 13758980293)) (node (lf 1925323) (lf 137455463252086) (lf 1925323) (lf 1925323)) (lf 3162443))))) (node (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 9372062974519473537064) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 1157555959674814538) (lf 14027432077) (lf 14027432077)) (node (lf 16846250187) (lf 9076536759274302636058) (lf 16846250187) (lf 16846250187))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 9371873833230728282170) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 9224254819355742208012) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 1044928583179239466) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738740763) (lf 7600842268271616311320) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 9298276025712291807322) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 1098989369283215434) (lf 122610245066955) (lf 122610245066955)) (node (lf 13946297033705294348346) (lf 9224480053213180903534) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 125906229469349) (lf 8855419025868775440412) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445588753034933305504) (lf 13154656324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 93468823470106) (lf 1827033) (lf 1827033)) (lf 3178773))) (node (node (node (lf 13490069637) (lf 3408225) (lf 13490069637) (lf 13490069637)) (node (lf 105015105904783) (lf 8043618181331607306286) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 1157560360539963508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15369609389) (lf 9076680874462378754074) (lf 15369609389) (lf 15369609389))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 9731956877) (lf 9731956877)) (node (lf 12416639143) (lf 7896134315027861192776) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406036) (lf 765693310043242516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618382004) (lf 1098993768940339282) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8043618171440365453450) (lf 6420178592157042720796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 765700456734605324) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 115458653700116) (lf 6241869901) (lf 6241869901)) (lf 14020102025499227422780)) (node (node (lf 10920940896786848227364) (lf 8043591150937750011934) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8412670172896167502018) (lf 1157555956453589018) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 9372080992216517935150) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 90169349013516) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 7231889378995314442276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039680132513813) (lf 1135023667417153620) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9372081006510169096264) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 16509943926) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 9002920928561263624234) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117288054694580748428) (lf 6862963500321660567580) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325179) (lf 141298653839402) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 8781388850795878055956) (lf 16980353229) (lf 16980353229)) (lf 140204578693311)) (node (node (lf 1400875) (lf 8043735266125826129950) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 107763280912452) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 130853293113386) (lf 1908841) (lf 1908841)) (lf 3309867))) (node (node (node (lf 112709673787531) (lf 3277175) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550856885) (lf 9372080995515052818484) (lf 12550856885) (lf 12550856885)) (node (lf 8929206034056162730178) (lf 747687707492515852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194289) (lf 8781559996377811468324) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822122132367603810436) (lf 7600842263873569800208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685107371) (lf 9372081009808703979598) (lf 12685107371) (lf 12685107371)) (node (lf 16711885001) (lf 111061815640138) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 9076743947946906239044) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 7600896313666168111132) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 765700457271476244) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 9002776801278559600660) (lf 14967038159) (lf 14967038159)) (lf 3416479)) (node (node (lf 1053944578930204810) (lf 7600959370658021179432) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058123378647646346) (lf 1157540564364312618) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117020815994978472) (lf 127557442535506) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178821)))) (node (node (node (node (lf 106662426919044) (lf 3457359) (lf 106662426919044) (lf 106662426919044)) (node (lf 6936768500368374268044) (lf 9371729710346070769708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1157552661676752978) (lf 1695823) (lf 1695823)) (node (lf 16175161517) (lf 945847191548346394) (lf 16175161517) (lf 16175161517))) (node (node (lf 113810124955787) (lf 3539325) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058213) (lf 9150548933142830039098) (lf 12685058213) (lf 12685058213)) (node (lf 134704470319301) (lf 9076707888363561631756) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675405039931916340) (lf 1044942876830400580) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407060603027) (lf 9371765728147973521432) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107771) (lf 9372081028500401651824) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 1071984264193359976) (lf 138003407855819) (lf 138003407855819)) (lf 140204578660539)) (node (node (lf 1026919682362613892) (lf 9372026939125384740892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 17248698450) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 127553684439066) (lf 1810649) (lf 1810649)) (lf 3424537))) (node (node (node (lf 13490266257) (lf 3514795) (lf 13490266257) (lf 13490266257)) (node (lf 131404458746023) (lf 9371846805035894243374) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965263) (lf 9530605580) (lf 7583965263) (lf 7583965263)) (node (lf 1080992568731861164) (lf 9076843004048964386842) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10403094675) (lf 963877533244899358) (lf 10403094675) (lf 10403094675)) (node (lf 16577454263) (lf 7896161336625625464904) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 1098959682469265428) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1126027461332516968) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 7379409283991684235292) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 1157536164304470028) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 135249863294996) (lf 8389369941) (lf 8389369941)) (lf 16980599005)) (node (node (lf 128104447402149) (lf 7379535385880762466334) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 91270472278052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 13154697284) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 7822320306140008218676) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 111060070252556) (lf 14027399313) (lf 14027399313)) (node (lf 140203773255855) (lf 8781415881189735350308) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516339626131) (lf 1135039060579942512) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 9372026965513663807564) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 1071941383239876634) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 9002956957358282653738) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52231030431771) (lf 6862972507520915324956) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 141301338194002) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 882796796362391572) (lf 6376087631) (lf 6376087631)) (lf 2105473)) (node (node (lf 10994736881380318609451) (lf 9298140884738121613342) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1044953874766045380) (lf 115459862306898) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66527500509225) (lf 111063828348996) (lf 66527500509225) (lf 66527500509225)) (lf 3506477))) (node (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550856851) (lf 9371864823832450269238) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056095482002) (lf 909818393589792780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 8560235096289913225252) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309060) (lf 8043618164838932889616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001394393259) (lf 9372026969911710318676) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 134151559823476) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302006923448) (lf 8781596046065551425610) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 9150422815860589019164) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1157540562887917588) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 9224254823753788719124) (lf 14966972575) (lf 14966972575)) (lf 3547567)) (node (node (lf 11068316686594672508940) (lf 9371864816135868874792) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 42336231399437) (lf 1157559256062263338) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 137453047332946) (lf 7449960523) (lf 7449960523)) (lf 3293509)))) (node (node (node (node (lf 1613957) (lf 3277139) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 8855364991469339918380) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879407095882) (lf 1157562557281550418) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16980517093) (lf 1125991176643493914) (lf 16980517093) (lf 16980517093))) (node (node (lf 927837190414786698) (lf 3539327) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16443154597) (lf 9150566947541339553850) (lf 16443154597) (lf 16443154597)) (node (lf 119311307415701) (lf 9076743917160580661260) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028053) (lf 1126007670123216964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194820755) (lf 9371873814539030609944) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 141302814277665) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 1108019658282156148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9298289549712696230074)) (node (node (lf 11678318759) (lf 6862945487022662680606) (lf 11678318759) (lf 11678318759)) (node (lf 178126521434181) (lf 16375881844) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 137449289236506) (lf 1777873) (lf 1777873)) (lf 3162395))) (node (node (node (lf 109962438246532) (lf 3228003) (lf 109962438246532) (lf 109962438246532)) (node (lf 8781505959783715651750) (lf 8855364992568851546158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448785) (lf 1071934786035892236) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 9224480007033692536858) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1144021519950659638) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 8855401035659521736776) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 1360014) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923153974) (lf 7748515309948968140842) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85837127663781805736280084) (lf 7895918118056491204636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 1157559254048997388) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 8781343814799604269076) (lf 8389369885) (lf 8389369885)) (lf 69827243729007)) (node (node (lf 128105521160359) (lf 7896044219945569435678) (lf 128105521160359) (lf 128105521160359)) (node (lf 712783) (lf 909817295487451172) (lf 712783) (lf 712783)) (node (lf 15638241477) (lf 15973269614) (lf 15638241477) (lf 15638241477)) (lf 3326245))) (node (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 8855364995867386429492) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846528083) (lf 134149814779916) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788145326) (lf 7748515306650433257508) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516339658901) (lf 7822104113566684741648) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 8855401038958056620110) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 91270472122404) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393833) (lf 9076843012845057409066) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 105014032031887) (lf 8043591149838238384156) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 141303619895412) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 1071947980712296468) (lf 6376054815) (lf 6376054815)) (lf 1056881)) (node (node (lf 102816082665643) (lf 7379481348182792060968) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246156383649867) (lf 141303217438830) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136904835899561) (lf 135253084520516) (lf 136904835899561) (lf 136904835899561)) (lf 3359031))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266796671122) (lf 9371927874227233570870) (lf 102266796671122) (lf 102266796671122)) (node (lf 64327135158293) (lf 1098969577939697676) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846348531) (lf 8781695104366632828964) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028833030774804) (lf 9372026932528314974224) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16845889723) (lf 9371927891819419615318) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694859) (lf 909820592747266090) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979483) (lf 9224444004624952574026) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447624741) (lf 8043699236229295472668) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 1125988427461771284) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 8781596016378737475604) (lf 778321) (lf 778321)) (lf 3293453)) (node (node (lf 11879686315) (lf 8855392010868080934952) (lf 11879686315) (lf 11879686315)) (node (lf 114912724082885) (lf 1157540566109143108) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181262891) (lf 134156391448686) (lf 7181262891) (lf 7181262891)) (lf 3424585)))) (node (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 1157562558757945448) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517037) (lf 9224137733462011756570) (lf 16980517037) (lf 16980517037))) (node (node (lf 1225023081257508876) (lf 878297595318222876) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 134702322458773) (lf 9372026955618059157562) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 9224443970540092112908) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1098989370893828170) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6862900449933387776138) (lf 9372062965723380514840) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 9395511308) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 11141283860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 68727732084797)) (node (node (lf 57727649128485) (lf 6862972508620426952734) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 17249026170) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712289) (lf 111061680865316) (lf 1712289) (lf 1712289)) (lf 3375389))) (node (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 9150666020136072118318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 7748299120674179547148) (lf 14027448525) (lf 14027448525)) (node (lf 62129856700463) (lf 945847192219435044) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190542357) (lf 1135017070347386952) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 9150566955237920948296) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 14094024786) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775538359) (lf 9224254835848416624682) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 103914386186381) (lf 9297870667660967264284) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 2105486) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 7231862348601457147924) (lf 14832853149) (lf 14832853149)) (lf 140204578889967)) (node (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1157559255659610148) (lf 7047028805) (lf 7047028805)) (node (lf 1876133) (lf 107763548586026) (lf 1876133) (lf 1876133)) (lf 3506473))) (node (node (node (lf 1207006484530069517) (lf 3342709) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686381) (lf 9298113875234985246772) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 7748326142271943819276) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 9076680879959936892964) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 99516339626117) (lf 8043483056850111528976) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576050203) (lf 9150666037728258162766) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 945846091231412260) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950812216) (lf 9224471008630530801706) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609742) (lf 8043600157037493141532) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 499745) (lf 9933168660) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 7231889370199221420052) (lf 14967070935) (lf 14967070935)) (lf 2105585)) (node (node (lf 129205167055019) (lf 9371765736944066543656) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 141303754309750) (lf 120410282221707) (lf 120410282221707)) (node (lf 136904835670185) (lf 130855440597066) (lf 136904835670185) (lf 136904835670185)) (lf 3473729))) (node (node (node (lf 6346382602072256233604) (lf 3309947) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133053390700690) (lf 8043681238323460374586) (lf 133053390700690) (lf 133053390700690)) (node (lf 102762089264516544363790356) (lf 7453367388276404027404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056435) (lf 9224443983734231646244) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 16845856939) (lf 9372062999808240975958) (lf 16845856939) (lf 16845856939)) (node (lf 121510733439179) (lf 1107978976351928362) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731871803) (lf 9224444009022999085138) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 160532187676709) (lf 7896161312436369653788) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 1360033) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 9224443974938138624020) (lf 1056857) (lf 1056857)) (lf 3440913)) (node (node (lf 103915460059277) (lf 9371909852132142661672) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1157560357318737988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925291) (lf 747687708432039962) (lf 1925291) (lf 1925291)) (lf 3195211))))) (node (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 9372080988917983051816) (lf 12684992677) (lf 12684992677)) (node (lf 13758931085) (lf 1157559258209747018) (lf 13758931085) (lf 13758931085)) (node (lf 16846250155) (lf 9224110711864247484442) (lf 16846250155) (lf 16846250155))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622757) (lf 7896161328929044070458) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530389) (lf 7748542315054057996300) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528305913909) (lf 1071950180943511594) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1270064576834273307) (lf 7822230218754297856024) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124085) (lf 9372063002007264231514) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 1107996568537972810) (lf 122610245066907) (lf 122610245066907)) (lf 13946306040904549089338)) (node (node (lf 125906229502117) (lf 9150566931048665137180) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 13557309514) (lf 1614019) (lf 1614019)) (node (lf 1827025) (lf 107762474844186) (lf 1827025) (lf 1827025)) (lf 3277077))) (node (node (node (lf 13490266245) (lf 3440993) (lf 13490266245) (lf 13490266245)) (node (lf 131404458746027) (lf 7600959373956556062766) (lf 131404458746027) (lf 131404458746027)) (node (lf 1071978771065200782) (lf 1157562559563251828) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16980222125) (lf 9224254827052323602458) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316511015053) (lf 981891931620196380) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577405111) (lf 8855365006862502707272) (lf 16577405111) (lf 16577405111)) (node (lf 9002984002601856041108) (lf 909808498119360532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9150688575524852891828) (lf 1108000968195096658) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8043618172539877081226) (lf 6641539521041959993372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 882794047046451212) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 127553281785876) (lf 8389369947) (lf 8389369947)) (lf 14020102025498824769596)) (node (node (lf 97318121824421) (lf 6863008537417445982238) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 1157559254988521498) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 135250937036836) (lf 1876163) (lf 1876163)) (lf 3359007))) (node (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 9371765743541136310324) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 11141218316) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 7453250307880231714852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657363) (lf 981902379597906006) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639145) (lf 9371873843126332932172) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 16778379386) (lf 8120901719) (lf 8120901719)) (node (lf 135805995245751) (lf 9076707904856236048426) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615939732) (lf 7822194192156302082076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 107762945212484) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9002749779680795328532) (lf 14832738461) (lf 14832738461)) (lf 9445881521099733975230)) (node (node (lf 32438747504683) (lf 8043744273325080887326) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270277) (lf 141300398866500) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 134151828045866) (lf 66528037642313) (lf 66528037642313)) (lf 3326251))) (node (node (node (lf 95118293049483) (lf 3309943) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405011) (lf 8043618185729653817398) (lf 12282405011) (lf 12282405011)) (node (lf 8043744303020015894674) (lf 8781388846397831544844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 9002920925262728740900) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309074) (lf 9371729694952907980816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107355) (lf 9298122900026426048596) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 115459862151250) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 9224317900536851087428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 7822257242551085383708) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1157518572655034388) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9076563777573532024852) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 1053944579064422538) (lf 7822320299542938452008) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058124478159274122) (lf 1157552658992398378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621220008) (lf 130855977467986) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195205)))) (node (node (node (node (lf 1155205) (lf 3162451) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1157555960211685458) (lf 5436465227) (lf 5436465227)) (node (lf 16980467917) (lf 1044926383350677530) (lf 16980467917) (lf 16980467917))) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058197) (lf 9298122885732774887482) (lf 12685058197) (lf 12685058197)) (node (lf 117112149942421) (lf 9224281840953506480140) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407238955171892) (lf 1071964474594672708) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 102814874558603) (lf 8043618169236979400728) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094074925) (lf 9372081032898448162936) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 1099009160492515438) (lf 120410684874907) (lf 120410684874907)) (lf 9372081034555501134042)) (node (node (lf 1026919682631049348) (lf 9298275991627431346204) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 17248878696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 130852219371546) (lf 1810641) (lf 1810641)) (lf 3473689))) (node (node (node (lf 13490266265) (lf 3539297) (lf 13490266265) (lf 13490266265)) (node (lf 131403384938639) (lf 9371864819434403758126) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 738668413609869324) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063197843628) (lf 9076870025646728658970) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1220755) (lf 981891931754414110) (lf 1220755) (lf 1220755)) (node (lf 16577388711) (lf 8855392028460266979400) (lf 16577388711) (lf 16577388711)) (node (lf 5973401683) (lf 1107966881724022804) (lf 5973401683) (lf 5973401683)) (node (lf 69827109511255) (lf 1099009162103128174) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 7526983236581629083676) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 1157552656979132428) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 137448886583316) (lf 6241820701) (lf 6241820701)) (lf 16980598973)) (node (node (lf 11879653543) (lf 7527109338470707314718) (lf 11879653543) (lf 11879653543)) (node (lf 5839118409) (lf 141298385584164) (lf 5839118409) (lf 5839118409)) (node (lf 133056612303042) (lf 13557350474) (lf 133056612303042) (lf 133056612303042)) (lf 3227941))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 7822338320538517733428) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 115458116829196) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788374734) (lf 9076563786369625047076) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108525670547) (lf 1144046259834699888) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 9372062994310682837068) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 1098962981004148762) (lf 5973385241) (lf 5973385241)) (node (lf 1117028513516011702) (lf 9076743933653255077930) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10551960982613844549658) (lf 7600842270470639566876) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325167) (lf 141302814589032) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 909818394126663700) (lf 8523604059) (lf 8523604059)) (lf 1056895)) (node (node (lf 1342130966160048171) (lf 9371927861033094037534) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 115459862044754) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 115461874925636) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308986039) (lf 9371873831031705026614) (lf 16308986039) (lf 16308986039)) (node (lf 1744981) (lf 945847190608822284) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 8781596025174830497828) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056276323049492) (lf 7822338300747308433424) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 138001394393243) (lf 9372081013107238862932) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195851) (lf 135251071451254) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854496202495295672) (lf 9224317903835385970762) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 9297996768450533867548) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 1157552657516003348) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 8781559987581718446100) (lf 17114587295) (lf 17114587295)) (lf 3383707)) (node (node (lf 11068316686594672459788) (lf 8855364989270316662824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458500) (lf 1157560355573907498) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960491) (lf 130857453863016) (lf 7449960491) (lf 7449960491)) (lf 3342661)))) (node (node (node (node (lf 10000375941) (lf 3293523) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510351) (lf 9371873825534146887724) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967755) (lf 1157555961688080488) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175112397) (lf 7231889373497756303386) (lf 16175112397) (lf 16175112397))) (node (node (lf 927837191354318991) (lf 1135014318145765392) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154581) (lf 9298140900131284402234) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771093) (lf 8781695091172493295628) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028021) (lf 945866983562952778) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820747) (lf 9150539907251877609496) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107757) (lf 141303619682337) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 1126035156303298678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9372076526007534436538)) (node (node (lf 12215189671) (lf 8043537107742221467678) (lf 12215189671) (lf 12215189671)) (node (lf 178126521466949) (lf 17248977012) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 11141414948) (lf 2105561) (lf 2105561)) (lf 3244315))) (node (node (node (lf 109962438312068) (lf 3260771) (lf 109962438312068) (lf 109962438312068)) (node (lf 8781442908838841073806) (lf 9150512897748741242926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 81373255860236) (lf 7583965257) (lf 7583965257)) (node (lf 62129856929871) (lf 765703207124287524) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1728659) (lf 981891933633462330) (lf 1728659) (lf 1728659)) (node (lf 8120639543) (lf 9150548940839411433544) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 11409670186) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684412239320891446) (lf 8781532978078582079530) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127663781805736280076) (lf 8043492070646436053020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 1125988426924900364) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 9076491719979493965844) (lf 14832853205) (lf 14832853205)) (lf 69826975227999)) (node (node (lf 15637749927) (lf 8043618172535514284062) (lf 15637749927) (lf 15637749927)) (node (lf 179226167328840) (lf 1157536165915082788) (lf 179226167328840) (lf 179226167328840)) (node (lf 15638241445) (lf 16375922804) (lf 15638241445) (lf 15638241445)) (lf 3408169))) (node (node (node (lf 42334217805837) (lf 3178869) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 7896161325630509187124) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 135249326424076) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144045712696787118) (lf 8560172045895129923620) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108525703317) (lf 5829873768000938803216) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 9298122896727891165262) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 765702106136264740) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393817) (lf 9224416965435002257450) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 122606218076303) (lf 9150395794262824747036) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 141303754113142) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 1098969578476568596) (lf 8523604047) (lf 8523604047)) (lf 2105599)) (node (node (lf 96218878664843) (lf 7600842277067709333544) (lf 96218878664843) (lf 96218878664843)) (node (lf 1486246157188956235) (lf 141303620092020) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803273) (lf 137452107808836) (lf 136905372803273) (lf 136905372803273)) (lf 3350935))) (node (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 133053390700724) (lf 9372026953419035902006) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327403610181) (lf 1107976777194455052) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 9076843009546522525732) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393365) (lf 9372062961325334003728) (lf 12416393365) (lf 12416393365)) (node (lf 138001528610987) (lf 9150666042126304673878) (lf 138001528610987) (lf 138001528610987)) (node (lf 50033349713947) (lf 945849389766295594) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979451) (lf 9224471026222716846154) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681447624741) (lf 9371864809538799108124) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 10805788698) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 9076743921558627172372) (lf 761945) (lf 761945)) (lf 3326221)) (node (node (lf 103915460059301) (lf 9150539916047970631720) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432139) (lf 1157552660737228868) (lf 14027432139) (lf 14027432139)) (node (lf 1958123) (lf 135255903092846) (lf 1958123) (lf 1958123)) (lf 3457353)))) (node (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 105015105904807) (lf 7600869301964008489006) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717199) (lf 1157559260625666158) (lf 131405532717199) (lf 131405532717199)) (node (lf 16174915757) (lf 7453367395972985421850) (lf 16174915757) (lf 16174915757))) (node (node (lf 10035389090458612408332) (lf 878304192388087836) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 9002857885867424645268) (lf 9298276008120105762874) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 9933275156) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1126010968658100298) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043492070650799079562) (lf 9372080980121890029592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 10805673996) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 93468420816916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020102025499227619420)) (node (node (lf 57728185999397) (lf 8043564129339985739806) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 1157536165243994138) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445732885817342951584) (lf 115459727441956) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391773))) (node (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 3288719401) (lf 9298239972726016966702) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 9076464693983683182604) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324303) (lf 1044926384021766180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801155093) (lf 963882483530252364) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 9372026963314640552008) (lf 3825541145) (lf 3825541145)) (node (lf 135254427492562) (lf 15570419816) (lf 135254427492562) (lf 135254427492562)) (node (lf 140204444672215) (lf 7748542331546732412970) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572230797) (lf 9371657643955939688476) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 141297580097562) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7453223277486374420500) (lf 14832804045) (lf 14832804045)) (lf 140204578889919)) (node (node (lf 15637749925) (lf 9371783745845017919518) (lf 15637749925) (lf 15637749925)) (node (lf 12101532535098593321028) (lf 1157562554194542628) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16443547845) (lf 111062083518506) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 1207006484530167821) (lf 3162487) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879653521) (lf 9371900851529957670964) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 8559982881516640485388) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 9224254832549881741348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136348821) (lf 6862900443329807499280) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624193450027) (lf 9298239990318203011150) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 1071946880798015524) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 9224480015829785559082) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 9371765730346996776988) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 17248190484) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 7453250299084138692628) (lf 14967070927) (lf 14967070927)) (lf 3187075)) (node (node (lf 837765199746654346) (lf 8043618178033072422952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058124478226456770) (lf 141304022745210) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621449416) (lf 134153975529546) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506497))) (node (node (node (lf 7526974222789667537028) (lf 3342715) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 7748515293456293724172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990867) (lf 9076897052742051069988) (lf 1990867) (lf 1990867))) (node (node (lf 32437673631771) (lf 8043483061248158040088) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856923) (lf 9372081014206750490710) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439131) (lf 1125993374861443114) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243499579) (lf 9076897078030818508882) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413531813) (lf 8043735265026314502172) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 2105510) (lf 1450145) (lf 1450145)) (node (lf 1056849) (lf 9224480003735157653524) (lf 1056849) (lf 1056849)) (lf 3457297)) (node (node (lf 12684992683) (lf 9298140890235679752232) (lf 12684992683) (lf 12684992683)) (node (lf 14832738507) (lf 1157562556342026308) (lf 14832738507) (lf 14832738507)) (node (lf 16846282987) (lf 6272631660065350516762) (lf 16846282987) (lf 16846282987)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p29633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc1b786830d0a29c452380d101b6037c13e890d12be0c0c0b282c309aa14d418c80fd026a40563cf876520271e2c07a4fd38eae22d47e94f3f8f96005c2d18209141f0a4c0c747cb8bf217f42d485a3009e1d5c3ad8a790eba29dc3ac8a7b0e9a165c2c8880702e20824507863304920c5c0f784070f9612ac3b48a7111121a0c2968726900f0df41bb836f053e09e413b80b3060501d63ab875d14ee10cc3ac8a7b009e1d6c45a859107060ddc3508f3f100e257c03380752023051c7f0c0b30019201e298874d0b2e16441bb836f02c60c64393888911161da43b588070f460fcc09b838d01fa128c1818f209e7f1d6c3ac86a30d421d5c53c8a7b0e9a165c2c8858901723cfc06d80df0a2a24344af8a7502ca135418c8fe1097229ca804ca6f009e171405c87570eb629e43ac8a7b0eba1d34507862b0c660c5c2d485e90bf20fa420385df0772402480786a10d46036c06f890d12be059416184d50a6a1b8409c8f8f10d1403e5fd900d87261f962d087e5201721d441850098eae1d6c53c875914f622d41bb836f0d061a145388a4701a209f47e9830294df1d5c3ad8a790eb229ec3ae859b0b220e041bb820d0c5618cc2d485fb0bbe102c1cc86a114e21a0c7fe4a218eae1d7453b859b0b120e041b7863504721094510863d14dd40063ab83770b220e0c0a5895f166a2dcc0959001174d401e008800c82172cd43ab89ab0216257a4d5c59107060ddc4d55003966a1d5c2c8838306ee400c085895f1357052c056814882171d5c2c4838306de042c53480b3174e03fc4d5410b82162e9c09580af16e5400e3ab88b5200600340228b54a00740045d38b350eae16441bb83830292257c095801116e540063ab88b50b220e0c1be83772002052c4af9003001a004c14f8ffd200b0bec13a4ffd97da2cd43ab838106ee3ff45de5003966a1d5c2cd838307020ddc5eb8049008602ac0cb88eb035601441068a0ea00303f43ab875914f62c5c3a680b90222257c29a8319026a3ffe3d1876b11161c9a088c0110eb21d5c53d88b507020dbc006810f17ae0124021811114d229d40cc86fd0472309c2ff87129ffb08340f58a0e82171d5c2cb859107060df408580b5015a257c07d84a516e6243405e8a709ff702d40064ff98cfa0bfc059827c9fef104c6114f378b8219cc79b4ff58086049a7f9c75d0eb217dc3144ff185fe04727f7c0b51fdb010c0064feb850205f27f4c1e91e193f9e3ae87590bfa18a27f2c53d022205227f1c5d90ddd3f86294854b1f75252e7f0830d0612252a7f0c945062e25ba7efc753098e152c2c04fbb9f7604e27eec36f0b12056a087c10f021600327dbc5811f6e12027edc32502d6033408681469fb305ac18f833f07093f5e7e285169fab16dc0c64fd3807a0032091c4df09490486091800702413f461c3843f0abe3f2c7e3859f07b6137c1d64b27964e2ca41c24fcf8b12162c1c24fcd873214fc2054fcb8a6e14e41d64fc98fb20d92786c5a11e1a073a7e3c43f08453f1623384690cf6146a7e1c38707553f0633c827a9f7f1db44174fbd8ece21aa7ddc5810f3e221441247c9910a1f227dcc16b0a8e01ec0a44fb7904a221440d482b8ed620ac2c04fb5862e14c40f783f30f9a20264168808911f22444474fb3910a1f42409c8130f2f218c3cb4bb197662ec41c24fb18b6a0eaa7d7c5f90c613eb617a82ab1f5719f413e4fa98bba1bba7d3c5f90c593e9612c832302fe08327d1c6070b5d3e862d885ae97870c8c12c838496c717e42d74b6196c22d8c1c24bc197822f0c1c24b678526038a5b2cb6516ce0e127cfcf3103a13e763ff88129f371e6443ec82110f93e4618c8f909f330e2430483e69f2f1cf43684f958c0e0bf40f34f938bfe16ba7c8c7510a6a0d9409c87d91f1f22143cf4f8d86ca213c42887dc9f17204c7c4c86310f13e1e33c85ae9f0b02bc0064833906616827c1c75d0eb21d5c572863b15bd1fce41087f29f031d6c2cb85910d0212ac23d8ab095ef1d743ad8af68ec71d8c3e34f7f8bea3df61ec8f3103a53dee00a800c9ef30e2c2d74af78b96173457b4f778eba1d5c32747ff90c61ffa4d5c15913553dd62388f548f6b1d8c3da4f738bde3c5a7b8c3e9072d3dbe1c48f6d8bf23dae33e85ae9ed316ec7a84f678b7616ba7a8c75d0eb23d427b2c75f0f5a05f27b1cf450f7d3d862388f5f88b23d761cb8f5b9e4a203a7a9c75d0eb23d4a7acc0d100191e560958107018a1e543c2c8750f093d5e0958106902f208440b4837906e16827aac5a108b220de41b8815908e20527a9c1fb0c553d461fd86289e9f104c6104f4d803600327a5c5970b22007401084aa9e9304ac0624f47906e16827a2c8750f593d0e43a87709e833c2c3ff4f3f8eb61d6424886a09e7b3c3c0e84f3b8076025279cc3e91e593cde3ad8759052a1a8a79acf2907b13cce2d0841310723cbc1ec4f318f8a3cbe41088009e5b3ca41eb4f2b80363c62794cf130ffd1ff63f887fc9e4f0f5c1cb87fb1e4b21d43f24f238076029404a4f21816e09f278fc12b00bd3c7600785ab1e313c6e0078f19807600323f8c8770fe11f0e3e181d09e2f168478681d29e2b218c3e14f138ec220d641a85a0943f1d6c3ac8a1f146e1a1451c4f1189761b2a787c5a11e1b1f0c785c86310693c263ae875704461942783c1910385) (ReplayFast.packedGroup 6 0x14d418c872711161dac3d1813701fa0c0c28d8a8102062b2a7e6c769109d29ee3ac875d0c5e003c53d463380320a7a317c6330b4618ba53dc0130eb61d5c567875915a21d74566838106ee08347f385b10b7229ec52886851832171c2e48aa3004e27b253dc37d06ee004414f4a798eba1d6c2f0802f0bbd1fde260846c8d571b841df886f10a21fda352c6ab0b4a1a9253ac2090c5529ce2d885de94e3003c0064a6b808602d4523c3871ef527761c0837d0386004c006495f807e0032486c38d11d702e425548b58b2e0e0c1be80fa90d302c436cc01700191b5e020800c82170524068c04b001901d63ab875b14f21d6453d88b50eba1d342cd85970b220ddc1b78075021621a42d285bb0b6216e43668b151836306436c86830d0a1b5c5388a470956034407080df0172036c4af827d121a14d418c80f50f161d943cf8883027204d4392804f01fa1bc4181800d03b20134205862e90d301d43ab875b14f21d743ac85970b22162431488eb10d2131c26684d109aa29cc5388a6b121a0e6425084a301b61a8c33684bc90d323ac3ae875900ea18a43ab875b14f229ec3a685970b2216247e680b910d21a04341868514e2291c25080db01be0fec486895f02ca14d418c89dd0eca1e7c44181350e4a03f428b8a7509f229de27d8c0093bb1d5c3ad8a7905860594809486982161d5c3ad8a790eba29dc3ac8a7b0e9a21a44ee895e90d33f3405c810b0eae1d6c53c874d1fa61b8443488710eca1dac441879120062434807c16501e94026127843b0cc1400e3ac875714f61d3406b80d514e2291c296900186261c9a7e9c2c3057a243406a8a469f9b23ac3ae875900ea18a431587570b220e0c1bb8fcd1fa6257c03d814a9fa7042c3ab875b14f21d7453b875914f61d344eec53506321c9c7b2888306be0b04161876513ba24344258661005e10dc5354fcd8eae1d6c53c875914f6165c2c886810d0612945384f65863214d437087271e9721a479fc885110529be5378396982316847b2883094df1fbc3da817c94db1ecc3f6c8210fd923ae03a8757116a044633f85ae821701d43ab88b502160444403c5b90ce216ba088c10b0eae1d7453b875b14f2171c53585c913ba01d445a837d06ee19fc05b827d04f204442de829f005a00bc05c88eb121a059c127843b058613541cec0f50f1a1d9c3be80a082231d743ac862b0c52009c00681d900d63e92085c7570eba29dc3ad8a790b8e29ac03a8759100e29b431586290222101c1ce8399021529a6436888682171d643ab8a7b0eb629e453886830eba29dc2e38a6b0b922774017900302163e94074900082231d5c3ae8a770eb629e42e38a6b0b9227743ac8a7b0b2e16441be8377094229a45388027005e05fc341829f015e03940888fb894db201c3ab875d14ee1d6c53c85c714d617244ee85c50eb229ec45a874d0b2e16441c0837d06ee0dbc2d285bb0b7a12840e18a71004e00bc0cc8683099a14b44868b1718222fec161847316e603d4057878b04fa003407281110eca076c18188830de21c7a3c9c76d0f2529a63ab875b14f21d6453d8a470d0a30443ae8a770b8e29ac2e489dd0b2e16442508bfb14e211cc013802f16e603b4074807b1355201e3ab8075116a1f4e2dc87cb8ce616ba03ac7570eb629e43ae8a770eb2165c2c8838307020df41bb836f0b4616a42fe85f70bf21f4c3e588070d4229a403a85c50b92171c4ee8a6b0386003c0168199047200ec78e80b70166128c0a38a21880e01fa03aca690f961f4c2d1875b0b521d642fe85f9100e1a8434087570d9a17ec2fb875d0b2e164451085e10bbe29bc25184070c6601d45364a6f8eae22d41bb836f016e09f4181803d004e0032510cc17144229bc05b8f1c94df300c60e87570b22162428a8c0d09ea29d2534c5a30eb616a43ac85fd0bf21f4c3e588070d4217ec3ab8a790eba29dc2cd85910b120e041bb820d14de18cc2058fcd091a29ac28a85c714ea307460184f518191f2e3e987570eb616a42fc85fb0bee17f453c875914f622d42cb859106ee0dbc7e987cb0d021a0c79f8a711e96129405b827d06063ff45348c171fda2882534c7570eb229ec3ad8a790f961a0c53886811e7e3f4c2fd85a30eba29dc2cd85c90b8e27745348a6a9ffb17ec2d1875d0eb61d642cd85e10bbe29a60bf8fcd0c651f2e3e987cb14d23cdc5b947cb8fa63cdc3e54a698fa63cdc3ab83770b220e0c5344fd38fa616a42d187570eb629e43ac8a7b0b220e0c1bb8a470d461a1479f8b7314d32cd40a5900112be02cc0958ba68fa7168c3ab875b14f21d6453d874d017229a40b8801d1fa6291c0c7868506260af4309828514da1f4c2988767110e1c9a7e9c29314d302e43ab875b14f21d6453d874d1fa629a4523868506260af47fe861314da14c439388870ece1f4c1414ffd8eae1d6c53c875914f63f4c5348a470d0a168c2d486a3002e17f42f4875d14ee18cc80483e9080e30642e3900e9fa717ec2fe85a90b461d743ad87590b3616441c08377041a18cc2058fd3093e1a827e9c5fd202e3ff2534c5fb0bee17f42d485a30eae22d43ad8759002e29a43509017183e02bc78c8a2094d3005c2fc85fb0bfa1d643ab8a7b0b2216241bb836f01a2037c4af8fd30606146c5348a7502061bf45d55017817217e42fe85a90eae1d6c53c875914f6)) (q (ReplayFast.packedGroup 6 0xddc08580e481b302e43ad87570e9a16241c1836f015a0c5c0ac8afd13a61554077858101af1e344368826819b1d6c3ab88d102ee013c200801701ae01a400680cd019e298c3448b9681af1d5c3ad891d099e0354296846f01721d342c885891322039418c80ad01620c5c7dd851715fa152c58340d381aa1d6c3ab88d1011a05dc29680b901a6264418c80d70d12298c06480d9001a166c2c882490816012c08b8047167d09263ab875b0eba2c2c027806b00ca04e450d88f70f42092421d80a302a31da43bf40d78eb61d5c0bb808d01a6264418c80d511a214b423780b90e9a166c2c8872711161dac3d18139026a013c20580d701920364006811781fa1d6c3ab838307ba011c5838fdd0202274a06bc75b0eb21a945cb40d38eb61d5c468859b0b220e0c1bb80c701a60034034840b0096052206ac75b0eae058c0b28991123a035c06a8b170d12298a046c46f0eb61d5c1c3801f0b760eac1ae808d02ca059c48e802b11ed02363ad875706ba007c1c3846f02ee101c29680b90b2e16241c18377011a15cc2628afd062e118c07e84c1097619dc235800d022e3f9408d89d313222a841988319026a1e743b787a702a1118e3ab835d0eb602342628afd070e11bc2dd817707f616442c4847d0a2e146c2318b6288fb0c5c2cb8589098212ec33b846a881f212444887a6862f165c2c480b1097502363ad875706ba1d74585817707f6007c1c683870a5a1d342cd8589062e103c04684810b0102360bb8387071a007c1fd835d062e11f43ad87570b361624056808d160e045c4e9855915c63fb42114117815a045c006408d8eb61d5c2cd85890a9a154457189d308460234006447d8a5a02e43ad87570e9a16442c4875f160e145c28d84510de211f43928a6910391d7e3ad87570b120e0c1b7855102b2274a240c42d08762b8c47b84210846022c208c5f70ca1103e29680b90eb61d5c3a685970b22162441287651036220c23e872508a21bc428a8b0708a612ec57e43178eb61d5c1bb8319061a0c5c4c88aa11436043c7dc435d8b7605dc20383fb071a0fa429680b90e9a1a0c2668481103620743b28767104a221c393871f06ba0c6418b8ac70e9a301c59a85f1081e0f543fd875f0ee2017a207c40f082216020bbc46f02ee20c61c38f0882ef3d043ac875d0c5e2a8c0c38f1d0b4616942d385bd0b6205dc3418b9682ef166c2cb83cd03d21d6c3ac875707020df41bb836f159e2b0c5fd8bf71762172c34481770f5a00443af80af106200342d08fd303b21c4455086fb17fd3f4e1c08377041a2f8402085f517e53c7655187590eba18bc0c3846f0eb61d5c2cd85890c523fcc7f385ab0bf6108478e86830d122b8c5318fd3159e2fe42098bf29fa71d743ad85e11f4a003c0578a7901ca019c0064f1d8b36162421087570b2e2fec60f8c07071e104c5558f1d07993d06551818708de1d743ad87570b36165c4678b0b0d063c245fd838f157e0f342d88f1d8f862f5a784c5bb162b007c1d64acf8eb61d5c2cd8597071a0e3c1e68ac2959b03d4801813890c321dc4304acb807a3f72564c3b307292b1e3ad87590ce60a5c3514aa3852e3c72540c5cd140529ee2e0818c93d717244f540d78eb61d6406b80d50d491ac63588af894db1d743ac838106ee18bc2dc8fe70419033e3ad8759019e03343524a518d622e62517c3c9075127b6536817a8f871d743ad81b70bc11db63b687828ec31d843e14977816e0032489c6031e1123c63f283968e3b20c42d042df8b423d041ea41878eba1d641c083770c5e0b7c0c385b91fce3cdc106418792ee09fc16f87590eba18bc0f487570eb62b3c5688acd0b36165c1c0837712261a0c0c3820d1fce16c42dd871d0b8e0f34551471d977229bc5fb41878eae1d6c567875915a21a0c564897705be1d743178acd0e9a0e041b7817102fe07ec0c389ed0c523fcc160824d0b9217e47fe8be7162a305c60e871d034a1ee43b387db109a0d943308213085a10ec5178ac711e2022c11c491392ee0b7c3ac875d0c5e1d5c3ad8acf159a244c0bf818713da17242f08c1892ef0b7c53d87590eba1d5c3ad8acf15a22b345288f1d0d0a244c2de818d03562f5a489c7590eba18bc0f4838106ee08345de8fe70b6216ec60c8bfb0b8e1724460c39314da05e216fca7b0eb21d74317875711821d6c5678ad1159a1d342c8838306ee013c104820120263f4c5658a5106260af478e8bed18322c5c2e385c9154627b4016802f11e2244c127843b09aa028c3bd877d0efe1d943b3876911061e343ee87270e4203d41b2853501720b7c4bb8147021e2a0278ec75d0eb61d642dc86a30b5218a2565c04f0eb21d743178209202608043ab8acd0eb61d342cd85910b120e0c1c0837706de405c2dc86291fe616a42fc85fb0d422b2c4bb806f01be23c40a38167049e10ec05980a31e3a1e0411c84250ed628bc56388530c7a197280bc04f0eb21d743178209202629ec3ab88c106fa0ddc14f80af001a00ec5aa50138eb61d5c567875915a20df41bb86810d0a1a0c5288ac9053e02e406f80db12ee244c0b18535063204e426a82c32029400e3cf88850f153f4e3ac875d0c5e08040278757159a1d342e285b10c5217e42fd8acb12ee01bc4788167049e10ec33088530ed61e0404f4acb8eae1d64568874d0b2216241bb836f02c6) (ReplayFast.packedGroup 6 0x298434086830ee20a7c57680b901c204d407e80cf1432083400686f10eb21d5c3ae8b0d0b22162402681d9029d033e3ac87570eba2c3429a816300ce1d943cf837d00ea1d343ad8b0b110603bc530837706321c9c340829f017205dc3418aed01c21dc408b8029119e166c1c1838103d2014447a80ab001a033c1d083dc822f061c03a80670eca220c3cf87590eae1d7458683190a6a058c01488cf0eb62c2c3a6859b07060e041be837714da18bc0778727041a29843418771053e2bb405c80e102ee014c47a80c9015501d60338765110620143ac87570eba2c3418c85350052233c3ad8b0b0e9a166c2cb85910b120e0c1c080130b7a03bc393872514c21a0434186f115da01d40c386291fe617ec14984ab094a0e342108ae1022e0fbc1f983d100a62c0c47a851b1fde02aa0a7ca9d0a361da203ac75d0eae1d64586875b16160c640338765110614d43a687270d062bb434080ef14c201d40098029119e165c2c8839907ba3d64255410d809a0032064c045001901d6033876511061d643ab875d161a0c6429a875b16161d34064807515d903263ab875d0192053c0868a610176246c1c1837d0172165c07d414f8eba1d5c3ad8b0b01a6179c5c7410d819202e4033876511061d643ab875d161a0c6429a874d030a05fc0d581bf143204340a786810e4d053e3ae8757119e165c2c884a5016e033c4ee410d8eae1d74014859b07060e0405588f500a22c8a067c7590eae1d7458683190a6a1d342c8858906ee0dbc0228043008e18ac39285f90a360c0c3b540c982e2019c3b287d10eb21d5c3ae8b0d06321d6c58580c914c20a4c5af40c98d0a0af414240758d061c9a033c7570eba058c3ad8b0b0f16019c48d84d5058603ca033c7570eba019c530859707060df407d8245052e2e5a033c7570eb61d74585878b00ce246c2cb838306fa03ec3ac87570eba2c343ad8b0b0d0a09fc01488cf172e00443528aa3093e032c1ee800c80cf0af40b184d5017603c2014c7590eae1d74586875b1616013c014891b02ca1354161806714c21edc00787570eba1e744e8802912360594467859107060ddc03a814701fa00f408780c9001a2a74440810d06621dbc58187a70aa2053a03ac7590eae1d74586875b1616019c5308685001e233c03a800d019e2e5a064c7590eae1d74586875b1616019c53086850626003c467874d007a043c0068a9d021a2c0c29386fd0e4502760b28535017605da03ac7590eba0272033c7570eba0ddc03385910706003c4678b7f00d214b4133800d007a051c4c680410d021e744e8804f019201d41328b7901fe2a72133c0b704ce12f403a452d972e2dfc03480671122003c3ab875d0f3a27443ac8b0d119e1d6c58585970b220e0c1bb868315da129405b800d007a051c4c6852d01fe040454e8b0304ca117403a8a5115f114b65d186d5175101a63ad8757055e19e43664067801e1d5c3ad875d161600a448d82c309aa05940278759161a233c05c80af0a5a003407a878b0f1a1d943b3879f0efa05dc4c6806700c201a450c88f5030e091c21a80a2912316c43e18b7e8f7721443dd46b182ca2b32296c7590eae1d7458685350a5a263406f8aec897b1d5c3ad875d1616165c2c48b99097a1ac2424c75b0eb2123433886a0903b0d9407987db103721b43c6479d8f3a1d5c3ae88cf14e21f662c4838306de02cc0ac47d5802e02b400647b7931a14d405d901502ed1e761c1803b159504262c8838306ee04240a3477186fa0ddc057829e8ed72a743b4c6fd16051d7e0b280f501460ade3c6886d0ef90a8e57680df14c109163ac87570eba2c343ad8b0b0d061a1457680db14c103263ac87570eba2c3418c853502c61d342c88589066a032409b879d0f461dbc3b587a71116053c39185510de2146c58140c9866a1d5c3ad875d16160adc3ac8b0d063214d43a685910b120404581851b0de21c8c151888111221f52014c00f009e1d743ab88cf005200341c1837d0b2e03ec05c87590eae1d74586875b16161d342c8858906de02b405880cb0192031c0ac8aed14c21a944c689d10a5a1a0c1898b1702ee2e9c3d181010ed62c0c44585190de21c8a014c38306fa165c07d80b90eb21d5c3ae858906de00ec0ae89d10052263404ec06900ce18ba014c161009e1d643ab875d161a1d6c585874d0a6a0c640bb879f0eca1edc3ec809d143200a450182c1048a0d9419a833100ea2a7413281a102e62982014c7570eba00bc0148abf11ea091c3af409d8eb21d5c3ae8b0d0a6a058402781770f3e1d943bd806300d623d40c3843501391d7e21c81630ef6028a1eec75d0eae166c2c8838306ee102c1ee804700962c0c0a48fdd131a27440808b3e890320b43c8447d84861982231cbc7077a2f4a214c04700190eae3ae8757045e19421aec5f70c9d0c5e6018413182d09260568fec82ef0c6409c41178eba1d5c219842915c1042e058846881df1a14800408d811a1a0c5cb80d98b722b1a06ac75d0eb61d642dc86a10b5218aa069c75d0eae034c2e38a8081a71d743ab89eb157d03363ae875b14e5023604680d301aa1d5c3ad875d161605dc296859b0b12004406c8401019a10b421d8ae311ee029421140d98eae1d6c48e84cf11a21d74585846f0b36164420580ef01620c5c06c8afd085a2b8c5c683db08a62c1a077c5910706))) (q (q (ReplayFast.packedGroup 6 0x2843c0877f105a2144429878f2012171c2e48ac5140e00bc7d2891f14ca0b0c26a80f5017202ec0a5899280eb300c5fb83ed165d00ae1e485de804f009c1e480270b6a12f2013c7590eae1d6c58788d300520e0c2c88377005601d457784cd171e171c2e48ac5140e00b4013802f049a003447c891f02ce10ec05082c30efe21443c780f5017202f44c980b3028d01d65c7802b01b21d643ab875b161e234c01485970b22171c2e48ac5140e0e641cf802d049a00bc568800d11f2247c21981670586135405087830efe1f8c428882f0f1e03d405c84a508be118457f8b090a4a3f7a015c0250eb21d5c3ad8b0f00520e0c2c883770076010c0a4899302c607642e385c9158a281c016824d005e23e448f843b05861354050877f10a21e3c07a80bd017600ac5778a65073205fc03a41d98eb21d5c2c8802500760ddc1c180430292264c022800700020e045978be703b2179c24780eb05262ee410682c08bcf00940238c0300862e8c3ac87570b22162460685170d5515ee11081e6873b2bbc05e8992858307ac50e41a5802e257a066c20d081618ba051cb55169e1b545ab40718b7a3d4a037c0411f09018e1fe804100fd00963ac87570eb62c3c01480250b8e17245628a07049a00bc016891f11f2059416184d50876028c3ab875900521d6c58780250b8e2b142e48a07005a23e4017891f049a0e0c2c88377009e018c0d586dd0c6a01bc05c814b1326014405d8a1d02fe2992037c02908761d643ab875b161e247c26a82c302ca1d3407a8791105a214c32e4063809e00a43ab87590eb62c3c01285c7158a1724503802d11f210ec017891f09aa0b0c0b2824d073a00ae06c87590eae0e0c2c8837d06ee02e40a5829f132602ec53240258eb21d5c3ad8b0f019a179c066824d169e0f242bd87570eb2009447c8167005620b4037884f10a221bc3c8875b161e1d340318a07005e06fc48f84d501ea1b8405c876480df00a43a6866080c7066c3ae875b0b621782015c7570eb203345a783c90af609343ad8b0f00521d343de88530cbe18d436e81b7140e0b040d14025819a2d3c1e4824d01b21d643ab875b161e234c1c1859b07020094055802d0056013c503891f0582059426a80710ece2bbc3b48a1d00de018c4c9800d017a1c4c07a83110f22299441687710f7a05c40d247698eb21d740f4862e8ecf1d5c3ac807115a21d6c58784d5009e036446985970b2212ac25080b90162003403080631326287429983150d6101c63ac87570eb62c3c26a804f01b2234c2cb859100ca01cc038800d143a264c18a871315de12ac05884a08e2702f429786b08af703643ac87570eb62c3c01483830b36165c2c883810af615e421d843311f22b44055802d005601cc038804f140e247c50e899305820c5435880bd0e25093601487590eae09341278a07005a23e236ec59b0b120e041b786dc8ecb03643ac87570eb62c3c2cb859106fa0ddc14f84ab14ca1a1c57740cd819a2d3a389c0b909562bba36ec42704761d643ab8ae50052291431e87570eba19545a846db905a1e02352c24f0876027a06cc0d90b8a16e434087590eae1d6c587875d0e9a1a9436e891f05861354370886b10da213436d85c500521d643ab874d201223e236ec0d90b7229e236dc02d0bc112f63ad84bc8d4b1d6c06c85b9097b1d742ef40d986ee03642c88383097a052c0a3803d0eb21d5c469800f1fc112f625e87570eb21d6c58780290b36165c35285c7079a2b12352c7590eae1d6c58786db09aa0b0c35289928db71d643ab80d90a5b0e0c2cb837d0db512f63ab875901b21a043ad8b0f00521d341c1859706fa0e342968ac5097a0b0c36dc0fb123d1aae27b8b088a5b1d5c3ac89930eb21d5c3ad8b0f0a5a179e16082c3140e00bc48f452d8626036434087590eae1d6c58780290e9a179c48f84d50d561724503802d11f2093c21d86db0dba1c4c568839915de02f42968b6c8e27058c02980a381461dfc428878f01e51b6e014843b049e1d643ab875b161e13540b1886b10e221b4416877d0f22028c07a8053017a2b441cc8aee8d571d643ab875b161e179c48f84d50d4b058c340874d0dc221c4416879101e5179e18981630b721a043ac87570eb62c3c014874d005600bc47c8a07049e10ec2e48c0d0a5a306c36d866d10d61a8443683990efa2b4402980a28a5b1d643ab85970b121ab425884b915fd12f621b85c709a21aaa24fc03d1ff50fbe2d985ae87bb058c18c8176874316a435141778a6a3ffc0bb43138b7e2122151c82d0f450a1633685ae84cf16fc2d7408d811a262c4b88105127d023604689bf02022a62122c5b90b5d07665978ba302562dba0c2c7590eae16442c4851b0a2e17e433d8710829f16e431541179f1a1982070c0290eb61d5c55085c913c5023608180ff139d019e17181d080530ddc014859107061d5c3ae8067131a052c0708aa3002226ac3ac8b0d119e00341ee849f011a2bb2070c377005216441c187570eba019c4c6814b002203840a489ab0eb22c34467800d021e3f9454e8b030dfa309c07ec5f90e2503861bb80290b220e0c3ab875d00ce26340a58759161a1d6c58586830d0a0a8a067c5fb0b5d01d63ae87590c5d019e3ac87570eba2c3418c853502c600a4467875b16161d341c0837d06ee019c3b2879f110601d407787270e4a) (ReplayFast.packedGroup 6 0x181c4ec4071918e0e0c0388609009a028c1c580b710022cf243ec75b0eae00a457185c71555200611081e7032a0bec50440718c12166c2cb838106fa2f4c5ee873500e2070c0698f6907991fde383887d10010e0e05188c70b3627bc2c4842114320e2c37883830b2e16441bb836f0cfe02dc3fb827b098211b4234851b0092220c0ae811d01be052c50ec5fd0402079250dc413169528663ad87570b36165c5e98bdd17921cd4209802915c61b542e38bd715560c4c1e64a09870616241b78221001a05640118090918f27bc5c94883844202540ca802300191fde05b867f0716165c2c8858905f6146c3fb47a38b22162437885150b2e12e44678bc9082624fa051c5fd118e220c3d18389014616bc0268a0903ce088459e4a09809a0e2437889ef0b3616442c482fb0a323e641f28427044218940f140a3918e220c3d1804d0b2e162425c86f10ce628640f3822111a6028c5044a19809a27bc2cd85910b120bec13785191f32109c4c8c22103311e8e2cb8589097227bc2cd842111a616442c486f10a2a1d5c49f87a308260bec60489910e6a2bd2441c5970b1212e41c0837d17a62f7446787351412220c36a81c31e6e2f5a463c5970b1212e44f78bd5182e30844248a090daa307c33985b9118e282e1c485ae94131bc43ad87590eae16442c48afb15fa1bdc37a8a8d15e2281e17d8518918f27bc60786f10b22162428a8c050f4613d45a888c7140b08842d78a0384de0662500c5eb0be230124fec9ef17a90b063ac8757058127ee014875d0eb22a0c37b8ade93f3011404c49f386fa0dbc17d80b3056609f24f8c6791e2127be48987570eba180c3288229168527663ac87570cfa27624f5cbe7077a2f824f4c75b0eb22b0437a8abc93cb1b5435b484f8eba213c4f285cd0b922a9a4f2c75d0eb62b742e58aa893c7143c1f349dd8eb21d5c286870e90cb211c432487b908e21ea4ebc75d0eb6275c51b85c91469276e0148ae30b9227ca424c849184122d63ad88b4909f1d743ad884e93ab264c5f749d393a630aa467c9dd17b922d645a88cf13b6171c4ea49dd89622f424c9c4b117c91e9e3ad87a71325276617e871093a712c460a48498962303a3d3c75b10922bdc3d349d18706165c1be801101f600e24d5c5ed1e65264e4248ab70b9227a23d6c5a120161eb24c8c99114ee2e824c8c4f909ea2e7a4c6c75b0eae00a458385c91401262e2c885890a3602d428a49718eba1d640148b010dee2a4a4afc4eb08b51da63ae87570ed124fe3ac875715ae2b6437a8ad2923f1d643ab8abb15661bd455c47a38eb21d5c3d1802515221bd4547491d89ee2b4a48dc5eb0e6a21e247cc2fb0a3523de2f884fb07b11e8e3ac87570f462a2a43cc7071e2621e247ac4f910dd22d63ae875b1169234e4698b988fa31d743ab87d11461239e0f581d091a712c45c648498eba27e457b8ab481a71d6c3ab802901a621242e58ac291a31c1c7c5845a919f17242e58a2a916b28f44ec85cd1451220e3ad875700522bf42e489fc90ff1dfc3ae8757150618ec54247c78f8e1c1c3eb887e90e312c4437c83708b521ae2fa87590eae28ec51c86f70dea3df2427c9ef13e2171c4f248498eb61d5c0698a048c871cd4321483b8eba1d6c51b8a350b8e289a3e8cad90c762b523dec1e90c551ede20683d88f4f171c4fd47a395e61bdc57a479f90761682012c6ff0dfa00923cec2e31e2d1e467f4862a8f1b17d416f4783941618e45044781877a0e4a3bfc6410c7a00a23b8cba509f6308a3b7c1ab17a91dae27d85f11e591da65138aab0c762a9a34ec5910b2e12ac1be8377053e1d6c5b58c0318122fcc5db8c07050211ec36a8a5a81eb058c05e82bf01e91a46348869d0b5d1d9e12d80aa8ecb15843a546dd8ace12e2355c4450a72167a32fc7550cbd179e22680aa8a671a7c2a087308a5b1d6416886970dd5052e0b5814a899b0e14143820c897b19e405b846c89230c6439244618cea2d8a076c0150b6a28ba073c0ed0006039a013c2c9004d117e2dd83a8886716ec1d6439f89b2159421f859e873b17dc32b413582c60c2c0818134849b0934473824311e9093612782411481076600e8fd48273059c0298533027103c60b1831500a204e206bc671071602c4248846a80eb0b0c26a858101ae03c2013c4dd01f500963ab8759004e247c45a87570eb2009403a804511a60362013c02500ea01143ac875711a6093401380d980223e12013c02500ea011401380d90eb21d5c46981d916e600340098764849b009c06c87590eae0e0c2cb859106ee02e4255824d02960e7203ac075049a003c012803b0eb21d5c4698f84849b1d643ab800f004a00ec469839f13260934006439f86ee1d5c3ac85910706003c012803b11a6404203ac02701b21d643ab838106ee01d40098011041a1d9450e8bbd166a07ac5f640758b22166c01380750816009402387590eae234c00689ab132602bc12642c18cea1c42126c02701b21d643ab85970b2212ac57781d9017a14b20ecc7590eae03642cb80270b2212ac5778b7316d211c405b8b6c80eb00a43ab875915a210cc3ad8b0f0eba0e041bb862f041a16f431485fb03b223e403a802d037e06ac56285c717a501d601387590eae1d6c58780290eba281c2f085c900e907663ac87570eb62c3c014874d070616441bb8167049e)) (q (ReplayFast.packedGroup 6 0x2ea61c0837d06ee0dbc5e38bc1174f17bc8064ba580e217ec3ac875d0c5210044f9862b17460ddc1c0820d03562f4a4f9c5bb13e52e8e0ca8b9d17aa01c40ca810907020df41bb836f178e2f045e985ef17430ef480641098b12166c5ce84270bf61d743ac83e90c5216ec0844b9d8eba1d5c20841098b2e166c1e680710eba1d641f4862f07020ddc1c480470bf618a42de820d018f003c052803300fe003404880c702112e662fd83e2972f19343a54b9385961bb20a2c14502920c940744b8d8b1a161427184dd1fad2dfe29b851a96f319f4057829304f52d2601083a882b70d340ad4b47968e2d242cf4b738cf6144405a846a96df104c1ea4b6d8ad610825b5cf3f1f912da623784eb08d52d8e26b84ab0b0613025afc1ad032d2d5e256846f08d12cfe28880b515c12cf60d58194893f0e2c24f4b3587163fba591c32304a20e12345c7190d152c5e27589fc962b19bc34f8714961f11c4347468b8daa1a2a586c4711aad2a9e33e828d154d2c2e6d684711b6d2c260f481d0941f07a45074b03835a0652580c29504f12bfe00c8f18958f2b1c4014abf87922afa57ec3e907ad2bee10781d2810f021c000808295f31c54388834b0ec92bde16586ea95eb02dc13d47618ec21eba579c2a10d692bc6572846a95df006c1d44aed891a11a4572c00307592b8633d846c814f029c03e4adf8bfe2b3256cc41305bd2b5e3ba805e95a73e7422c4ad18362065209fc11f02d604fc2cf4acf88ea115a566c66f07dd2a0e27b8a8295970eb423784588eef1ddc3f74ac78ec6073a562c2c30fc12afe00a8a08957b0ee41db4abb88260eda3d5c7ab06c92ae62378a2a956f0fa423783ac956b0e1c2da85ae9567008440b8f2f09ee27f422c83e908de2942555c2a10336065a554c6d50d1928ae51585a0954f0ba413d4a9d85de2a724f1c5c313c52a8e1078f0c953b0be41c24a998e1216ba548c2d903a12a3e0d38194951b0d240ae4a8b852e28c2542c8351e2a073c107871d1e8a06540cd817895070f647ce887695030744442c17d05b2221253cc19b032929de40b87b294e700f47a64a6d845e0652395c66f0e561c524eac47313a929a60bc81cf0336083c0ca4a65807a006c1c3800c84cf0e1c337826694c71b5441988610d6d2986238845694a3170c1d64a4585b2074a520c295146319f417f8a2f816609ea515c81708ad27ae41b887693c700840c747fd8ffa0f524eacf5d08ad1ede27587b6932713dc1ec488584fe09ea43bc4f708b521d632e84cd9f9a209a0b2c3230999058e0b18fba80eb059403a417782c605da436c7511ec9218e1c58fc490b302e47c04713899e1c4a42bc1631f21214603889ea908f012c4f1483f80e22752416c071132503d626780f489231d4424840ef8ea603ba23ec75508f91f5601e87d490431d6c7f147f9859a2f0a3f1c75b1f511b863a986e08dbf1d4c36f413782c604da39cc74f0e711cee3a7873a8e431d44390409f82ce027a330c7550cc103ce0b280f28e471d4439147278ea21c9a38fc7510e3d1c963a887248cbb1d5432e47cf8fc61f3a3d2c7e30f491f5e41687f88f5720b43d5479b8fae1e6a3c4c7d70f111dde3eb87768f3320843cc477590421dd2406c85110191fd643687f4900b2214402483d908e21623c3c8470f0d1dce4318772907321dc41f482f90ea215a414c8751079168641c85a08b0320bc2c0482790521602412c8270b01208e41285808fbf208c2c043658fbe0d923eec7dd06c9289e1c38f2a8143059c050415382c2054a3b2c7570ec914ce3ac85328ecf05bc3b345e782de179a031c01b00c512f61c584bc88bf0e1c22f4433870e10ca352c1670d4904d62948134943b1d548044a1b870e2c52085c38b021528661c38fca94130e1c7d84a078efe3e0a0a3c16b028d0ea61c383a8815705bc055414582d605120a1c16b028505260b5814887c70e241f1415d82d205720acc16902b119ae3ae866a874f0e1c1d343ad870e0eb2234c38b08d1119e1c5846688cb0e2c23249fd8bea0f5a1d2c387074911ae1c5846a88db0e2c23643df87120f7a1f3c38907cd03ee0b680fa87c30e241f043e587120f924f9c5fb1ea11bbe3ad86ee8e971d5c3a546ed8eb61bb2375c75b0dd5056e0b4815a8e931d5c3a447478eae1d1a398c7590e6127be01f8a1c81db0e1c076402782da009a4e9c53d1fb51f6e1948fb88f7301347cc41a383460d943ed886d0f711f861b285811f7e1f82422c3650fc61f823d1c03b014a0202321c4b109ea0f647ce845a847b16847858844846f08dc1b5823c80e317f403843838bd6190a038c383071601c433f8fa08707028c2c489d30eb616a43ab85971e22274c03885a30f8616244e986090b3627bc21085a913e627f43d1838293a7220c4e9807113b316c43e149d3941227bc1b78381047616242cd84270b22274c1c4804d07ce281c0f349d3941227bc1b78381047616242cd84270b2e12e44ec8c2313a6286c3e849d993b227f2504c07116fe08844f8c1b7032927662c4859b13de10843d1491d981212c4600463f8f5a05e231bc63f0c6e00a22bdc0450af501c6038806916fd231e02482fb03cd220e3ad87570b2e16244f84801802a0f321c1c59b0b1210846058ff7070501c603880a317390e0e2c485910a2e165c25c8c0b182a274c48e8baa8147) (ReplayFast.packedGroup 6 0x31c2cd8b9d0b121084038802f180a0fcc2fc8c0b17c617bc0168b4b012a010c3ce8b9e849b031c038802f021e09341f9c195179109361bb83810eba1d64317820d03562f22087cb9d018e00bc2cd858908423c8c5a5402f973a00bc0878b5084272eec0c3c1eb1509043e0878007173a00bc03880d30b76289c0218a0d03361dbc3ae875907020ddc106818704230fa4317418796622fa43ae875907020ddc5dd820d03d605e431587b30bf23cbc3b889fc821f2e740178b5101a6166c5ce8589018e108404c8387002a043a017c413005d043e3ec800c805f166c2cb8b9d0b12031c21080d30b760e1c038875d0eb20e041bb802f0bf218a43158407041a16bc33d867509721f4459e88ce805f043c069859b173a16240638421082a00541c380710eb61d5c0c38be717e200bc10889da805f2fc43b4802d005e08443ae8757049a281c1bb836f168a3c8c04a847d00860cbc181887e8423281c3ae837706de18ec37a89fb09a22b6a0c3c10f0b362e742c480c70842281c20a87690bda034c3ad8757030e06545e98bdf147a276a0c3c2110426166c5ce8589018e108450385ed071a01c43ab802d005e10dc51e802911e611f421d804f080e02840c3877b0a6220141f9447d8eb61d5c3a6859106ee00a457188f3122a059c21d80a1058613543be86db10360d9480783190172052c4bd44378eae0e041bb8a1516b22f7c31d8f2303562ce41068bbf03d6285a087c0d30b362e742c480c7084210543b480150bda0e1c038875d0eb61d643ab874d147628d451c8a37086e275c32c865b005a00bc472890502ce0b0c23e8783021e288c186833310d70d943ebc6db0141043e5f8838706ee0dbc16c830303a6043c05987c5129e29cc7978b3900a60f523c1c75914721d5c51d837706de1bdc37a8a2314661346181898b0236003223ec59b173a162406384210b7601c43ae87590bf2118c314862b04ce2fb42038fa5143d10de2cd8b9d0b12031c21085ed01a616ec0388436882b17b406985bb018e166c5ce8589084201c41dc8413082a20ec21bcbe710d6118c60e44158826034c1c6859b173a16240638421140e10545e98195086e00a43c1887c886f1d6c3ab84370c7611f4571885309a21f5c1df487d983a00a439a8069183510562cd8b9d0b12031c2108a0708260ee42f680d300e2105443e863b0f06285451ec6f51e6928563ae838106ee2fc45ac8bdf1e4606ac59c820d177e07ac50a47838eb61d7456e85bb070e01c43ac85970b1217e4314862b04ce16bc203867b0cea3e9425c8a5515aa1a143578c248eff1bdc78b44638eba1d642fc879087431dfc3ae875b0eae28f431c8a4281a7166c5ce8589018e10842cb83cd01a61da41d08c03077a2fca1d0c0d30b2e166c1e68b9d0b12031c21087690742118c5fb83ed16e2224a231c5970b360f345ce8589018e1084069876900e210542318783169d2dc67918b4f8b2e166c1e68b9d0b12031c21080d30ed216445a38b27877a2d3a516c5bd0c5128a65ff83bd18390e862cd8b9d0b12031c21083a101a51e0e0d58f2301990e862cb859b079a1da442885ef15b1034e0638071173a2fa45fc8c05182e0ef41d08bbb0f06034a406c5f50fc91e0e3ae875907d20fb4317820916610e865ce8bf9077a01c45f480c7180a17d40b880cd0f06203460f8a290f5a1d743ad875902f205ec0f4827f074218aa406c7e50eba1d642c8858907260e541f4846f08f611c43148b71181e16a42d585f9016211ac3ea851a8f0717d42d385b9183e1f941ca847b08e22dc4607801701623c645a840d38bea4032066c75d0eb2166c2c8838106ee0332063c071173a1d743ac838106ee27cc08480c701a616f42ab820d0c5e0fa43c1880d1453066c506c19517a91e0e1bb8071070208342cb859b079a1d743ab876910a2224c45a81eb109e1e0c50648b587020df41bb836f17720ef45d8489387020df41bb836f165e0ef4593484f8efe1d743ab8a150c76285a406c07117d22fe460b8bbb166207ac1de88c08aaf17ec020840107c5034e08480c70b2e166c4f983cd0bf60f3c5ce875d0eb218ac31481e907d2100451480d30ed206542314415916a1dfc42740d38b2e166c1e6807117d22fe460b8b31077a0e4c45a80d3109e1fa43f6855706761dcc2d0805d0be610bc39d8415101a224a514c37700e20e045d1820c8ed31d743ab87690efe28a431c8a2c97471dbc0d58bd303562ea20c0c071106a168478a87ed039e2f844288392821317ec038875d0eb61d641c083770b6218ac31485e1080206fc10640c78b12166c5ce8427081a27cc2fd80710eba1d643ab859707020ddc08483cd1746066c0c085a50b7a16e45d280c7041a18bc1ed870f175630745f38b2f177217ac5e14bab87020df41bb836f177a2f445d58b2697a32eac5f085ef178707ac31f4bbd87020df41bb836f17562ec2063c047071210040634bab877a1d6c3ab83930fce1fc441c83b70ba612b43658bab0daa2e9c5f64bab974e2fba5d2c75b0eae2fe460b8c1f077a0e4c3f387f110720edc2e984ad0daa1b2c610418193e62e8c5ce85fb00e21d743ac838106ee18ac3148401041a1dbc1c4837700e21d743ac85fb0c560e043148401041a16242cd8b9d084e011c4f98ba3030200342d78109174a2ea41388198975301c45d483bd178d)))) (q (q (q (ReplayFast.packedGroup 6 0x424014820f0f8a210c42d88670ba6066c0088197001a0a840ed86b717c612b40e5846902e611bc554463b821217e43ac87570b221624228867d07071c4438782ff0a2d04460168109181603861c385f90b763daa016c11101c218ec01682d90be63c3c57d8028860317dc2d7402d8be616ec0848029041e1d743ac802d0602302436a83830e6a30142fb879081ab2b1c1ea402d8be60424014820f0f3e0c043b18c07005a1d743ac862f073203521c1c3830b2204243788589105a14542f9883310c21ad433f82a11e410e0e08483828c7704442e2859b0b2e0f321c1c3011811009631d802481c301c41c1402581c200944c6463b8eba1d6c3ac863b004a1bd454d8a9f0b92278231dc75912e218ec2e489ff0dee277a31dc75b0eb22c1437b8a94870704442e2810917c62fbc31d8bed0f7a1f445f4423d847a0e0a416c75b0eae2c1c0128aa08fa31bc42cd85970b2216241e684210626104c28a84b9105a24fa3dec5b91fe60fa43ab85f70eba193c206810917c617c416f463b82122f8c2f880290eba1d5c2cd85890c761cd45f485f70c9e1ef411784228f7b0e041be837706de2f0231dc6d507020df41bb836f1e8e20cc43288390d6a174c150819b032e2f0231bc38106de065c11a41cd8eba1d642de8a74819b04243ae87590b3616442058a2d019906062dd875d0eb20e041bb862f1692117c00d820c822301c40c085bb070e0424378875b0eae16442c48637039a2fbc36a8ac30e6a27a45f485150bee04420e6c1810c6e16ec0848029041e1d743ad87590eae17cc180879f18121d8c36a8ac115861cd437b8c05039a17dc3de463782121bc42cb85910b1218dc1808c070626145425c891d123d0c062f985a10f3e3cbc3b183008c6f01c437885970b2216245f683130a2a12e441f891e8303042403881810c6e2f8c5f08bed0be216e43ad87590ce611f435046378be60424014820f0e3a16843cf8f251e5e1d8c1808bf3180e00b43ae87590c5e03541f4846f07210c062f98029041e1d743ac81cf03a607a40128afd0c5d060603881090eba1d5c0c08c0917de17c4180840d06ba3d3a0c0c1090de200a4107875b0eb21d5c2c885890daa2b0456187350de61bdc4f4879f0a3614543b1867f03a61d6c45d807102120e041be837706de2f845f488590bee2d943a6863a82131d6c3ac87570b36165c4f987d100e204241e688b50c6e1bc40c088e50be62f9c5f786d515821bcc56146378bf627cc3e8810910fe22d40c0863700e2212446788f3083e2d62424c849116a165c2cd89f302120f343e886810b22162425084b91126234c5564893916a27cc3e885fb021221fc0c0863700e211c45f285ef181e107c5a648498bf627cc3e8810910fe22d40c0863710a217bc424841f164d18de2cb859b079a3ddc31b88510bde21261de8c168c6f3ddc03886810b2e16442c488f3119e128425c8637181e212444946378b12165c25c85ef0c6e20fc55248f397e217bc61148b5805217ec03880691169239642885f3145122d63ae875707020dbc11a8233083e193a449c471155906064f981090bf600a4107875d0eb2224c2de86290c560fa40f48180912721fc4f981090052083c3ae875911ca18bc1f4840111e61c747928393112622d40f5818091e7214480648e580e200a45c181e9154521fe4f980710052083c3ae875907020ddc5f088e510fe18bc0f4820d0aae3c340388be10b36165c2c885890bde2fe420f8b4690ff239447985a513e62ecc084807117c217ec014820f0eb21d5c1f48401165207ac4828bff0e1e0f6c43f8f770bde2fe2482c07117c217cc0c048f380e217ec3ae875907020ddc314862b08020832472c9f302122fdc0388be10b2e166c1e685fb071200a4107875d0eb21d5c2c4838106de16f43a686290c560fa40f481810bde17cc5fc8bff0c9e107c467867504662fd425c8bfd096206ac3d348cf8cf6277243fc9f30bf600a410787590eae1e7c3b188cf0b4a1c4416c81d310fd233e2fd875d0eb20e041bb86290c561004051820c90ff028c5f0487d895611a2427c5fb0712044241dc19b03d205e23e3c7c703a51f463e886730bf616e450547d18bf61d743ab807117da1f4460f864f083e2d523ecc0290eba1d643ab862f0c5207542d287108fa327cc5fd810918320ef42f78029041e1d743ac8835174e3c541084783948a1c423bfc47114551dc62fe8201007e078a3b7c0b708d91da61f682de8e9b16f42d7465b814a01f224fc00f093d08460e781e9042118ee3ea80cc89a33cfc411447d88de10de3f28394882b12b40e386b887e713d422d43a189ea21ba180c5a11e5e1e7c3b1875d0eb20b7c1ec83e9004a2c24317424d8d6a071e4328f46821f17b45008c0a81a7012418081e6818f17b416f402f86fa0dbc13b8af511060aca014c0290b621d743ad85df018e00bc1e4875b0eba16c42f08071037e0332017c02f0b362e742c480c708423c8c5a1402f93b200a2016c1e9039d00a606380710eba1d641c0837701a616ec017810f005218ac1068b3d179100a603880d3005e031c0878b2d173a30145f185bb0b361624210824d0c2600a44278bc9038e07ac43f8bb703320084132818e8053031c038802f0bf2302c5f18b9d180a17bc601859b0b1210843ae8759005a1da441d83a10b8e00a43bf8a3e805b) (ReplayFast.packedGroup 6 0x253e5bd892382de05b40098922927f05a40b582fb0239248e0d58030923f05bc0b48914923b00740b5816d015e2d9a48ac2210121244e7ad8458921716640b7859302da00c400a80110945241633f846891e70084193861b0a6629422a2c62b0c5a0c9c2a2873091cb110432482570cd5234e31888cf8c5622ee223866a916b088c0cc489389ae22462b2859e910714341f2487f8cfa09ea433c3430ac604640ac48638cfa09e242dc03b014a003c189807f10b30ca40a34851808e18141f2484985962bdc37786bd0f451f8e3618af68f930b543f141378a6a3cfc7c787c90e4a04dc17181ec907f159c1a586c90e8d20b61fd8b98900319cc148827689d313a407d47f98b6e06223f2c5a70bc11f66286867b07ca001c23547d184461dc23e1c40715dd1f0601f81e3068207923dfc6630f7a0d3c32747bd8cc6194a3d6c5390a7e11aa3d3c6630c591e8e2fc8fa0804b0094591413f804a04fa3c8c02515391aae01286aa873f00941cf4165804a05923c1c0251fa11d7601287f88eb700947ec459f804a167a1c2c02507091d6625883b68eaf19ac12b86c783ea078a35bc4eb081a0f9a119c27f04651ace20683e286ef0ddc4e6469d94ba242c05e89588c7f04044b7463b8c1216ba31cc3970fda216a31bc68f08b2205c42d459b94ee11622cbc9ed0729164623a8f548b1319d47d1446392ea270c07f8a7e8757248c4cd810313310e460528032870720e443085d315561ada1c0c02103150df617181d281a7181c0694377952e03fc4c44127809202cc093436f89f60b8c7bf4317807e0202189c00f0f450b067a2817a84671eb40bd41c789ee1162015c1c70055084e0f4863e8423005c7c240eb802e04ec05680ea839b011c04c41cb8e6a23420c2c6f5137d060602681e4822301340f34109896228aa06ac1f90032062a066c6ad0e71031e00f83a880e3004c0d58036805f004c088402b8e6a1aca014c82f0e39009601281091711009601283b90052165c2c4838106fa0dbc038802b0b46169c2de85bb019a003c017869d047200ec052800d0066024c0ac80ad01f500be448802507720424014859b0b120e041be8423011600bc0e18034805700ac038802f0d3a224401283b90212031c18b83af08260ef45f48bf90bea0e1c0c08407002a2cc406a8613042604460d5818a81ab00a41c08071005e1a7401283b90eba1d642cb858906ee18ac2d7820d035618dc3d386c70981031e108802b005e1a740388891004a0ee4428818107d2031c5f4402f8212166c2c48421084617dc1d5402b80e200a4107875d0eb20e041be837706de08d42fb869d1fe618ac20683e903d203545e040258eba1d6c01785bb00560092087c28102f500960128b8e814707ac7f5402f804a00bc0518be70212300c1088109081a1a7418b40a3805e00a43ae875b0eb20e041b785b10bc2066c3e18235037e17dc7f9862b07d207a405188c1175d028e3e18bc6805f04243ae87590b3616442fe802f0b6218ac31480698402102a017c02517ee01a41c98f25005e1c72034c10918061d743ac83e907da18bc1008b2e805f042460185ed182e244c5e9402580e20092016c5c9155d0096088802d0b8a00a41c0837706de009401780a3060601a4441823504661a740458b3503962742051c2d9021200a410787590eae0e041be837706de19d438784eb00d208d434e8bc9178210347bf402f87020df403480a2804b00b4014838106de043c34e802d02220b0401780250b8a0424014859b0b120e041be8423045e028e0e181cd019a0e1c33c874c805f01a45ef40258582028c08480290b3616442c4837d06ee009428a898b030a0e2c33b874d06261a74211822f0086023c017811d053e037459a431380520e041b7810e822300b4014838106de04420e5c59b0b2e2002051c02907020dbc05181118bee043e0348234814719b40e58882805b04243ac87570b2216241898451005a17e4051866f0705028e01680a302220c4c0168463021e17b45f4869d00520e44084859b0b12108a1c8c38106fa0ddc1b7822f1781043e5f685f90eba1d64087862907d20e441c38f6a87232fb45f084710fca0e42087c5bb17c211c421b40d58bea0352016c10f0d3a1034016811104222fc44898bde842300a4107875d0eb217d43cf82df0ec60842087c02d021e01c45f8410f805a044401481091846043c107875d0eb21e7c3b181cf03d218bc1f48ff705bd0c4e016875b0eb218ec60a8639184e16e4189867117fe1a840e5846f0bd210da31cc02d0c7630ac0888029041e1d743ac86d500e22fc42fa883510663c5441c8861039e174c2e781e9033618bc1f482df081a1a7461186370c722bca34ec75d0eae0d7231dc1110c76118c0518be488c717e4014820f0eb21d5c2fa8463106a169478a87828c7704443ab87590bf219ec38882d90052083c051863b0bf219ec1c5837706de16bc2dd80cd016e0e041be8bc10d3a2fa41d58b448d3b00a41c0836f0c6a3c6c11c463b8bea3c5a0e5c38b04890446084811117e600b460585f918121714014820f0eba1d643ab85910b1218ec600838b0cf61c44387874d17920b642888bb70b5e16e4603869d0daa02c43c887ed07260e541f4846f0c5e1f6443181e917c612b40e587c10f7e21847a286b702fa0a8413f82788f2302c436a82d90716)) (q (ReplayFast.packedGroup 6 0x5ac4e5495b97aa05a40b58a67134e04044ad4bd582d205ac0908b7697a701041f244b98b32162c25c43838daa0e0a5e8c1eb182118862fc862115312f2633e8716978f1c5407e867514012f062d885f90cc63e845de87090c512efe33e8fa2847b17ac11e4bbd8bee198c3284bbb8bee3e82584c41f16112ee6127865c90eb093c21d8874958b13545624bb38e6a1ae25d7c5fb008210041f24533816e2bd4299846a939f088c0ca46fd89ea3cb20c2c1850dfa1bdc4e74185830a26da4c4c7930eda2eba352c58b0b3a1082240c4810876093c3f0836502661b6c3524481849e120203ac24f09aa0b0c18c8075090305341b286db0902262203ac535087613542c0876d0d4a04ac03a4335916e05a44db816b067a0cd40468bb714cd2ec624086db09a62ec257bc59902d20afc15d8997134a1a6c3e448958b320dec0b48895111a1ce435686eb0d021a545d94adf8b32162c1bd836d0d7e1bb456f86ea8e6f05a4457816b065a0ccc4d48723976e0232261c16902d603fc4578bb7011a05bc470843b061616641bd815f0a5a1bb457b8b9f139a03f42e2868118521c8c444888b1f9a20ac39b84c2976f16642c5837b06da1b043768adf15ed2ece39189cc976310e45d7d00f0256027a25ec679016e09f436484bc97571a6c4bf4ba982d205ac08281030dfa24f25d3c16f02d2237c12789b8974b05a40b589bb020225b231fc16902d618fa5d1c16f02d2237c21d842f137219144d848fd82d205ac0b688fd020224024c4c6a50256403a4c3c16f02be05ac0b689691312261c46e88ff130a0b6c17087510586093c21d884510aa19724e5c98701fe272a5cfc0ff0a6a2732481c16902d605b448180ff11fd1eae15a87ab02a52e760b4816b0dfe1bdc1bb49bd82d205ac37a863f8c7e26f234cc58b0b3a011402684248197032c07d45d5855e19e42ff873d0d9a1a6413c800b032e16bc16a85b90ba91a6633c82af0bfe1cf45ce86cd1ff23e5c1688ba3173e1c3c17a855d032e175434c85af07120e2c28b81990b2608741c24ba38e7a0abc33c86cd0d2e065c2eac2af0cf21cf43668f9709b61bbc2ff8b9f05ea2e7450b85d5104206c42d7864f070a3f3c1c4859d08452e7e15786790d9a136c7908b830e2d2e761748ac1064e09da5ccc4b1159d1ff62098fc3075a0ee41f487fd15751cae29c872a971f2e3c6a384731cb5216629e8858972f02bc059856d02b20d9c1b4834906860a7c13b4b8f88e211d469e42e781660b9c13d4b8983d605e25c1c55d09752dc6110819496df180c3294adf8e8e2b7c3a54a0d8c12283224cc2d10d361bba249c4930932167a5b3c3fb07c92d96301822903cd2d7e3b38443089e19525acc66d04892d5633a8b518bf21c5a5a7c3e5087a0f9a5a6c5f90cde1ca438a4b4b8e620c841468af4968f00541d34b45888219aa479c2090b7a2ab4203862d11e618c25a1c473072a1fac40a8b2296730bec0c04b318bde1682597c2950ce61aa2596c225042e0e12594c0b3164f09ec162827c931b0cfc0c7898d14f5224e21e867b0f5a19ec570889308d528262418a08964711cc22c4b098c020f9a583c1eb1e9205f4582c7870f612c0e416855f07c92bf611280a5070a03dc0184afb81663fc20e5c5eb03952bce2398f5e95df17ac7a34ae382de05a4049493f816624fa56ec9fd0bea3e7a56dc35306aa1ac256ac1e902f92b1e3398278958705bc0b6819b00712b0633e82e90e212abe16682c5032d2ab600c8209031d076614981d8955713e422d4aa585ce0e12226c031006e11343b34aa3858a16f40c64aa18bda2dba261c24f0876197a15bc2c309aa03cc15b80a0897f130c2c284be953f0e247e34a9d8ade057254dc4f908b12a162d48a758332065c13c827d0682094c16682910709081e1038203070929ce22b8a5d9eb60e5252ac34b0ace1b243a54a3f864e14ca3fcc601083e0f8a0fbc1ab002616dc581818d005e065c1a382c5004907c61648196835b06b410a81d50ff1075e0f281e703ee07c410f8384835b06b42db80010316075c58147f9835a078c0f28b5f0ff2087c1628a3e94a315843868746948b18241a783450221290e3048347067e044251bc34b0e8d275e2ae89d694530fb41c941f983f616f431840d5803207e406a8a29146e063a51fc31b070928e60f281e30316063c0de831b147128de18d8a36947b180c0f14a3b8c1206040f18a39868228de1298384946b151c0a54a338a86052a0dec1bd031528b600981bd031928a60fc801901aa0b340c74a2389ae13023cdc79b1005287e225866a942b004c0d58a14942f08bc0cc4a1583160c8c0c648d38b7a17f40fb837306ce07840f28001008a063c0c5823b064e06b44694a0d809a0f8a505c6cd0da2136c3774a078ad61d22500c56b172d27fe0d9819293f7157c2b2846c93e70ef41ca49ed808a0884301899b933615ea4f4c4b1150527860f3831d03c5277610a82610329276e11181e293b3180c32b483f8e1a20fa4ebc4d90d5527462fe85ae8d7b0b2c5c986ef0d7a09124dfc1ff13330bb40f243178a72102a089c1951332079a041c20113de020c18b831f0226005c0a3499b832a26660f1833f131b0b1c4b7498b83ce25bc0f1497b869215a40ae49718ada15bc32b41818c1206024b7c259063a0e124acc4fb0e0d206622c87891031) (ReplayFast.packedGroup 6 0x3f40c28491166e222c10482a3027202742d780b9134a19cc14f40f182d22f5403a80ff115e0c2c481815f02d60dd42c980f10ae615dc26484cf09aa134c4e389c5134e270456f8af7011a211444a86f1173a1a5439840f182d22f5403a80ff115e240c0b580f1056a0b0c15d89a9134e26945db808d025a0ddc5cf8b9d0922222c440888f0262154c4e386c317c2130c4c2413182de05a45ea807501fe23840af882b08761ce44c286ad17c104b62cc83750b2614b434b8b550e6103c60af807506163f240788845111a1f747e6815102de05a45ea80ff11c2162c0b5836d0266027c2b8805100a60eac23186270c3e0ddc4c2872517721bc40c286350e9103c60b7816917aa01d407f88e1061605ac21a843b08c6261430d861f06ee0eac028813680eb2f540b7816902be05ac2ce837f02da22dc4db890f11da04b40788075029a269c3a984d5026216e45a68823011a0cf42408a9302c6171433585f70f9504ce3ee87e102a204cc04f413182da243c0a689a702de23b40988a93049e10ec15b413182d226dc45b8bd50b1605ac2ce837f06da04c419e8339011a2894323866b02ef1d243a586750f4504c60b6890f029a269c26a875300ea03c4096816f11da057c0b5859d06fe058c2e2866b02622114188888d1422014459980870c360ddc29a8726826305b4487814d134e13543a980f1025a05bc4768169136e2f540af816b048e09045088a250262187c323837714fe023429a8727086a156c26841638ea621b43708a9710e6187442282471421053603a80f1025a05bc476816d17aa16641bd815f066a053458c86ef0b8a045c549882117b905365ea833500ea03c4096816f11da05b44878169136e22dc0af816b0b722d34411808d0e9e0534549824f090221142bb84cf111a2a243938695152d05362dc88b717c901d6078812d02de23b40b6890f02d226dc45b8bd502be05ac1b082b505860aec4ad89a714922edc046855b00ea1a5c34d8377151214d426780bd0e4e05dc445805100a620ac50884630876187c549407582da243c16189a7056a256c15f89df06be22dc2cc837b06ea164c410884915261cc403a837681e305b448788b70b320dd42c98681029a2a5c39880f1056a0b0c4ad8849134d03c61ba85930d02053454b87310bf205b448788b70b3203c405c80bd151212ac25285bb0cf616ba078c16f11da0d645088247025a05b44878bd502be058c2be857709aa03c44d382a3066a0d920b1c16f11da0d645088051048e05b448781630af21d7a0b1c16f11da05b448783591422014409686b0829b05bc476835914220144123816d121e14d40b189a709aa0b0c0a680b915b6215a0a6c163134e1a0c5448685149205b448782c3029a05bc4768359142201441238681025a2f542cc837b06ea164c14f84ab02e20e640f78a7d17621f320b1c68102de23b41ac8a11048e01d45498751025a05b44878bd50b320dec0af86ef066a20842eb89df14fa0afc5d88364829b1a040b788ed06b228441238075152616641bd8a7f029a269c37788210bae2b0c4ef414d82de23b421a8359142201441238681025a05b44878169136e2f542cc837b06ea164c342868309aa0b0c5248a89029a02e414f84ab02e20e347da414d8a6a1d4442b814d02c50d66340812d02de23b40b6890f0b320dec1ba813106ee14d4188835f0496093c4ef8a931042187c4d38a7f0d0a13540298a4902fe0a7c05c86b0862304c41bb816f11da01d4549861f14fe10d4029831102a2027a188c16f11da04c41bb80751526187c53f860d0c3204b40b6890f0b32164c3d08139017202f454484a50cfe3de203ac5350ea204b40b788ed02da243c0b489b7116e2f542cc837b02be05ac03a843b134e1bbc19a85c5143a214c42a8fcd0db621145f182b513be256c3e48bb714fa0234269855b104d04c61ba85930c221cc431188b71ed504b65ea835906b60c540988311025a0c645088a49152e1874549816f11da10ec0b6890f0b32027c3af86db099e13544298a89134e19842e2849893931c9c21a84d0822f093c21d811692ff05ac0b788dd12d22f54123824f129218744c248238b160db43a487470cda0c0240fc61b1379133621d84cd1439201621a8053104620141f8447f82d205ac5ea8b4d124e02fc080852911fa1a040b686950d2e039c4d989a1099e02f415d847e817f2f5449388fd169a1a040b4816b02da227c54a808d12fe1a5434b80e712ce254429184cf057602fc23fcb7509f211fc40f8793201d25fe0b4816b12560cf42a8816f11b216641bd816d0c7e26f4293871f110222244478fcd0e721ab437685c5143a2f7c4b54927969a1a045ea859906f605bc0b4816b02da040c08288d711362a5404686ff0a9e0ccc493893d061a1c844408889111e3f3439c86ad0dda171450e8bdf1271249e0b4816d02d623ec34a869701ce24cc49380bf16e90a0e0b4816b17aa2d344538a95011a24dc19889030d02057c16d8b9d0d2a1a5c4bf8955057602fc7e48fb3050526160b4816b130a03fc4e44be597ae2f825f1c2bf013e04c44224be18b320dec376816f02da2f7e2ec8bdd8bae00e25ebc59d06fe19b437183010cd52a562c5836d0e921d1c2fb8b58934f2f544d38a9486ef2f540b4816b06ed299e1bf836d03ca0784022823a939707ec0f049a782d2))) (q (q (ReplayFast.packedGroup 6 0x18845008bc10e9502fe03a8bd50b320dec0b7816902be05ac0b680bf020214a408188df120222ac4dd80d701e21f243778821135a171406689b9174e134c3aa8a1d10a62ec441582b50a9e1c8c4ad40f181ae01d45ea80bf020205a408189bb115614a40b5859d06fe1a042dc8b4d104611fc046863f0a9e26f418c87271102223c0788357174e1cec2ec86350cd503c634080bf17aa01d4081810102d226ec23f863f063214a439388891f9a2204447816b0b722d344558823011a26f42a780d702de237c2cc837b01e20d5439c86ad0dda17142ec80cd0cc226e2078c681017e2f5403a8103020205a44dd847f0c7e0c642948727111a222c0b585b9169a22ac411808d0e9e035c0af884501e20cdc4ad40f18e9e16e40b488ab02da24040b788df0b320dec0af837f06da2ec442289ad067617744ce86ed032219b418082350bfa1af206bc07517aa02fc0808169020626ec455816d120214a40b5899501e21a042dc8b4d104611fc046863f137a0c643938887103603d44d9869b134202ec5ba80d7121503c65ea8075017e040c0b4810102de237c12589bb115616641bd816b0dd61bbc06680f1013e014402983ab135e189c3098fa10c7e1aec33a8185173503c60b4816f11be0dec2cc86ef019a17140b6890104960afc2c9877d0db6206c3fa885301ea19844d989b90bae26b426983bf121a403a066c43b087226e42eb89ac817f01d45ea859906f605bc0b580f1017e1bbc066813311b204dc21d843912d6175c4b0413782de05ac46c8941049602840b7816b11b22504125837b0b321bbc2e2816d0db6214c3308bdd12d504ce1bd859900ea02fc37785c517aa05bc0b4816b02da0414490813317ba24e2099c16902d62f5403a810502de235c1258132819b2f5403a80f106f6166405f86ef0b8a03340f7816f02d6236409b896a83df0dec2cc8075017e1bbc2e28bd502de05a40b5810511ae24e409bc24f026710ec50e87d710a503c60b4816b174a041449d40cd80ea16641bd816b019a25b405f8820819b01d45ea859906f605a40b581051276249c410407597aa16641bd816f02d601d4453896911ba0334123824b049e25244a189850c3203c44d388210bb22f5c37640f180ea03340b5835f02da23fc26a80f300ea03344bf837702d605bc46e824712922f544b4824f130a187c4ba8531086a0d6c1b18169126e057c3c5881b1e7e2094392855901e225e2096c4d50586207207fc58b0b3a0dfc1b6864d0e9208e421286210bf21a641f240cd819a03fc0b5807512d22f540b48937066205b447f816f11ba229c0af83750b2604b437882db0e6216e4411808d0e9e0a0c0f7412d819a03fc0b5807512d205a449b833102de23742cc837b02be028436d812d026e269c37581330a5a2d344aa8b1b060e0d9209bc16b02de01d446e80ff02da0adc47f412d82d605bc03a88dd01fe028436d816d11fe04b415b89a6825b03340b5807512d205a449b8331114e057c099813706ca0c24183894912aa1844311812d0d7616ba09bc16b00ea25a44538bd502d21d543a78b1b130a02342fc87090c2a16ba099c16d02d601d447f88a7056a0aec4ae8955176e04b2066c0ff02d601d44b48bd502d224dc198816f11ba04cc2b8813705460234050877905c2223c06642e1826604dc0b5807512d20ddc186875102d224dc198816d11fe16641bd815f0ef61b6c79f83650e420b0c34086eb134d0a8e0b5807506ee04cc0b4857112d20c343a880ff126e0cc40b688ff02de2374453815f0f5625745db81ef934e0b0c435413786ee05a40b5807502de25a44538bd50b160db437882e30dee1c6c078808d0e921d1c2fb8b5916a62fac1148096826705ac03a896906ee0c343a880ff02d224dc198816d11fe229c5ea815f02661bdc04680f112f215643d58ac512ba2edc4d340f18de2162c1b6816902d62f541bb807512d21bdc04687470e9218d4453859906f603c43258b59130e1bbc35d8fa0826705ac03a8969061a1d4407f8169126e0cc40b688ff114e2f542cc837b02be1c94440888b111a223c42282b505860aec4ae89a712aa2edc046855b0e7220ac35684cf17561baa07fc16b00ea25a40b48937066205b447f816f11ba229c5ea859902be15fc2bc8435087610bc231898512f2187c305861b06ee252c0788725111a211415f82b50586250c4ae89a70bb21af2078cbd50b1605a40b5836d0de21bdc04ec08d0c8a1d2203acbd502d201d448180ff013a04cc078835505c21cdc4d384d5026e0ddc5cf8491029b221c09cc81b01e504de5ea807501fe027409980f10e6e269c0b4816b06660234197899f065a26a416e816f11c20c2c09b8985087605341d586270c46270c02981ef0272214a0f7c16f02d2238421d88af0b160dfc1b686611772172431a899702c71d243a581910b1208d20a6c43b00a207b43e681398db6027a09bc169115e05bc470858b02d60db430d86150c8e18744e180870e921d2c0298589164904ce0b7816917aa01d407f88e102d61d543a88985139a186c30e89c3010e014c588409d82de05a45ea807501fe23842c5816b06da091c120824f0756267c4c2860d0c3a027432387490e9604c633a8714813b05bc0b48bd500ea03fc470824f130a05ac12383ab0c3e270c029861d173e0ddc30c860d115e0c2c481837b06ea) (ReplayFast.packedGroup 6 0x5ac0b7816911ae0dfc1b680f10cba248431a819114ce08d207ac16902d62f5404f808d017e01d404e810302da041447d84d502de235c44d87530b160db407a885502020eac1848247022e15e42938525127a24bc30d89390cba18d43108748822f22340b4815f02d6160439280d7127904060b5816f02d2235c0af81010b0210d421d892f0c3e24e2080c16902d6040207ac0bf17aa01d404e810302d205b40b5810511f60b0c0b788d70ea6057c07f83ab01ea04062938525127a189c49740f597aa05ac0b48075013a04140af80bf0ea6040c0b788d702da23ec16180ff0756027c04684d51136162c1b680f5127a184430e8623127221d431a8a990e9103fe1848247108903d605f8bd500ea0274081816902da05ac08288fb058613540b788d70ea6057c1868725108a222c1278247105624e41d584350c3e24ba04fc0bf17aa01d404e810302d205b40b5810511f60b0c26a816f11ae1d4c0af86ff0a9e0ccc04f893d0a4e0c34392888b111a20ac42284350876091c49789390c3e0eaa04fc09d066601d405f8bd5020605a40b6816b020a23ec161816f11ae1d4c2cc815f0b3a027c2928523125e24cc30d862712720eac18481170b8a171c49683990799027e5ea8075013a040c08280d70666153c37f8733017e05a40b6816b11f613543a9815f06ea1f7c44787390d5a1abc49a809f0971035e0b5816f02d2235c21a843b125e186c49c409f8cfe2d44299409d80ea05a40b58bd5013a16e45a6809f020222ac411808d0a9e05bc46f85290d0202fc47e84d50ea6057c06b83e9086a014c402882b09f613dc4458b3718261c7c04386710c7e18442d740d780ea2f5404f810102d205ac04e85b9169a22ac411808d0a9e05bc46f8529017e23f416184d50ea626bc06b861f0c160eac18a80510d6202ec4d087130b5e1a4c4d940d782d205bc46f815f13722e9c07a409f82d205ac5ea809d0b722d3444f8823011a01d4495855102de236434080bf11fa0b0c26a875302be027c066896b01ae0d6c12389450c3e18744b189c90c7d035e0b5815f02de23640b4892b0aa203344b5833d026610d407f881f12c50336127843b0265027e0b4816b12562f5404e85b9169a227c411808d067a01d40b788d911fa02fc3a9815f0a4e149429181850c7e258c4b3896b0c4e1a7c127894512a20c3c096409d97aa01d404f80cd020205ac29289630a46259c04e896b017e23f40b7816b11b210ec12782c309aa16642c980a10efa1b6c40d8853201e287405c85c709560e644b0409f82de05ac03a8bd5019a040446c809d12d610ec1278551017e23f426a875302be04ca04ec16f02d601d45ea80cd020223642a880bf11fa0b0c26a87530b1605a40af836d030a02744a080d70b0220ac3b68793111605344a28247013e258c30d81370c7e252c37886f50fc2023419c87490c8e25320a6c18502d623f416184d506f60dd430e863f01de25440bf829f0172403a04fc16f02d623641238055013d04de0c2816b0c3e186c4a587250c7d035e03a8bd5019a04040b5809d128205bc46c80bf11fa0b0c3a98169086a10bc21c896312ca258430f85db128a035c123808d067a04dc07f409d97aa01d4080818502de05ac46c8551017e23f416184d50ea6162c0b4815f06da05dc21a842f12c6259430d863f029a1bc437a809c829b04040b5816f11b2057c47e8551030a05dc21a89630c3618fc30f894b029a1c920c2c16b0a4e149431f861b12c505de12581338b021db405040ff82de05ac46c815f0af210d44b1861f0c36252c31f8845111a1c92066c0bf17aa01d447e82c309aa16640b7816902d6164c46f892b0a5203340468177026e10d421d89af1372187c30d83ab01fa0c540288b370e261ac420388eb136503360b480cd132a05bc46f80bf00ea2f542c5836d01fe10d421d8ba3135e26e43a587490c16186c09840ff91fa05a40b788df049605ac495852911560b0c26a875302be0dd42c98989111a21542c084f30a9a12444d8863f0e621c2407889b90f46035a078c5c9143903360b488ab02de237c5ea816b0b3a0dfc0668ba7048e09041d5899d0c3e26bc21a81770266191c33540cd80ea05a40b5892b0a5205bc46f80bf17aa23f416184d50ea6057c066808d0a9e03c44d680ff026e05dc21a843b085e26bc4dc89b10c3e186c47283ab0c7e267418a872506762daa0bbcbd500ea05a40b5808d026e153c4958529017e23f426a875302be0dd42c9882b1116124431f87310bf22f2209bc3750b261bc439889bc81ff05a40b788df02be17142ed813681e310e407840cd80ea05a40b5892b0a5222ac0b788df017e2f5447e82c309aa1d4c0af80cd01fe17140998137899a26e2099c58b06da198c0bb40ff82d205ac495816f11be057c2ce837f01fe26e43358ba301e103fe0af80f5887603c64c48580819b05a44558bd500ea23f405f858b06f60dfc1b685750a9a152c4d889b5019a035c4dc80f10e961d2435286c50d9217e438a874d0c42070c42880ff033103c60b4816b125605bc46f82c309aa18d45dc898910a9035e2ce837f0c8a19aa066c1690a9626d42ba88ab0b160db42e280cd0cc226e4331874b0e921b143d140cd8b8a05a42a689b109e605ac4958529115623f416184d50b160dd42c9836d1096213479f8fbd09221b7c31f86ad0e62)) (q (ReplayFast.packedGroup 6 0x1f44221858f084d0416082829f05fa0a9413e44c38606057a042c0b708d211ac2ae803f040227bc47c87ad0a7a003c0424425868e0092085c9d30109027e65a810b013d0e0e2f7879e83fb11ec6558ca7099e20cc796838f0705042e23785a503fa109426184cd0bc2042a266c4cd08de109407586151a16341466784f709e215fe7a38f35102a0ed422d44cd83fa15fc212ccc308f6327a0fec1fd0162186a0fec425099a11ec6614141802e05040fe807c8c37330c30ac4711979184e68a847b195d18462ca84c08c1f0cfc1c24435836e065a212c425086915de19f85768c1b0c7c0a345c98f6a083c53c817a8a471c2c1908730813f01bc04f85c90a46175e2d884d30bad172605885c88bb3176468185ef19e9175e2d087ed0bae0e522f0c46b09ba157429684c08bb317b42fa8cf88baf0ef465f45c98b4e06922bfc0170afd16261f38b4f112115fe2d386d6813f32d404f806e8aef0d040cc45338a660e122b8c5830b0a12aa2a7c58f0b2a12aa299c2a9097306cc0cb44238b4a168c32786150e1d027e2d8838d0b4a168c05b813704f20a942968553067e058c659809f030a15dc29b84df0b2a16642a7831d084615c42bf8533197e330465d83bd0826292a04fc5b10b4a14b465980b704f20a941c68553026e058c19f85a3097211742c685950b3213642a7831d084615c42bf8533149a294c1de809e8a6714cc661457f8b461994327457588d215d42364571867e02dc1c2836305d215c218ec50d0a1e0c722a7c03f0a9d15f61a6815c8973169429684b90aa515e60b6816b01c515de0c2832d0aeb14dc2554573869e1d222b8c51b0b0a157443e4559844627822a9c0b7065a2d8c235454f85ca153c10a83848847108c2af85650659154610582050709110e2af87d10106110c213454f85ca078c0f983848a5b02dc29644f18bda17d468787d119f5134e65d85f5196d01be65e84d300de16c465d8cbf077a0e543f684f10b4101be00b85a700dd15361de853592260e52269c54d0b6232ec29a8cbf09ea0ef4269880d072915362d88baf09d614d22a5cf451e4a20bc0bd83950b9a1a3229acc9f197e2c8c1de8a5c8a670a0464f453189ee0f5a296c2af04f114a627b85f51ea9149e0db8036887316843f684388a4b0b5437744398b4610e42c845238082169c434451f816e09e228ec2d9026d10e6275843889e714dc29f83e489e317c42fa84d289d313dc59144d3996e0e4466344d18bea0f62267cca70bea3292266c0b1193d130e00b80e88973157426044a985fa04da22ac6b708a90c26286830911260f9a253c2fb145d1266254858d094d124656983d6890317c42fa8cfe88ff0ef421b446389ea17c47aa44399ee20f92082c1fd02090c761818401063910d6654847b1a150c761b9831d063e027602085a70b460f8c04e8086885f0f8c1f383e909d63d7a212c47108e632b21dfcf5511e213ac1f483e4875711ec1408f470f3e23c43c387b507d203160628feb025207a4042439185fa27ba1bbc5ed0ff900ae2f5802a86cb1d542664363867e2a921b0c5f30f8d04fe01e813e86bf19fc5a5435b8b8226320d6c1dd0359090e0268a3a810700fc04140d586820352089c1130331040e21e8102817f090c05f4359858e2a8a1abc3fb16050d5610a8a8e86a7003c1c8433b8b7e2bb219bc5fd1395032e27180ca866b17ec5b343318b822cba196c67f0edd0c661e28a08862b17dc3de4311859203ea187c9ed142d0c362fb87be8617181c4df43098c0a220a170c045123d0b76022891485b718143ec42d784462762093c2fb024d0afe2fa83d4856f0e2c42342b58a6a1242096c6090259035e2de80d6811b0d1404642a389c21262141c04516c9093e2de8aac84970d4454e41f7924607da120c049127d07be26d87e283db16ec3e14185816e24120bbc2d709d1058e1a28a5082231824088415f8cfe3c820a6c5c3169104de33f8af482670e2431d413185a603ea096c04d07c9045e33185e0820b181c4cc41038b1e165421f83a9074e16fc252410185ca2cb207fc51f0b06147207ac37106e63c1a078c53b0e61035e00c8209031502fe31e865e813f34342098d00813b110c53880aa811b1c342b0874880eb162c0b4816b06da2f5403a809d0206041404f808d01ea035c2b885750a9a24c405f893d061a1c944448fcd01e21d243a585f9026103c60b5816f02d2235c31a8645177224e205fc16902d62f5404f808d00ea0274082810301ea035c27885750ae202fc0b688fb058605bc46b889b0ea6057c07885f90e1218842d7892f0c460eac043805516560fc40c0880b164a0b7407f40f186ea164c07840f582d205ac081810511360dd42c986f1175203c654a873081af05a40b58bd5013e023405f8075013a040c0b6810511f613540b788d70ea6162c0af836d01ea0d4c1978925025a035c49e8725111620ac21a843b085e24bc49c89310c16191c5e3874881af02fc3a98bd500ea0274081810502d205b40b588fb09aa03d41a9809f011a0cb4494832f124a04b408b87cf05ba0d5c0b788d71136162c0af837f06da035c4138fcd020224bc09983ab0c3a188c49c887501e218d40b18920826701540f6410181ae05a40b5861b0c1e189c0808938825b05a40b5889b06ea164c29385250a4624f449789330c1e188434887308203) (ReplayFast.packedGroup 6 0x28405780b31a3636746c085b90b7616c46d28d9b0d1a13a431f409f813e03d405b85b90b7616c46f48dcf1bca0a0423d83bd072a165c6d887eb0336065c41e82af0c7503d605b839a813f028404f85bb1b9a186c21d8150813f071c05984730b7216c407a820b09d20e541cb83bd07da027c628420b88e636346c883bd0c7e0a043f58597102a360c0cd8b99032e0abc6c940f58b72071c23980a11bbe091c140863f0a961fb4105880f0e3a36fc2698b99166203d2274c7eb102a13a20e3c0b3015e02846918d190b7216ec2d885d71a42071c693462388ea11622e8c2cb0ddd08fe05b823e8a9b02bc0598d328a031c6434744f18e3a3c9431f44e7877a12be239843688ab0ec41c9443b8bea10e627b85a11e6a205c1e3c3b510ed071e31f8f5b038d0e9e2d88ec0848f16c46ed41c788e2071a105c0a11976139c6d741a38b7216ec72d40a1816e068c05085bd1b3d068e05b81a30a9a02840d081eb048e168c0018007047e0e6c05c80a3050204ac3d98b070eea1e64237847b00be0fa41f283e309d63d5c171855f1716373c6f683a702061404105439b815e3492123c0b7048d0aee3bb805e848f02842dc8de8834702dc0d1423f8166362a0d1c0a11b8202843118cbc834302dc62741738ada0562050c5bb014205cc2de8d9a82e705cc050854d015e02cc2dd8c4b1a42361c0d085b91ba506861408475160d05ce05085bb02a3193c6de40c3847e068a050c0af0b6202cc2dc80f3018602842d1800709e205440b983bd07360e5427587e90fde1fb41f287730f6a2cc41f481a10b7a1a520d0c1eb0146017c0958d9082e705442dc80f309e202840038df1087217bc32e41518b7203cc27880a11a4e175c31f87ed193e2cc420f8d2881e711cc23885d6818716c42a68c3708e6028462883bd072a1fb42dc8c55078e2cc4616841f18a502862d885a3000e191434b84730c960ef41ca87e70fd21fbc3f587f110721dcc3c4881508aa12bc34c812b1e92030c59182bb09d603cc1f2878f07d205443dd805f00b6091c050843b0ba205cc0d046998166361465884e71b0511560038455076d1a5e68f8c9f09ce347234acda3083e32ca349c32903c91a4601885e7006d192e3258dc28c7b11cc31e46458a9a1914624468d8b7a3682330c5bb1895197e2dc8d908cbb37bc20f8cbe8c9f36b42738cb88c9736cc2738cbe8c8b30b42738c4684630ef4118463f88e227ca31ec4711ac918ee5548dea86a7137c27183528c4736c4273c00709cd186e0598d868c1b02bc68d409981320f9a2ebc0af1a5515362de809e8887110c1f242a98552066229ac27f02f5139e17084c38b461026110899b13210f1e23884f081330a0c114886701310eae01980310772066c460439b88e61532105c3c70b3d031653b810e813f082c05980af013e0312118c4730729031629a85830b0e161442d80c5073616c41e640c5814a000c062413185fa079204fc5a50b7216ec5cb809e81eb37846d784c31bb903161a981310069027e2d880c5016602bc00180070b4a029404882310c4a102404f807d06e20c94306827701ea0692118c0a500060c4c42d858d0b1e164c1d583cd04620d4c01a82d30aa10eae2c1858f084106960d28030818b031405985a3000e0f9c003861a818b139c06283ab016e16ec6e743ab8b7202cc0578baf0bae107c05780b71bda349405b8de70bd6000c00383ab1bd1188623d88f0818b16e4062461b814a14d42b180928c2b09541c2461389f217ac7aa4553855e264229ac0070aa50ff60cd8a6c818b139c29a80af018a16ec69040c58aae107c29a80c50b76374a062c003000e168c14084750c260ff45e984eb08b2203c3c28f450189184e5d784eb1ba216442f585ef1bae0e446de45358b6202bc5d784eb0c2a184c29a83bd1a4d18565d784eb080211cc591880f1e8a3c941ca83bd1be23fac0f483128c2711c469544e789ce178605b8d9e8baf0f6c280885a8aa70294791834d0125139e2dc84e6869b0d340ac454784020c4a278c0070b4610ba273c0af0b62139c2dd8d9a89cf0e345c78baf09d611644078f2513e63682261c2af142d082e2dc820a89770a940cc444387d21e02116c73d0565082e03085bb1971069607d84e70069051e26b84a2813f01f40408547028d02761c28fcf0b3212ea046c4090b3d02162af8b7e80df16942d182f104fa0d1c0f34061813e32d403781a5016e1694237846908d60214116803d013a16c42ae8061011a1302030c01709ba13640728061006502362d284b5055e082c0fe815f011a1b32116c09d002e13c403741fd85a21bba04ec0850b6201bc05b85a5034a11bc23584eb08d212b404e8aaf053e0c6c0af82af0c2607f4661409d816e0274287850d053e0da416284c2810b01bc05b85a5034a11bc235838d0b4e00fc04284010886155a0d2c1a5007e01042eb420b851e1754157815f033208b418141a5834a082c2eb4481890234242f98cf4834b01bc10580b7071a169c042c1a5010904160b5816f00f902164f7831b0402168c3e087d1016e1694082829f05f6099404282d10ae21d245bf86cd0aa50c765578384841701bc05b809d0802155c5d784430b4e1b6405b829f06d20a9418e815e813b10041b9832504160272278c0b70b4e0032267c4d7095501be30d806e899b066c0bd44438abe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aa470684fb1d2d1c8639084f909ea382a390c7211c291fd633f80b708d51626279858883f317f40fc47e78002078a3f1c04d0c12078a3efc2950b8206223e8c7d101fd1f7633c82af0da11a4e024869302391f663eb8e8b1d2211d46a647d78fae2c346a847d788f611cc75247d18a3214e450647cf800e3e523e6c0b3023a0d2413e4173812205cc04a451f8cfe147a227c44f0cd51f2e17d804903bd1f260248fe08f8f0bc417e874686b70d6c13d47c3868e095c1c247bf8c5a18a419585410e61162626b85888f5b3e942f146138c263f0a3d5c3ed07ad1c8e225862885970b1416586a28e3717b456c4613875a275c23544e988e213a2217c5b30f9507660df81d8853b0a7453d43658b72184a06ec41f085d01de03b80dd1469059e0b38364836b01140da43098c0a0c221eec75107b90aa602282a880cf17cc033420b8b66082a2acc5bd0e45050601f81408a5b180c2ac437d8be60df2216c6770a5904c63038130817f10b405f41178b62045a1abc5fb06ad0cee338833a848f012c12340cd82ce0332384c00f15f904361c4810c881308641c242e185c2011420446fb8b0a145a364c7290e1d091633782448553088417082a90d911bde1f4840d07bd130e17084c28227088417080450bfa044a379c3890c0a2b320dac60703691b8e009818c8db701140f244c3808a130a364cb7104420ac44c54429871210a2362c4b10d7b17b420985a114561fcc55d838f05bd1aee3948fae8217000c003810a8d5b17bc5e846a5960a3d22309c6050c251a662f683f0861f0b841874697877a19b62588a72836b0b84110857b16e2078c17b81b512dd193638c81e90c61091e30282468c2719bc38440f381e617e4309464984fe2c1a309c00b013e3dac079460d80162efa2b9c4730a411536239846285630ac411581988a7b066436686cf0ace15ca1ddc4b108ad0e6e68985ed1a110a1630082848133182404c41cb8962072a198c41f0ea9082e33686e30d4103ce10580f30c9904b60df80d681e7082c09680af1a3e1ab45ae85f309f20b8c7aa85a1106a3dd423780f30f323c547c4810703a21c1438c83310c1a07ac1ee420b841611cc09686970d3217cc290420b825a0e6c23983bb1b7e378c2f9820a87771e2c21c439b825a0e6c23983bb0e3e148638e8a2b1e4a2b221ddcdcb0c2637121cdc0070c021d54362841f056b32dc2f98cc682c717dc318412d8bfa002c04f8f87025a1824301839b025a180c30485e902c602cc05785210a9a0eec69c416388e604b42f48108825b192404f8163025a0ad41cdc6c91bc21aec38d8df708260e6a15ac12d0d9204b404f864902c637ec3d58df6825b04b404f864902c602cc05782b50a42153469c86db07770eec35245218d2a1c6c35e83f18962104c54143bb8826190a15ac473025a027c324816309621c6c5154163801622d413885ae825b04b4326812d0c9212c43568aab101e3d14057809f0f5a1bdc68d412d8c9202cc00384730eaa103409684b108ae20443f88759077a36340db8b71196104b60038755081a11cc1e78451097e02cc25889d508ae0fa44088815025a1fc42af87590a320eec29084f30a7614f4573897d1e8e04ac1f8880911160ad437986fb15d2058c54346c389622aac2f888368c931b0c2fe864908e636ec2318dae8c9302cc3df83e9025a001c3aa855f08a2146429d809f001616bc13981e70f8e19243e147c787d218a23e1c0b30f7e0fa409684eb164620546da8aef1b751efe23983970fd620546c18a9b1b751ef639486288f7739ac2f58e648e031cd438047ad815e2d6c39147778bfa1dda3d5c5eb0d8905d67b1817482172ebc20082090216093a3d0c71f1b8a1e4e2f58dca8f1f0dac3b2478b8bea17c46e547858cc6178a3bec5f10f3d1c2639487088ef711ec55447798bea17b46e247098d521a8c27987088eef0804200862c8d6f17ac35b476f90263d5a32ec7290cba2d323aac47307c60f9c1f484eb0ea91db639486a88ebf3b1c2f78ef28eab3d7459147538bee07ec4ed474f8e9e3b442f58eca8e9f17cc2f78efc8e771cec75f85f11da11cee2f985f51ddd1ce629d86288e4717f439147379d9217ac76146db8db61c9e2f585f11add1b6e6b985ed0db51c9666985eb19991c8e001800703f628e2390c4f71d3d1c7e2f785f31bf11c6e38d85f10bd6377238dcde30bda37e2389cdc50bda36fa386c5ef0bea3772384c4e109451bfe0598d828d8b11cc362456f88e611642b783968def027c099827104e6065c41d81808427084c0ef46f5815e353a36fc0e716b51b6e71880ad1af91b260578d2c8d8b001c1df46c3815e347235ec0af1a511aee0598d928adf13ac2b746b79e8e21945d946b18c0a0f9a18ec92306391abe111860302251ab60578d2e8d4b02bc0598d3487c3116c27583e08d3302cc6ca46978166361234ac0af1a451a3e30381e68d1b19f47c9431d942a2cf40d5802f032e0634128834706391976387864f868a1d2a326c0af01663462325c0b31b01191605b8de48c7702dc6f345d7816e37622b7c3e90259152e1a7864d140d0236202808c8a6711ec7a444e988f635821ecc5b91d490e6e27b83d91f3a2c8a123c51307c9071e10a81c6841713e47aa41c7843e14ca0a8c56f02b10266003841f0131028643389f8813f16f404f85e1013e) (ReplayFast.packedGroup 6 0x1ac031803f04020412031c075163e1a04029806b00c600ec59d406b86f60dd400b863280c705bc0b5806b020a018c5c2407582de05a459d82dd01822e1c05d8b3b00a609fc5c08075123a2dea03ac5f502de05a40f5817d0f661ebc7978f1503a21d5416c820f00ea1edc04b40c19676014c13f804710d22dec571841f172205bc0b486ad05ba2e0205dc0530d020dec1ba8869053d0276100813e80a72cec09c809d0d0216642ce85930182013c0738b5b0956014c05d840b019a09040f740bb82d605b45278973017624420f7c053013a2e1409c8b8b01e63d7c275811e819b02745c281390182014c1cb87ef0f121a040738b5b16ee13247a440538d0202745c281390182039c5ad85990b2612ac066816b06ea0db41f483ed00a601545c38953128e011c2fd828107ca0f8c5bd84eb083e07ec5c88b810bde16445c5824105b60c0c09b40e78b3205ac2c9816d01ce128405880110af104e604e8b8502d605b4237847b0dbd030658f809d170a00ec007806a813b05bc0b58b3b013a2c7c00d803b1441027604e8b8b018204da097c16902d60b0a060c04f02720b6419e8b87009e07bc4488b5b018211bc04e8b8b16ee3d243ca878709f61ec45cd84a91702028c097433d967602745c58387008e02dc7bd4241816a143c08f41ef967602745c5889116b60dd41b6828116f604dc05b81390b8600840c781ef060601a428683fb10a107be1c380c882732c7c04e8b8b026e0b644488b5b146209045cd8b810be604e45bd85c30042063c034850f00960cd209cc0a303d61d82060c09d171622445ad81390d0205ac09b851f030a1fd40f7833d06be1a1c0608689131d0d7e0b5816d0d3a1a0c435433d86ea164c38587308587010c08e413986be05b44838169134602745c58681026e147c0c287f5107e07bc52f8a5b0ab60cf416184d50272054a1afc09d171622445ad868102d6164c0b6828116f604dc28f81850fea07bc1af837f0176245c342891886ff2604342898286bf1c2c1af40cd82de05ac0b688e911b602ec46a409d9676164c44886810b3211442528b5b08ea0e1c1bd837506fe0db455f8015013a1ea45bb80cd008e01145c3852917010336589816f02d22b8c04888e5019a1326140812f929e2df2066c16f02d205ac0b68953134623a44838a5714b204bc2aa84c901991ea60598fec80c7018c034413982721ea2448c01f015e15e2411c1fb1045223e0b7816905bb0b745be488d8cfa1e8a445c67d05fa09f2444c2fd02bd221e2398a72910711bc0c248818bda264a08fc16902d6047a43ec94700a6238a43ac5bb0c6101ae0b7816b020a01ac03f487383d63cf20edc60703b6088c57c486d87f6117a435c957017a242233ac67500f101a6034886992462df23e8c58b02d205ac2c983ab0a2a02cc08fc043023d1d562fa81ce89370fa456e43ab8b160dd42c9836d07550f6e2fb874c87570c0c28d807480f317e43a6406982de05ac1ba837f041a01a409f83870b76006c03c807e827f01a41bf8375041a05bc0b5813f075601fc0048079807a01e42fc886b0b5d0eae1bf8375001e08320eac0050b5d04fe034837f06ea08340b7816b027e16c400085990b3a0f3424d413f801e01fa03cc58b0b26146c09f406980d20dfc1ba820d080e01e42cc816f0b3a05b45e28033006206dc1e6406987d221a40fd806903d2000c1d58b7a80d321a4034804d07b601d40ea816f02d218960488b3a87b721a4034804d07120034434806907b61f441bd837506fe0db4008862516c218241c485af0cfe1824026875517991f464348069071218943e883db00ea075450189d08fa30e24026860907ce09044e8858b177e19fc3e8406990d20e342ce859300d121a60358599071a0dfc1ba820d002605bc2ce816d10d200c40df83cc90d3004c24dc16f02da00ca035c20900d504fe03a85990b1605a41ba859d06da0c0c059813e80d701e403583e90802126a035c38d03d20fa42ce8593079e102c104807900d621a41d58b410b1605bc0b4859d0122024c117842090d716642c5816906ea16742c9836d0cfa19fc28a807504e604fc18148698b2616741c683cf081601e410483e9175a07a41d5449b83d22ed41d5c16f02da0eaa24ac4950936167a42dc67904f1215e3398b0090ab06a40cb485385e6010c3e6484d89ba03ea425c32d0fea135c2b284c090930abc4224847898215d2422c19704a6066241dc1af043606523b2c74b0eca159c1964839859e147a26ec4dd09c611a20fec6790d9a1f7426d81fc90570f3400a8432830705fc0c186a88a83135c2a0859e904f0c9c398482585d221fa068c38901a1208e2de818a8c2b0d1c30a482184b6083240fc5c303151b867a586e0903b09540f1435b965a08841598101015e0a3c7e042958ce60a541ad481b84ca02dc19687f501be0484092804312f5052e192814a8c1f0b1430748198ce6002c53a475b8bee19942a2454388ea20647a44425858a04c42128f94854f1ca42fc8b4d0e22158429b851682930a9c144827881d3002c2d6827904f60b1c3ad40e381c603a42a18148902719cc13d4409844e1022408c811102613dc27c8ee290273b9c27d8ee09023389c71084f51c3d20361558158901718241c4857b09862812404c609009a0bc410f81e6900b013430481d68ffb0aac0c947218e42)) (q (ReplayFast.packedGroup 6 0x10fc24a410b8b363faa020c0410032042c00640d58b7a27bc06a877081d70e2c6d883871b5a0e246d780eb08c636ec14d8d830a420e246d785f50bda36ac6da80d3045232d214dc0eb071636c41c38dad071236bc27b84391ebe17d41f483ed1b5632d42a38c4681d70e2c6d883871b5a0e246d780090b5611bc239859f1a3a03ac6c184390bea17c42f68dab1b7636d4185876d053610240f383850e470bdc0f740eb871636c41c38dad08e634742cf846f071236bc00480eb0bea17c42f68dab1b7636d4185876d05361c8a075c3871b5a0e246d785a10fda03ac623845587da115416f40eb871636c41c38dad08e634742cf846f052e03aa42ac03b014a05ca0b5c1bf079205aa428c67d05fa3e54003827a829f1ca40a7434d81260d3404a483f871619dc1804541800e00042df8540903f20746958dd308e637a240ec81d1a4a11ec6e7481d88ea11c469042ef85de1c42295c8a107ba22f2218c00b0b5a09e21c7c4310a560e3a40dce39077a38fa2cfcb0b1b6113a6274859f1d9901de192807690331fa43ff8aa08f131e2442e43f587ea0902402c3bd110d1db633785b90ed9200e27082a3172609e2364c66f0bf21b223fcc7b70a3d0ade2fd82b68fa714142fd86aa8fa305a40238375083220b23e1c2790f6f057c2bec31b0aee21142be47b1851e20923d1c047061100a60148aa88c6f11d41408636810301fc42c80808afb2abc0f7456d88320f8a047c56d011e15f2293c5f10a4d1e66238869685630ac442281ee80c7100403140a78076029a0ddc1bb03151e4633d838b1f251e0e152885480cb06dc032415b8ac6056c28c80ff008e023c29c83e282b7158c0ad46c78cfa1e0a1c2c5fd0d8d0cfe18d8384831b010418440cb867e063c0c682c705b902ae2e1831c80cb06541c383c9002a2afc07680cb006a1124006808900ca02aa3c3c21b03251e1642684e3062220e23c1c2fd0eef09ec3c1827c896b1dc43bb88e50aad040e33b846b08d213f425a824080372ebc2ab855f0802006c43685bb020610cc26f8a1904811d560f587548f070b14088818114860092134c26504d22be214ec01d05391d762d585a70eb91d8602485fd03f6208c3aec1e503c6063c0de82530c791c8e20480d28e130fec03546e1808e0f8a36fc5f11db91aee2d2850f0d7611b20a2cb5713c903960a280e48d7716942d1850f0096109423546af8a1a11aa355c32d084a1fd234ec0b304f62ca401243398cfa01247fc839f094d054e13082c703dd02fe05f833902a51a4e17a8717069609f2055c2550155119e1a7874688cb1224232858d0b0616ec57886770981119623284670b4a2b92344c4d904810c8619081ee80a7014c42b45db84c2176c50f438f89960e3c7db43298dce0902189c00f00760c4c194807e8d0f19dc25b846c8c7b0c6c1a081ee8c6719e4180462580920e021aec66306b9099e41685bb066a099c436461f890609021cec5b10f09074e38381d30e66083c1ce461589ca103e21f824082a7103c0a94613888a1c8a307cdb9096236c22dbcb8f1caa39c423d8d4089d313a475a84751ab9167e31e8eb88b3b1f143cc8106857b096431540ef857a03bc34286e08b3302c400f848f0991164e2888ff9103628c22c5c1eb02f9162604f85ae8ad3158c2b4832c8af30bec13e42eb85d61a4a0f9c1f3042a077a2acc37f02190d8617183608aab06bc2a8c1b303dd0216234808508d91506338848d099114a61c5867b0f45149e27a8f3489931324234451584fa09e42bb8295863607ba029c0530529135602988188993014c309435b80a60d6a250c0530c2910260298408892b014c24a449380a61502248c0530f85109602985888757014c402439f80a610921c2c0530c1d0236029808c8703014c357437f80a615620e3c053038d0c26029830886f7014c2a8437580a6124a080c05302010d8e029836283af014c0eb420780a6081a1b6c0530e110d7e0298a84835b014c0d6433d80a6262a121c05304850b76029896e81ab014c06a402580a6009216dc0530f210b2602986aa8587014c1cf416580a60592133c0530f050916029875c8483014c2cf41ef80a60e120b7c4710921032e21a85270592032a0b6c047161105ae010881f0b6e053430f85e282d3011c1ab413f81561d9c40e41398b860e02097c5bb07f620b400083a8823f0054214411b882623da082c3fb0bf618a2073c6011f0d03062fd85b107123e1a04ec5b90d7501ae02387f880d307ac3b08b8880c717ec318405380c6014c59d406380d62e1c03183e902de05ac5c283ed163e021c104809c80a701ac4478053172a16fc03183e900d21aec3e8848d012f00541d6406b8bf601aa031c09700c617ec5c3409780c62e1c035c38900a61f4c5ca406380a62e541e7806300d201ac04b80c1019b17e412240c180120014082409780a62e54035866f079e16742c98097081602ee2fc83871ecd025e03585f9079e018c03480971162014c5ca824500d5025e58f806b00c62e041e7806900a62e542ce859303d62dec2e085f90e5218c4133840a80d7018c1e783ab00d602cc08f8b3a80d7018c1e783ab170201ac2c5859309d614544fe80b510061d8c04b812f1675025e1d58b8102de05a416c811b03a6083c31240758b720c02035c5f51702018e4478b3a80a71a040298075163e) (ReplayFast.packedGroup 6 0x13143978268833b198462385b118a2136c15082ab054a1b541de8145163a2c8461685d30b9e130c41d819b033a067c62481ef032a29b4182820f18a617bc32c8f7308fe298c126833308f211dc25987e08abf12b4441455b885a311a2a4c0df1465051604f85a5108621043f68865028a0e5229cc2e5008a0e161c281ee8a27013435541e3883e078a12ac4c3185d091e2ce84c48113000401b8031011209542f340fd8cfa09f438a80fd0bfe295203bc00300020bfc51882470a2601dc092452f896223d20d7c1af0f0d14ae15788b4851f0a3c17341e38b46011411481e30c32194a291c4710a41145e007807e86d709fc345826886a30d4413c432186820c82166c2c7059a147a169c36b05a514562fb85b10f4d126e2aa819480ff0e2436b407d80fa01fc0f4849a8a070abc26d424d8daa093226dc845013e169428a8aaf04f113164128863089f0a940f7441d8cfa09f438a827b064e0b140f743dd969e0f941ff8240879b107412042d384be05ca087c10f14ee2b3a0f8c2d303e10f2e2f985f51dc5068e2de81a2867f16f472240c5818a188a0a0c33f014a05021c7ca450e910db627e824086b71a8c35484e117250d462be827c86930d240ac434384f6032c42d42a7854e01ca19fc21706d90ca633b86ce863b19fc3c2430d8be21bf217cc34706b507f615781fc829b05344f142f78bd61c0216dc0090eb90b4633e8692850b0e24142429785e61f3214ac5f10c8505fe2e1817e80830e24020426181664012055c015015509462de8760846f19ec35741f3807e07ca106c0b30af1082e0058588820b16ec08240e78712039a0a4c0af02910826009831c840b02bc3d841ed816a1aea0c1c53b0a4505fe0f684070412035c12785db1f4e05320bbc37f0019053609c80210b8610cc0a68a3f0c5e18c42fb85da82c308dc12a87c1047505462b285670cad0466239810881a7098c22740bd88de01ce03980cc811b159c327407b8e2a158438840738eda0984191866f0b721ca435082d10bf20e240028387071601ec03980bd01a60234256811904b2096c01a41438b1a1654205411985a219bc0f7833f068a1b2436886ed0b1a1bea069c5f90e2a1c442b085170b1a163c29c86ed0c521cf405fc25d0cd502f630983cc811b19bc394876d0b721a84168826100f60e2c1c483230bf202341a181ef04ba18a40a88118811b19bc394876d0b721a84168826100f60c8c2fc80d302c202340a1862904ba07bc1a281770cde16e439486a10d02193405f88c3114a02f444c408d8cde1ca41688009011a05847d2838b070e00141c4832302ce1b241a28207104200d20b3c5390a2e161c205416185ea0dea069c2970ed901ce33787290eda16e435082d104c20c8c039825d03de0bd406940bf915a22fc46488c31172232c0b0855b017d034e039866f0e52198c105800b0bf22be413e40bf8ea20e3a039c66f0e521db42dc86a105a20984004808d070e0e242fc862900e6060c10380d70bc6111420585390e560d14364408d864617e40fa81ef05ee1c44281868e80e71ca42fc85b90c5219bc35086e7041601ec1c3838904c21db416880d302fe178c1e5807306f6102c2c185390cb901ce33785b90e521a842fc862907161db416882610dce05fc2f183cb09b601ec3ed85c5000a0c8c340836b041a013c039808d0062152414a87450abe158c388834102ee02fc05c83dd118a23344648897098a059a0bfc07b04c21ca42fc85b90c521f6c33786a10dce1714002876d05a21a042ee824504b23e940278073011a00cc2a482950e8a157c2b181770e2202e41a0852b017e0f7446288cd112e132c0b3c52f02cd02fe44d88a9113a02fc45140d38e5217e42dc8629064605fc41080d282ff0dec102808d061a157c14a40d38bf216e40048323041a3e941b582510bc6194418a874102e62a7a03dc76d04c20c8c33785b90e521a8416885f905b618a419482f90a06034c1a88323048a05fc03d4503869e00921a8c66f0b721ca4350876d05a2098419185f905b618a419482f906a20e1c1c480d300f60dec20582ff0e550d460058009053a081c06b8a35068a0d4408e407b801600241b5834506a2083403d811c85f30e1c1c485f90e5219bc38886c905f214e41bd840a86531ca42fc85b90cde1a843b682d104c20c8c16d832905fe1c42194c5f90c521114202859505a20ca412285e30dda1b047fc432985a21cfc1a786ed01a61eb216dc5f90e5219bc12e82db03de1c5438887430e8a1cfc28183290b2a19a43764329865219aa08cc5f90e5219bc38886c90a72158c08c851684c319bc2dc87290d4217e4315876d04c2099438a87110ac20d2c360874b0cca167226dc4db0d3a1b2435f86dc8d3b14e42ae82408c9b0e2c25f84db17061afc36443cd89ca0f32130c0cd001600142fc85b90e5218ac3b6866f0d420a5c13e82f502ee1674130826300610a563648b4d0e8a0a5231bc78f0cd516ae057801f091e19fc264442d885a0abc3db451b8aba13042c6851a8b3f22241cf84a883cb012417d88c70d3a07922cec28b052207ba25ec51116e628c417f8ff90d3e2c5407e834b0bfe12f43b2459b8c0a14341ef454787f616ec43684df0759031e2dd83fb105a0d5c06344958cee11b2185c4f90ede2a6a14dc06705c61672085c6370c9a042a063ca1b018e))) (q (q (ReplayFast.packedGroup 6 0x143419687f509ae1814355800107f6159c1fa44a9813e1b1a247c045045228f21e4c46f079107460f581d102fa0b6413f887e891b0a0401441fd802a17420eec0450bce184c09b403f9b0600fc0898cb0838f0e1c33c82af09b606640cb8f870a7a087c0e381dd100209dc29281fd0b0a1d2223cc9dd08f10bde33f86be807f123401f82f71b121a2c6ca84f508c611bc00a866085ef0bdc6c1842d1b15123617b860b007d0e8619086630c550bde25482f71b26362434583a11b290bde6c984a9007e360c2468d811b16362433f86a1091e364435d8d191b1e365414082f6891b12a401f8d8b091a1a82254c0e1007f00fc6c344538bda0e7a1c1c03b0db100fe01f83830c86360a1c1c03f1b0e36241c184531c6a36241dac4f50be2168479a8817076a0fca229c6af1b290e0e1c18d8287d7086c56843d1877a2e841e88758870736241c183eb0bda17d47178e1b061e33421f5c4531c5a36241cf83eb1c5d114e23f84f108de195a1f5c1b714da33421cfc4130d7a14842298f34870703cc1c181db8bf219f417e888b1f5a076a1c1c5e3096204243bf846f00e636420edc87f054a0e7c0ed819508ee155201fc03f1b15095640c8780807f360c216803e81df0abc445403f9b16361c6c48d8301de0e0c1c5867f016e1a8423783eb13a236542f8866704aa00fc53843eb9b121a2c23f8d8c8707364c6c183830cf60e2c2fc85af013e167c17e84a911123eb455781db032a0ebe12281e083b708540ed872f03dd0e0e6c380ef1b0636242f1867b071617e42d7809f0c9e0a841c184ad15c20614275846f1e6a0ebc21b43839b1a298c32f40ef9b1603bc6c342f78826137a077c6d10d9e360c6c986931b1236543458d850b620e2c33f80b71776172415080ef0cce1a22077c5c50e6a0e0c35b88331e8e1ed4256886110f6061419686b508de13ac36984c711e210dc17b83eb077203bc26685e48daf0e0c78b87b504eb0b640bd827f04e9015e1f681eb1e1e074428e80568da314a46c546cf9b0636247028e010a52381c3678e030d3b0e2c34e46cf882608f410789f089a317c43fb84d08d930a8435b46c1873e222a330cf390865149e209852688971584225460b8cf202ea2f1c5f51b09177e330888a87933ce41d64319861a2adc23142cd8cfe2ad42da8015079203b418c860b0bc6177c16686ea852b104c14a46bf870e16ec4e846bb870e16ec18046af8be20e8203ac67300e91aa625683f2874312c41d046a18fea146c0c2469f87da23c234ec67f17751a4e1c585b10cfe2742347c3ed0f011a2e2f885f51c391a266308f1b1999199e1f68f2d16d223c2330c60d0cc105161de81448a3b09fc28e46618cfa0e7c0048bbe8cbb12c42fa877e842300ec108439f85fa0e7c13d465988de13ac3fa465780e638ca329c88b013e2efa327c4db1ed505fe0bf85f711e517062e082088c9b1e0c10387de848f3eb4123464381e6188e33c82af06a1187e238810886b719cc409827906b60b6438c87028c3316744094613804a079a2f3c1010a730bc429c45dd8026014a2edc01d0526032a227c2ab089d17461c5854112ed172633f87c289c715c45bf44df8bd608f42e4879e8197147c0658136859f12c45314089944e06bc2aa8015001a07bc0c982cf0111117627184df006506c60f781b10565051e22e81468ab731c4636855b18ed173e2ae8688892b104c3b444258cee11ac21284948b57136c7c3444b8d96174436844418bf621d219dc631067618ba081c67702061414235412f8882112c097433b8b622392161c5bf091a0cec16183a4865716ec2fd8105066a0cac31644198bf61efa1e6c41907990cae19580f089b3137c26c818488cb13f423245a389120db412083e50ace001c236459b8c020f8c1f2841706d916266f08ddb0daa377a2c1c32d030a141c30f457d8cfe02dc3bb456d82560a6a16ec2230325090e33f8777059a0b9417882dd0485103e0f784090cce194a1fac3f50912166c20783a887eb0fe41fa4311862220e407d45678aba15941ef4563808e15b21e1c4030786005422f455b98ea0e1c2b18c79033a156c63785670962168440b8a6310ee0a847fc8c5a8acf19f42f485ae8ac7067463a85f10b42205c2ad8c6f09ea11642f884f50b2230e400f846f075a0fa4186455b816e19fc2ad85c3004216642648c3908de158c01485f10ace31e22adc67f016e31942b38c790be215f4237819d0ab515f60148281187206742d54579891a01ca2b3c67b0175158e13f82810a3e04dc63280210195156e00a84c887ff0b8c2f984f911a10fde2de8208863709f418d827886db14141b6439387fe0fdc12042bb85760e4a0ddc1bb03dd140e37281c1022d069e0d381a903dd130e0f587b50ec629a2189c0a50625129602383fb0a8e0cd41d68a190fa212921cbc39714de1fa413f8f15152204da02bc17d14de1ecc2378f2f162e1fd202ac0130315014602888db00aa25ca028c05100ae23ba259c0b70f45089604f85a513f5009610b8225004a18f436d447785ca11da23cc5a30ca22dbc2b5874688ef0c8c0f04333815205ca0cec5a70b4a168c3a6819d188909560ce8254828b1b540a285d2860b1cbc560419d833a16c4628419d833a311c2818c56833b19840ce85b9077a315462784710cd906762dc8c550ab6067462b419f83de) (ReplayFast.packedGroup 6 0x17f400d40ef86d239041e683691cde03bc00d8cdf036a39d42df8696879b0da473783cd1cca1abc73e43cd86d2390400d83691016337a154c2a919bd0da607783cd1b3e006c1b4865719650da623e85a306d2134401f84391b39134633c801b0bfa079223eccb30036202c6cb41618c122ebc10084010ee2058404140ef81de368a086c09f00061a4a077c0ef1b36006c2f0864b07fe11f465985531b2d03be00d80ef1caa043466c8e530cae397c14a8e5d0aa638e2086c0ef19b203bc00d880b1c7103be6cf810d0036365c3638339007e03bc23e410d821a337400d8045148d0436086801b148e011466a410d821a0e1c00d84d1038e19e42da89d089a3291c02484d0884f19cc0f24357905a0d5c195812f084d1346022803f19c21a6466d447d9b4e1a646ce43699b3e369c1b48da8821b006c00a810c879b03cc6cf401b80361ac407985e08037368c6cc801b1965041e4d584eb08f9006e08384d100360e2c78d8d9b08261d1462242b78e6a13ec1e641079b3a32cc2688047056e1f4c353838b008e03643d18da9098213ac2f785b71b02369c68d812b05c61cd40838f9b0e0d13063fa8a2306590ade33f86a70a1e11ac23684d70982159415b447d88fa11aa18fc32502390c0e18f83028d63006c6cd44d189a2368a2dfc46f08e21ad2268cd9f003636646cd84d10b7e1a9e3118d968b7f1b146d344d19b3617bc6ce83891966011c80384d08b6f367428b8c4489a315cc68d44859caa16dc21b43ad8b3a2b1a1b7c6b3076d006e6d18d99075a104c00d80150bde16843c689ab0fe60fa4275832d08be12b455e401b80360eb424280b3007e178420985ef13d2369c6cb809f070e0abc0cc820f06de11846d44485875a006c6cf8d97082617bc242803f13d2188c6d34485870e3dec0218cb2879b0b8c26843ad803636721b4c2951b390c2e02383cd0d61007e1b4827c80370eb46cb801f003617bc1ff830a875b007c1ff8484803f365c00d83f50f59006e2a0801b015e188c057801f085233742dd83fb143611bc0848ce0803716fc00d86e907590ffe0018007094a099a1d6c54107fe12c41fd85bb002a2ae41d643ff87121e747bd430b823e337a00dc5bf0d4e150437885fb0b760fec00d851900020eb4237879d0f620ffc6a28e0318ce0b8c18543ff8962011c39a83ff19911ec62978dfe8f3b011c66e45bf8b7e369c31186e9813e3dbc6d445bf8d4e15042df82af0332083c6cc879d1b0116fe3788e051ce6352427c85911cfe16fc2fd8519008e3382353c389009602cc7bd43f58b760fd22a0c67f0bf61ec2161c3fb0a820fe41614485823e335a145c67f0b72121414586e90d4d1e9e3d389ee870b10241c247bb8aae1dc4200820106751ede1c9859a8f630fec2dd801507860b1c1d6451987f60cd41ab851909e6025a3d6c7ad1cfa17bc72847ad8be617ac7264331808e0cc23d3c55708021dc45d7820103060cea118ce5d1a9208c473b478f86da1e16243810285870b0c416476f9c8a139c69d476d8bf6011c1e6839307c5181e6bc80731af50b8630382e0861b0fb418647618be217b477e475d85c601a23a8c4fb05c63d5a3a5cc5114c631523a4c21b04a606523a2c3ed0f1919661f688f10cb23cb202bc5f500ad1cde02287368b47168c3dd46bf8d7e3a6c2f58e9e8e7f3a542f58e8e8e6f004c0bb4467862a119c1ae472b8bea17cc77c46d98db23b02387c6d11c8d1b7e36f8ec483731cd44ac405583720152381c5f50dd51c0627d88788dd71bac39b85ef1de91bee2be86fb0a251bf6287804b0d551bee16c84eb1235076e05b81da8ddb103411e46eb8be61cda373c27d12f604821b4c27906360a7c1b4830289c70cb427181848dbb02dc2ee46db8bfa07ec3f388228db317c476b40df816e19fc28380de8da717d42f685f11db51b462fa85f11ca11b3e2f88ede849f0f3c12745a38bda17c473e424f8be20e6a0cfc2a50556067a06bc0d7049e0a340d3425984b2065210ec1ef043a126a1b5c27b06d609f2262c67f00f203f220ec40d11ed103e301840e858f120c2d141db81de076a0d8c2c703610cae1fd832a85a70b4420e425384a60b4a1a1c679068512962dd84a483bb17f40ee43dd8bf60f72232cfad09890c7605b831c81fb02cc07e41478a6e051a220c3fb0881090e05b824287f30fe423246c1871625da289c6090a25053e2fc814e85b7001416d406f813e01ba2a4c3250a91052633c814883a717cc0e9410b88ea042a35fc5f10bda3ac20f2c20d03ca0d1c46340df85f6129c10680df151a047235ec38b00e91ad60398e788493004412446a18162401a1e4c09f00060f22349c4f707930f247aa46919e3632220e8c8350e3a3c547a281d08c1b027c306468b815e35aa344c043148d14fe29f84a2892b17b424a408d8e1e023438a46698bea199a330c4b113d5197e1f68f608caf01142e446378bf21ca45a6809d029e1c44223863681fb2cfc28884bd14623fe417f859301fa0b14397829e8c27104c440460b997e33145318cc28bcb16ec2cc45e383861a422e8c3e9159514962fc85248b9319f436042a78cde0a9a2a1c2810a8507d62fc82fd03ea08640f045c587da2bca03bc04b01660e2403b800c8a4b1674332814e89bf19a421344a989523dba252c047018e1292266c7d100e5131e394829e87eb)) (q (ReplayFast.packedGroup 6 0x372a1f8cda91b3a1abc6d3435f86c603141af803f03e20c0c29786231bee149c6f0435f86c6031401f81f10606188c1af40698be60b8c29780691919056e0ad852f18ad0f9e2978de0878f3b8c77483f11dd50d7e6f184f70cc20d7a062c0c5073f004421442318d9208c20adc2e311ce056c3e24363851e031214bc74f0e760a562688428851f010c80385ad10760d44147844e84b337346e882951ba904ee2f981eb0f3e1ed43b18a80814f010c3ea8017027616b414b8351051e0a940f7821b04b2029a19ec7611dde17ac77643038da61baa018c5550061031606281f183e20114110899116e212ec1558253067a07bc2d482e504f60c8c0ef417583d605d43aa42b79e52046a062c6230189056e7978817078e23da0aac43b1bc503160628dc102b60554062803f0e7603fc6cf8dd9056e29b40cd8ded05c613ec03e8303178630f2181c4fb06b6313a15bcded05c613ec03e82b7036e35dc1ad8c94856f35d41ad8c9280fb3c6c01d80a5001e22dc03e8577060508c60cc8197041e066c36b41b788260ada062c15502b608c40db803f06c608bc53689f1033603146e486c31b9503167638ec91abe3b0425884f9018a20147628eb30ce61aea1b1c3630da6198476c85271dbd0d8e7638ec90dd614ba118c15b02aa06dc118822f142e00fc1558855073e0d8c6fd8d2d09ee0d6c62b439f9bc617cc27c852f1ae20d6c64643638bea1982118c15b02aa1c0c118803f0cc20d8c2938df686c713dc1afc9ab1e0908c66c48de10a5e378a0dbc15502b600fc6ce86d11b5214bc6d341558c4605540ad8dc10086291c0db822f142e12ec4f8883b06c60aac30c84e9046237243c58108836f36fc6e48dcb052a37120aac62302aa20ec11789f10086291c50b84bb02b60d8c1558619036e1cec11ecdcf1bca207c23f41b78556186411885f5103e06dc11e86af1a5908f62b981091ba906de6eb85731a5d043e0cd8075021d05560ad8703036e188c6ec8043148e379c6f68deb1b9e104c3b482df047a313c1f4820f014a0c4c0488155093506de31181b702b61c0c0218a4704620d7c1cf42319bb6348c6f082311b990d7e29385a2846312c440241b78462056c31183eb06be1c0c0218a47036e10d415283e708861162217c42f191d11662f08ddc88870e7c27a844286bf0d7c2da84d4888726ac2b2442f991a1adc645410f9bc2348c6ef84b1021d0e7e6fc839f1bad0f9e052800f034908c6021815b01de08bc50b84bb04621cec52389f11076395473683bd055616fc242423181de056c118870f07ce392c344876e846303bc0ad862307ce1a246d485f30e3a3d1c792881504620eec25883f31a7e11cc72943e7845e27c20adc62302b50d6e0f5856c82b70d6c21484d106ae056c3a783e71c523b2c77e88351e2a019c0f5851719250f9e21484d102b61d3c1ab835b07ce38ac7678f01106a3c5403381eb0a2e32521f3c15b1b8210bc21484d107ce056c3a7835706b617ec02383891bda3c6c38e8f25106a3c5422c82e300ce246c0f584eb1922110c63f4459830e31720adc42909a20d5c1f3835b085e056c2708ed91e0a17cc22c44e1896213842878699100a1a9a0adc42f085213441ab83e706b6056c22c85eb0bde3b7a22cc4590712139c78d88351e2a14642908473187e144c6bf451999063bac289c1eb00cd139e7168e2509ce34da0adc4b10d2e12c41ad815b0a3214bc28945198962386469888051c2d056e25885fb1e8e20540ad895f175d056e1ad842909a20d5c2588f47102a20d43b9879f008e056c28c845b021213ac23783e507d216dc53084731742181a2dbcd6d190a07ac78f415b8d6e0a840cb81990046083c376815a8a33130c63144e189c204242398ee90a5e388a270cd7d0a5e34d222ccd671daa139c75d442f86b6011c2fd85bb0a310f9e1c4811f1e3610a426885b7085213441ab83890bf610bc2f08458853704ac0f584f905350d7e21785b506bd0d6e21484d106ae0f9c34484e10e9e379c3118dcf1bca37046f68deb106a11fc39a8f89103e16e41ad851704fe1ab462744e18852134434484e10c951a9e6b185f31af91a6676985f31e05116622c85a28c97116432544e1885213441ab86890a2e138234bc5eb0bde144e6b48ed7100a3af2270c4e10a25192e31185a28a27188c289883b0ce60d442dac2ab054a16fa1f3c3e7085213441ab874f07123c6c2da43e78c4610a426883890bf610bc3448565071217ec21786890c960f9c5d7464b871217ec2178623085213441ab86890bc3138428945bf86c618622dbc3570e9e16d66e08187189d168e6fb8dd1023234a22b2cdf708b2207c08445138f3e144c27481091b91144e40f81090986315a287cee90be63ada268c047083e08bc26844598e3e37121f3c4eb08b2207c40b83e71ea913862f585ef1b950f9e598879282b7011c049815b07cd134604a80230329116640f8458898f18d41ab447d81661a221e6c5f90cfa3fe417f8a31054a2be4122c327098d07c611082450b52231a068c0b301a100c601881f103dd099e00a804d04cd0a2e27086ca83bb144c28284fd0eda0a2c0ee42458442083425387cb055609145b842bb82560fb415d4107877a17b4083436989f626aa1abc01b1966044c6cb42a985860d5a0dac5fd0f4d03be1b48e4106d203bc73d801b0552) (ReplayFast.packedGroup 6 0x36fc1b48dc4817f0b8c7a3879f0b4221ec3b18f2f017d031e1c5867107dd02fe27d8154814f11ec58340898bf601f61c5880680d301f414a40319076067a00bc06905c202246e08017011201a408780a70cfa1aec2ea8a17054229b408a8295055608bc05e87330062066c25d80bf1dca3bec77f83bd043a08144128d7704fe11ec2cb40bf80d2043c0538a17054229b408a8295055608bc05e87331bb237940868de8806339847398e6d021a39c200bc0170112370200bc01700d2002c04f8f6c802f03bc03485f9039a042c7d680c701121c346e78dd91bce379412a83ed047a313c1028017051e00ec05280bf006103be513808901de01a4063870d03a2313a063c08900d20e2444680ef018e056c04f8461015e03d431d86451bd617bc0bc881f091a37a20bcc0af0006011c2fc867d00e60d9427984a308ba09ac1488353104218da0adc069021602241c4888d01de031c6f385ef047a07441c18c4e818f01a41c4888d008e17e41ff84cd07f6031c19a856301021cbc3858fab10fe0a9414f410f813e002c346410d8bea0932044c0690112002c04f868d011202cc04f800b00d20434230810f007e37146df8dc908261de44f4410f81e60ffc6de410d811201a4005809f08c203cc057815b021e04346ea410f816600fc005809f08c2043c10981f0821f02cc01f870d0b420424797881708de043c039869508ea377a0adc0f307fe37541ff80f3021b37442f7810d021102260ad80691f5a188c044822f142e29b40bc80bd1b921ccc536819b142e0a8425886b910be3d1429a822f09763eb40d041798c4601a404484bf14da066c50b8295045e12ec7d6815b017a1ccc0bc8de10bea3eb438e8f4502f609fc0d0c825043905e650b82a109621ae442f88651e8a3d1c536819b171208bc0bd817904fe072451884651166094c346803b033902f62ff8651060a054a053c5ff14da285c3118fad07d6198c2d881b108ca1cbc191862a8113188c0538dc9014e01a4085815b0342042c0e9803f0e2612c42fc81cd0c463eb433e85a11e8e205c41e88771d823b1405e8a6306d63acc15082e9070e022443141a1896210a402381a1102e116c22b84eb1b8e0cd4008881c8343188c2fc867d0f660684105821b0395082e13f817b0336011c03b85f90c463eb40c980bf033d06860d08464817f086c19940a78c46056c03480bf014e082c109c5f50ebd082e31180a703a600fc0f8c5a11e5e37843098df683a7188c14783cc814f1c342d081d1102e12c408580a7007e21dc6ef8c4d14c2289c6e640a78962042c31185f9039a3fe41e682a1014e1d2a085c5f9039a188c33e82470b7201cc39488030d4609a40d740bf8c4601a42fc81cd017e074c08585ef1bed074e2fc81cd021617bc08f8df51bde1e646e8410b8bf2074408581d30a2e312c2788c5083a7145c62a410b808e289c06385bb066a0fec62a8c3709d6042a05fc04700ee17e431182470e5202fc266836504d2094c3c341cd8c4619f41f581cb833e0d420d0c04700ee1d220adcd9906ae01a433e85ff04160a542ea8a6d017604546ce8da71b3619746d241158bfe091c2dc87290cca0af2087c09f000614c427b85d0821b11bc039881e80f717e433780730e5201ec1ba40ff8e5e0bba05ec4b102121dfc05e8ec4817f01cc24b849d0eda14241854081888202fc0824069810203fc187806902b6043419e8221000e26445b8826d0336084a086c0ff00d202cc11080070c12202408887e313c205cc136825b0aa2064a07fc06901fe285c04f800b021d03fe0408dc101021d3c03480b3021a01a404080ef022a027c00580ff0c7608fc1718deb0f3e246c3b184eb11ce2ebc0d0415b898e39ba08ac0811bd9043601f8ded021a0abc0cc820f06fa1f147978dd9023618ea086c63b0bae06dc6f540c5898e3962040c069021a0c3c2a980f30102031412c8dd6821b01a404080c5013e002c0868a17021f09c4180410d81e602cc408803f021a0abc0cc820f1bae03cc6de810f1b99043618180f304b20f1a062c0690102031408a8553016600fc08684f907920f9a086c08100d202cc062803f022a04346f14115844217a42bd853904da27fa087c37d06c21f1439988170d521f72062c0c5021e17c427a83c900d1043e0408069015e002c0ad8115142e29b4157810e822b01a40408695018a01a405980811b1213e40ad8dbf1bba0b8c1ad81cb189a378433c84070229056e0408d9c818b01a40408de30166031450b82710d750316181810d007d0206405806900fa03bc062808102b503fe2fd8f86810301f407f80b3015e000c0038baf0802029404040ff816603cc07f8e2319023adc14d868a81ff03cc04f800b039a13e407f82e3039617ec7c38dd4839b03cc30d415b81e6375a08ac2af0a7a065c16a8313056103fe0798dbc818b01a400184a480fb08bc50b816d083e18040e6811512e20d22034c1f100d237041b18069018a00fc0ad807d045e285c536819b055621546f682970eba313a03ecded00fa3b2c1b48ebe80fb37b414b80ff03a6376417184fb00f9074e171862303a60fc41af88e687e3324c0db8c9486bf1d8c3be41d390e6321a0adc0691b3d055620e81d280d30d8c062862303e20d7c1178a1714da00fc155819b07e221540aa80691b921abc6df40698be6056c034415582aa)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec3a641cb850e28b20cbc5bd032d071e14682e6838b13ec1718794826719fc09941bb84061d6a0a8c1510d0d05361f4806703d205320d8c3ed0be218820ccc2570c79065e0f7820700a906360c3851b09c5061e3fa85710981051e0a3828b0955042e15684b7021505f623d847e81f3050c29f408d81f202c42c6808c82ef02c40d8415d8a8a19ac45d858f104e07e20a8c5850aba112a06ec60101b9052e3488d00827b07ec41182db02ed02be00e80af05260d0a097c3ed0339049e73485f51c9d047610381ba822f0c542b58bbc8103020450f83730e61045620183c108bd026604c80c88227102432a410b8216147a087c5f90f7904162fd87ba81cb0e2c26240df82260182068c0171c79012e0b8804a802f005c03040bf815e172204bc0970836198c2d88601022e0e74272861507261ce41ee40978f72119c2b0835c811f17fc39487110e861862046c48701c9021618a8bbd083629143a340619966012e025842d0096021403080fd00f60234312808f00f6120433f80b719e633d4333849f186502360258061010a023403d808f997232ec02b849f18590236025806101fa01ec0e8867f196e33046628cc7041a037c39a82a1082901ee2fd86fc80c3018403d81c5011a00fc240808f198e02fc65d408d80f60184025867f016e025c663407b80c2012c046807b196d02360258061011a00fc047c1d1198232ec15b8cc6811b32dc6608cc50df6331a030c08500960e2c04681050f22043c65c8cb71976015c0ce808f0d020182046c04b010a023465c8cbb0a5219fc05b8cc1020e32fa046c08d0096021405b850d046e0634302884b07be11bc6168cb901a23302046c04b03b632da042c04b0cfe1aec08e804b011a021433f80b7198e04ec5328c2c810b0234042811d007e33146608cbb036e331a046c11d038a02142ec804b0cfe02dc6608cbb082616ec2fc85790b32330c64f82810e3a3cd441784eb0119021608a804a80f701ec042411d996e0bdc02541158cfe0fd40844085821e0212085c18505460ca2042c67f016e088c301810b0a3606140428b7f0ac20b5a085c32d02a2130206fc32d0a0e061429b867f016e0bec10684a70092037c08582ab151a167408e81f30295042e33f80b705f60834253804916522a3418f829e82130b0c2fd82a90b760fec0008433083204bc163407b848601ec16e41058f221434260884b0e82108a068c1eb0bde0fa41cb404b809632f2032c03d146204f41938afb04962b02025c04b00ca034408286af198d012e068804b00ca042408585d51989042e2298cc08213042408784d30872187c2b9803f19862a2c64f41098d8a3302068c04b1975023e03a8cc280f7088c088804d0a5a2024152826f03de11e40bc404b997a0194025807b011e0344082c0f30c463312068c4b101a2331c2f9877e81a303cc6638cc30ce6025e28b813b1859023e08a8cb680f7012c300806501e60e2403b810f1f5a32dc658864f054a088411e821d193e2094239864880970194321804b038a01ec03281cd01e6023c28b81871869023e032804b00f633140e281cd012e168440b83bb08e632c40e58c9e809701ec03280f30c4633040798389011e073467f8cfd021214bc2398ccb194a012c803408f809a025c0688197011d0346079838919a21c940848473200e328204bccc5198e17ac297408f81e6202430488c71672023c10a81e909d6142c22d815d101e0bac7a281ef02fa0a9413f8260811f18244638127011e1ee203dc06501e6188c032807b198233142f78b310fe6205c25886050efe116c2758097197e1bcc6614097877a2e8437b875880f703cc3638cb680cb32e465e838700ca01ec04b86bb00ea19f433c80d1020a093c01f80b3196e084c150810a832f12c466241758e56091a068c6bb0cf219f404b801501a20fec219846f056a094a085ccc50962182a04bc8b5139e088c30182ab0416155203dc065038e042c03d8679055e212425c8199032e136c107823903360d3c1a086cd141609dc13f869b012e101c65b8cbb02ea30b203dc10b00f6074c68b8d110a4e341a0e9c10b00f617642d088170b76005425881d3016608c408483f308de0ddc68942318bb208c467a407b8bb233141e180650962074c7fc82ff054201ec30541d383a600fa085c10b0cf20abc11f88490332065c11c819b068208cc13b410b802a034408581cd07f610cc23782538b42205c1dd8d1715363342085c06502160fec418846f196e330466285ef0211071e00a8065070e1f240e38267007e03840e8824f8872341c2978d08820b041424042478d9e3b1a11fc2af070e17a42d542319a0608c468441c7855e0e1c2958653038d08f633e8fad040a0d44152821c84433dbc04f85170339084e0cb81990336083c38e8f171e8a09d2105c2e503fe0782087c10f1f5a17fc11182fd139e0ebc42841058cfa1aea040c105025e0202046c67b08da11ac046846f0a0107c62f8843883a710e465d41d1849e0e6c2f58d02839b073467c85f31a2507362f785eb19fd072e1c4804b039302b48034123879e17d436f410b87860054436854707f60204085882b0e5a048a0d8c78f084906862d8862d0a2a137a0bcc38902b718042d741558ef61e242994115809a0e02086c4b50b7206d207fc5f901fd042e1e18729010103d627b854281df) (ReplayFast.packedGroup 6 0x2d0c676828100f90266037806b000e17a400b809786aa01343a981fb0b7a1f8c0c081ad012e0c840d481890532057204bc5bd03f6233c0fc408580261562037c00700d617a42be824300de028436d81fb0b7a06243ef819880df17a4035803900d602640054039809a1aac282857d05ca090c0428595082e166c1648449088e00e4188806f01ee1f1c0894085809a1aac09f80e306d9009602680850a0603a408889e100490216026808501d2070404b40e9844e16c4026838503fe08540c040e38cfe090c05b84d909ba00e206ec10d0aae1004100841b034102fe1fd8483168d028605085eb001601ac06f8cea814303a40354025977a0d1407183848017002c07a806b01be02846da400b81ea002c03585e9017e037408080fd022e009461d4117800e01ac2f485f1004a3102080c00b00d6013c05f85e901be001c0128d5b0be2353a071c5b1022e198c0e082210c650376003806b0bd2038c0278213004b011406c80110b5a0794012837101b9038e003806b008a04042f88d7d01c63272080c0451ade322c071c0d900221dc44f782010416085c0718100817f01ac05f85f101be36ba05fc00b00d6011406f8007148e02fc141848f05f607a407e811f071619fc01f8e9f18f23a5415d83bd17763ab208fc00700d6037c74f8ea90e4231e42e28e9481fb0a0c17882fb0452215207ac06b0bd603a606f80071b75038e0a0828901d1037614480e2804b01142f381e7004a09ea005c5e900d6002c05b800301be001c05f80dd01ea17a4035800b0c7503d605b85e900d6002c06f80bf000e17ac6f68003000e037607984a50e7d02fe03580df000e1afa005c09f00160a0c13985ae811f0d5404783aa800f01ac254800680ab099c028c54102ed001e028800700d607ec2de81bd000203f2028c00700d60374028801303f616f419b818f051a1022028c00700d6037405f805103f60dfc2de833700aa08ec1a3888a81bb0bf403540bf800e01ac2f48355017e037404781d681bb001c0d4806b03f616f406dcaaf031102fe0358007000202fc0d48822817f01ac0038355011e0cdc0358355043e088c46981ee811f0bb4391405180d60114003813d00d5001e0358007011e02fc02280511c760bf419c86570722167c098803f0dea31b41538e9703d23a747f5828108ea1a9205fc08f00c23392047c08f00c217b4675408f8bda01140288e41067202fc01f4051808a167c00b4035808a03f2003c06b01ba001a013c67b004e153c23540278cf611ac570857109250026028887d1425001e2f482fd01fa001c7d5867d04f60b14004800105060ce407a839103ea0b4c0e185e3171a009c10280db03de10240ed81e10e222d7c313861d006a20ac21f8654804f03f400382fd03ea0b4c0048339171a19f404783911f5609ec162829f004e07fc23b872f1582191c35d862f0aea059a07ec60d0b9103d6187806081bb037403540bf872231cc19c82fd017e167c1538d551d4603d475740fb893212fc3ec860f118503762d881f280fb11c42f484eb0df20f9458783e90c7101ae03e806b01ba005c03084b300fa01ac06e806100d21e82045c0170cfe02dc03080470d5613f4282876d09ba136437e86c1071216bc26d880d01f6008c045819481f702440c8803881cb069422680fb0ecd03761fb806a80fb01ac03e83f70be217b42fa85e9002e01841c5842d0cfe037476d8edf0d7a285c5368bbb0d7616bc09182a1033605840a28ebc81bb005c07e803f0ef2005c05b838b00c23c6c294867f085a17d43c886bd0d7620ec11e819d08ca09fc6e180a39b92371c6de81551a3d01f603580a300f903361fb801680fb01f46df40a78b7a1e0c103802e80fb0fdc03e83030bd2005c1c5867b0b5e00c600b80b700c200c426d407d8be617a41fb801700c20e2c03e867f0ff229b45dd85af0d760a840cd80a7079605840ba81451ded029e2f483f7002e0e2c33f85af016e018478d819d0d761fe4536819b05422eec41d807d01ca08f42328d8904fe37346ef8ddb028a35c4053812681470fdc216801680d736ac2fa8daf046e047c1198dab0be601ac0518d5b0be603cc008842919e1028e0798389019a028c8038d5701ba328a051c047196901ae05185f300d633c2051c5e9066101ae23980f30712033428b806b0cda0e543f787eb0f6a205459184eb02da30c46768cef014619d4659406b87120ef41d989d507d201ac4468ce8823f36b41198dab07f601ac2f9811f19e108de6d582330be632d40b68db10a1a36ea119cdab0bde36d204ac043012908c600b8e3681c703dc0714117822e1d1c5de4177802a12920b0c6d90bea1b642f98ef08293354c74c839f19d102861148283083e02840b6411f87ea0ffc082c11f196902c605881030f0a122c120836d0d0d039e1c586a0814b16843f68454810704142008baf0a76020c052816080df19e4073809f0eee0b94026806f0c0605240bb8417081d088637287e481bb11c402380dc843b1f143d981eb110a239a10cc0470eda13f41ee415b8b66056a10ac2190741084e3938d7c8133004c1c48098827b004c09e420b8076196a101c28706b209e20e9c5bd03962a9c0e9819683e719f47d1800b0bbd076e1a5834f0f9e222a0e9c2f5055a3eaa0ccc5bd050e06642a240fb8b2a03ea0e8c2fb0166012409241cd8712)) (q (ReplayFast.packedGroup 6 0x1824212815109fa040c1c78065020b1db465a4065800613f42d285950f0a0192081c003009a182421284fd09d616942d8815106121edc2ca8785020611bc0a381810e660fa40e08a0d05b2152c08840ff80ea15046d6407580ea037a02ac05508a201d400b4055800601340808f2500aa03dc40b856f0712401c68e405580aa36b2052c003020900f6637803d1aa101fe0528dae801f003c001807e81fb000c52340fb87da1fb47978a29076205a207cc0030bb903ce2de81ba811b16c408e400b82121c24005401180220232078c009054d038e1c4815a816f16e408740b380062c9a056c0030246038a04fc1bf0739025e0018a26801b003401d8cb4801b000c006408f839236da03cc2c10201000e03c80b71b6203cc6d686ff013e000a03cc0b700f1021e6da811b0f361d42001c3ff1b5e000c10f4079802e027c104407789ee04f203ac5bd012e023c0fd807480db28fc07887f480cb051c081402d87d20642012c13f1b6e01cc23781a8801319f405d80090b260bfc5bc8017007a28c413f8339004a38e47408c6b004f04342c54025804e00242c982ff16f2005c5458db700ee36bc012803d14623fe413f833907da04bc63780650e3200b458740658cfa17e438a871101fe18a41a5825d02c900b641e8174804f00242c982ff16f2005c01e8a8b1b6e0ce403b8daf146209fc2fc8027002e38e47408c6b0b1607ac3d987af0eea3cbc78a805d057e1d5404d840d041e025467140258012164c17f8b79002e2a2c01e8a3104fe0ce403b867d0bf20fa46d78db7004e38e47408c6b0b1607ac01287b309d61dd438b805f025202b2013c017067201dc6d78a3104fe19f417f80b3004a13ac38b8715015a1c64094802701a231bc0138e8303d62b5c10e402788e218e45874025802e059c3fd8f45004a009c2c58c6f02de31aa013c01701a205bc71c40259d0605bc740400994623fe416285f9004e01e42d385b90b7a0a7c00b824506ce0c941918ac1024213ac00480250c5e0fa45188ff9058a0a7c1b98367004e005c19c80770566019439e82350f5201b479d840d002e36bc07e8160804b16c45188ff9058a185c043822d01a500265188ff9058a01e42de82450bf216e414f8ac106460c941b38027002e12642d8819d005a185c159873d01a60094004402d8bf2009c03c85bd002e04842d88a311ff20b142dc829f06e6070c1228323093201dc3178317028611143778017004a00b46d940798bf2009c5188ff9058a0ce403b867d05fe01e409082450e220d2c07d80ff0646059412e829f021e03e403940ff8c6218ac223831681f73fe42fc82ff0cfa28c41628079048a1c441a58027002e0acc5188ff9058a0dec03c867d01f61cf429280ff053d03ee17f8a311ff20b141bd85f9004e01e400b80770cfa02cc07d81ef0246019207dc2c50bf20dcc14f8729013a053c388840504ae098c5b68f3b196901e605981d30bf202cc5538a311ff20b1433e80791f5a081c0d380fa80f3290433e807881f707540c5407981f601e2090c5f914623fe4162867d05fe02cc5a6871505a21cbc0cb829e815b0bfc05981250242010c12540278cfa0bfc05984bd0a22009c38a403d815a00f20e4c471041500f601e800c81d7010c07581c91a39055e17c81de816b02d428381571fe908de08d8f3100cd08ce0f58222800f001c380421d800e087208cc0070231029600380a4844f001c2bf4223800e3cf2110c0070c41087e0038692842f001c30f4215800e239a109c00710e1082e003869e840b001c32c41b9800e06e20ffc00707a107e6003857283eb001c21b41f3800e199a0f3c007059d00a6003802883cb001c26141e1800e2f0a0edc0070499075e00387aa839f001c3b441c1800e21e20b7c00702dd06f6003847e835b001c3bf41a9800e14820d0c0071e4d066600385308323001c5d0418f800e16420c0c00711e105f60038f3482ef001c16f4175800e3d1a0b6c007106905a600383d482cf001c1eb4161800e0f4a0aec0070e09055600381ce80170b0c2fd83fb07f2011c2b181690656090400580be828b001c2574141800e1e7a09fc0070a4503d607a8ace8247048c78d400d801e048c006402d805a27dc4fa85c713cd00b60168aeb0b962ac2016c5cd005904f6003886e81f70e2c1c380fa8263001c21c41238716048c07541279d160ef475041238b4e082400b411f8f0612840ca407d8b7a01f204bc5fb012d045e009802e8227001c419410d9e8a0406003871c81fb3cbc07bc0070b4103d6003883681d3001c1df40e58b62213a071c1f700c103760f782cb0759036e04c8cb4814302dc0308857055606ac326402f8f0606ac03e802f0526039204cc3f700c1020e0038c108103001c0be407d83561b8a03ac1a901b501ae0348060804b11bc03987d880170f140404007800e01d4035807d027a002c01285f119e10096035807d027a002c03a802519c901f6035804500ea001c678806b004a01d42f8804519c901d603580df00df07ec2de802e804b001c03585e9004a025c06f4025804a01ac2f480d50106002c06e4025813201bc0358025010a002c6734025804a0264035804d07120214005807501e600340088ca280eb01ac042809900aa002c67140258bd201ac0038085014200940058cb301320154026838919c633c467483bd00ea) (ReplayFast.packedGroup 6 0xb6102802d008a31c2016c205005a0214628402d871a19fc2de85db00c6026406b400b8cfe00141c5800b005a17dc34e80d507b602442d7806b033a00ec0908ec08077002c016869d071619fc06a83db085a1af408088291e4a0184536819b0bee16bc048819d00d60ef42e98a290b1100b60118005014e00b46dd8e87015200ea031c5bd014500b600280631b86036c00580b10bf60434023808b005a0f8a058c0b1001619fc00281071b8902c60028dbe814f001405380d480c700146d58063000a029e2168dc880c7029c03180a9895a0614237800b076607d2053c023000a372a031c5b1001619fc002838b00c63a1c05685af18f617ec0908ec280c7018c01dc00b000a1adc15080db02be019416c8c69123613ac3fa832d08de135c0c083e907da36bc2fd803a80c71b2421a400b801600146de400b8cfe008c00285bb0016018c35d801b02fe028e0538117035608ac3fe40638cfe16ec002800b1c6e00840848483091211bc065828d04fe052c0fe8db7032e05ac1e18e85048200a40858e888017036c0b8867f0046001435d800b14d600fc0778dca8077159c10c401f80c20e2c108809700760244216867f00460014036801f030e17ec2008557054a0aac27e837b0146018c317833b0b62034c0b940a38046209c0c18136813300440364095854a04a2048c67f07160f6c042c06500c101e60cd807880db008c0c6405b854a1fe2021c67f006a01840218011085a07bc0ac805b026e01b4054809080db15a443384c080b70654011803500c206bc2168265016a28dc33f8011000a3e940a9825f012a016c208842080b7008c01c843d030a28fc31740358cfe00d4008c2f3002100d601185c10cfe071c2de85db0f0610b410381a7031204e40368187006a13fc205862f023a12440ca40598162163c2c385950209013604280988073161c30840238cf602ec2fc867b07161d340114033833a16ba011c023006612cc65a4033804636bc018c04d1969008e216800900c212cc01f85290cf600e401887330eca1d0435e879114da08bc50b80230982066c0d982a100ca04ec24d819d000213ac08181430192136413f8033013602f402c8d9d025e075c3fd8f431e4a016c09587811a850166002817b0f663cbc0eb805901460e9a02cc77503d601640958d22817b01e40d18e5703b63972018c0610bf20e2c3278031043608bc0914031871617e4327867b0b5e00e40ca80bd00610596171823282c3004c0adc0751969056610d822b03dd055e33b81cc82ab141410c410d802601d2074c1eb02a9039e0328c6881bf004c59a8cb481ab00146d5406f8ad20562026c0051b2e01946d58dad00ae311a011ca1714da08bc36082ab004605ca022c06501b500ae23980e880230aac0154005802201bc00240358b0e16540a1401181be001600280f9000a055c02280111b5e00fc65a803503e236ea022c0451b6100160228db101ce056c1ab8db7000a32d40088daf01aa04347088c5b009a1254704404d870e0084026410d802236bc27b810d002236bc4d58c730cbe3a3a0adc00501ce056c0088daf026237f20adc1fb091e32d2002c0e71b6e04fc0b08e3904a200140ad4161821a11f4659410d870e056a073c171002236bc07380eb826200fa073c3391b7636dc0088daf09ea05c40c78131196a03ac01f40c7863236ea059c0091b7501160228cb4809304347f540458092011407e8dac809332d402280e7009232d424782290c0600446d78161018e36dc0598065062a30e420681ce816705043da81e9002236bc23d8feb03020fb40594161996a0124247820101ee1fb40088daf1b660ef45148c46816708040fd8c64809301246db80b302af17f421340b382c2059c008803f016636ba024c0111b5e05841ab8167009200fc059c36902ca36ea024c67f0d02012417d820d094e02cc13f81011e8a32d40b4829f15aa055a0b4c0111b5e104c19281d109d605f20b3ccb5008a00446d7867f001a31cc09080fd1d1d059601a8cb482c30e2c0adc737196903760328c768007000c06e401f8006007a0a8c0030cd1053e001821c8293000c0a4414b8006080a0a3c00303a5050e0018846827b000c0a5413b800608f2099c003027504a600183ac820f000c083412580061b9a091c003033d048600181f2823b000c1a8411180060c6a087c0031025014e00180528213000c26441038006213207fc00309b903260018824810b000c57f4075800610a2032c00302450156001887e809b000c064403980063eb2015c00304f9004602a801100ea36c2008c0750022077465a4011826606d40f68109020600440da86090056078c01c402b800601d42a08085009a0c246dd80ff0b4a00ac234846f03020fa42d881f510360424081810f0b2a01940a087b50c121d5c2be84eb1b6e0b640c1862f03d23fac6ac891b1aa900ae00180750a8216940848103021e13ac0328db701fe01341848dbb02ea21ec2568cb503c604442be83e905b20604110815d0d0600aa088c00300ea042408184ad0a82169408784eb0b2a01942d88db7009a0c246dd817510f605043da80850c120d5c3ab857d05b2060c0ae862f03d2020c7f58685005735640158d54821f000c2c6846b08da121c26741098a0a08943dc410380ea086465a4065800616c42d2807501fe150402683091b76))) (q (q (ReplayFast.packedGroup 6 0x9c7448e4317b62f6406e8e9301f6007a013c001002e008c6d78015026200fc0008017002a008c6d780090d5e36ea00ac0230002019400a800f18de01fc745400f8002005c2de8013001d00560708001002a11f40328005004e170c0b68f15001e36bc7418e0d1b7605343b5400f839606ac0078a15034a056408f8192804f0004002801701a200fc7418c6f02ca36ea011c023004e00a40008033005a3a9a019c04707120434000801701b207e46ac4029804e008c014810d023212c40008017035a36dc33980e306ae00c60b68f15000a011c1c4806501b2352c6aa8c39026608543568dbb05b209fc02a402980020014023838900ca01d406c8013002e03447418c6f1aa207ac04180490052088a016c1f7002d009e000805100ea004c00b8dac804700040118027021a365c023838900a2019406c802d00623a9c0118027021a365c0288065008e0e2406c802d00620ef40a28d58806300041c480311aa202046db867307b2033a018c0f7102e1fb43f98781077a12c41f483b7081a0f82016ce9300023a2c258816d028203dc78a87b5102e00146a68c6b1d022b3c2c58215005336dc13f82d9021d009e000810d002d008e02383cf00ea03f400080231d56052475081191d19008e0008013002d007e3e287b31712162c10a80e905720c1c19780c28037008410f400f8002003c00b4011800202ac00b400f852601f2005c04b1969000633f800b0002006c35e85c106ae0044099800100361af42e083570016009c0088057001e008c6f140118002006c21685c1008a003c008803f003e002c011802d00523162016c045001e3132014c1b718ad009e00d842d000217040078011007e007c02281fd0016008c0138c7d190a06dc6414027803600042e0800f002200fc00f86bd06ae07f4005802303d6375c11b8dcc8023006c000867f0022009c1bc8094804f003c022801b0002010c1488026803f007c000801b0d7a17041ab800b0cfe008c014814f0eea00b40998ef4805b002c000801b0d7a17041ab81eb008a02842dc85fb00f6011c3e9808b006a0fa402e809b069900a600f804500021af40198c8a803f000400d85c1008a1af41ab800b003e015c629401f808a000400d86bd0b820d5c01181fd001619fc77481331901006e0078daf000207f401886dd0001003e0448001808a0004216800b001e36bc0118dbb0cfe311c0998d970b7a02bc06f883f1a3a021c6c1400f800210b402c8001085a008c005800f1b2e15040608dbb1b6e19fc0998c6b18720204638400f82ae00060148045003e018c002801b000200b40078023020205047a28763006e31f4642803b190100de005858b0a3a0852014c001008a007c0318061001e002c33f838b0bee29b42d7819b033a07846cd401f801e36b4000c01f008a018c33f801f0d760114016800b0046001400d87f9054a000409b82d9004e00fc0b682231f1207ac6268c5318b206e462b40278cfe0b9c0214001803e19fc2f286bb059a1fe415582a5000a0184013831d004609fc51f829f06e60c8c014806f00020e8c1cc801b00f200da000c5bb0c5e287c0698b45075200040494029803e29ac03040278cfe007c35d85bb008a00b40058023000a04240c287f5004200e4275851b09fe173c00d83a507d2009c02d8042804f12b408882e7054209fc013816d0ffe27f4217401f8cfe17942dd8045005a002c0118dbb1b5e013401080cb021209fc68e846f008200a400f81c51b0500a602285bb0cfe013401080cb0212152423785e51a3a0a3413f814b005a36bc6db80690052156a034c67f0b76008408484890906032c1468115011a09042c182f310a6141c09240298052065a020c0450b7619fc0268021019604242a4846f0bca3474146827f029600b46d78db7004618d434e80f3008207bc014c023001636ec33f816d0f2e036c3a888531c2600a4707404d808a311c33f800b004636ec0998d9680830114016855b0d3a31ca016c0db005a15040078065189500b606d800b0bf6003c33f8023008e1aac0aa80ff09b202fc6eb8dad00e204cc03480c4801f003c1de819102260fa43f8802d0bf607d423780db030a011c256836e80670e2c33f85fb006500d62fd80a300c2022c370402d805a003c33f800b008200d40a8810718a500d60168c4d008200d4016867f0016008c026806306ad01360998de2808300d4016800f0cfe06441de800b071617dc1ed85af033a04bc02083fd00c10106080882903c2174c73486d51ccd00d6016867f001636bc0a88c46805b003c08987f1077a00d40168557081a06f42af83b6806b02141c5804c801f003c34e80e5005a16c401a80ad004631640a0800b03ca028c1ab4035801e1a74072802d0b620e34005867f00d6010409983570bb600d4036406b81ca02b40164041801e1a7462980e5071a313401dc16d0ffe0e2c4d5811b01b613ac6218249030d00b6005867f1b5e054406d8065188d007e6398c77036e316a007c00b0cfe008c01685fb00f600ec007801f033a326c64c8c5f00c605e41718061192e011c48d84eb0d55007e03d8041003d003e01d802d001e31c201dc02d001619fc011803b1b7604cc027cd97002601d406d403b805a008c6f9804f001619fc099806300d60d5a016c00b0cfe008c0168daf1de200ec027813300c6398a01dc38b0279) (ReplayFast.packedGroup 4 0x2e00080090016170c118400b996e002c01080751b7e008c00d800a8047002c1c380210f523612005c001046200260008171002e000e0b88023001636bc0138009007e36b40f880031b7500260598009004e36b40058daf00460c346234027996a002c6d7802302e211f4075400b8bf602940118027001619e40238dad027e36dc01585b9050a00c2004c0650015000e000867d079e002401f84f7027e36dc01480f10b721ca403982f5000611bc0d083e9013a097405b402985220322013c0150015008e0008db0801f00842e1800f005d007e00080cc802b000400f8027002e008c6d780150052037407b81310fda00fc347847d1d2500a600080171b5e12c4014847d00ee00fa014c001002e36bc6d680f70fe607fc1134027803e0054011800f1b5e001407c8db701ee1fb40138e89005211f45598e12805318fc749402781f236dc07b8817002612c40f38799173221dc15080271c1235343d482930861009e23e8d82803f003c00f8013002a008c6d7802708fa05ac2e1821f1c1d009e0118daf003e005401480dd004e3a4a014c4b101f236dc10b8e8d03b203d46a6402781f2023a00fc0010046005c6d78015004e11f401f84f70426000400280171d563a247218bdb17b2037407683e9003e3cbc0cc40278002008c00b8daf000a)) (q (ReplayFast.packedGroup 3 0x3e43ec8db71aa206c463781f5025a049a002c001076a2f3c5e5801d017205b407b87730ffe1fb4003803d07da075c514818102ee13b427784cb085616f42c087a5000a04d4507805e800b00142de801d141e088a003c005000205b47c487ff1e2a0ed41e786f11c1a1c843b582e3000e0df403388f707d2057432081e90b7a1c640b18ea28013000400b8d96800b001400080090462003c005801b1b5e03dc07d80e71969006e0b0800f8356003c005813f1b8e0a740fc8d1e801f00046e0400b801e00040058eb5012e33da007c001001600247248e83001e3ad2005c00b0036002472282091d01006e0058009067d) (q (ReplayFast.packedGroup 2 0x1c0a380c68003000400280111b61002e0028011009d001e0028011002a32d2002c00907ee36b400480051b7600940038daf000203dc3f6800d18de0fb4514871b0772049c04f8ea2800f0004009807519cd00160048013000a056c6d7400580020014003830d0a9a30e400c846300a61f5a003c001000a) (ReplayFast.packedGroup 0 0x1f0006001400080090022002c6d780210b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29633 : (runProg 6 (evenMask 217) (s29633,get4 s29633 0) p29633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h68 h75 h89 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29633 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1131 118),Z5411,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1960 118),Z6604,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2719 113),Z7404,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨Z1327,Z5724,Z1327,Z1327⟩,⟨Z2162,Z6997,Z2162,Z2162⟩,⟨Z2946,(R Z7568 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z622,Z4926,Z622,Z622⟩,⟨Z1512,Z5864,Z1512,Z1512⟩,⟨Z2329,(R Z7146 u7 7),Z2329,Z2329⟩,⟨(R Z3126 u57 57),Z7832,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z921,Z5175,Z921,Z921⟩,⟨(R u96 Z1656 96),(R (R Z6246 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R (R Z7293 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,Z5531,Z1186,Z1186⟩,⟨(R Z2024 u99 99),Z6696,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2777 118),Z7446,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z4152,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1360,Z5751,Z1360,Z1360⟩,⟨Z2183,(R Z7038 u7 7),Z2183,Z2183⟩,⟨Z2993,(R Z7612 u19 19),Z2993,Z2993⟩⟩,⟨⟨Z667,Z5057,Z667,Z667⟩,⟨(R u96 Z1549 96),(R (R Z6039 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R (R Z7178 u11 11) u75 75),Z2348,Z2348⟩,(R Z3180 u54 54)⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5236,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1755,Z6324,Z1755,Z1755⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7314 u11 11) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z5583,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6916,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2807,(R Z7497 u19 19),Z2807,Z2807⟩⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨(R u32 Z1431 32),Z5786,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R (R Z7064 u7 7) u11 11) u75 75),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3032,Z7661,Z3032,Z3032⟩⟩,⟨⟨Z714,Z5077,Z714,Z714⟩,⟨(R u96 Z1600 96),(R Z6114 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z7208,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3251⟩,⟨⟨(R u68 Z1035 68),Z5272,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1856,(R Z6402 u19 19),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z7336 u11 11) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩,⟨⟨⟨Z275,Z3852,Z275,Z275⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,Z6942,Z2116,Z2116⟩,⟨(R Z2866 u54 54),Z7539,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z505,Z4779,Z505,Z505⟩,⟨Z1482,Z5834,Z1482,Z1482⟩,⟨(R u112 Z2280 112),(R Z7093 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3078,Z7741,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),(R Z6182 u19 19),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2430 112),Z7231,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3322⟩,⟨⟨(R Z1090 u81 81),Z5371,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1919,Z6456,Z1919,Z1919⟩,⟨(R Z2676 u115 115),(R (R Z7375 u11 11) u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1140 118),Z5423,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z6624,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2726 113),(R Z7413 u19 19),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z329,Z3877,Z329,Z329⟩,⟨(R u89 Z1336 89),Z5733,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2167,Z7010,Z2167,Z2167⟩,⟨Z2965,(R Z7576 u19 19),Z2965,Z2965⟩⟩,⟨⟨Z645,Z4988,Z645,Z645⟩,⟨(R u32 Z1521 32),Z5868,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R Z7151 u7 7),Z2335,Z2335⟩,Z3132⟩,⟨⟨(R Z931 u81 81),Z5185,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6264 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z7299 u11 11) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3761,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1190,Z5547,Z1190,Z1190⟩,⟨(R u48 Z2032 48),Z6710,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2781 118),Z7470,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u68 Z385 68),Z4176,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1395,Z5765,Z1395,Z1395⟩,⟨Z2187,(R Z7046 u7 7),Z2187,Z2187⟩,⟨Z2997,(R Z7617 u19 19),Z2997,Z2997⟩⟩,⟨⟨Z671,Z5061,Z671,Z671⟩,⟨(R u96 Z1559 96),Z6064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z7184 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z1017,Z5253,Z1017,Z1017⟩,⟨Z1761,Z6344,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R (R Z7319 u11 11) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1216 32),Z5603,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R (R Z6920 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,Z7505,Z2823,Z2823⟩⟩,⟨⟨Z488,Z4688,Z488,Z488⟩,⟨(R u96 Z1445 96),Z5801,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z7068 u7 7),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3044,Z7666,Z3044,Z3044⟩⟩,⟨⟨Z721,Z5097,Z721,Z721⟩,⟨(R u96 Z1604 96),(R Z6132 u7 7),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,Z7213,Z2401,Z2401⟩,Z3261⟩,⟨⟨Z1046,Z5303,Z1046,Z1046⟩,⟨(R u68 Z1860 68),(R Z6420 u19 19),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2646,(R (R Z7341 u11 11) u75 75),Z2646,Z2646⟩,Z3528⟩⟩,⟨⟨⟨Z282,Z3859,Z282,Z282⟩,⟨(R u89 Z1284 89),Z5662,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2133,(R Z6959 u19 19),Z2133,Z2133⟩,⟨(R u118 Z2878 118),Z7544,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z509,Z4831,Z509,Z509⟩,⟨(R u89 Z1499 89),Z5842,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2287 112),(R (R Z7101 u7 7) u19 19),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3094,Z7765,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5143,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z6196,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7237,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3335⟩,⟨⟨Z1095,Z5376,Z1095,Z1095⟩,⟨Z1924,Z6480,Z1924,Z1924⟩,⟨Z2681,(R (R Z7380 u11 11) u75 75),Z2681,Z2681⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3699,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,Z5459,Z1152,Z1152⟩,⟨(R u35 Z1988 35),Z6644,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u118 Z2769 118),(R Z7419 u19 19),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3881,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1340 89),Z5742,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2172,Z7016,Z2172,Z2172⟩,⟨Z2978,(R Z7594 u19 19),Z2978,Z2978⟩⟩,⟨⟨Z653,Z5022,Z653,Z653⟩,⟨(R u32 Z1531 32),Z5879,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,(R Z7168 u7 7),Z2340,Z2340⟩,Z3153⟩,⟨⟨Z967,Z5191,Z967,Z967⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6278 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R (R Z7304 u11 11) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3765,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1194,Z5560,Z1194,Z1194⟩,⟨(R u48 Z2041 48),(R (R Z6888 u7 7) u19 19),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2785 118),Z7485,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5771,Z1404,Z1404⟩,⟨(R u35 Z2203 35),(R (R (R Z7053 u7 7) u11 11) u75 75),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3009,(R Z7629 u19 19),Z3009,Z3009⟩⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨(R u32 Z1575 32),Z6088,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z7190,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3207⟩,⟨⟨Z1022,Z5260,Z1022,Z1022⟩,⟨(R u35 (R u3 Z1772 3) 35),Z6362,(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7325 u11 11) u19 19) u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3493⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5624,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z6926 u11 11) u75 75),Z2083,Z2083⟩,⟨(R Z2835 u115 115),Z7511,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z495,Z4728,Z495,Z495⟩,⟨(R u96 Z1452 96),Z5816,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7080 u7 7),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3051 u115 115),Z7672,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z748 u7 7),Z5116,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1608 96),(R Z6156 u7 7),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z7220 u19 19),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5309,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1873,(R Z6424 u19 19),Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7358 u11 11) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3564⟩⟩,⟨⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u89 Z1296 89),Z5692,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2144,(R Z6965 u19 19),Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z7549,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u11 11),Z4875,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 Z1503 89),Z5854,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2310,(R (R Z7106 u7 7) u19 19),Z2310,Z2310⟩,⟨Z3105,Z7807,Z3105,Z3105⟩⟩,⟨⟨Z883,Z5147,Z883,Z883⟩,⟨(R u96 Z1648 96),Z6220,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7270,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3372⟩,⟨⟨Z1122,Z5394,Z1122,Z1122⟩,⟨(R Z1948 u54 54),Z6492,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2698 49),(R (R Z7385 u11 11) u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1178,Z5505,Z1178,Z1178⟩,⟨Z2007,Z6664,Z2007,Z2007⟩,⟨(R u118 Z2773 118),Z7428,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z352 u67 67),Z4100,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1348,Z5746,Z1348,Z1348⟩,⟨Z2179,Z7025,Z2179,Z2179⟩,⟨Z2987,(R Z7606 u19 19),Z2987,Z2987⟩⟩,⟨⟨Z660,Z5040,Z660,Z660⟩,⟨(R u32 Z1535 32),Z5943,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,(R (R Z7173 u11 11) u75 75),Z2344,Z2344⟩,Z3158⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5211,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1749,(R (R Z6288 u11 11) u75 75),Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R (R Z7308 u11 11) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3773,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1198,Z5564,Z1198,Z1198⟩,⟨(R u48 Z2048 48),(R Z6904 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2795,(R Z7491 u19 19),Z2795,Z2795⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u32 Z1424 32),Z5777,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2236 u99 99),(R (R (R Z7058 u7 7) u11 11) u75 75),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7649,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z5069,Z697,Z697⟩,⟨(R u32 Z1580 32),Z6100,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7201,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3234⟩,⟨⟨(R u68 Z1027 68),Z5264,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1818,Z6380,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7330 u11 11) u19 19) u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3847,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5634,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6931 u11 11) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2846,Z7527,Z2846,Z2846⟩⟩,⟨⟨Z499,Z4757,Z499,Z499⟩,⟨Z1466,Z5827,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7085 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3056,Z7683,Z3056,Z3056⟩⟩,⟨⟨(R Z773 u75 75),Z5125,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1632 32),(R Z6168 u7 7),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R Z7225 u19 19),(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1076,Z5336,Z1076,Z1076⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6441 u19 19),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2672,(R (R Z7370 u11 11) u75 75),Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨Z292,Z3869,Z292,Z292⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5706,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2153,(R Z6970 u19 19),Z2153,Z2153⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7561,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u68 Z606 68),Z4903,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1508,Z5859,Z1508,Z1508⟩,⟨Z2314,(R Z7114 u7 7),Z2314,Z2314⟩,⟨Z3113,Z7817,Z3113,Z3113⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5167,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),(R (R Z6236 u11 11) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z7280,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3392⟩,⟨⟨Z1127,Z5404,Z1127,Z1127⟩,⟨Z1955,Z6556,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7394 u11 11) u75 75),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1134 118),Z5414,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1962 118),Z6608,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2720 113),Z7407,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨(R Z1330 u25 25),Z5728,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2164,Z6999,Z2164,Z2164⟩,⟨Z2958,(R Z7571 u19 19),Z2958,Z2958⟩⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨Z1516,Z5865,Z1516,Z1516⟩,⟨Z2331,(R Z7148 u7 7),Z2331,Z2331⟩,⟨(R Z3127 u57 57),Z7839,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z922,Z5176,Z922,Z922⟩,⟨(R u96 Z1657 96),(R (R Z6248 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7294 u11 11) u19 19) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3758,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1187,Z5534,Z1187,Z1187⟩,⟨(R Z2025 u99 99),Z6700,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2778 118),Z7449,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z379 u4 4),Z4160,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R (R Z1381 u11 11) u19 19) u25 25),Z5760,(R (R (R Z1381 u11 11) u19 19) u25 25),(R (R (R Z1381 u11 11) u19 19) u25 25)⟩,⟨Z2184,(R (R Z7040 u7 7) u19 19),Z2184,Z2184⟩,⟨Z2994,(R Z7614 u19 19),Z2994,Z2994⟩⟩,⟨⟨Z668,Z5058,Z668,Z668⟩,⟨(R u96 Z1556 96),(R Z6052 u19 19),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R Z7180 u11 11) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3181⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5240,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z7316 u11 11) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3799,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z5585,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R (R Z6917 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2813 u51 51),(R Z7499 u19 19),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4652,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5787,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R (R Z7065 u7 7) u11 11) u75 75),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3035,Z7663,Z3035,Z3035⟩⟩,⟨⟨Z718,Z5083,Z718,Z718⟩,⟨(R u96 Z1601 96),(R (R Z6120 u7 7) u19 19),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7209,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3252⟩,⟨⟨Z1037,Z5280,Z1037,Z1037⟩,⟨(R u68 Z1857 68),(R Z6404 u19 19),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2558 113),(R (R Z7337 u11 11) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩,⟨⟨⟨Z276,Z3854,Z276,Z276⟩,⟨(R u96 Z1247 96),Z5651,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,Z6945,Z2121,Z2121⟩,⟨(R u118 Z2867 118),Z7540,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z506,Z4806,Z506,Z506⟩,⟨Z1486,Z5836,Z1486,Z1486⟩,⟨(R u112 Z2281 112),(R (R Z7097 u7 7) u19 19),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3080,Z7747,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5139,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),(R Z6184 u19 19),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2431 112),Z7234,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3328⟩,⟨⟨(R Z1091 u81 81),Z5372,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1920,Z6464,Z1920,Z1920⟩,⟨(R Z2677 u115 115),(R (R Z7376 u11 11) u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1141 118),Z5427,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1972,Z6628,Z1972,Z1972⟩,⟨(R u118 Z2763 118),(R Z7415 u19 19),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,⟨(R u89 Z1337 89),Z5738,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2169,Z7012,Z2169,Z2169⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7590 u19 19),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z650,Z4989,Z650,Z650⟩,⟨(R u32 Z1522 32),Z5870,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R Z7155 u7 7),Z2336,Z2336⟩,Z3141⟩,⟨⟨(R Z932 u81 81),Z5186,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6266 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2476 112),(R (R Z7300 u11 11) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3762,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1191,Z5548,Z1191,Z1191⟩,⟨(R u48 Z2035 48),Z6712,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2782 118),Z7472,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z403,Z4212,Z403,Z403⟩,⟨(R u89 Z1397 89),Z5767,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2188,(R Z7047 u7 7),Z2188,Z2188⟩,⟨Z2998,(R Z7621 u19 19),Z2998,Z2998⟩⟩,⟨⟨Z676,Z5062,Z676,Z676⟩,⟨(R u96 Z1560 96),Z6070,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R Z7185 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3190⟩,⟨⟨(R u68 Z1018 68),Z5257,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1762,Z6348,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R (R (R Z7320 u11 11) u19 19) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5609,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R (R Z6922 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,Z7506,Z2827,Z2827⟩⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨(R u96 Z1446 96),Z5810,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z7070 u7 7),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3046 u115 115),Z7669,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z723,Z5100,Z723,Z723⟩,⟨(R u96 Z1605 96),(R Z6140 u7 7),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z7215 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3262⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5304,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u68 Z1863 68),(R Z6421 u19 19),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,(R (R Z7342 u11 11) u75 75),Z2647,Z2647⟩,Z3531⟩⟩,⟨⟨⟨Z283,Z3860,Z283,Z283⟩,⟨(R u89 Z1286 89),Z5671,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2134,(R Z6961 u19 19),Z2134,Z2134⟩,⟨Z2891,Z7545,Z2891,Z2891⟩⟩,⟨⟨Z510,Z4848,Z510,Z510⟩,⟨Z1500,Z5847,Z1500,Z1500⟩,⟨Z2295,(R (R Z7103 u7 7) u19 19),Z2295,Z2295⟩,⟨Z3101,Z7768,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5144,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6204,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7253,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3337⟩,⟨⟨Z1101,Z5381,Z1101,Z1101⟩,⟨Z1929,Z6482,Z1929,Z1929⟩,⟨(R u49 Z2692 49),(R (R Z7381 u11 11) u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3701,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,Z5474,Z1163,Z1163⟩,⟨(R u35 Z1989 35),Z6650,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u118 Z2770 118),(R Z7421 u19 19),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3884,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1341 89),Z5743,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2176,Z7018,Z2176,Z2176⟩,⟨Z2982,(R Z7595 u19 19),Z2982,Z2982⟩⟩,⟨⟨Z654,Z5028,Z654,Z654⟩,⟨(R u32 Z1532 32),(R (R Z5891 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,(R Z7169 u7 7),Z2341,Z2341⟩,Z3155⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5192,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6280 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7305 u11 11) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3767,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1195,Z5561,Z1195,Z1195⟩,⟨(R u48 Z2044 48),(R Z6889 u7 7),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2786 118),Z7486,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4400,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1411 u75 75),Z5774,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u35 Z2206 35),(R (R (R Z7054 u7 7) u11 11) u75 75),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7644,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨(R u32 Z1576 32),Z6090,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z7194,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3211⟩,⟨⟨(R u68 Z1023 68),Z5261,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u35 (R u3 Z1774 3) 35),Z6364,(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u113 Z2550 113),(R (R (R Z7326 u11 11) u19 19) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨Z262,Z3831,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5625,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R (R Z6928 u11 11) u75 75),Z2084,Z2084⟩,⟨(R Z2836 u115 115),Z7523,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z496,Z4732,Z496,Z496⟩,⟨(R u96 Z1456 96),Z5823,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z7081 u7 7),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3052,Z7674,Z3052,Z3052⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5120,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1627 32),(R Z6158 u7 7),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R Z7221 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5311,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1892 u33 33),(R Z6428 u19 19),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7359 u11 11) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3566⟩⟩,⟨⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u89 Z1299 89),Z5697,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2145,(R Z6967 u19 19),Z2145,Z2145⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7550,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4882,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u89 Z1504 89),Z5855,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2311,(R Z7108 u7 7),Z2311,Z2311⟩,⟨Z3107,Z7813,Z3107,Z3107⟩⟩,⟨⟨Z894,Z5158,Z894,Z894⟩,⟨(R u96 Z1649 96),Z6224,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z7271,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3375⟩,⟨⟨Z1124,Z5396,Z1124,Z1124⟩,⟨(R Z1950 u54 54),Z6540,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2699 49),(R (R Z7387 u11 11) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,Z5507,Z1180,Z1180⟩,⟨Z2017,Z6668,Z2017,Z2017⟩,⟨(R u118 Z2774 118),Z7432,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,⟨Z1349,Z5748,Z1349,Z1349⟩,⟨Z2180,Z7026,Z2180,Z2180⟩,⟨Z2988,(R Z7608 u19 19),Z2988,Z2988⟩⟩,⟨⟨Z664,Z5053,Z664,Z664⟩,⟨(R u96 Z1546 96),Z5951,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,(R (R Z7174 u11 11) u75 75),Z2345,Z2345⟩,Z3164⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨Z1750,(R (R Z6290 u11 11) u75 75),Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R (R Z7310 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,Z5565,Z1199,Z1199⟩,⟨(R u48 Z2050 48),Z6909,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2796,(R Z7493 u19 19),Z2796,Z2796⟩⟩,⟨⟨Z471,Z4580,Z471,Z471⟩,⟨(R u32 Z1425 32),Z5778,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R (R Z7060 u7 7) u11 11) u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3026,Z7650,Z3026,Z3026⟩⟩,⟨⟨Z702,Z5070,Z702,Z702⟩,⟨(R u32 Z1581 32),(R (R (R Z6106 u7 7) u11 11) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z7203,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3235⟩,⟨⟨Z1028,Z5265,Z1028,Z1028⟩,⟨(R u35 Z1819 35),Z6388,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7331 u11 11) u19 19) u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3848,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5635,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6933 u19 19),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2847,Z7528,Z2847,Z2847⟩⟩,⟨⟨Z501,Z4761,Z501,Z501⟩,⟨Z1476,Z5828,Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R Z7087 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3074,Z7684,Z3074,Z3074⟩⟩,⟨⟨Z774,Z5127,Z774,Z774⟩,⟨(R u32 Z1633 32),(R (R Z6170 u11 11) u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R Z7226 u19 19),(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1082,Z5337,Z1082,Z1082⟩,⟨Z1899,(R Z6443 u19 19),Z1899,Z1899⟩,⟨Z2673,(R (R Z7371 u11 11) u75 75),Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨Z293,Z3870,Z293,Z293⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5707,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2156,Z6978,Z2156,Z2156⟩,⟨(R u113 Z2936 113),Z7562,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z614 u75 75),Z4904,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u89 Z1509 89),Z5860,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2315,(R Z7115 u7 7),Z2315,Z2315⟩,⟨Z3114,Z7821,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5171,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z7282,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3393⟩,⟨⟨(R u118 Z1128 118),Z5405,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1956 118),Z6560,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7397 u11 11) u75 75),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1137 118),Z5416,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1966 118),Z6616,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2724 113),Z7409,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1333,Z5731,Z1333,Z1333⟩,⟨Z2165,Z7000,Z2165,Z2165⟩,⟨Z2959,(R Z7572 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z634,Z4971,Z634,Z634⟩,⟨Z1519,Z5866,Z1519,Z1519⟩,⟨Z2332,(R Z7149 u7 7),Z2332,Z2332⟩,⟨(R Z3130 u57 57),Z7851,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z924,Z5183,Z924,Z924⟩,⟨(R u96 Z1658 96),(R (R Z6254 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R (R Z7295 u11 11) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3759,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1188,Z5537,Z1188,Z1188⟩,⟨Z2027,Z6704,Z2027,Z2027⟩,⟨(R u118 Z2779 118),Z7451,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u68 Z380 68),Z4168,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u89 Z1388 89),Z5762,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2185,(R Z7041 u7 7),Z2185,Z2185⟩,⟨Z2995,(R Z7615 u19 19),Z2995,Z2995⟩⟩,⟨⟨Z669,Z5059,Z669,Z669⟩,⟨(R u96 Z1557 96),Z6054,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z7181 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z1015 u4 4),Z5242,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1759,Z6336,Z1759,Z1759⟩,⟨(R u113 Z2508 113),(R (R Z7317 u11 11) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1212 32),Z5586,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,Z7502,Z2821,Z2821⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4668,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5788,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7066 u7 7) u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,Z7664,Z3037,Z3037⟩⟩,⟨⟨Z719,Z5091,Z719,Z719⟩,⟨(R u96 Z1602 96),(R Z6124 u7 7),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z7211,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3253⟩,⟨⟨Z1042,Z5293,Z1042,Z1042⟩,⟨Z1858,(R Z6410 u19 19),Z1858,Z1858⟩,⟨Z2628,(R (R Z7339 u11 11) u75 75),Z2628,Z2628⟩,Z3524⟩⟩,⟨⟨⟨Z277,Z3855,Z277,Z277⟩,⟨(R u89 Z1281 89),Z5652,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2130,(R Z6946 u19 19),Z2130,Z2130⟩,⟨(R u118 Z2870 118),Z7542,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z507,Z4818,Z507,Z507⟩,⟨(R u89 Z1497 89),Z5837,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2285 112),(R (R Z7099 u7 7) u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3087,Z7752,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6186,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z7235,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3331⟩,⟨⟨(R Z1093 u81 81),Z5374,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1922,Z6468,Z1922,Z1922⟩,⟨(R Z2678 u115 115),(R (R Z7377 u11 11) u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3684,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1142,Z5430,Z1142,Z1142⟩,⟨Z1977,Z6632,Z1977,Z1977⟩,⟨(R u118 Z2764 118),(R Z7416 u19 19),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z341,Z3879,Z341,Z341⟩,⟨(R u89 Z1338 89),Z5740,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2170,Z7014,Z2170,Z2170⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7591 u19 19),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z651,Z5001,Z651,Z651⟩,⟨(R u32 Z1523 32),Z5871,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,(R Z7159 u7 7),Z2338,Z2338⟩,Z3147⟩,⟨⟨(R Z933 u81 81),Z5189,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1712,(R (R Z6268 u11 11) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R (R Z7301 u11 11) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3763,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1192,Z5550,Z1192,Z1192⟩,⟨(R u48 Z2038 48),(R (R (R Z6885 u7 7) u11 11) u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2783 118),Z7477,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u89 Z1399 89),Z5768,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2189,(R Z7050 u7 7),Z2189,Z2189⟩,⟨Z2999,(R Z7622 u19 19),Z2999,Z2999⟩⟩,⟨⟨Z677,Z5063,Z677,Z677⟩,⟨(R u32 Z1573 32),Z6072,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R (R Z7186 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u118 Z3192 118)⟩,⟨⟨Z1019,Z5258,Z1019,Z1019⟩,⟨Z1763,(R Z6350 u19 19),Z1763,Z1763⟩,⟨(R u113 Z2518 113),(R (R (R Z7322 u11 11) u19 19) u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1219 32),Z5610,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R (R Z6924 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2833,Z7508,Z2833,Z2833⟩⟩,⟨⟨Z491,Z4716,Z491,Z491⟩,⟨(R u96 Z1450 96),Z5813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z7078 u7 7),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3047 u115 115),Z7670,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z740,Z5104,Z740,Z740⟩,⟨(R u96 Z1606 96),(R Z6144 u7 7),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R Z7217 u19 19),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3264⟩,⟨⟨(R Z1064 u17 17),Z5305,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1865 u99 99),(R Z6422 u19 19),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2648,(R (R Z7354 u11 11) u75 75),Z2648,Z2648⟩,Z3533⟩⟩,⟨⟨⟨Z286,Z3861,Z286,Z286⟩,⟨(R u89 Z1292 89),Z5679,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2135,(R Z6963 u19 19),Z2135,Z2135⟩,⟨(R u113 Z2921 113),Z7546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z511,Z4854,Z511,Z511⟩,⟨Z1501,Z5849,Z1501,Z1501⟩,⟨Z2303,(R (R Z7104 u7 7) u19 19),Z2303,Z2303⟩,⟨Z3103,Z7799,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5145,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6208,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z7256,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3339⟩,⟨⟨(R Z1119 u54 54),Z5389,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,⟨(R u49 Z2693 49),(R (R Z7382 u11 11) u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3703,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1175,Z5484,Z1175,Z1175⟩,⟨(R Z2001 u7 7),Z6652,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u118 Z2771 118),(R Z7422 u19 19),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3886,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1342 89),Z5744,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2177,Z7020,Z2177,Z2177⟩,⟨Z2984,(R Z7596 u19 19),Z2984,Z2984⟩⟩,⟨⟨Z657,Z5035,Z657,Z657⟩,⟨(R u32 Z1533 32),Z5930,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R Z7170 u7 7),Z2342,Z2342⟩,Z3156⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5197,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6282 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7306 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3769,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1196,Z5562,Z1196,Z1196⟩,⟨(R u48 Z2045 48),(R Z6897 u7 7),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,Z7488,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1419 32),Z5775,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,(R (R (R (R Z7055 u7 7) u11 11) u19 19) u75 75),Z2218,Z2218⟩,⟨(R (R Z3021 u51 51) u57 57),Z7645,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z5067,Z694,Z694⟩,⟨(R u32 Z1578 32),Z6092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z7198,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3222⟩,⟨⟨Z1024,Z5262,Z1024,Z1024⟩,⟨(R u35 (R u3 Z1783 3) 35),Z6370,(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u113 Z2551 113),(R (R (R Z7328 u11 11) u19 19) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩⟩,⟨⟨⟨Z263,Z3832,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5628,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6929 u11 11) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2838 u115 115),Z7524,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z497,Z4744,Z497,Z497⟩,⟨(R u96 Z1457 96),Z5824,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R (R Z7082 u7 7) u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3054,Z7676,Z3054,Z3054⟩⟩,⟨⟨Z764,Z5122,Z764,Z764⟩,⟨(R u32 Z1628 32),(R Z6160 u7 7),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z7223 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1070,Z5330,Z1070,Z1070⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6436 u19 19),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2669,(R (R Z7360 u11 11) u75 75),Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5701,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2146,(R Z6968 u19 19),Z2146,Z2146⟩,⟨(R u113 Z2930 113),Z7553,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z591 u4 4),Z4900,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u89 Z1505 89),Z5856,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2312,(R Z7110 u7 7),Z2312,Z2312⟩,⟨Z3108,Z7814,Z3108,Z3108⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5160,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1650 96),Z6230,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z7274,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3378⟩,⟨⟨(R u118 Z1125 118),Z5399,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1951,Z6544,Z1951,Z1951⟩,⟨(R u49 Z2700 49),(R (R Z7392 u11 11) u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨Z2018,Z6672,Z2018,Z2018⟩,⟨(R u118 Z2775 118),Z7433,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z375 u4 4) u7 7),Z4136,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1353,Z5749,Z1353,Z1353⟩,⟨Z2181,Z7033,Z2181,Z2181⟩,⟨Z2989,(R Z7609 u19 19),Z2989,Z2989⟩⟩,⟨⟨Z665,Z5055,Z665,Z665⟩,⟨(R u96 Z1547 96),(R (R Z6037 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,(R (R (R Z7175 u11 11) u19 19) u75 75),Z2346,Z2346⟩,Z3165⟩,⟨⟨Z1002,Z5224,Z1002,Z1002⟩,⟨Z1751,(R (R Z6292 u11 11) u75 75),Z1751,Z1751⟩,⟨(R u112 Z2485 112),(R (R Z7312 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1200,Z5581,Z1200,Z1200⟩,⟨(R u112 Z2058 112),Z6910,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2797,(R Z7494 u19 19),Z2797,Z2797⟩⟩,⟨⟨Z472,Z4584,Z472,Z472⟩,⟨(R u32 Z1426 32),Z5780,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u75 75),(R (R (R Z7061 u7 7) u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3029,Z7651,Z3029,Z3029⟩⟩,⟨⟨Z705,Z5071,Z705,Z705⟩,⟨(R u32 Z1582 32),(R (R (R Z6108 u7 7) u11 11) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z7205,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3248⟩,⟨⟨(R u68 Z1029 68),Z5266,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u35 Z1821 35),Z6392,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7333 u11 11) u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3514⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3849,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5636,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z6939,Z2110,Z2110⟩,⟨(R Z2864 u54 54),Z7529,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z502,Z4763,Z502,Z502⟩,⟨Z1480,Z5832,Z1480,Z1480⟩,⟨(R u112 Z2275 112),(R Z7088 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3075,Z7686,Z3075,Z3075⟩⟩,⟨⟨(R Z775 u75 75),Z5133,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1634 32),(R (R Z6171 u11 11) u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z7228,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1083,Z5362,Z1083,Z1083⟩,⟨Z1906,(R Z6444 u19 19),Z1906,Z1906⟩,⟨Z2674,(R (R Z7373 u11 11) u75 75),Z2674,Z2674⟩,Z3617⟩⟩,⟨⟨⟨Z294,Z3871,Z294,Z294⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5712,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2158,Z6993,Z2158,Z2158⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7563,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨(R u89 Z1510 89),Z5861,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2326,(R Z7116 u7 7),Z2326,Z2326⟩,⟨Z3115,Z7829,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5172,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R (R (R Z6242 u11 11) u19 19) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z7289,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3394⟩,⟨⟨Z1129,Z5407,Z1129,Z1129⟩,⟨Z1957,Z6564,Z1957,Z1957⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7398 u19 19),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1139 118),Z5417,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1969 118),Z6620,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2725 113),Z7410,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z299,Z3876,Z299,Z299⟩,⟨(R u89 Z1335 89),Z5732,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2166,Z7009,Z2166,Z2166⟩,⟨Z2962,(R Z7574 u19 19),Z2962,Z2962⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4984,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5867,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R Z7150 u7 7),Z2334,Z2334⟩,(R Z3131 u57 57)⟩,⟨⟨Z927,Z5184,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6262 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2474 112),(R (R Z7297 u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3760,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1189,Z5543,Z1189,Z1189⟩,⟨(R Z2028 u99 99),Z6708,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2780 118),Z7452,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z382,Z4172,Z382,Z382⟩,⟨(R u89 Z1390 89),Z5764,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2186,(R Z7045 u7 7),Z2186,Z2186⟩,⟨Z2996,(R Z7616 u19 19),Z2996,Z2996⟩⟩,⟨⟨Z670,Z5060,Z670,Z670⟩,⟨(R u96 Z1558 96),Z6062,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7182 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z1016,Z5247,Z1016,Z1016⟩,⟨Z1760,Z6340,Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R (R Z7318 u11 11) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z5597,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R (R (R Z6919 u11 11) u19 19) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,Z7504,Z2822,Z2822⟩⟩,⟨⟨Z486,Z4676,Z486,Z486⟩,⟨(R u96 Z1444 96),Z5795,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7067 u7 7) u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3041,Z7665,Z3041,Z3041⟩⟩,⟨⟨Z720,Z5095,Z720,Z720⟩,⟨(R u96 Z1603 96),(R Z6130 u7 7),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7212,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3260⟩,⟨⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R u68 Z1859 68),(R Z6412 u19 19),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,(R (R Z7340 u11 11) u75 75),Z2645,Z2645⟩,Z3525⟩⟩,⟨⟨⟨Z281,Z3856,Z281,Z281⟩,⟨(R u89 Z1283 89),Z5658,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2131,Z6955,Z2131,Z2131⟩,⟨Z2876,Z7543,Z2876,Z2876⟩⟩,⟨⟨Z508,Z4825,Z508,Z508⟩,⟨(R u89 Z1498 89),Z5841,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2286 112),(R (R Z7100 u7 7) u19 19),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3092,Z7753,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z6188,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z7236,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3333⟩,⟨⟨(R Z1094 u81 81),Z5375,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1923,Z6472,Z1923,Z1923⟩,⟨(R Z2679 u115 115),(R (R Z7379 u11 11) u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3697,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1148,Z5453,Z1148,Z1148⟩,⟨(R u35 Z1978 35),Z6640,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u118 Z2768 118),(R Z7417 u19 19),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨(R u89 Z1339 89),Z5741,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2171,Z7015,Z2171,Z2171⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7593 u19 19),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z652,Z5007,Z652,Z652⟩,⟨(R u32 Z1530 32),Z5872,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,(R Z7167 u7 7),Z2339,Z2339⟩,Z3152⟩,⟨⟨(R Z934 u81 81),Z5190,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,(R (R Z6272 u11 11) u75 75),Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R Z7303 u11 11) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3764,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1193,Z5558,Z1193,Z1193⟩,⟨(R u48 Z2039 48),(R Z6887 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2784 118),Z7484,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4236,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u89 Z1401 89),Z5770,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u35 Z2191 35),(R Z7051 u7 7),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3005,(R Z7627 u19 19),Z3005,Z3005⟩⟩,⟨⟨Z678,Z5064,Z678,Z678⟩,⟨(R u32 Z1574 32),Z6080,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R (R Z7187 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u68 Z1021 68),Z5259,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u35 Z1770 35),(R Z6352 u19 19),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R (R Z7324 u11 11) u19 19) u75 75),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3491⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5618,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R Z6925 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2834 u115 115),Z7510,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z492,Z4720,Z492,Z492⟩,⟨(R u96 Z1451 96),Z5815,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z7079 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3049 u115 115),Z7671,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z747 u11 11),Z5107,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1607 96),(R Z6148 u7 7),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z7219 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5306,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,(R Z6423 u19 19),Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7355 u11 11) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3534⟩⟩,⟨⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u89 Z1293 89),Z5686,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2136,(R Z6964 u19 19),Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z7548,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4869,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨Z2309,(R (R Z7105 u7 7) u19 19),Z2309,Z2309⟩,⟨Z3104,Z7802,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5146,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z6212,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z7268,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3341⟩,⟨⟨(R Z1121 u54 54),Z5393,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1945 u54 54),Z6488,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2694 49),(R (R Z7384 u11 11) u75 75),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,Z5487,Z1177,Z1177⟩,⟨Z2006,Z6660,Z2006,Z2006⟩,⟨(R u118 Z2772 118),Z7424,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z351 u67 67),Z4044,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1343 89),Z5745,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2178,Z7023,Z2178,Z2178⟩,⟨Z2985,(R Z7605 u19 19),Z2985,Z2985⟩⟩,⟨⟨Z659,Z5039,Z659,Z659⟩,⟨(R u32 Z1534 32),Z5942,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R Z7172 u7 7),Z2343,Z2343⟩,Z3157⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5203,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6284 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R (R Z7307 u11 11) u19 19) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3771,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1197,Z5563,Z1197,Z1197⟩,⟨(R u48 Z2047 48),(R (R Z6901 u11 11) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2790,(R Z7489 u19 19),Z2790,Z2790⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4536,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1420 32),Z5776,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,(R (R (R Z7056 u7 7) u11 11) u75 75),Z2227,Z2227⟩,⟨(R (R Z3023 u51 51) u57 57),Z7648,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z5068,Z695,Z695⟩,⟨(R u32 Z1579 32),Z6098,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7200,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3228⟩,⟨⟨(R u68 Z1025 68),Z5263,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z6372,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u113 Z2552 113),(R (R (R Z7329 u11 11) u19 19) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3509⟩⟩,⟨⟨⟨Z267,Z3842,Z267,Z267⟩,⟨(R u96 Z1236 96),Z5632,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6930 u11 11) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2839 u115 115),Z7525,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z498,Z4751,Z498,Z498⟩,⟨(R u96 Z1458 96),Z5826,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z7083 u7 7),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3055,Z7677,Z3055,Z3055⟩⟩,⟨⟨Z765,Z5124,Z765,Z765⟩,⟨(R u32 Z1629 32),(R Z6164 u7 7),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R Z7224 u19 19),(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1071,Z5332,Z1071,Z1071⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6440 u19 19),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2671,(R (R Z7361 u11 11) u75 75),Z2671,Z2671⟩,Z3613⟩⟩,⟨⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5704,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2150,(R Z6969 u19 19),Z2150,Z2150⟩,⟨(R u113 Z2933 113),Z7555,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u68 Z605 68),Z4902,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1507,Z5857,Z1507,Z1507⟩,⟨Z2313,(R Z7111 u7 7),Z2313,Z2313⟩,⟨Z3109,Z7816,Z3109,Z3109⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5164,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R (R Z6234 u11 11) u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z7276,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3380⟩,⟨⟨Z1126,Z5400,Z1126,Z1126⟩,⟨(R u118 Z1953 118),Z6548,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7393 u11 11) u75 75),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1185,Z5513,Z1185,Z1185⟩,⟨Z2019,Z6692,Z2019,Z2019⟩,⟨(R u118 Z2776 118),Z7445,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z377 u7 7),Z4148,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1359,Z5750,Z1359,Z1359⟩,⟨Z2182,(R (R (R Z7037 u7 7) u11 11) u75 75),Z2182,Z2182⟩,⟨Z2991,(R Z7611 u19 19),Z2991,Z2991⟩⟩,⟨⟨Z666,Z5056,Z666,Z666⟩,⟨(R u96 Z1548 96),(R (R Z6038 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,(R (R Z7176 u11 11) u75 75),Z2347,Z2347⟩,(R Z3179 u54 54)⟩,⟨⟨Z1004,Z5230,Z1004,Z1004⟩,⟨Z1753,Z6320,Z1753,Z1753⟩,⟨(R u112 Z2487 112),(R (R Z7313 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1206 32),Z5582,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z6915,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2801,(R Z7495 u19 19),Z2801,Z2801⟩⟩,⟨⟨Z475,Z4600,Z475,Z475⟩,⟨(R u32 Z1430 32),Z5785,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R (R Z7062 u7 7) u11 11) u75 75),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3031,Z7660,Z3031,Z3031⟩⟩,⟨⟨Z706,Z5072,Z706,Z706⟩,⟨(R u96 Z1599 96),(R Z6112 u7 7),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z7207,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3250⟩,⟨⟨(R u68 Z1031 68),Z5267,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1844 u4 4),Z6400,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2556 113),(R (R Z7335 u11 11) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3850,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5637,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,Z6940,Z2113,Z2113⟩,⟨Z2865,Z7530,Z2865,Z2865⟩⟩,⟨⟨Z504,Z4773,Z504,Z504⟩,⟨Z1481,Z5833,Z1481,Z1481⟩,⟨(R u112 Z2279 112),(R Z7091 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3077,Z7687,Z3077,Z3077⟩⟩,⟨⟨Z777,Z5137,Z777,Z777⟩,⟨(R u32 Z1636 32),(R (R Z6172 u11 11) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z7230,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3318⟩,⟨⟨(R Z1089 u81 81),Z5368,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1918,(R Z6448 u19 19),Z1918,Z1918⟩,⟨(R Z2675 u115 115),(R (R Z7374 u11 11) u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3618⟩⟩,⟨⟨⟨Z295,Z3872,Z295,Z295⟩,⟨Z1307,Z5720,Z1307,Z1307⟩,⟨Z2159,Z6994,Z2159,Z2159⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7564,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z621,Z4916,Z621,Z621⟩,⟨(R u89 Z1511 89),Z5862,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2328,(R Z7117 u7 7),Z2328,Z2328⟩,⟨Z3121,Z7830,Z3121,Z3121⟩⟩,⟨⟨Z920,Z5173,Z920,Z920⟩,⟨(R u96 Z1655 96),(R (R (R Z6244 u11 11) u19 19) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2468 48),Z7292,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3395⟩,⟨⟨(R u118 Z1130 118),Z5410,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1958 118),Z6568,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2718 113),Z7399,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29633 ok29633)
