import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 8781289767206029213708) (lf 57349)) (node (lf 8191210140627843072142) (lf 7527091316375616405520) (lf 945847186716147738) (lf 8191210140627843072142)) (node (lf 1515697) (lf 7896161313535881281566) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 9372081009808703979598) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3211591) (lf 1071986463082397708) (lf 80999653353768227677749252)) (node (lf 12684992653) (lf 8043555118842196099096) (lf 1071967772995338314) (lf 12684992653)) (node (lf 121509793849485) (lf 9298239969427482083368) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554371571884) (lf 90170759217172) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3422724115) (lf 3449251) (lf 1099009160492466190) (lf 3422724115)) (node (lf 101716973625493) (lf 6862900449926877265948) (lf 134154512121906) (lf 101716973625493)) (node (lf 50033618231379) (lf 9371783754641110941742) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 11141390374) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054144109948558278664) (lf 1144024269602144328) (lf 90170020020246) (lf 84628054144109948558278664)) (node (lf 16845889723) (lf 7896125283639350624284) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 9371846809433940754486) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527037) (lf 5534662808028219293704) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 172037) (lf 3522845) (lf 9224038646573628030988) (lf 172037)) (node (lf 30239724216359) (lf 5829873772398985314328) (lf 1071965570347876378) (lf 30239724216359)) (node (lf 1630279) (lf 7895981175048344272936) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 725156514947497992) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453732493) (lf 3490125) (lf 7453160223793056235534) (lf 918828892453732493)) (node (lf 11879702695) (lf 7379517368183718068248) (lf 16376496292) (lf 11879702695)) (node (lf 52232104501263) (lf 9297969755648862617644) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773452463) (lf 747686058896179222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 3506557) (lf 9932324884) (lf 46732801155093)) (node (lf 65424633258007) (lf 7600815248872875294748) (lf 9076707920249398837318) (lf 65424633258007)) (node (lf 6241820755) (lf 6863008549512073887796) (lf 6241820755) (lf 6241820755)) (node (lf 9372063017957968232630) (lf 945864784204152902) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673631771) (lf 8043465042451602014224) (lf 1107975678353915926) (lf 32437673631771)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 7896107285733515526202) (lf 1794139) (lf 1794139)) (node (lf 140204578824415) (lf 7305577260705321746440) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 891802895568650252) (lf 40134926016521)) (node (lf 1333096278779019272) (lf 6198817661073102192664) (lf 135255768875034) (lf 1333096278779019272)) (node (lf 1646665) (lf 6863008542915004121128) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 90169348988940) (lf 729121) (lf 729121))) (node (node (lf 113810124972175) (lf 3424599) (lf 11007016974) (lf 113810124972175)) (node (lf 1450033) (lf 8043681219631762702360) (lf 108862791794726) (lf 1450033)) (node (lf 122609439662223) (lf 7896107278036934131756) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107209818288) (lf 111061479538714) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 918841536568459288) (lf 747678905359712276) (lf 1237015)) (node (lf 9076653869361651826838) (lf 6715425576528734748700) (lf 130855440597066) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 8043681235024925491252) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 14094180434) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 8043492064049366286352) (lf 111060741341206) (lf 51129237069845)) (node (lf 8523341871) (lf 8043564129339985739806) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 8855419042361449857082) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 909817293809729544) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033271307) (lf 3473717) (lf 9395650572) (lf 5033271307)) (node (lf 12483674284) (lf 6420223625954293252120) (lf 111061680865330) (lf 12483674284)) (node (lf 1486237360156401674) (lf 7600977385056530694184) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1990851) (lf 88520215707662) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849072140) (lf 3260783) (lf 1125977980355887118) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 8855392002071987912728) (lf 1071986464827228198) (lf 11879686289)) (node (lf 5436448785) (lf 9371909854331165917228) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 115459728089170) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985504407) (lf 954870334661230632) (lf 115458653700116) (lf 100615985504407)) (node (lf 16711622839) (lf 7527109337371195686940) (lf 15973843054) (lf 16711622839)) (node (lf 118211661586583) (lf 8043744285419708792884) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663513274) (lf 137455329353850) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870935) (lf 7895981161854204739600) (lf 1108019658819026966) (lf 34636696870935)) (node (lf 499769) (lf 7600896314765679738910) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 9371927884122838220872) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1062958372837965832) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3522841) (lf 666609712409772044) (lf 155655)) (node (lf 270361) (lf 9371783738148436525072) (lf 134151558971418) (lf 270361)) (node (lf 1630403) (lf 8043744273325080887326) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 9371909876321398472788) (lf 6376087583) (lf 6376087583))) (node (node (lf 112709673787531) (lf 3408201) (lf 9076870017950147264524) (lf 112709673787531)) (node (lf 130304007577765) (lf 7527055291976643887128) (lf 14094205010) (lf 130304007577765)) (node (lf 1062970472298815690) (lf 7600842279266732589100) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574767) (lf 891794094777704468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570224147) (lf 3187075) (lf 9224480000436622770190) (lf 5570224147)) (node (lf 134702859460773) (lf 7822131141761518780444) (lf 15972810802) (lf 134702859460773)) (node (lf 1522266157846519826) (lf 8855337970971087274030) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775440087) (lf 134151559979046) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 84122774184073) (lf 5756068777307456864272) (lf 10066542614) (lf 84122774184073)) (node (lf 4094124077) (lf 7896134290838605381660) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 8043699250522946633782) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 7305550239107557474312) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 82472767504396) (lf 4764803079)) (node (lf 1324087979945549830) (lf 6641530511643681980440) (lf 13556596762) (lf 1324087979945549830)) (node (lf 1468216364308684806) (lf 7379481348182792060968) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587295) (lf 725162012505718792) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 3539279) (lf 9224047654872394416142) (lf 25840603766799)) (node (lf 131403519221927) (lf 7896026202248525037592) (lf 1108016361223667822) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 7822239236948668891180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788341934) (lf 10805755926) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 1107966880112656404) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 9297915703657241051164) (lf 15839313990) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 7822239241346715402292) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 129755660951622) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 6198808649475800924176) (lf 8781397859094644441110) (lf 32437673615371)) (node (lf 12684992669) (lf 7527028273677414498334) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 7822338323837052616762) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 8781316786604770230280) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001391241) (lf 3359023) (lf 129753379078156) (lf 92919001391241)) (node (lf 101716168335525) (lf 6862900447727854010392) (lf 137455329034266) (lf 101716168335525)) (node (lf 12101460473106039095304) (lf 7896026211044618059816) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 88520081686540) (lf 1827033) (lf 1827033))) (node (node (lf 783713206245908618) (lf 3490139) (lf 1107975677817045006) (lf 783713206245908618)) (node (lf 7583703087) (lf 7600977376260437671960) (lf 1098989370893484070) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 9371846803936382615596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 270362) (lf 16846332147) (lf 16846332147))) (node (node (lf 30238650327059) (lf 878288799225069596) (lf 9224119715764967358484) (lf 30238650327059)) (node (lf 3825655849) (lf 7822230220953321111580) (lf 134156257935434) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7896125296833490157620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827243499579) (lf 1108000967859552338) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 7527028265980833103888) (lf 15838920726) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 7896017198347805163550) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 7822338331533634011208) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 1071946880395362312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3506487) (lf 108861046964236) (lf 9597722763)) (node (lf 1417261) (lf 7527028270378879615000) (lf 16375906354) (lf 1417261)) (node (lf 120410416439435) (lf 9371864816135868874792) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 88520215904270) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 3375473) (lf 111060204470286) (lf 97316511015049)) (node (lf 16174686353) (lf 8855401009271242670104) (lf 909835981346619442) (lf 16174686353)) (node (lf 14027448525) (lf 9150666019036560490540) (lf 14027448525) (lf 14027448525)) (node (lf 1117027414004367540) (lf 15839035425) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118208171532435) (lf 900827139937992756) (lf 15838904340) (lf 118208171532435)) (node (lf 12416524441) (lf 8043618171436002656284) (lf 16376512622) (lf 12416524441)) (node (lf 135804116066455) (lf 9371927873127721943092) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 630578716367486984) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 9371720687753653223440) (lf 11006263322) (lf 52231030431771)) (node (lf 466977) (lf 8855274911780210950174) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 9298113888429124780108) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 15838806024) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3277083) (lf 7305577262904345001996) (lf 1597579)) (node (lf 1319065) (lf 8855337954478412857360) (lf 111055640870938) (lf 1319065)) (node (lf 630857) (lf 9298140884738121613342) (lf 630857) (lf 630857)) (node (lf 8523604047) (lf 9372081013107238862932) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293082253) (lf 3539273) (lf 666610813532012558) (lf 95118293082253)) (node (lf 130303739076749) (lf 6862999526919656341528) (lf 1108000968060878930) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 7379508371979579588652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648386740299874350) (lf 9932382228) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10134659219) (lf 3277179) (lf 7305586274501646270484) (lf 10134659219)) (node (lf 1098981675520925860) (lf 9150296715071022415900) (lf 135255768875058) (lf 1098981675520925860)) (node (lf 133605092909203) (lf 9371864819434403758126) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310421687) (lf 115459526115378) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280507017) (lf 6420151563962208682000) (lf 747687708163620886) (lf 119307280507017)) (node (lf 4094074909) (lf 8855392004271011168284) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 7896161326730020814902) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 1062927586511929352) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 9224047653772882788364) (lf 2617434119)) (node (lf 127005875314855) (lf 7526974227183351070744) (lf 1108000964973576218) (lf 127005875314855)) (node (lf 127007486189767) (lf 6715425583125804515368) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056863) (lf 891801246032773128) (lf 1056863) (lf 1056863))) (node (node (lf 43432789794827) (lf 3293523) (lf 129751901749262) (lf 43432789794827)) (node (lf 12819226767) (lf 7527109335172172431384) (lf 1126035157779693686) (lf 12819226767)) (node (lf 131405666967751) (lf 7527109346167288709164) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 1107974029086474262) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3539327) (lf 909817294615035924) (lf 99516339626131)) (node (lf 105015642742935) (lf 7527046286976412385308) (lf 137452242026566) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 7527109350565335220276) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1693423836756377656) (lf 945866983227408458) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85231410240267290920763402) (lf 7526974222785304559632) (lf 10066739222) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 6641602572536254922782) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 9371864826031473524794) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 7305586267904576503816) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92369178460297) (lf 3195187) (lf 1125990076192342028) (lf 92369178460297)) (node (lf 101716168319113) (lf 7822131139562495524888) (lf 909818395200405542) (lf 101716168319113)) (node (lf 114362699792520) (lf 7527172394363048755240) (lf 114362699792520) (lf 114362699792520)) (node (lf 1810641) (lf 1157540562351046668) (lf 1810641) (lf 1810641))) (node (node (lf 927837191354310794) (lf 3408225) (lf 1062940781054312462) (lf 927837191354310794)) (node (lf 7583703081) (lf 9371864807339775852568) (lf 1062964971921096742) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 9371864818334892130348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 137449758998554) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832446984199) (lf 954870333855924252) (lf 1071938082557018132) (lf 47832446984199)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 130855977467986) (lf 3825639449)) (node (lf 119311441748167) (lf 7822347327737772490804) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 1999009) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121506572181645) (lf 9297915697060171284496) (lf 137449020801046) (lf 121506572181645)) (node (lf 17114325175) (lf 7527091324072197799966) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967399051466) (lf 7896161336625625464904) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 747672308289945608) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 1098989369148653580) (lf 13624270987)) (node (lf 164930771066892) (lf 9371702677753190219800) (lf 945864784405479494) (lf 164930771066892)) (node (lf 981897982089117834) (lf 9371873823335123632168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108016365720617126) (lf 9529729038) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 15838855182) (lf 6493974569610265067656)) (node (lf 1378133375436873746) (lf 9371927857734559154200) (lf 1126008766681628722) (lf 1378133375436873746)) (node (lf 14027432137) (lf 7896017207143898185774) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 137449960325153) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963857191877664914) (lf 963877534855512118) (lf 137448886583316) (lf 963857191877664914)) (node (lf 1531963) (lf 9371783744745506291740) (lf 137455463252086) (lf 1531963)) (node (lf 9076770979996205891734) (lf 7822257256844736544822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711438235534327868) (lf 7305541231908302716936) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 105014031999119) (lf 7822203192758487072784) (lf 1343514) (lf 105014031999119)) (node (lf 96718788214909369626001440) (lf 7600959365160463040542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9371909871923351961676) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 137448081276936) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1409359877) (lf 3391773) (lf 1062930885315297292) (lf 1409359877)) (node (lf 11544101029) (lf 9298113855443775946768) (lf 16374972442) (lf 11544101029)) (node (lf 696397) (lf 6715389554328785485864) (lf 696397) (lf 696397)) (node (lf 14967070927) (lf 9372081016405773746266) (lf 14967070927) (lf 14967070927))) (node (node (lf 774704907479523466) (lf 3293515) (lf 675618011176157198) (lf 774704907479523466)) (node (lf 61026049777679) (lf 7896017195049270280216) (lf 1999012) (lf 61026049777679)) (node (lf 44535523106831) (lf 7896017206044386557996) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735759) (lf 134151224328212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 3391869) (lf 9076473705580984451092) (lf 1220629)) (node (lf 65424767508519) (lf 6641584557038233780252) (lf 135256305745970) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9371900848231422787630) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 135250735710258) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161576584) (lf 7526956208386795044880) (lf 945846091768283158) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 9298122869240100470812) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 9298122883533751631926) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 9224011622776840503304) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13745036271623) (lf 3408169) (lf 129751767531532) (lf 13745036271623)) (node (lf 126456052383911) (lf 8043483061248158040088) (lf 16509747226) (lf 126456052383911)) (node (lf 963883583378350274) (lf 7822230227550390878248) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056861) (lf 134151224229896) (lf 1056861) (lf 1056861))) (node (node (lf 81605370723237347941498886) (lf 3424597) (lf 90169483345934) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 7527172385566955733016) (lf 129753512558630) (lf 131404458746023)) (node (lf 113813078204559) (lf 9371783753541599313964) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 91270269943834) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954848893111279762) (lf 918841536031588368) (lf 1071946881200668692) (lf 954848893111279762)) (node (lf 855785096552431766) (lf 9297933718055750565916) (lf 115462277578826) (lf 855785096552431766)) (node (lf 1761367) (lf 7527172400960118521908) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1071967769371164705) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897410068490) (lf 6862900443329807499280) (lf 1107967979624480790) (lf 85232590957989897410068490)) (node (lf 4228309039) (lf 7600833264370896437278) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 8043735281518988918842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 747672307484540936) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652559497) (lf 3326259) (lf 1062940780920094732) (lf 900812294652559497)) (node (lf 12550791341) (lf 9150296712871999160344) (lf 1071947981786038310) (lf 12550791341)) (node (lf 1663051) (lf 8043681228427855724584) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 134151224262668) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898509) (lf 3514795) (lf 945833992576712718) (lf 44531361898509)) (node (lf 11879702697) (lf 9298086838244058185752) (lf 130853024677926) (lf 11879702697)) (node (lf 7583965263) (lf 9298113870836938735660) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 11006263329) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546408279781031942) (lf 900827138461597726) (lf 108861583835156) (lf 84023517546408279781031942)) (node (lf 8120639513) (lf 7822239228152575868956) (lf 134156258000978) (lf 8120639513)) (node (lf 135804250415255) (lf 7896161325630509187124) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 135255769227382) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224588) (lf 6862963493724590800912) (lf 1126029659282030614) (lf 990895282853224588)) (node (lf 9371806279240076607646) (lf 8855256897381701435422) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 8855401035659521736776) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 9076545756577952743432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 130851279847436) (lf 24740957921293)) (node (lf 15906250925) (lf 7379472332187444281368) (lf 1107994370991112262) (lf 15906250925)) (node (lf 12249052440094493458444) (lf 9371900844932887904296) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127393965) (lf 134151224279054) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 3342711) (lf 137448483930126) (lf 7674638256168252833928)) (node (lf 11363464596172608782356) (lf 6346391615862070296604) (lf 1126010965704917042) (lf 11363464596172608782356)) (node (lf 14027399313) (lf 7822239238048180518958) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 891803996489564198) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1126029659147812884) (lf 1253401)) (node (lf 67623924949019) (lf 8855337961075482624028) (lf 137455329968250) (lf 67623924949019)) (node (lf 5973401685) (lf 7822320307239519846454) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180253) (lf 1062926487000285192) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 855771900802154638) (lf 7896017190651223769104) (lf 135250937036826) (lf 855771900802154638)) (node (lf 1564833) (lf 8855337962174994251806) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 7896161339924160348238) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 639588116256112652) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 1098956383799328780) (lf 90117)) (node (lf 1318945) (lf 7822239221555506102288) (lf 11140382746) (lf 1318945)) (node (lf 1515681) (lf 8043735266125826129950) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 8043744303011894837332) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 134156257427468) (lf 81000834017446539126980612)) (node (lf 15906349229) (lf 9371720692151699734552) (lf 134153975922762) (lf 15906349229)) (node (lf 130305886871693) (lf 6641611587432091074604) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399170220) (lf 141298251235348) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 5570207763) (lf 3473785) (lf 9076870019049658892302) (lf 5570207763)) (node (lf 134702591025317) (lf 7379409283991684235292) (lf 1108000964973576242) (lf 134702591025317)) (node (lf 12470404365078758055954) (lf 7527172397661583638574) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140204444672231) (lf 11141128230) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210772) (lf 954875284275494988) (lf 747680004065935382) (lf 84628054252200188107210772)) (node (lf 137451705696443) (lf 8043699236229295472668) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 7600977392753112088630) (lf 8120901717) (lf 8120901717)) (node (lf 139104127525053) (lf 738668413341253640) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 738672811656265740) (lf 1006706695)) (node (lf 10846928735012546469894) (lf 6198808653873847435288) (lf 134153706717210) (lf 10846928735012546469894)) (node (lf 47834058006599) (lf 9371720700947792756776) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 725157614459142152) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3359055) (lf 82472901722126) (lf 1171471)) (node (lf 11879702671) (lf 7527091320773662916632) (lf 135255769251958) (lf 11879702671)) (node (lf 61028197523471) (lf 9371756731943835041836) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407143362735) (lf 88520752775190) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 3539325) (lf 129752304402452) (lf 46732801187861)) (node (lf 65425170161703) (lf 7822176177757792567324) (lf 115462009143366) (lf 65425170161703)) (node (lf 5704933397) (lf 7379517383576880857140) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 13288128545) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859676187) (lf 9297843639466133225488) (lf 1125990076863430678) (lf 50029859676187)) (node (lf 12685058221) (lf 9371927859933582409756) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 8043681238323460374586) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578824383) (lf 7748299118475156291592) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3440941) (lf 909817294078165004) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 6346391613663047041048) (lf 134156391399450) (lf 10920724719606218145800)) (node (lf 5436416071) (lf 7379517376979811090472) (lf 5436416071) (lf 5436416071)) (node (lf 663585) (lf 90170759151628) (lf 663585) (lf 663585))) (node (node (lf 113811198713999) (lf 3473751) (lf 129753379094542) (lf 113811198713999)) (node (lf 3288719405) (lf 8855337958876459368472) (lf 7748542329347709157414) (lf 3288719405)) (node (lf 131405532684431) (lf 8043681230626878980140) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 111059332055066) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 30238650343447) (lf 927848735823216664) (lf 91269397528596) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 6862999529118679597084) (lf 16376217674) (lf 1107989974220062870)) (node (lf 65426781003799) (lf 9298059832039456702516) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 129756466258002) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 6346436645261274316816) (lf 9076707893861119770646) (lf 33537051025421)) (node (lf 8523341855) (lf 6862999530218191224862) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 9150566947541339553850) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 945846090828759048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1812062219) (lf 3506485) (lf 129751767728140) (lf 1812062219)) (node (lf 11678351498) (lf 6641584554839210524696) (lf 115459727441970) (lf 11678351498)) (node (lf 1486237360290619402) (lf 7822338313941447966760) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16242229442) (lf 90169483206670) (lf 16242229442) (lf 16242229442))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 108861181181966) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 9298113859841822457880) (lf 134156257640486) (lf 16174686381)) (node (lf 7583965257) (lf 8855419034664868462636) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 1343521) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 878300894926897196) (lf 1062964970713137172) (lf 118208171548823)) (node (lf 12416622761) (lf 7600896313666168111132) (lf 1999084) (lf 12416622761)) (node (lf 135804116164759) (lf 9298122882434240004148) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663316666) (lf 5239505895649074839560) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915351) (lf 8043555114444149587984) (lf 1126034057328541718) (lf 52228882915351)) (node (lf 499761) (lf 7822257243650597011486) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 9298239987019668127816) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 1062960571861254152) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 738671712144621580) (lf 155659)) (node (lf 270353) (lf 7600959357463881646096) (lf 1107976775717404698) (lf 270353)) (node (lf 1663171) (lf 9298122870339612098590) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 9298140914424935563348) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3424585) (lf 5534689832924518449166) (lf 95118293049483)) (node (lf 130304007577741) (lf 7822203197156533583896) (lf 129756466282578) (lf 130304007577741)) (node (lf 990906280989769868) (lf 7822203208151649861676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856700463) (lf 909815645347594260) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3422773267) (lf 3195259) (lf 675621309711040532) (lf 3422773267)) (node (lf 134702859460757) (lf 7895918118056491204636) (lf 1998898) (lf 134702859460757)) (node (lf 120410953392339) (lf 9371846805035894243374) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775440055) (lf 1125991174495322145) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 101715094462613) (lf 5829855753602429288464) (lf 129752438620182) (lf 101715094462613)) (node (lf 4094124061) (lf 8855364982673246896156) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 9298077847537477845046) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 7453124191697502322696) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1062931984826941452) (lf 1543626759)) (node (lf 1324087980348203014) (lf 6715317487938654404632) (lf 14093533210) (lf 1324087980348203014)) (node (lf 1468220762355195910) (lf 7527055300772736909352) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778333) (lf 88519813054472) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3195219) (lf 90169483149326) (lf 43432789811215)) (node (lf 12819226791) (lf 8043600154838469885976) (lf 1126030759733182574) (lf 12819226791)) (node (lf 100949364644900102929432590) (lf 7896026213243641315372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317645164718) (lf 17248206870) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 86321931657363) (lf 3441023) (lf 1125981278890573844) (lf 86321931657363)) (node (lf 101717107859607) (lf 6641602571436743295004) (lf 130855172161606) (lf 101717107859607)) (node (lf 134705007206611) (lf 9297978767246163886132) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623448) (lf 134153707462726) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 50029859659787) (lf 6641530507245635469328) (lf 1098969578610147350) (lf 50029859659787)) (node (lf 16980091053) (lf 7895963155152276619294) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 7896125300132025040954) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 9076464691784659927048) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187435657) (lf 3457327) (lf 1071946880663797772) (lf 110511187435657)) (node (lf 92919941079177) (lf 7379409281792660979736) (lf 1126035154961088538) (lf 92919941079177)) (node (lf 114912455614601) (lf 9371765736944066543656) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 891789696731193356) (lf 1827025) (lf 1827025))) (node (node (lf 927828394321764490) (lf 3539291) (lf 1125990076326559758) (lf 927828394321764490)) (node (lf 3288703017) (lf 7822338305145354944536) (lf 9076707902657212792870) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 7822338316140471222316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662547) (lf 1318938) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 878304192388087836) (lf 945837291111596052) (lf 30238650327047)) (node (lf 3825655833) (lf 7896017197248293535772) (lf 1108015264262176842) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 8043699249423435006004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702428837122097210) (lf 1933473) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280076) (lf 7600815242275805528080) (lf 130851950936086) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 8043591150937750011934) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 9298077857433082495048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 134151425556488) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155211) (lf 3522871) (lf 1062958373106401292) (lf 1155211)) (node (lf 1351112876781576204) (lf 7600815246673852039192) (lf 135250937036850) (lf 1351112876781576204)) (node (lf 981897982156300482) (lf 7822347321140702724136) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16577781959) (lf 891790796242821134) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697059465) (lf 3441009) (lf 115458251046926) (lf 114908697059465)) (node (lf 32439284441139) (lf 9298122867041077215256) (lf 13288128562) (lf 32439284441139)) (node (lf 14027448521) (lf 7379508373079091216430) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513849524) (lf 15839035553) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145171) (lf 918841538447507508) (lf 130851816718356) (lf 118209782145171)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 135255903092846) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534573660) (lf 738667313829609480) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 86441664369572614550798358) (lf 6641611572038928285712) (lf 108862657576986) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 9150422816960100646942) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 9371900864724097204300) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 130851011411976) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597587) (lf 3293467) (lf 7453151215494289850380) (lf 1597587)) (node (lf 1319057) (lf 9371846788543219826704) (lf 115454224252954) (lf 1319057)) (node (lf 696393) (lf 9371927861033094037534) (lf 696393) (lf 696393)) (node (lf 6375989279) (lf 9298140915524447191126) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479126669) (lf 3195211) (lf 81373390077966) (lf 112710479126669)) (node (lf 130304812884109) (lf 7379508360984463310872) (lf 1126015366570393682) (lf 130304812884109)) (node (lf 1062970472298815628) (lf 7527082324569524437036) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203907735783) (lf 10805739540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 3309947) (lf 7748308132271480815636) (lf 14161191059)) (node (lf 1098981675520925844) (lf 9297870667660967264284) (lf 134156391399474) (lf 1098981675520925844)) (node (lf 133605361344659) (lf 7896161322331974303790) (lf 133605361344659) (lf 133605361344659)) (node (lf 135805995245751) (lf 1318962) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094446217) (lf 6641512492847125954576) (lf 90170020216854) (lf 101715094446217)) (node (lf 8389107765) (lf 9298113862040845713436) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9298113876334496874550) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 8781289765007005958152) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 90169348931596) (lf 4764917767)) (node (lf 127005875364007) (lf 7600761203478323494936) (lf 1933338) (lf 127005875364007)) (node (lf 127008023060679) (lf 7379508369780556333096) (lf 127008023060679) (lf 127008023060679)) (node (lf 778273) (lf 909815644542287880) (lf 778273) (lf 778273))) (node (node (lf 43433863536651) (lf 3342675) (lf 134149948260366) (lf 43433863536651)) (node (lf 16040583343) (lf 7822257240352062128152) (lf 909818389160411174) (lf 16040583343)) (node (lf 131405666967695) (lf 8043618180232095678508) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395039200723024) (lf 1125988427595989014) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 99516339658901) (lf 878285499884830736) (lf 945846091634065428) (lf 99516339658901)) (node (lf 135802505322663) (lf 7822194192156302082076) (lf 134156257902662) (lf 135802505322663)) (node (lf 990910679573217428) (lf 7896044232040197341236) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775554777) (lf 13557309514) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85232590831888008332066826) (lf 7822122127965194256400) (lf 129752438816790) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 6862963501421172195358) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 7822347331036307374138) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 82472499068936) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109961364504713) (lf 3227955) (lf 747674507313201164) (lf 109961364504713)) (node (lf 828759099802173604) (lf 7895918115857467949080) (lf 945847192219435046) (lf 828759099802173604)) (node (lf 118760746303624) (lf 7600959370658021179432) (lf 118760746303624) (lf 118760746303624)) (node (lf 1810593) (lf 9395511308) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3440993) (lf 8781397854696597929998) (lf 1187857)) (node (lf 7583703057) (lf 7822347312344609701912) (lf 1098993768940060710) (lf 7583703057)) (node (lf 1712209) (lf 8043708252224643252268) (lf 1712209) (lf 1712209)) (node (lf 1126035163149394130) (lf 91270471270433) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 84022336846697872777953286) (lf 981891931620196380) (lf 134150351110164) (lf 84022336846697872777953286)) (node (lf 8120639541) (lf 6863008536317934354460) (lf 16376283218) (lf 8120639541)) (node (lf 119311441748119) (lf 7896134304032744914996) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 16510099574) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 846764701413179532) (lf 9371702673355143708688) (lf 1071986463753486358) (lf 846764701413179532)) (node (lf 12819226783) (lf 7600878300367170224158) (lf 12819226783) (lf 12819226783)) (node (lf 1126020867820241098) (lf 8855392028460266979400) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 91268592222216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 3408193) (lf 1062964970176266252) (lf 1663115)) (node (lf 1351112876781576204) (lf 6420241640352802766872) (lf 13288898630) (lf 1351112876781576204)) (node (lf 1679437) (lf 7896161319033439420456) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 10805690382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674566190327676371080) (lf 3211639) (lf 130851414065166) (lf 7674566190327676371080)) (node (lf 1482805) (lf 9298239960631389061144) (lf 945866977925742642) (lf 1482805)) (node (lf 16174948557) (lf 8043591159733843034158) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 137449960644730) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386017198226) (lf 981891933365026870) (lf 1071986463619268628) (lf 963870386017198226)) (node (lf 33539064487963) (lf 7600959364060951412764) (lf 134156392431726) (lf 33539064487963)) (node (lf 9076798002144061472918) (lf 7896044233139708969014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245805) (lf 7453115184498247565320) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122606218043535) (lf 7379508356586416799760) (lf 15839035418) (lf 122606218043535)) (node (lf 1564861) (lf 7822320294045380313118) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 9298140910026889052236) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 5460875833932270125068) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 73733) (lf 3440925) (lf 8781316788803793485836) (lf 73733)) (node (lf 12080971941) (lf 9298122862643030704144) (lf 135247849472026) (lf 12080971941)) (node (lf 630789) (lf 7379472340983537303592) (lf 630789) (lf 630789)) (node (lf 17114587355) (lf 88520216551438) (lf 17114587355) (lf 17114587355))) (node (node (lf 918820095555379338) (lf 3342667) (lf 738672811790483470) (lf 918820095555379338)) (node (lf 11142328850567662002214) (lf 8043591147639215128600) (lf 16510124150) (lf 11142328850567662002214)) (node (lf 61028197556295) (lf 8043591158634331406380) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 1125988427461771284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 3416479) (lf 9224047658170929299476) (lf 29139004497941)) (node (lf 34638307680279) (lf 6862945485923151052828) (lf 1126035154961088562) (lf 34638307680279)) (node (lf 8929206032956583854226) (lf 9298122879135705120814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 135805189939383) (lf 137449758998578) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7969822190145161560200) (lf 7600743184681767469072) (lf 11007082518) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 9371909845535072895004) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 9298140897932261146678) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889967) (lf 5534689829625983565832) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13745036271621) (lf 3424553) (lf 134149814042636) (lf 13745036271621)) (node (lf 126456052433063) (lf 8855139800492854706200) (lf 16778215450) (lf 126456052433063)) (node (lf 1035941177416278210) (lf 7896017203845363302440) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 761889) (lf 725157614727577612) (lf 761889) (lf 761889))) (node (node (lf 81605370723245044522893318) (lf 3490133) (lf 891802895702867982) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 7600959361861928157208) (lf 1071947978161668134) (lf 131403384938639)) (node (lf 122609439694991) (lf 7527172396562072010796) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107185) (lf 10804936730) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087250813074) (lf 954870333050617872) (lf 134151425654804) (lf 954862087250813074)) (node (lf 1107989974287311014) (lf 6862972507520915324956) (lf 1062964974337015882) (lf 1107989974287311014)) (node (lf 65426915254355) (lf 7600959377255090946100) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812229816) (lf 134153975898186) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 7379409277394614468624) (lf 1125982378402398230) (lf 1286173)) (node (lf 4228309023) (lf 8043555122140730982430) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 9298113878533520130106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 9127018504) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1138699) (lf 3375413) (lf 8781397853597086302220) (lf 1138699)) (node (lf 11745468555) (lf 9297870665461944008728) (lf 134151560003622) (lf 11745468555)) (node (lf 50033081294923) (lf 8855337967672552390696) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 1125976880844120076) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175837705) (lf 3539297) (lf 9529868302) (lf 26939175837705)) (node (lf 11879702673) (lf 9371873814539030609944) (lf 16375922726) (lf 11879702673)) (node (lf 5436465169) (lf 9371900847131911159852) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 11007172658) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301523) (lf 981891931754414110) (lf 7748542319452104507412) (lf 87421443301523)) (node (lf 12416639157) (lf 7896026204447548293148) (lf 1126029663308562514) (lf 12416639157)) (node (lf 122609976631495) (lf 8043735278220454035508) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 137454792163361) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615890572) (lf 7379472327789397770256) (lf 1099009161029337110) (lf 8117414157133615890572)) (node (lf 516153) (lf 9297978755151535980574) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 9298122893429356281928) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 9224119709167897591816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 16375709708) (lf 42333143965709)) (node (lf 12684992677) (lf 7527046284777389129752) (lf 945866983428735050) (lf 12684992677)) (node (lf 130306155323595) (lf 8043744278822639026216) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554573168844) (lf 1125988427059118094) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1204243) (lf 3375481) (lf 1071986463216615438) (lf 1204243)) (node (lf 1387141674337476658) (lf 6420178592157042720796) (lf 14093533234) (lf 1387141674337476658)) (node (lf 16174948497) (lf 7822257252446690033710) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 909818394999078950) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 13745439023113) (lf 954873085252239432) (lf 9224443974938138624020) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 1126035162611531894) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 7896107283534492270646) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 8781280757807751200776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999887088878010510) (lf 8043591143241168617488) (lf 137449960325146) (lf 999887088878010510)) (node (lf 1548473) (lf 7896125284738862252062) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 8855392031758801862734) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 7453124193896525578252) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 9224011624975863758860) (lf 155653)) (node (lf 270367) (lf 8043618164838932889616) (lf 129753512460314) (lf 270367)) (node (lf 1450145) (lf 9298113863140357341214) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 8855401042256591503444) (lf 6376087631) (lf 6376087631))) (node (node (lf 86321394720907) (lf 3293511) (lf 1108015260101427212) (lf 86321394720907)) (node (lf 15906218125) (lf 6641611576436974796824) (lf 1107996570014367818) (lf 15906218125)) (node (lf 130306155323533) (lf 7379481350381815316524) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 747686058761961492) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3506553) (lf 9224443971639603740686) (lf 1812127763)) (node (lf 134702591025301) (lf 7526983236581629083676) (lf 1126015363751493682) (lf 134702591025301)) (node (lf 1522263958689046546) (lf 7600959373956556062766) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204444672215) (lf 129753513467942) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 981896882039767116) (lf 82466727739414) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9298077833243826683932) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 7822338321638029361206) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 6124958618387998687240) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 675616913275142156) (lf 1543577607)) (node (lf 1324087980348211239) (lf 6346382606463792283672) (lf 1107994367903711258) (lf 1324087980348211239)) (node (lf 47833655336967) (lf 6641611585233067819048) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587343) (lf 725160912994074632) (lf 17114587343) (lf 17114587343))) (node (node (lf 17043571204103) (lf 3457359) (lf 1062931984961159182) (lf 17043571204103)) (node (lf 16040468655) (lf 7600878297068635340824) (lf 137454792507514) (lf 16040468655)) (node (lf 100949364644900102929465414) (lf 7379517379178834346028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773255855) (lf 891801246972297238) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 1071938082556821524) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 7895963154052764991516) (lf 1098993771087544390) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 7527091336166825705524) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372063017957162926262) (lf 13288874054) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 9371630615761105649680) (lf 91269531746326) (lf 50031738724379)) (node (lf 12685058205) (lf 9298239962830412316700) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 9298059835337991585850) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578693311) (lf 81372987424776) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 79790579942186610048679940) (lf 3457325) (lf 945846091097194508) (lf 79790579942186610048679940)) (node (lf 1333096279248805896) (lf 6420178589958019465240) (lf 1108016358136594458) (lf 1333096279248805896)) (node (lf 4899528713) (lf 7527091329569755938856) (lf 4899528713) (lf 4899528713)) (node (lf 106390194915959185433296928) (lf 141298251169804) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124955787) (lf 3359067) (lf 1071946880798015502) (lf 113810124955787)) (node (lf 3288719401) (lf 9298059816646293913624) (lf 111061815083046) (lf 3288719401)) (node (lf 131406606491791) (lf 8855337969871575646252) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011597390000) (lf 115459526115354) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47830836387863) (lf 954870333587488792) (lf 1062940781456965652) (lf 47830836387863)) (node (lf 1515577) (lf 7379508363183486566428) (lf 135253487173706) (lf 1515577)) (node (lf 65427317907527) (lf 9371846808334429126708) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 134154512121889) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 6641584550441164013584) (lf 1062964970847354902) (lf 51129237069837)) (node (lf 12819325111) (lf 7527082316872943042590) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9298140900131284402234) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 11006967816) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033287691) (lf 3359031) (lf 134149814239244) (lf 5033287691)) (node (lf 12483657866) (lf 6715371531134182948888) (lf 1343538) (lf 12483657866)) (node (lf 120410416455883) (lf 7896125290236420390952) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 90170759168014) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429036952849055752) (lf 3309935) (lf 1062958373240619022) (lf 82209907429036952849055752)) (node (lf 11879653521) (lf 9371900836136794882072) (lf 1108015261846257702) (lf 11879653521)) (node (lf 5436416017) (lf 9298140892434703007788) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 1343649) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118209782161559) (lf 900827139401121836) (lf 9076743921558627172372) (lf 118209782161559)) (node (lf 12416622745) (lf 7822257242551085383708) (lf 16510713974) (lf 12416622745)) (node (lf 135804653068487) (lf 9371909858729212428340) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135045111048782010) (lf 5460866824533992112136) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870927) (lf 8855211853688846254096) (lf 9224480004834669281302) (lf 34636696870927)) (node (lf 499745) (lf 7896044219945569435678) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8781559980984648679432) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1161938600137375748) (lf 3195163) (lf 6124985642184786214924) (lf 1161938600137375748)) (node (lf 1319071) (lf 7822320286348798918672) (lf 1125991174495322138) (lf 1319071)) (node (lf 1728707) (lf 8855419026968287068190) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 9371927890719907987540) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3457353) (lf 666610811921399822) (lf 112710479093899)) (node (lf 103915460010125) (lf 7895990173451506008088) (lf 1071972171041849426) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 6715425585324827770924) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438094895) (lf 945844442366623764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5570256915) (lf 3219847) (lf 738672812193136660) (lf 5570256915)) (node (lf 134702322458773) (lf 8043492070646436053020) (lf 16778215474) (lf 134702322458773)) (node (lf 118211795902611) (lf 7822338317239982850094) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775308983) (lf 1125991177113255974) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507029) (lf 6198790635077291409424) (lf 134150485131286) (lf 119307280507029)) (node (lf 8389107771) (lf 7896161312436369653788) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 9371864823832450269238) (lf 14564384981) (lf 14564384981)) (node (lf 9445872510601273245884) (lf 7748272096877392019464) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 8781325796003048243212) (lf 2617368583)) (node (lf 100617059377319) (lf 6862891440528599253016) (lf 129756465610778) (lf 100617059377319)) (node (lf 1468220762757849094) (lf 7822203205952626606120) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778329) (lf 747686057956655112) (lf 778329) (lf 778329))) (node (node (lf 43433863553039) (lf 3227987) (lf 78068681228302) (lf 43433863553039)) (node (lf 11745419407) (lf 9297978751853001097240) (lf 135256306122870) (lf 11745419407)) (node (lf 114912858300615) (lf 8043600165833586163756) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788145326) (lf 129753177833494) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516071190675) (lf 3473791) (lf 747687708029403156) (lf 99516071190675)) (node (lf 135802102669479) (lf 6862963500321660567580) (lf 16376184902) (lf 135802102669479)) (node (lf 121510330785941) (lf 9371765743541136310324) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259286072) (lf 134153707200582) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738740763) (lf 6862891436130552741904) (lf 9224119716864478986262) (lf 50031738740763)) (node (lf 16980091037) (lf 8043537107742221467678) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 8043699252721969889338) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881518900173848766) (lf 738672811387830280) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261177481) (lf 3506479) (lf 134151425589260) (lf 110512261177481)) (node (lf 101716168335497) (lf 7526983234382605828120) (lf 91270471368742) (lf 101716168335497)) (node (lf 119310502125705) (lf 7379535391378320605224) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 909815644810723340) (lf 1826977) (lf 1826977))) (node (node (lf 927837190414786698) (lf 3318163) (lf 747675606824828942) (lf 927837190414786698)) (node (lf 3288702993) (lf 8043699234030272217112) (lf 9224281855247157641254) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 7896125292435443646508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846348531) (lf 15839010842) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836371463) (lf 900827138327379996) (lf 9932521492) (lf 47830836371463)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 1126034060818202698) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 9298077846437966217268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936633724986) (lf 2105580) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736230924) (lf 7822176171160722800656) (lf 16375791638) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 6863008537417445982238) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867210) (lf 7822347338732888768584) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 1107975677414391816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 111060070252556) (lf 13624254603)) (node (lf 164930771091501) (lf 7822176175558769311768) (lf 137449960325170) (lf 164930771091501)) (node (lf 927853687049044106) (lf 8855364989270316662824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781927) (lf 909815644944941070) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 3457393) (lf 1098993767329447950) (lf 97316510998665)) (node (lf 1378131176279400466) (lf 9371909843336049639448) (lf 129755660206130) (lf 1378131176279400466)) (node (lf 16174948559) (lf 7527082325669036064814) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 16375906465) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 954870335466537012) (lf 16375775252) (lf 118209782210711)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16510779510) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 7379535399074901999670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711438235534573628) (lf 6124949611188743929864) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 111061680865306) (lf 86441664369572614550798350)) (node (lf 401441) (lf 9297996769550045495326) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 8043744298613848326220) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 16375676936) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13020315786) (lf 3326235) (lf 7748299120674179547148) (lf 13020315786)) (node (lf 99517413531813) (lf 7822338300747308433424) (lf 409626) (lf 99517413531813)) (node (lf 5704851461) (lf 6420241649148895789096) (lf 5704851461) (lf 5704851461)) (node (lf 8523603999) (lf 9298239994716249522262) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552868493) (lf 3244363) (lf 1062930885449515022) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 7527082313574408159256) (lf 1933476) (lf 8707709976289488437388)) (node (lf 1695823) (lf 7600869300864496861228) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 129753177817108) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 3342715) (lf 82473304375316) (lf 14161207443)) (node (lf 1499191) (lf 9371657643955939688476) (lf 1108016358136594482) (lf 1499191)) (node (lf 8929206034056162730178) (lf 8043735274921919152174) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310323415) (lf 15839010866) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6789122479188201341064) (lf 6862873421732043227152) (lf 891802896239738902) (lf 6789122479188201341064)) (node (lf 4094009373) (lf 9371900838335818137628) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 9371900852629469298742) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 1098956383530893320) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 747674506507796492) (lf 4765048839)) (node (lf 100067236446375) (lf 7822122132363240767512) (lf 15972810778) (lf 100067236446375)) (node (lf 127008023109831) (lf 7527082322370501181480) (lf 127008023109831) (lf 127008023109831)) (node (lf 761945) (lf 945844441561317384) (lf 761945) (lf 761945))) (node (node (lf 43433863667727) (lf 3375445) (lf 1125977980355690510) (lf 43433863667727)) (node (lf 16040452239) (lf 7896044216647034552344) (lf 945847186716246054) (lf 16040452239)) (node (lf 122609439695047) (lf 8855274919476792344620) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132323012656) (lf 11006124058) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 117110136316053) (lf 878288798419763216) (lf 11007066132) (lf 117110136316053)) (node (lf 135802505322647) (lf 7895981168451274506268) (lf 1126034060549767238) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 8043618184630142189620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775325369) (lf 129755928674337) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897477251090) (lf 8043483056850111528976) (lf 1071939182068645910) (lf 85232590957989897477251090)) (node (lf 4228341791) (lf 7379472335485979164702) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 8043708259921224646714) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 9076473698983914684424) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438246537) (lf 3277107) (lf 7305658327697637818380) (lf 109962438246537)) (node (lf 828759099802173576) (lf 8043492068447412797464) (lf 11141414950) (lf 828759099802173576)) (node (lf 972891882211819656) (lf 7822320299542938452008) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 10805673996) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3473761) (lf 1098969578073276430) (lf 9346855575561)) (node (lf 91882494582086001678942224) (lf 7896134288639582126104) (lf 9224317884044176670758) (lf 91882494582086001678942224)) (node (lf 5436465229) (lf 7896161321232462676012) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 91270472278054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84023517438318590189256710) (lf 878300893987373086) (lf 1107966880112853012) (lf 84023517438318590189256710)) (node (lf 3825541145) (lf 7379517370382741323804) (lf 135254024044626) (lf 3825541145)) (node (lf 135804250415303) (lf 9298086853637220974644) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229403) (lf 16778535034) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 990879889489035404) (lf 6420241635954756255760) (lf 134156257509398) (lf 990879889489035404)) (node (lf 17114325167) (lf 7822239229252087496734) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 9298113886230101524552) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 1062940780651659272) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3440961) (lf 1098993767195230220) (lf 1155085)) (node (lf 11879686309) (lf 6641602569237720039448) (lf 129755660976198) (lf 11879686309)) (node (lf 5167996941) (lf 8043735271623384268840) (lf 5167996941) (lf 5167996941)) (node (lf 139104396091565) (lf 129751901806606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 16375726094) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 9372080980121890029592) (lf 13556596786) (lf 31339638579221)) (node (lf 14027432081) (lf 7379517380278345973806) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 141304022728826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 981891933633462330) (lf 134156257493012) (lf 963870386419859607)) (node (lf 67624059232283) (lf 7822320292945868685340) (lf 1108016366055506030) (lf 67624059232283)) (node (lf 9076798001593970114710) (lf 8043618185729653817398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 7748263089678137262088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 122608365592727) (lf 7527082309176361648144) (lf 130852890460186) (lf 122608365592727)) (node (lf 1564857) (lf 7896107270340352737310) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 9371927886321861476428) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 639588114645499916) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409392645) (lf 3473693) (lf 1098959682334261260) (lf 1409392645)) (node (lf 12081004709) (lf 9298239956233342550032) (lf 137447141163034) (lf 12081004709)) (node (lf 696325) (lf 7527046293573482151976) (lf 696325) (lf 696325)) (node (lf 14967070879) (lf 88520619204628) (lf 14967070879) (lf 14967070879))) (node (node (lf 918828891648401546) (lf 3391821) (lf 675618012786769934) (lf 918828891648401546)) (node (lf 11142328850567662002190) (lf 9297969744653746339864) (lf 16778559610) (lf 11142328850567662002190)) (node (lf 43435743043599) (lf 8855247897879028072492) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 90170020077590) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46731190542357) (lf 3441021) (lf 90169885802516) (lf 46731190542357)) (node (lf 30239992635415) (lf 7379454319987958022172) (lf 111063962566726) (lf 30239992635415)) (node (lf 8929206034056095482002) (lf 9298140893534214635566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957968363734) (lf 909835981346619425) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17044376608787) (lf 7822104113566684741648) (lf 1071946881334886422) (lf 17044376608787)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 9372080996614564446262) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889951) (lf 738671711876186120) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 747687707492532236) (lf 22541666230281)) (node (lf 1384489) (lf 9297861658262689251352) (lf 130857722298394) (lf 1384489)) (node (lf 1035945575462789314) (lf 8043591156435308150824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 729169) (lf 725160913262510092) (lf 729169) (lf 729169))) (node (node (lf 87420906365067) (lf 3539285) (lf 909817294212382734) (lf 87420906365067)) (node (lf 131404458745999) (lf 7822320290746845429784) (lf 1107976775717503014) (lf 131404458745999)) (node (lf 131405532717199) (lf 7600959372857044434988) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837136) (lf 108856349040666) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 954862087519248530) (lf 878287699444989976) (lf 1107975678219698196) (lf 954862087519248530)) (node (lf 1107989974287310998) (lf 7822203199355556839452) (lf 9224317903835385970762) (lf 1107989974287310998)) (node (lf 65426915254295) (lf 7822320306140008218676) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315055288) (lf 1126010965704917025) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 7526983229984559317008) (lf 108861718052886) (lf 15944730714125)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 9371900854828492554298) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 747687707224096776) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 1098969577939058700) (lf 1006739467)) (node (lf 12550774923) (lf 9371657641756916432920) (lf 1107976778805067814) (lf 12550774923)) (node (lf 12175256455500821782538) (lf 9298059825442386935848) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1990887) (lf 1125988426924900364) (lf 1990887) (lf 1990887))) (node (node (lf 44531361882121) (lf 3211631) (lf 129751901945870) (lf 44531361882121)) (node (lf 16174686383) (lf 7896161310237346398232) (lf 135251071254566) (lf 16174686383)) (node (lf 5436448841) (lf 8043744281021662281772) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 111061681578058) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615582834835) (lf 900827139132686376) (lf 111060607123476) (lf 100615582834835)) (node (lf 12416639145) (lf 8043600157037493141532) (lf 9224444009022999085138) (lf 12416639145)) (node (lf 122609976631447) (lf 9298113875234985246772) (lf 122609976631447) (lf 122609976631447)) (node (lf 138005018534075) (lf 137454792482938) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 9076870023447705403414) (lf 1302559)) (node (lf 516145) (lf 9371765731446508404766) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 9371909869724328706120) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 9127215112) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 135249326424076) (lf 42334217707533)) (node (lf 11611185293) (lf 7822194189957278826520) (lf 13557334090) (lf 11611185293)) (node (lf 114912724082829) (lf 8855401018067335692328) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573168812) (lf 88520618360852) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1543675923) (lf 3408249) (lf 134156257443854) (lf 1543675923)) (node (lf 11363464596172608782356) (lf 6641539521041959993372) (lf 129756465610802) (lf 11363464596172608782356)) (node (lf 8855378520966094717072) (lf 8043618181331607306286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672243) (lf 945847192018108454) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 31337759301641) (lf 963880284506996808) (lf 1126034057194323988) (lf 31337759301641)) (node (lf 11585104751533025091610) (lf 9371846795140289593372) (lf 9224480053213180903534) (lf 11585104751533025091610)) (node (lf 8120901719) (lf 8043681236124437119030) (lf 8120901719) (lf 8120901719)) (node (lf 139105067049149) (lf 1098955284019249160) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581619609750) (lf 9371756716550672252944) (lf 91262820859930) (lf 999903581619609750)) (node (lf 1548465) (lf 8043699237328807100446) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 9298122896727891165262) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 78074720927756) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 5534689831825006821388) (lf 90119)) (node (lf 270365) (lf 9297996761853464100880) (lf 1071947978161569818) (lf 270365)) (node (lf 9445588753034933305504) (lf 9371900839435329765406) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9298122900026426048596) (lf 8523604059) (lf 8523604059))) (node (node (lf 95117487743115) (lf 3342663) (lf 1126029658610941964) (lf 95117487743115)) (node (lf 97318390243469) (lf 7379481339386699038744) (lf 1126010968523882570) (lf 97318390243469)) (node (lf 130306960629901) (lf 7527055302971760164908) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 88520618557460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422740499) (lf 3539321) (lf 1108019658282156046) (lf 3422740499)) (node (lf 103915996881045) (lf 7600770212876601507868) (lf 1933362) (lf 103915996881045)) (node (lf 1522266157712302098) (lf 7822320302841473335342) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204444672183) (lf 1071947981584711718) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 981901280086278228) (lf 945838390623027222) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 9371864809538799108124) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 7896125297933001785398) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131196) (lf 639585917232857096) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 7748308127873434304524) (lf 2617319431)) (node (lf 1324083581899038726) (lf 6420169582758764707864) (lf 1126008766681628698) (lf 1324083581899038726)) (node (lf 1468220762757857351) (lf 6715398561528040243240) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 666607520298729480) (lf 14966972575) (lf 14966972575))) (node (node (lf 43431850270727) (lf 3490127) (lf 8781325797102559870990) (lf 43431850270727)) (node (lf 97318524477583) (lf 7822239225953552613400) (lf 134156391841902) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 7527091331768779194412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341966) (lf 945844442500841494) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 134150350913556) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 8043537106642709839900) (lf 9076743949046417866822) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 7600878312461798129716) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372058511608756486326) (lf 129755660206113) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50029859659795) (lf 5829873768000938803216) (lf 1062940781591183382) (lf 50029859659795)) (node (lf 16980091061) (lf 6715371534432717832222) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 9371846811632964010042) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310388927) (lf 1062930885046861832) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 79791760605864921497911300) (lf 3506477) (lf 11007000588) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 6641539518842936737816) (lf 135256305745946) (lf 97318121824421)) (node (lf 5436416009) (lf 7822239234749645635624) (lf 5436416009) (lf 5436416009)) (node (lf 1827037) (lf 747686058225090572) (lf 1827037) (lf 1827037))) (node (node (lf 113811198828687) (lf 3391835) (lf 134151425605646) (lf 113811198828687)) (node (lf 3288719377) (lf 9371846792941266337816) (lf 1062960573874520102) (lf 3288719377)) (node (lf 8781650092566125297862) (lf 9150485875051465343020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 141301337702426) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 981891931351760920) (lf 1098969578475929620) (lf 47832447000599)) (node (lf 3825655861) (lf 7527082315773431414812) (lf 137452510462026) (lf 3825655861)) (node (lf 65426780905495) (lf 7822338320538517733428) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 134154512769106) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 7379454313390888255504) (lf 1098993767866318870) (lf 85835946946058649289785356)) (node (lf 12819325103) (lf 7822230222052832739358) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 9371927876426256826426) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 129753379045384) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033385995) (lf 3424567) (lf 1107962482066341900) (lf 5033385995)) (node (lf 12483674250) (lf 7379454317788934766616) (lf 130852890460210) (lf 12483674250)) (node (lf 120410282221707) (lf 8043699242826365239336) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911047) (lf 747686058359308302) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3342703) (lf 7748542316153569624078) (lf 79724190736521)) (node (lf 16174686377) (lf 8043744270026546003992) (lf 9224480013630762303526) (lf 16174686377)) (node (lf 7583965201) (lf 9371927868729675431980) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 2105508) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100615985488019) (lf 900827139535339566) (lf 9224317874148572020756) (lf 100615985488019)) (node (lf 16711622837) (lf 7896044218846057807900) (lf 16779149434) (lf 16711622837)) (node (lf 135804653068439) (lf 9298140896832749518900) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144052310303523002) (lf 5534653800828964536328) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52228882915343) (lf 9150359758868735950864) (lf 91270471270426) (lf 52228882915343)) (node (lf 466993) (lf 8043618172535514284062) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 7896161338824648720460) (lf 8389369933) (lf 8389369933)) (node (lf 3293455) (lf 115457848393736) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204363) (lf 3244315) (lf 666609714020384780) (lf 1204363)) (node (lf 1319069) (lf 7896107262643771342864) (lf 108856349179930) (lf 1319069)) (node (lf 5704884297) (lf 9150566932148176764958) (lf 5704884297) (lf 5704884297)) (node (lf 6376054815) (lf 9298239993616737894484) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3490121) (lf 738671712278839310) (lf 112711552835723)) (node (lf 130304812884133) (lf 8043564126041450856472) (lf 134154512793682) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 6862999537914772619308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648379043718479918) (lf 945837294265974804) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 5570453523) (lf 3244411) (lf 675621311321653268) (lf 5570453523)) (node (lf 846777897163456660) (lf 8855148809891132719132) (lf 130857722298418) (lf 846777897163456660)) (node (lf 120410819158163) (lf 8043699246124900122670) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 108862456250418) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094462601) (lf 6346364587667236257808) (lf 1107967979624284182) (lf 101715094462601)) (node (lf 4094074925) (lf 8043735265026314502172) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 9298086854736732602422) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 78074452492296) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 9076473701182937939980) (lf 4764852231)) (node (lf 127005338443943) (lf 7379400274593406222360) (lf 134154512121882) (lf 127005338443943)) (node (lf 118211393167559) (lf 9371729708147047514152) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 88519813251080) (lf 778321) (lf 778321))) (node (node (lf 25840603750411) (lf 3277139) (lf 9529671694) (lf 25840603750411)) (node (lf 16040452263) (lf 9371765728147973521432) (lf 137455329378426) (lf 16040452263)) (node (lf 114912858300559) (lf 7379535393577343860780) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712428351662) (lf 134151224344598) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108257235091) (lf 3506559) (lf 90169885999124) (lf 117108257235091)) (node (lf 135802102669463) (lf 7379472334386467536924) (lf 135253218738246) (lf 135802102669463)) (node (lf 134704470319253) (lf 7379535397975390371892) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259286072) (lf 1107994370789785670) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738707979) (lf 7379400270195359711248) (lf 891795194289471510) (lf 50031738707979)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 9298077849736501100602) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 6124994647185017716744) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 1107975677682827276) (lf 110512261243017)) (node (lf 97318121808009) (lf 7600770210677578252312) (lf 891803996690890790) (lf 97318121808009)) (node (lf 118761216090310) (lf 8043618178033072422952) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810649) (lf 945844441829752844) (lf 1810649) (lf 1810649))) (node (node (lf 927837191354318991) (lf 3375457) (lf 91268994875406) (lf 927837191354318991)) (node (lf 3288670225) (lf 9298077831044803428376) (lf 115459861659686) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 8043699245025388494892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 16375881754) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 129752304599060) (lf 47832447049751)) (node (lf 3825639465) (lf 9297969746852769595420) (lf 15839412306) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 9371864822732938641460) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140467) (lf 1998881) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 103914386137229) (lf 7895963147455695224848) (lf 135249997512726) (lf 103914386137229)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967399051474) (lf 8855365006862502707272) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 1125990075923906568) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171595) (lf 3350935) (lf 8781559983183671934988) (lf 1171595)) (node (lf 1351112876781576204) (lf 7895963151853741735960) (lf 909835987386449990) (lf 1351112876781576204)) (node (lf 981896882577490058) (lf 9298086847040151207976) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15503777959) (lf 945844441963970574) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 3482023) (lf 9224317870850037137422) (lf 114908697043081)) (node (lf 1378133375302656018) (lf 9298140881439586730008) (lf 1107994367903711282) (lf 1378133375302656018)) (node (lf 14027448465) (lf 7822230230848925761582) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 135250937389174) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809042) (lf 1144021519816441908) (lf 135249863294996) (lf 819742003801809042)) (node (lf 9150418326558640242840) (lf 9297996768450533867548) (lf 16779214970) (lf 9150418326558640242840)) (node (lf 9076798002144061571222) (lf 7527109351664846848054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 630578717978099720) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550765582) (lf 7527055287578597376016) (lf 115459727441946) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 9371783745845017919518) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 9298122895628379537484) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 135249057988616) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 872488965) (lf 3375389) (lf 81373255860236) (lf 872488965)) (node (lf 98967590600869) (lf 8855391997673941401616) (lf 15838101530) (lf 98967590600869)) (node (lf 598021) (lf 6641602578033813061672) (lf 598021) (lf 598021)) (node (lf 14967070935) (lf 9372081014206750490710) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552966797) (lf 3260747) (lf 9224038647673139658766) (lf 112711552966797)) (node (lf 1433647) (lf 7822230218754297856024) (lf 15973253230) (lf 1433647)) (node (lf 61028331806791) (lf 7822230229749414133804) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 134150350970900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 115458788458643) (lf 3375485) (lf 1062931985363812372) (lf 115458788458643)) (node (lf 31339772796951) (lf 6346436651858344083484) (lf 1126030756914511922) (lf 31339772796951)) (node (lf 8043744303020015894674) (lf 9298113871936450363438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310323383) (lf 16375881778) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7969822190145161576596) (lf 7379382255796850196496) (lf 909817294749253654) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 8855401011470265925660) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 8043744286519220420662) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 9076437670186895654920) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3326247) (lf 9395453964) (lf 1122313)) (node (lf 126455515512999) (lf 7895909108658213191704) (lf 1998874) (lf 126455515512999)) (node (lf 8486466157489772093634) (lf 7600869298665473605672) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761937) (lf 10805641224) (lf 761937) (lf 761937))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 747687707626749966) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 8043618169236979400728) (lf 11140481062) (lf 105015105872015)) (node (lf 131405532717255) (lf 9297996777246626889772) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200477232) (lf 11007172634) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 810733705035423890) (lf 900827137522073616) (lf 129753379143700) (lf 810733705035423890)) (node (lf 135801968320663) (lf 8043555121041219354652) (lf 9224480031222948347974) (lf 135801968320663)) (node (lf 1098999269854716052) (lf 9297996781644673400884) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1153058410315284696) (lf 129755929387082) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957988797898440714) (lf 6346391609265000529936) (lf 134150485327894) (lf 85232590957988797898440714)) (node (lf 8523341883) (lf 7527046288075924013086) (lf 8523341883) (lf 8523341883)) (node (lf 104575551798932480008470554) (lf 7896161328929044070458) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105599) (lf 90169080496136) (lf 2105599) (lf 2105599)))) (node (node (node (lf 109962438312073) (lf 3309875) (lf 91268860657676) (lf 109962438312073)) (node (lf 828759099802157192) (lf 8855148807692109463576) (lf 129753513492518) (lf 828759099802157192)) (node (lf 118761216090248) (lf 7896107275837910876200) (lf 118761216090248) (lf 118761216090248)) (node (lf 1777825) (lf 129751767588876) (lf 1777825) (lf 1777825))) (node (node (lf 26939175854093) (lf 3490145) (lf 9224119712466432475150) (lf 26939175854093)) (node (lf 11879702701) (lf 8855364980474223640600) (lf 15839051814) (lf 11879702701)) (node (lf 5436465225) (lf 8043735273822407524396) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 91270472015910) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84023517546404981246148614) (lf 878304192522305566) (lf 1125981278890770452) (lf 84023517546404981246148614)) (node (lf 8120639529) (lf 7527091322972686172188) (lf 137453047332946) (lf 8120639529)) (node (lf 119311441649815) (lf 9371873829932193398836) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229371) (lf 130857722298401) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 990895282853224596) (lf 6641602564839673528336) (lf 1108015260772515862) (lf 990895282853224596)) (node (lf 17114325151) (lf 8043600158137004769310) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 9371900862525073948744) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8781397851398063046664) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3473729) (lf 15838838796) (lf 15944059559947)) (node (lf 11879686285) (lf 6715389545532692463640) (lf 1071965573972082758) (lf 11879686285)) (node (lf 5436448781) (lf 9298113868637915480104) (lf 5436448781) (lf 5436448781)) (node (lf 132507057627309) (lf 1071934784021995534) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850312) (lf 3309943) (lf 135249460641806) (lf 7674638256168252850312)) (node (lf 33538661834773) (lf 6198817663272125448220) (lf 1107996566926999602) (lf 33538661834773)) (node (lf 16174948553) (lf 7527091332868290822190) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 91270270042150) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 918844288233209928) (lf 1108015260638298132) (lf 963870386419851410)) (node (lf 67624193450011) (lf 7896107269240841109532) (lf 135256306712694) (lf 67624193450011)) (node (lf 1777753) (lf 7527172402059630149686) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 76974940848136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592719) (lf 7822230214356251344912) (lf 16375906330) (lf 122608365592719)) (node (lf 1564849) (lf 8043681222930297585694) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 9372081008709192351820) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 738668413609689100) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 106501) (lf 3490077) (lf 9076464693983683182604) (lf 106501)) (node (lf 1368103) (lf 9372080975723843518480) (lf 13288128538) (lf 1368103)) (node (lf 1459212463857270788) (lf 7822194198753371848744) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 14967038159) (lf 137449759055994) (lf 14967038159) (lf 14967038159))) (node (node (lf 918828892453707914) (lf 3457357) (lf 7305586271203111387150) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 9371756720948718764056) (lf 130857722740846) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 9150395803058917769260) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 90170759233558) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29138736029701) (lf 3473789) (lf 747678904554307604) (lf 29138736029701)) (node (lf 65424633258023) (lf 7527028272577902870556) (lf 8781560015069509140550) (lf 65424633258023)) (node (lf 1744981) (lf 9298239972726016966702) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 945864778902454305) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 17044376608779) (lf 7895891089861657165840) (lf 134151425671190) (lf 17044376608779)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 7822320309438543102010) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 666607514997129224) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 90169349128204) (lf 40133852274697)) (node (lf 10920724719606218145800) (lf 9371648634557661675544) (lf 16376496154) (lf 10920724719606218145800)) (node (lf 1035945575865442498) (lf 9371756729744811786280) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1056857) (lf 88520081489932) (lf 1056857) (lf 1056857))) (node (node (lf 96217938927759) (lf 3359063) (lf 945846091231412238) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 7896107267041817853976) (lf 1125991174495420454) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 7822320301741961707564) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731837104) (lf 108862456250394) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954862087519273109) (lf 900827138058944536) (lf 1125990076729212948) (lf 954862087519273109)) (node (lf 1107986675685179542) (lf 7895990175650529263644) (lf 15839346762) (lf 1107986675685179542)) (node (lf 65426781003847) (lf 7896107282434980642868) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180837560) (lf 14093533217) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537051025429) (lf 7895918111459421437968) (lf 1098987170796453910) (lf 33537051025429)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 8043744288718243676218) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 90169080692744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812045835) (lf 3424565) (lf 9224119711366920847372) (lf 1812045835)) (node (lf 102266259734666) (lf 6346436649659320827928) (lf 1125991177314582566) (lf 102266259734666)) (node (lf 1486230763086635018) (lf 9371846801737359360040) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1892547) (lf 725160913396727822) (lf 1892547) (lf 1892547))) (node (node (lf 82209907356971112272592904) (lf 3244399) (lf 1107963581577969678) (lf 82209907356971112272592904)) (node (lf 11879686313) (lf 8043735262827291246616) (lf 137450094542886) (lf 11879686313)) (node (lf 7583965261) (lf 9298122878036193493036) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 115459727441953) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118207768879251) (lf 918841537642201128) (lf 1062960572666560532) (lf 118207768879251)) (node (lf 12416639129) (lf 7379535384781250838556) (lf 1108019662845558866) (lf 12416639129)) (node (lf 135804116164807) (lf 9371900851529957670964) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513306) (lf 135256305745953) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044242358287) (lf 7822194185559232315408) (lf 9224443976037650251798) (lf 17044242358287)) (node (lf 516129) (lf 7527109338470707314718) (lf 516129) (lf 516129)) (node (lf 6241869853) (lf 9298140907827865796680) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 108860778528776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 137448349712396) (lf 42334217805837)) (node (lf 15906218149) (lf 7895981166252251250712) (lf 129755929411658) (lf 15906218149)) (node (lf 130306960629963) (lf 9298122875837170237480) (lf 130306960629963) (lf 130306960629963)) (node (lf 131957301805228) (lf 81372517711892) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1812111379) (lf 3424633) (lf 1108015260235644942) (lf 1812111379)) (node (lf 1387141674337476628) (lf 6715326497336932417564) (lf 1071972167417741362) (lf 1387141674337476628)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 11140382753) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 48932092846101) (lf 981894683016511560) (lf 9224480003735157653524) (lf 48932092846101)) (node (lf 16845873339) (lf 7822338307344378200092) (lf 1126035163148402806) (lf 16845873339)) (node (lf 5973401625) (lf 9298059833138968330294) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527069) (lf 9076428662987640897544) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581619609742) (lf 7379517363785671557136) (lf 909818389160312858) (lf 999903581619609742)) (node (lf 1548449) (lf 8043708244528061857822) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 9298239990318203011150) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 1062927586780364812) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p34352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5356347845f273e2392a69c61b0f595346310856a88a713ec17480f688a3114432a8452a99f0eb43c554cd89e217bc32d46b58f6a1ad2a65c21102c60802a64c4f901e9076e10781daa98f0e643b754c582ca0d7ca59448f8c8e192c24754c38b1e187c275865aa983081426a80b5291b1914a4681eea43b06b43a382eb24395226103838b034a0722416c1eb0b72522441654bf8afe05140c154bd841601ec2f481cca977081c1ca8079039952e63d885e30ee14f5e00693d7036152de365840d022614bc28d54b586b2162c3f6c6450fda060aa59c593032d20de41b8228a9630ab413354af86ae0912448c87d112152b608e85e5290d1fbe46c87eea94b0b4c27380e0825b04b400a47d98bd61f64a484dc78ac205c2609c5eb0732529240fc8d9103d2fbe363866296e32fbc5d18b71035a2c525f7cc1317de068c6e354ab8cde0afa9c5c409022a1b2c9c547db8fb620b29f1d3e30d6d304e0d281a11825529e10394a6a953160c1038359023a529e0c38819039152960e487d9903e1f644908770a94701cc00a483d91de20f2a50c27d0431521e104948690830444a2d47d38fa62104139549f87e2061443a88039202200aa4ec1670029526e43a83f0a93308240c380e5292f200c48087ea91771f6445d486b8fb621aa432c92710c9201e46c8806a92b0b2435b549380e20052a48c3990399523e0898518a91b208c467548b8c8a1fb6401890111a51f5e3eb87eca9131f6c4654823924e208aa43c18710320732a42c6fb10a223ce48688f2a907092c10d548190662154176547f831204440b9547d8c8a1cc43ea88d28fe31f6c3f8547b80d60272a0fc207283d51e617f94311001206640c891b100123b63eb88ec911b23bc446547791162404475483f8fb620fa42ec7d310b9023e0478014a8eb0b4c27386b6a8e70e4c3b85471873217ac398877111fa246648d8918a8df1f6c404546d80de0052a35c06508bd4ed608793b4a8d31424457c00d115e238c3e354678cca1a9a9e8c667087d20de41b93d1085551962b0843ea8c716bc28354618f6e189432d545f8be60762a2ec3c903fd2ce62ef860318952cb6596838d07122ce2596cb2d072e2dba37ac57d0f660d341dc86f50e5f0fc439787d510e910fe204843e9897312c0e6545b80d60052a2bc64528ae1e52a2cc64527d6515ea1b88cea8ab10342b6485d90ba0bfaa29c2d9045a0952492c925124e245aa28c39f03af083c0eb544f841e0e7c1e2840691ff0f3447f4bf197e21732a26c6c90cc5512e440842aa8471ef4a1154398bea122a362c7bd0d893a0e7418e81080d21ce43983f097e3145c28c86d10ba12ef65f880ad01562ef25f8cbf101523412392d43907e107ee10681fa8e431c8432e8724a89350dc40b54478afa312a9d7c7db11b523fe11683388fef4ebc3fb47d58faa23fa625c6451032246c4684c2798960f046135415a82a071a135c3f104d621cca22c91b108150b61d8942ca887083c2fe809703b122de48d88b691af1f6446b8644a8831924264543f80d6098a450c8d9114150f61a386f728770fc49f5943990e250de4938924a86b24343fb5433a52616c4943542d870e0d1c17582f987e250b417c543192362172a17c2ff07e250b642e891b10e550ae2cd873ca853141ca13c1b9284b22b4407c8f5101d508e27b86c49c8b391472184069deb3bcc77a8406a843085412b541f839a0bfc40d885f9202217aa0ec6cd0cc5506e3378662a8330e8c16f8406832b08440ca41f9841a07e2a0bc4f108ad505640f83f10fb221e2a09c61d0b9950462fd878ca81f0c04a06c2490435502609b94090279502e337823aa8131664a034199842216740cc5407842206629e1c20d079207e23f1c7e3121a224a417d3c3105d501644a88aca80723344895401a712224a9ffd3c50a114ff63338662a7f702ec9fcc83127ef23d43f24471881611c23ccc7af0c1a1e629fac6650cc54fce3cd86650e4d4fc60898014a7df199c94b4437881210da9f6c7af0c221e629f5c7af0f314fa63d885eb07e2073443993e7923620629f2c7b50d6a4f8e1f888ed11de21da3e4c005000606e440887c9112e118a9f0c8ad121f23d448753df80d609f404c48bf924e22fa451c92711454f76186821ca7b720cc3fcc8e30ff14f2e9e58428910b233444253d9a78200349ebd3a3101d4f0607f93c0a7ab07740dc47cd801a1f2e3e687caa72b4e5421447d18fa220da9e9c837085a4f463e88886901b04140ef81b9017620349e7c90d0fc51f0e3e1822aa79b15840bb53cb910a233441a53c98a124f1421653c78a7e10b49c293c591024f0e48688aa912b23d444a53b9863e0bc2484c7bd0f724ee23f9c9090fe54f060de81b6a77f0c7c29f93b4a77b0bbc9d985069163233445853bb91c622ba9dcc27f0cf94ede01a8228a76b142417893b39162233442b53b1805a0a6411553af921a21429d6c0ff037a007409447c3905e1f0c42882f0a75721444868031105e08a29d4c01504ba08723efc9090fbd21564718854a74f11849d2c00d112a4e8e47a87c4a743039c03480cca73f233444c539d80ce118a9cdc49b2733118c9cbc42d272b4e344495393818a00529c8c23d04494e3e0348014a71b2434440538b8ac214729c4c90d105d4e1e24d842ca70b04342845383806a08aa9c0c22d04a5) (ReplayFast.packedGroup 6 0x562627986c4ab0f16640cb558585c61b02ac1c2f3043556063ea8730aa7f03fca9f557f806208a2aa4c1092a9155f617484fb0d8955262a183252a91550629f9540aaf713b421d557987821c963928796aaef0d8c12a5575821e040c8a05573867605baab8c01b1f7955be24d88eeaadb006c01287c4aad721543e35569803600847ce5567820a1f3aa9cc0fd2a7155963b2876107a21edaab1c7670ebe0e843c64343874e1e3219fc34307ea0cfaab0c021225d20b6304882c8a5b044c296851aaabf0c9418f909caabb168429c9556aab716fc2e2865aaab303ec3e655578da21472aaac02500321f1aaa9c4632aa35014283554f90aa0bc2aa6c029085552d62d894b4aa9722bc282554980620562aa3c325006208aaaa2c35910f53ebe0148fae884f126c2135543a86a0562191c82b07e10c66191831910f5550601a842aaa7f00743e6553da92a1e5aa9dc24b042d4e5e017849d272e117aa9cc17b003200940ab95378ff21f1aa9ac7cd10ae0bb2a99c89b08bd54c61ae833ca81b0c0ca06552f89ea03daa96c59f027554ae183821caa53225c42a949105d9549e2ff83ad03b5541e47e94dd92321dba154c6690552091c11b54d9806610aaa69c01b1f59533e27682e70d89531e23194c18a72125421f54bf8b6210ec21e84950a7252d6231940528e11f8636487750ec9020e01180d5002e1f143f08082a95b1024333944ca9530efca60549591ae24baa48c2f30439512ea2587c0a87b00bca1e47f785da1fdc0ab547385e2216444d54718b624e12a1ec49d0859507e35a941991da233aa0ac5ef0b9d4fa61de943c90131624404482d840a20b2625c2071895304e10394149673081c59c492789ca537248dc20929691f6610387d8921b0e44a0f49018f6251c247fc35d11fd23d610393e891df00cca8348e38b0a52b246dc5e5295123661038c129123161444848d5841252fa469c7b1298d23463d99472919b1ed4a4a48c9840e524243ec36328311cc63d987308e571ecc39541cb840e072a0e4c2070391071e10381c6839b081c0e647958f5e1e523cbc7af0f2d037e10580de8e5b1ecc396476d8f621db2072c20b01c9038610580e08d671ed435946b78f6a1ada0c3c209030d06061048180830708240c14185841206123b8c7b10ee11dae3d8876a8edf1ec43b7486d90fa21b2410c87d1041229e46c88c8911f2364453486f91b2223a415c8d910551f3e43787ce90b321bc42c481590de20523fec86f0ff9204e46688128ff723343fd48a591de229244fc8ef113d212e477884a908b23bc42248c19202230245cc9011171222e480888a90cf240443348c79236231a44ec91b1139231649388c49023238c40847f591c61fd23f0c8f50fc10b5648682d48fbb24343ee464591b61912467c8d50c8921e6469864490ef2344322484f919e19121f8c87907e11efe43b83f085ab213c16a400d8f7e00323e7c7cf00191f063e0800c83d708140f541ed840a07b2071c20b01c507be10281eea997138ca6c542b8c46532a3dbc7b729a51eee3dd942a8f731ee4a6754d78426535aa64c213299152ce10894b2a94b0e4ca5c548f84165292a44c5df291151d63da9474a8bf1034a47545d841e517aa1cc20d28b9504627894388f7b1ee4a0840f9842603e2079c21301e503c610980f081ef084c07b40f5842603d20eac20f03a9074e10781d283b3083c0ec446d881611b2100c20d040107f610681fc8d871ef436146c18f7a1b0235fc7bd0d7d1af63de86bc8a33103428c4517881a145a28ac40d0a2910f6204843c8873102421c443b881210ea28dc40d0a351476206851c88d7102c235419b8422066a0cbc211032d11be205846e8f1b1ee43c6473f8f761cfa3d6c7b70f591cf63dd873c8e771eec39d47398f761ce239bc7bb0e6d07fe10681fe8f571edc3d547a98f6e1ea23c5c7b90f151e263dc87888f0f1ee43c347858f721e12a8bc06b2a2d114e1098452a98b0844a6254438752510a9d7c07308e121d612183f110ea20ee480883a90f70fc432293af10f521c643883f0aa4b0fc443e887aa733199c261843e801314fc2d79399000e0024a91c463277f501428453998a7e16bc9cc800b27914e6629f85af2731134608793be8997134432584ca8fcb018c3f255218d96198a424c927109120de01a8836aa3f043c282551d80de0ab406854b180de52c2a8dc07304cd54663688662a80700bc9cc48998e9a500c44c5517850a09923e3c7c700195456156823aaa2701bc068551181aa02e2a87d38d10a154362d98506aa1716cc2845509a7f608aa3f3c8cd0fcd541e2a3842caa0b16cc9c247c58f8a0032461c8a511de230a488c8e31221540e12c867ca79700d49e5938291bf23d446f5501a74a118aa7fc7910e994f0602f93c0a9fb019ca7dc5b508c553e611587cb801a1f2c41a53d3806a4f4aa7bc79111ea237c34854f5852e1f0aa79c74d27c21422a78c54729df10b4440c00d110224343e0544b921a512aa76c31f0f8553ae3c88690a9d3197c00a48dd921a2372a73c49508c54f4e9e9822aa9cb14e421654e3862a08aaa70c01d0105537e05580ad17814e8e5de8a0a8fcb04140ef802b017600349d187e49123081c08e8355030d20260c3844911222022a6ec03f059a01e4a4c54db8db2198aa6cc7b505a21adaa6bc2e101e9)) (q (ReplayFast.packedGroup 6 0x5c9e1b1835b04715c961d183a70d015c8e148821cabf317b430b95f8ae43014402b84f929ad5c7e017849d29dd5c761ad821aae370b4c27386b4ae331024205869909da131aa4bc3590b1606142bad49701c515c62ba86490ae15c5e20684090b1e15aab8ac0a9077e07bab89c4e10bc221e2b88c4090c965c3e324844ea8a70d74a29570d86b21cb2b85c62904015c269e183c903fe157430e851caa1b0434a8657078b2a163421e558d8c8e1944266428d88de12b425a958d0be6173a144c28f0512101a143c287051a101ab82c3a501315c0e3378069056e03241e7823aae0301c425c846caaf75aa4abd86c2a847508cabd86c4adff19bcb30843f0b1e115ab7ec2dd2cc65aa4b3056fb8cda5072b7cc4bd08d95bde198823aadeb150428256f38c32133ab78c5ff03ad5baeb75836504355bbe03596ed84fa0992b75c05129925752b74c45708795b9e1eb862903fd5b962f8878aa99f19a4a6756e384ca099c13d82752dc30aac20356d984fa5b62b6fc4ed2cc6098c13a827f0d895b7613f867eadb70d8420356d984c60994b0e96b4adaf0b6c06180f4adab09f413f8492ada7191c24956d18c361d6c3d456cf87aa0f2ca8d56cd879a0f14a8d55bb87aa56eab65c7630ece1b243c656c98c4a5b1e1e887a88d4f1a9c35796c585ba1b12b61d69d275e5b0621d843f299b185ca6656bf86be0ce2b5ec27f0d015aee31195a8ad6b09f4a5096ad2d6a0872aa9c5af2aa55ae6ae3876ead6f09941318219043a5ac41cd96b6ad6b0e6cb5a56b7878e5ad616c8406ad6717f40ed56b1843a0d8c10c56af84a2086ab56c27d29420d8c10e56ab902a226ab54c4f70d855a9e12596a2ad4b19a415d823aad4708641d1821aad4315a40b9569f84f60ff410e83a72cbd5a76039846cad3716bc284449189d21332246c4910ca21232b4cc5910e7d56ee31295baad2f093411a55238b5e548ab3fc06f055a19a4b3f94b0a96b14fca5a56958b92555ab49c267073a098ab48c2a105ce08dab47c2af04c55a3633486aea99b163ca66568b893e118ab44c48b0cfd59f6337967cad0f56e43808662ad0b0a0cb41c37f04c959f611b967d04cd51ee142947aad0301cc337951b2cff08dcb3ec263078a0d74b39567b84ce59cc1315679879e05b43118200acef0f3c31384cb099a080433784eb02da10f23f1c4630fc602eab3ac6270c521abab39c2df073a101ab38c2352cdf0f14133566d84ea098ab35c2130422092c028566984260834b33c2ad019158b6335962caccb19f433f83a70bf61e22b31c4ed0d3a0b7436156618cde10eab2fc6812cbb19f4b2dc4f30d85596631181faacaf056421687fd8ffa221ab2ac58d2ca7187c32d56518cca1e6c38e54cf8d521abca678236ac9f1724237564d879218740fe564b863a041c3e5822881e703e407982db2bc559262c8873cac8f1634285856eab2f18d431f86410e8a0edcacb5645822a158c3678518ac870dac39f5641823615fc0c1563f82c2065ab1dc6212c7558f6311816d079e07f2b1dc3d10e321ea2b1cc3ab0cf21e2ab1bc59f06da066ab1ac2e901f158ce2c7859d02e558c62cf8196ac5f51343c6562d8ad210fab15c819030558a63119438ac4f167c39f562594c630e408e8b18ac471b6c33156218d9a4fd2b0fc2af287d58760358263078e0992b0dc5ef0bea146aac6c09f01360b8407b53cf80564f3ca1a80bb29820562484c9092b19556e484955aa99b2424a6654c39212530a43ec90910f9513e484944e8cb7242432d44079212101ab0cc1912bed585e36186bd05ba585613c8262ac2724241318237047609e41ae8406ac2300bc214560fab9e092c04a8054ac1b168424a8470ac170a643e15609abce304254ecd5d153a04745a756079c16359c0908aee9a03068c5b74cff99fe34043a18cfcac0b08f410d5603897211c2a2bc6150786515ab00c3c30f2d57fe30a83c310f528ae57f8145145557f6a1b8796abf70c4c10e4bb395f22eec0d28bb2abf3142c2e655f781ce014aafac1cb2be7523caf8c7d7103957be1ac858b0e5a1ad4af6c8ed120557ae18e80310f85539ea73843e9e9b151c1928836921324247a655e98ad20ceaaf3cdc503422e82af2c5610a39578e0378262abc31f5443c55df8f2253ca406c06300562032aeecbe5179a051c52455db80e60992aecc03f29314e5624e802f272a51aaa5fc067297d575e366856eabab092c02b55d38812198aae8c1eb0fb61912ae7c24b04314ef608793bcab0708f4ac155cd83be02eaae5c50b0a61572614c802d044d50fe142943eab8f246443b4ee788ca172a041c05d010524264848ee6ab8b23b449655c382ce07f2ae0c24b046d56fe036848308d956f6452892caab3556400a55bb8d4a1eb2adcc3610e7956de10588cf10f21f5c40180e307ce061aadac0f501e60b9402b55b383aa07641d2813aab6317e4ad7c39f03b156b62f685d0ab57031cad4c3d303fd569e0278369033556964408428ab470b6c07c55a18e521be2acfc02700623ec2acec4570c9615baacdc49b08bd3aae7558ea9080d56662c9819aab17043cac555978ede565648c8872ab270c8408382f083671f1c40881b2ab2307f4068558f86ca0d6c0ff816eab1b0e8c16b84069ca3199c21d4e4f9ca2393c2034ec79d8e3b142034225863e0892ac5c31f05d9) (ReplayFast.packedGroup 6 0x115a5cfc07509252d766da8213041a080c10783ff0ca6084458689b5076a2d745d0878d173e1b7c36e8b4d027e2e3c1c38351024238740ce8b9d05a650babcfc85f05fd5ce601e82cf2e72061a5cfc20f041a2c341da8db50cb210145cf86c5173a5e7c1b98f12af3f083c10989b505a6162c1ac979b8f66080c48357978282087c1a055e18d425132483d525120e1cc25aec20d041e2c341da8db5071a2d745cf876906b2162caf087630f62083c10989b50c9a080c32c840507f21b145ce82d309ce5494483872d27ca1bbc34287acabc305f47ae4b5d8ed205f45ae95dd8ec63d725aec7690cae193420183f916ba1ea439d86c90ec92d763b4820d041e2c346da817d04221bf4383870516ba05d40a187651d650dde432832682fb193410783f90e8205f43d487ab0cca0ddc37e87070e0a5774af097970342254c3315797841a256c33155e1841a084432983ff0e821e2c1098203041e19642028be7140a37145b48ab71b7e35d43d885eb073215fc307834b07761b146e082d309ce21eaaeec7410c9a0fe43d486ef0f56194c1ff878b041a080c10885a50b6616b4bcb8a491a021ec4bcd81a32bc257745f2857f10f25e76460854caf3708341088175041e2c045a9979982863ab2bcbc20d041e5e621bbc17d0ca60ffc3a0878b041a083c1bb97972f3306b40d2874716255e5e3a0864d07f21ea437787ab0426083c5b697972bc2068c4d684e709b62dac34c8b62af2f29242c583590ca60ffc3a0878b1a021ec42d685a510eb080c43a4beb842608344dc82d317d12db6106820f17d6068c5b64d01841a083c68055e1842608344dc84e709b62fa434c8be0949308341078211145a068c52443778e8219341fc817d0f521bbc32983ff0f16084c10682030cb2101410886c52f2e0ddc5f38a051b8a2adc6e18dc10f620e641ac858b05a657843f8946f2a4a07940f09699a91e06f40c1437784260834101837506ee36d40d08c0f18222704b4c8c0caf2f084c101820f04222da45d08b9f136a28e45ce837506ee5a663d883590b160b4c39755e1920e1cb2794cb9f0342303a78ac1a10bd630426dac20d041e084452a81a1147133fe3d983590b1621d6af0872c82fb194c1ff87410f16084c106820f0cb210145b897952f2628140be887505a6368a43ac20f16d2194c1ff87410f1637142f58399041a2f9c30a83c30f5e080c32c840510ea549449893eb0dde33fc6d1c6c51b8133fe1018211156e084c50286570806139c43d858b0e7a370a43ac20d17ce18541e18211156e084c50287af0cae100c101834b06b20d446ba8dc31a6a06746e084e70e7a5dfc377870d1b724fac6df85792929067632c84050d8905f632983ff0e821e2c106820f16e25e54bc98b691b8a17ac1cc8be70c2a0f0c1088ab7042628143d7864d0406196420286850d82370434482d309ce1a1c67f8db5033a131c26680a310ea233c427887b0fae208c071817d03dd21d62bf85891b7e10bc6d1432381c61f5c3df419d8ca60ffc3a0878b2f2a5e4c32c84050d0a1b046e086870426281416986890f2208345f3820f16d206746e283990c2a0f0c1088ab70f5e080c1fc8323057e087c43a8c4f045a35d40a1834b10e22194194487585a600f41aa8874864736d434296990426281432c84050d823704169820f16d20e641088ab7041a2f9c10180a32e8e0ab41918f291e0a00d43e18f148647050c1a5832303dd5e56106820f0e921d14b045793841a083c3a18d019a022fb2b4cc64d0cb201bc03984cca9f71e6c38f969927e5226603383790b6a53ec3c88898af235dcc01a888708515e3e1ea86a1057e19b43d647e18bde1f82bc6c52322755ba6a8596e89607081c1058205134e012c581578b8c2e15b20aac209040a15040aa57898b32066abc3c2ad046d5e160828154af07188c0fe57818af6182c32256b380ae03da04bc0972d655dfe1b386e10e7d5df617080f8aef7018c08587ceaef30ad41335777821e51a2bbad3d1299a3942bb9c0350f9d5dc625684708fc7127c14c87e2aa1710f4275843ea84f542c2d99426aedf11bc2748470aedb1b243b98764aed750ac2c9816307ea065abb4c69509da1b0a094c7c70fea215409481a505dd5d9e011849f2a015d9644d8462aec718a43d4576185620a8c20356558c92192c22b8438ac3713a4368961b0da2555cb2a851aaebf148c28353e18a0e4f843a5575d83260142badc6c90ee61d943b0866307aa1a843db450386e24ef2005c00b000e10b49e28502aeb30a5ca7555e9880608341fc821102de57a40b854678f36519ababc37105dd5d5633482af0d555d4e2a193b4aea314fc2a08eb0ae9f150418e93b4ae9b084c10680ca9c9b393476557498cae1964108844f00a539367269748ae97084c1088050ae93017c72a574784260834ba2c4b9019539367269743ae665d06109820f27be3baa75bc213041e02626e3c20d042204546e34e4d8426083c726806100ce38fc9ef8eb69c9b084c1078ec100be39349ef8edcae7f1994b9ec6cf0cc55cee0e481eb1046205ab9cc80329355cdeb1581ccae6b18541e181ec9d070ffc201840507f23a0ab99c213090651eab98c6570c9a19b43378572ae5f0404a9a572d87660fc2b95d56b05e1391620183ff080a0fe47225729842608446218aa1007a27fab6bc4ef2dad))) (q (q (ReplayFast.packedGroup 6 0xe44dc81e9037e29240f08b6d0b16080c106820f00722c042ef81e504462dc430388d7120a0d643984223837e29240f08b6d041a083c01c8b010bbe193410183f904460eec3d686ef19fd0eee32c84050d8a083401c868503ca06fc52481e116da162c1078b010bbe080c11188d711e22fa45f586b4844706fc106803912ae19341fc86030b5618145f28be107761a7c31f83dd04461ea21eec79b07b918fe25b8f3287bb195c32683ff0ca615ac2b986d1022a1d940d3851a877708344ab864d07f20c8e3d6871504471c3c33141e183ca083401c81bf041e088c19181e10c06181c5f287eb16e1079610680390cb210143da81e48647083401c820f160206fc5248657080616142bf8be317ca1fac5b8819d17d60c8c39e873f2efe1c3436e8bc3179a34041c9811b06a20ef447a4323841a084c4dc820f16021964329807500f6124c5ef4223841a084c4dc8659080a07a627381e483c306fc106820f00722c042ef820311ae24840f041e58d8a2fa20f0c1bf041a083c01c8b010bbe29240be820d041e2c041ff86530422234c5f6878d0dba1b7c5f1813f023a3a5201cc3ff0ca600e40f096cb0f15078601c817d2bb900ee1ff86532d9500e610781bf0346196420280390d8a2daa01cc20f037e068c524817d0cae100c1068211007200ec0f08b6d2f521fac5a9817502863acc3cd873c83c31a14109820f034626b459d80a909ce0b4c3da86091492080c2c5941f042608340f0869f019e39ca01dc1bf0346083c01c8b3b042626b43048a490c9a0fe43d681e50dde2db42c581e903c25c3438a871711f62d9c5a98823029e5c5201cc039037e18240d18a490c9a083c20283f900761eb437781e516da162c0f481e12e1a1c54bc7871711f62d9c0518b531046053c0f741e9837e29242c583590426083c0d189ad09ce1ed4304887483cb083c0d18a49041a0844bd487eb16a605d4bcc403b8426083c0d189ad09ce1ed43048a4904061a1435086a516c602ac0f0803b16da5ea43f58b5316ce050c2bf948c8077162c01d41e1841e252c1ff86530bba17645b78b65034f536c3c6403b8426083c4d684e705a61ed4101941e8073084c10781bf034626b44a581a7035629240be820d07ba0f0c0f281e1077e0eec5b88b3b16a65e94bd48b6b16da139ca4b8039007a00ec3e68b1b106a578411682232f4e3c343cd97aa837f0c8c32c8405037e368a0f3c6152c01070ea838730837f08441918ab70c7e370c2c5835916ba083c5b48213140a08345f384030406101416984e703ce07141c88395037e070c69a8cb3293200dc01e9421189d079e1088ab7042628141068be703ca07841df83bb292e33f46ba8037007a514c62741c583ce139c169887b07e207040e287ef100e523c0ef818283cf0b4c0f481e703c60fc43f788072d3118fe5ae832304222adc1078213140a08345f3817d0cae2fdc31f835506960d446278d751a6a0674bd48dc116e2139c30a964304222adc1078b69041a2f9c10186e10dbe36e4af385e50b0a5ae25aec32312ea08345f3817d041e0ffc32c8653080a1ed43d787b11c3e37045b895e70d821a4cb17463f8646303c5fb863f04222adc1078b69042628141068be702fa195c201820307e221cc4038919175a313c01e88911b722d7439f4bad8646303c5fb863f042628140be819d175a139c6e04c0f841a2f9c10783c307762dc4bd48d7497ef083c1918b69041a2f9c1ff865307220e6469a97af2bcd2eb61088ab7041e2da41068be70cae080c1f88873100e2464b218b5d1b7217942c2811d10f6078c0c14b5d8dba579c2f5876e8c7f084c50282d3033a3702191c17d04260834101820f1b6a2d740d0838b13820c8c316863f0c6a16142bf858b1806302460783db0fd62dc45fb8bad1c3a54925d6c657041a0d541a88bad17961b84b214bf78cae100c106893112461e54377873b0dba30423f5c65708061c1439e43db841a083c1d883b717ae5ea45b84323841a2d740d0821313820e2c6da817d0406083c1ed8bad007a0b3c1aa8bf716e20c8c60687b509ce386c1d88bd72f52303ca5780e52b021faaa57c355059e00f40de8187100a20f4a574e1b86aa0b3c01e83f12e721fbcbd14323842608344e082030cb2101436086992f4a2ffc0678bc109b6537c1d98e1b06452fde6da8355042608340d089c1059e00f41c582030cb210143d783b72e7254941f881bd12621fbc072862f09ce1e5c60686850d810f6e1068b5d0342084c4e08db502fa080c10783ff0ca65e845fb83db06960d641a88bd7181e2f2c0ce8c0d09ce5ea45b897ad0dde1c34604860d0f2a24bc46b8f152f5f1b7c3c657ad8cae100c39e57a98cae100c383873c97ef2d740d0820d12b605f41078bf707660ec41db8bc117ae2dc411695e12f4e5ea4bd5c40307f20ceabd4c79b1eb95e9e32683f92f4d578632683ff0ca60fe43c5878d2bc21eb438b944caf4f1eb43d586cd0ec95e9632c84050d361b025fbcb5d0342084c10689c117ee38761698e1c97ef2d740d097a1041a0e2c0be8657040654944918bf717965e9460796430dbe3c54608c76f18215e965ae81a104065e841c5890697ef080c5ae81a12f420e2ca4d88031b6a046c5fb8186af4706f407257a1841a1ed470ec19d18192fde5ae820d034236d410989c1007e2fdc01b86570cb2) (ReplayFast.packedGroup 6 0x1dc427095c68e1b1b8417c83750df61ecc01c8f512eda3b2c109820d0406083c32c84051b6a06841c583591382256c2d28b71076e1c3457f889d10ea5e5478a88d3122e248c36194372a4a1a14163879717821844b318bfe913b3b2c1ba820300720be437d86e1071636d41ac8213041a06844e0820f1ea25db44ad85a516e20edc3868aff0f6619cc33a8bfd176601ec166826a8edb2114137470d8f660b4c27393e28dc30be41ba86fb0f6600e47a8976d1d96084c1068203041e08444a98b69136a28e4586858b06b216945b886150dc20e241c68387166e2e845a686790dc62e0c5c795812e251b86370820d041e0dd45868ecb00723d44bb689530b4a2dc430a8b69076a0be437d821114720d642c58213136a1ecc101979b059a0b4c3868b3715fe21d433b876d1706246427085e710ed1c361078213136a2da47658039059a0b4c59b867515fd1b867658375041e2da41bc8f128b4b19341fc85ac86eb00e47a8976d1d961934106820f07f20dd40d281ad129216943a48b710b5b1eac2d587a88b4b00e47a8976d1ea90dd617c80391d96084c1078a4916da162c1ac8375135a16942d68b610e6223f4481891911da51d45b586731a0217743b545ad841a083c5808609042626b452483590b161ecc10184e10bb651f22d2c20d041e0dd45808609042626b47658a4905f22db41ac858b0f66080c2d285ad16c21384a3e45ad9d961694106820f06ea2c043048213135a292417c8b6d0b161ecc01c82030b5a23f4482891911ae139c5b586730cee340459687708b5b3b2c52482f916da0d642c5873086eb3b2c52482f916da0d642c587b30072084c10682030346177c4dc83751a021b842da85ad0e1a2f7c3398be909ce5064a3a470d89c201ec43b889d08f11b861068213137200e47a8976d1d96083c398890311da51d45f486730cea02845ef8bb300fa39721bacecb14920be45b683590b16240217cc0391ea25db47658403041a083c1ff840507f2084417c837514921c340d185df12ae23d45b888fb1a025e4c1cc876b123a217c3708be3023a3a6c09f830d1de91b8610686e11786046c1a882fe91f708341078ecb00725db41ba870d0346255c47a8b710c0e1ebc10989b90bbe292410182110dba1b7c09f8be31786161408e835111f51c367658375149200e4bb68213041a080c1078211129626b458088f50c122dc43d7870d0dba1b7c09f8b65168617642c28351024223ee74d85b50b663a2c29281e5117a22dc71e946f10ee03740c3470d841a083c58083c30c12195c2018d012f261774386876a86eb00e4bb68ecb0cae100c106820f034a06b44a488f516e21d2430383b706ea2c4c1c6876d0e1b245ca1b879507b71bbc39e4375841a08441078a210dba1b7c09f8b0915fa048474d42f98cae100c39e8ecb11f6282457f87b51b6a00e47a8976d04260834101820f06ea06841c589c112b60f6c16988f516e21c34bca83790dba1b7c6018bcb023a0d4417c470d841a083c76580392eda06844ad88f516e20f6c1c586ef1b6a080c58d88751e2a1dc448b8923286e54943ca834b0c1a2f5c3868c089637083410782110dba1b7c09f8c03023a3a6a1bacf511d9623ec5048aff0f6a00e4bb68213041e26d41698f55041a083c76580392eda254c47a8b71161a0ed46da820306ea5e541bc86dd0dbe2e3c5a6835102420be2504c8fb1ea23b2c10797ad163606844a98a08963708344ad8a0895ff08341078b9d0342303250fc66b089d23ee7a889752f5a1b1c47d8662941319642028a078d8e4fd436148fb84222adc1068be70e121c2c6df8175028a3aa247ac64d07f21ea43818bee8df73b2c37d8dc290eb3b2c106820f2c111fae1db87948e5f019c2d897768e2f09fc130470f83422d3237dc20d041e3ca2350c06d08dd18fe33686628b5719945f743dd8d9e157c28e43bb897a11c2191c2d309ce507a111c58b2a8907a63c886fa83cb01b4241846e83c307843a38743141107865038749143d06feaf880e4834f00fc657419d86aa5ce20bed3bf08c1033e9e2850480770d642c5872e80733b34106820f07fe194c0be81bf007206b40d281e103ca1a140678b7100760edc3c58797162624a42ee838d29b9033e0f2868503c2083c0df8039035a084c10681a5134e067458784e70f6a252410183ff0ca607a4067971b11e2235c2ee85d91626069c58440cf841e084c10689a70d421a7c57d80cf160e02b473941e5841a083c0df8039035a06941088a210c9a0fe40f282230f5a1c5438b817516162bfc0a38eac844705f41ff86532d963d720f2c17d07fe194c0f2878d2bba194c1ff878d2f4d07a6107820d042228842bf858b16161fac58841e583c2083c0df8039035a084c10681a5134e067458784e705a61ed41088a2102fa080c0f28b130bba0e343b7892111ae16142bf858b16122c2c58886e10fd62bf45b883512b2d07960df8039035a0694107820d0ca60ffc3c586c91292198a0f0c1bf007206b4107820d034a252432683f90c06181c5858b710646083c0df8039034a06b41068605160e181c5b8894907fe194c34f81e1071a0e1c5898afd2c461e320f0c039037e06b40d2820d041e181c5b88605160e1a9457d83b30d0a0844510860316161fac58883590426269c0ce8b0f09ce0b4c10193e48073084c1068659080a)) (q (ReplayFast.packedGroup 6 0x401abe1c62703f9539624a94e4af831e6c3b357bf80ba42aabdec5fd03a91e3e3c78726af77008480557b980be1f3a9e2d4d9278a525abdbc1d3073e0ea413257b5803e00848035019803e008480c5021803e008481057b380a2532402b57b1906a215cbd457af8a4645d2bd6c05d0f9d5eaea378922af5303ec0079396af4f017c3e65481a90208a2bd2c1b91026215abd1c547064236d2bd0c297092a1f92bcdc37103715e6614c87e4af2b00cc8c85793804244b2a97c021227504c6098952f057d04c613e82db05b24f7c0988216aa5f003c13e8eb717d254eca978131039e085c1248406aa775ce4a9d8307080d5e3e14b8226af03149c28a577fa7020bc2240c00f09021a842f9809eaef308ec1ae8236ada35b44238478f8f1e1a42aa1d54310a15dd61bc8c4eaec7039c028575f805e5c52ba3c5a127795a36b469152ae8b039c04c573984a20c0410b571fa39a04448b6571da25e04448c95719a26a04448cd571580c61f3a88ec11122395a06b40913aa24f04448935713865a08eab86c55917395c2e891811123154ffe2a093ff29b15bd60889120adc35b848e456eba28a04448d356e1822245a2b6dc53f08555b465b782b52c9a0342b65c23704760d7412b56b9855a50fab5ad19d022244e2b4cc029088a10a2b46c111236d5a06088919eacff052c9da567d91564ed4a1a81a902b152161909484ace3216448a41298f9e04a445985069c3b16c40338e1cacdb592c02847bd8f7a1d92b34c541006610b2b33c3d303f9595e15a93a0aca700cc4579496a9b31504a6c5651855e08eab25c195032e167402a56478b1a14cab20c6470c9e15b2b1fc099013a17f40eb56398a722daab1ac4410a722d82b18c561087911f6036847d0cb612b4236541588e211b430b9414ac5f12d423e552f813254bc04f562986ce1cfaa3dc48328f656fab13c58d0a6d588e2a080332791586e32884ceac1b0e8c1cd95da9c37081470d4487a7661412077c48501de02720e8c48703a2027aaa6c1cf0502026278ac3331a6b0ae411d4bcb807a27ca5e1c3c5080d11f623e8f1495fb1114aa6470f97861c3c57e81a517951c3e0d6870e97872d0c69a81a317855826328958d2dfd58063ac83a10f1157fe08582eeabe311c4bb79652abcf0f1c11d55a7880e0cb4ad355e58c8e192429b55e18ca2195429b55dd8f361d7aad3c24d0471565e30e81faaacf0d7c0cb55458a32551428e5563a8ae14da258c4b10d721aaaaaac211041e04daaa2c5ed0a6d541e1ea87aa85270abcb49428b85260a2c20354df888a3e3aa3dc6192c3e51ec27784cea9bb5a4c20354b586e2545aa57c5b108c1527e1578236a92f0424b7a547d896e11c4bba846ca8eb00c4a1054578bda17d423754278b2e1cdaa10c0672acd507e2a98518a83310b49f9d60d0a114fa62e4964f2c3611c27aac06b17423d54b6d8b9ca74f16c403393a6a7c715a421e53bf8226516a9cbc2f127064e061b8829704cd3d76178874d062a1e3c3934f5585025a0a794c3790b664ed278ac4810cb53bd62e780389d5b0de42d993bc9c7b01b42e4964f03ca1204ab14e1f8c92173a13bc277054a098a70ec8af0a0d088e10482229c371ebcaff4dc58f5e4fa22eac5d504c10be610482f88647082c191403b841200ea0cec20b0339370e032971e9b8300c4b254db58066595a6d6c20528ad202610488088dc30d243704cff841233fa6d1c4d72f0135d612596ea9a03082cb894cfd80ce52d2355c6670d55313e086942698230f1cb5a4c0facfa502a606c0fd2aa930260329396924f1624493491b8f66246a3ecc3990fb10556019815498070d74b8e4bff822200525fec1032ebd2fde1a8964097db0aacb3840f3aefa03ca5f5d68128152fa6150966c91b31ec446c48fb8dbe23ea44ec36b11392f9e2c5970c97cb01c4ba24be1822a57925efc35f2c7d2f5eb3f96a4979b185cb234bc180de59a25d6c06f2ccd2e8636693f2973b1b34b284b83855e5a325b8c035044d234e2f588d2919317ac46440978752025a5b7c06f2ef12db6038974696d719bc21f4b698c4a5c625b3c3d72ec52d8e1eb970a96c319bc21e4b5d8b36590a5a9c36d2c4d2cb627d963496370db4b184b1387965b42580c5fb2c712bfe2ce95a68f7317fc3dc4ab78816198a524c5a10a721472504c27f0439281611c823b0492091cb7049b989de03d24dac07308dd26b61d585f70f1525d6204941a92b70fdc20083388bab098c03789568ba7175432385d292af003c0c4947f2c5205ba4a9c5470855252e33683370475241e1fd83fd270124062c3872c91f70e9c1b388f58f12193c39f48b78be21e2244ec5970e7d21d61b28135062521961d087570f11200617397688fd70a4410c470d85921ad237dd0e321e6126c87446e1878215fc0a386f70442061419488650ffd19e634f87150f59169645b880086eb1d243f542f98b160d64a4f41c58bd61dc201cc0391ea20dd4370870d038a0e541c88399196634d46e286e30cf236e420c8dac838b0dd4106870d17ce083c76580391ea25db44ba85a516e20f0c17c86fb04222adc1ac858b042628143d98203038a32cc1668906838b0dd438682031d9608345f38213140a1b841088ab705f21bec3d98359041e00e47a8976d12ea16945b883c30b1607146e086150cea19dc43a8dad0bd6) (q (ReplayFast.packedGroup 6 0x5ddc44d94c6a04f009407d97772ada14e444a94e69d8308f43f54e9b8cd6004c0078ec1003e008400d8e9b2676409c8b182910fd65c8cb588bef238e04449f18fa306260134b824e9b9d82008400f866b0026198c363907120ba044474d841d1d5a54bc80e917505e65c8a74dc66b0026198c36698291d364b4c8bc505da0e23b0433580130cc61b3482e50719d82008433580130cc61b1c893505d8042007c00180fb083a47441bc85b32a1a4f8445687b10fb2203c0db5003917e153a760c66b00263b0433186c726b23d1c969928e9d8319ac904962d092a044482e80130cc61b343638ec1295e41c48be92af06f216cc9a6852317fa3ab445688b305e6203cc0193c1218e5c8c80152afa2fa3d8496992aea2fb5ebc9bc950d1166600c87e5071a47e3b3c96991f69d830444b5b8ec122fa0de42d9934d0a462ff475688ad05e6203c44a93c129fa41c4b919282a69b5a0474c92d2a2fb45f4bfb934c9d830444b5b924930c261b48f68ec125a561b600785af17fa22b444a846300c240ec76796d923ed6186088911d1cfa4b4ab5bd7af247e4de4a8688ad112a53f49a452d3801e09fcb5b52098cd661b28a3c119022d4176335801330c261bcc39920920ba2fbc969505d8cd6044437780130cc61b1c8a3852325be0de42d9950d1d5a22b4179880f30764b8c9e0972320b94826335986f00262fbc9045873b0de469277ac3f90ca60ffc1c18ef4b0e3196c607847f05420aac4da84070be20a0c340586f8cd64bdcc36c1170232004c33186c72e3d4bde33592f6b0d70194bb358698b624b32c33d6df30cb09fcc31d66504396186335985f80265072c2ec5970a654bde08892f6b0b700b43e75849863e614a905c32124155fee33395d69e37438478d97fb0fc960761998406aeb3018c01581df30921f1a8d5d147022246aa8c0c00f230146360079839303a5942759d7d7181e1254bac4e9b9d3604447595127a24e4632c2cc31502e9615e2d9837930ab018c01597ef83be5fbc3e3585381f600b403187cd2fb9614689681112321212e496884b0539613ea378930b09b22ac459938910b255fcc25d5832b155e9e00f97a6a113007c84458498ff20562c23d13d02224682c22c3791019610e13d952ab083018481a583f870600e2c0fd66b303d60f63888662b0774974363925ab0730abc60755d7896e51f421f8663282a193432b95d6b06f00c418e983581f61f343e08857279e60ce1789831852e0dc4a8d582f864a4ec2c16c27d27b960ae13e821cb053468c088913ea303505421f511da23a4602c13cee12fca2facb6197a1217d60962da8460b0471ba44d6c9ad0dcd608603197e5217d607eb5395c10496573c11c821b05ae0f34b938406b03b0fe4201833c8a231444331581b89e25bfac0cc3250451605eb938908b02b1d7cc09c3cb0f5960462fd84928d575b6413e8eb68987130c15d86aab01f0c2410e580d801e2f04c03c2ad181d5e0ec03978297cb003c25c8b6d2e024ebcb6c85ef092613c427a843902d22f92c04c3672c916016011977aa8eb466401590bea5ef60144a598092c5a189cad452bda5ee51d495e580ba4c2464c8f494752499482e8c7831d24154e4614b939104355686ad086e8a9f300c418e94f8b01358b4c0280c71295601619b8569300a4f8ac03c4c3056a4e640b49512b00b08e457f8174b00700b4bbd580180be1f34bae57eb84fa420ab81c31d2a6902ee14c80ba854f50fcbf59516849b007c82241cf864a455204cc00f01ce5c0c126980105160a9c04c81cf080d6006073800f2742032426081fcafff196caad852b0a295ff60078e4d28f95fee14b8c0e8acb1594260843eaf4b5e9417857f98b6222cc44d94710a7210fc24a939cafef16c49ce940517f95fd62b284bf087d5f8624f87e4aebb00c4bf055a78542569a126c24d2eb95fce10883ff041e100c188813e9ff7017c7fd55a78556569ab17c0251f0552be00794ae8b83039c04d447dac5e171c2e0847cae2b00acb8a57f18372053c17857ef902206e2bf6c2632fd70dc4a7a57e9916223dab17c4712c5e11ba2aac555089a10f2bf3c0251f1d04c60078130a95f5c0425c8b6d295d04c613e961d0262098abf2c4b916da5b0abf1c00f096e51f423686530cb2083c10993df09255f8618e97dcafbf0c749d857d788e25f5c23657dd81f6003cbbfc83510ae5dfc1155783801e130c5b79399056a03441e49782afb74e0411556d1801e12f4b6857d9ac9a544abebc4652cc253345b556c1864207a2a57d6c108e14bf603394aea29f4bf4089914eafab17343b3576580ce1274baf9764afa70d8439f57d1879207f2a01c49d28055f3e8f7811523015f3691985b1267d4f5607d800f04ce544c1b893d4adeb550c17853c38a8251c25b1d59727862d8c3b35657adea462299dd33b022604448cc533ba21a045489951c5a26a044c9445163a2c6044c08891c4a2c7458c08a9116a45b457c089933aa18741247e3929f2cae430a891d22d0226448a781c8b90a493bfe8988111232d20fe019888129b1090e77f82431e0620fc32257cb805e5dec24e889b28d5566e44d959aaf93007c82157c7a262044c93d57a981f60c74bd497b111661fec3e6938503560562be2d121022648aabd4c7d110b25ea2bddc01f2f75409ebe2902702224052be2c1150226) (ReplayFast.packedGroup 6 0x425418f98532db24062852d7e5043e445c8e991d7214a0c7c9d890fd0fa24aba88bc00f25a609fc1fc8405057e098a87ed70b222e429409890fca5fb130c97e935b267a4b5c95780212fca607c9198fe9300a43c29add14725fb4bf4b70933d8222004c969827f09020fe41ff95db289a0e0a97ed2fd234e3a8496952fd8132003cc0f8be9259a4b4c607911705564b46c21940f080d4b363268657259715bcb74475d801e51f425b97e307f20ffc238827f2bb61d741c152c9863e4ec2957c5230042003c459887f17fa547c2d0853908de10f42398441083d1d5e0098663001e439c969827f0ead48b67ac96d9210943f6815801f30a541768bb811123ad130e04c84c321fa4174333922d1e624cfc91993650b62150c9579384a45b3cc496b515f8a864abca8f505da0ba4cfc87392d304fe4f7479d505da2be43f4009800f20ba48b487352af863a613282ec03101f648cc033905d083a106c9a6528b8b5e07a4bf48508a2bf43f4261809922be4b2c8ff85430642004c79492cd289a4b228d5c02502f6055a8afd0fd0282130c04c8013001e457c08b91ab245b4b4c13f86630eaf194c32c864d1d6e099424581d10eae1a028d5c5b125ca0c842a19471276a22b41b888952dda4bf48b1c47520b1457e9028eb925a543f687790fd22be199c798933ea2bf0464873933ea1fb43bc29180fb001e43f43338f3124664d3423a90771e965b62798c00f25a63cc432c9616895b12b496b50fda1de148c08c84c3013203ec8af90e722c616c49a68bfd08ea22cc42c93652b160bcc87e821ca2c743bc08c923321cf004c00792d304fe439c240515f8a4603ec0079203269a11d48af92d304fe3adc723515f801e1aac82c512786f254349d993b8a1df5b84b8f92d304fe4f747494e85add646ac969827f27ba3a12873c6630ca6196410e8eb709161b6c34050718b6203ec813c8992982577a261c0990cde130c0a0981f001e46345f4957b1e6248cc99f90271fd13cc600792d304fe3cc2813c01b204d130e26190711d52003c5f481190cde607c009957b21ce09fc2408663043a1b6c33e50e7804219bc07d9233267e3fa4be6936100ce5fdcbb3849521e210fc0b595149d53472475492d2a0e341c408896e11d264b4a838d1c9022e4b4c13f93dd1d5d3e9e1fc83ff07060992798c6530cb23adcb4444c3801e02642b282a90cde607c07d942309863cc4010852324664cfc8788fe900463872798c66f2e163cc40888fa722be425400d802300ce4172798c66f23193a6e13f82188acb09fcb4740999d3605048a38098895b3c049694481a5a609fc1ff84032bf50a36c0f8fec81df195c8934099851a3a6c0a0866b0026003c04c941d20e22fbc24081172ff6460425684b50aca03bc7e18555224e196c23f846f0be2585c33d40ef9d36004c335941d230212d4077856522c6608400d90e68acb05042b240ef9d36050408b866b00262fbca0e8f3121de3f0c2aa80ef224f194c29897f2a1df19ac74d8013283a3cc474d801b0cd6609a798c141230212d42b2c11703a34b4ca6386530b9d03be33585552d8612d4256800f29cd02661468e9b028219ac0078481022e3cc400f801b20e2617c04c90ef208a3b847e182852a2e50fc2aa961d03a203bc1c1865b07fa159489382bea1df174c0a094c7022d02662e98141022e531c82297c725263b847e1961f06f216d4a1f8099251a0a5c85f849f101943560ef81b8a0e30a349a74f3189020a3433590d530be3cc4838916321de019c93d516386f24a4a877ce9b21cf03ec9049252a0e319acc2f8481051a3a6c877907100ce018cc0690e6a1df174c007837106f200e499e983904ce4d74c0682972fc243ba838c28d09024354798927b301a19acc2f828d1d3603ec0a0929328ea42fc2da97ee9e6319acc2f85d31d3603ec8389163245a48240338f3125a548b61b8803925a5458e77e92d2a0e319acc2f85d31d36050408b981f245a4a2c8b180671e6241c2945c371007241c2916c02b004a60347c6516381f61f3442b82ef05e6282286ace9b0282120408b828d0cd6004c07d8f43245a019ca0e935b06f24824968928b20e3003c5f4984322c51206be2828d8cd6004c86a801f003641c4a0e92af17de52bc8c0828d095a12d42aa952f09014abe009866b0cc61b1c9b1507181f641c486a841d08364d3400f8e9b0282045c3358013255e617c2e994c717de4a0a9a6c5b12aa24bf2957d363252a4f7487ec27d20ed435674d90710cd61bbc00986630d9a1b1c86a9181092a4d349b150d58cd6004c74d8141022e198c36386cd0ba643f495790d5298e4a0a957c66b0026198c36392af21fb43f49a4552f801e619a240ceed209a120432d54e797d661c41fd95a6a69b52bc009866327c6018c01581df0fca60d4c1b8297062a08ec9a654c7a5a60fe49699843307d4f8e8638e7925a54d6677d92d324a14356335806720ba00c4015866b0026198c36386ef21aa60349a6d83b1e124b4a86ad0c7303e4352957d2af204e3cec9699282a55f3f2c71c92d2851b0a347be50fd80ce4174018802b21fa6034971520980620c74b95517d901e2154bf85163940a503cc0e50278b62019c813414b85e2052c0dc505d8b624172893c66b2fe941c633580130cc61b1c91b4481850a1202146c00f09060a3282ec0fb0f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4c8cf4eb39e4a4ca496992729c3f17b470f4e8789365fda70fce1f0a6503be27f80ee989f00c48af87cc81df313c333866f01324c1c0779264989f48f404c800f1d0e000c00f802100364c1c952903f24d63efc8f4971d225e0a14a8b961d0a860dc4957926d0706313caa681df01ce42e2743ce870232416404c81170232499499e90e69d0f416491e8099002603ec0078e87256642c40a08117212a074493097e52302575c24a8eb3219a4a7c2d990b903be018c3f287c7052e2044bcd82669d6703ec0078f1b21725c54473926b1db63acc9335095a162050482c80990026003ca26928b2bae425488b9268a12b4164009944d2162050491e809924d24254969528ba0b2026494550b1a0b2026485892d32e394ace7439059247a026422c87572e3a050495e980d2566150ca38980b11654af607d92bd0a8651c4459971521714af607d90df2e2a5fe2959c459257a5fe2957c013289a49a2743c01320b2198c91e8099255e1b4c8f492d304fe4f7474352af8026513490c52a5a5a61d5cb998e48a47b004c04c905917de48f4009905917de507404c968d0282045c0e89268a53f4afc98b979921c10746969864d03a14a2e3ab9268a19b00c401592b32fca433291ec119090249a2893c29127b944762d8939c8f6f19743b9976d0ec2597c1fb87b6a1633a1c0888ea2a0b302649835049afda09927acd6710e99026604c81689de755ac9dc422589061a020b5c2852a2e079424187590d0105a69a792891e824b4a0afd7230fd604c6179823d27560bb2077d1171e61026688e8523004203bc098809901f6057c32e866725360c7c858912730a64a5494c929d21823bbc1b893b910ae22c45fe951f0b4216c429c90a524fa12d4779965482bf44742918021023203bc0988099002603ec0079059063e48f408b912730a647e4bf28f5900ce16c49a697f717fa11d424a88ab115a22cc21f938911e6203c42c853902be05a40b593d52b164ee437c80cb052e0bcc1b8872904260894132823d06de5d841418281209148f618f8021002647dca2691fb247a47d494591ed255e5f943e893b121554a2e18f80fb0b5e4a2c5fe8539115a22c421f88952fba12540038462a47b0c7c07d9783215600b4bee87cd2ffa01948f651f9a196513486350598a46008400980fb23f24a8c956944d25620de42d9950d27c222b44598769101e600c9e090c9209e5f9414292850d0211cc9a64ef3ae0211fc23d84b9275e2db477787730b8e3bcc82c865aa2bf150c8af51f386ba0cea8c6c3d70f59457e3fd88b12a9206ac284511d81de04c404c80fb2e3200c4bae87fb11624a6c2a195490a12547c8f881ab083a303a838c00f0ee63bbc1b8890b05e65d1c85240ef81de04c492a4ef3801e12e4b8093af08f65934b0b950301a13bbe009800f2eb6099a485c6eb0dce515cc2e40ef81de242a607c54306421f1cbbb87f910aa05640d6959283d30a14241867e81df04c404c81e901de0de460783210a863ca2607c5b30cde003c777980d181e432414b806303be2034a608c4e81df026409881e90cde03ec00780ef25623bcc95283210a86603460790cb052e018c0ef9759279e007c4289051296a564a077c141013204c40f481170cde004c07d800f0cc61b240778c0f052e41c419085432542447403181df2eb24f3c00f88512b260dc4a8b904ca23b04c4009866f0cc61b24c0693e3254141c6009866f0cc61b2495641e98cde05048c691f323ea47e41908543301a42ac83888f903d247dc5f291faa0e300ac07d88592b260dc4a8b9033003e5eb2485c66f0262026407d890b0a4641c4858929d06f216cca8688ad1166203c487885927820bc418a823b2ca24a6ca7f82ab253e4a9c82582852a2e0e0c3c096fd0cf942c609891f0a0e319bc09880131d3f198c36492989d031e04376490b813204c488e866f01f6003cc238e812d6a42c4c1483790b6641c43c895df0e9a3bfc29c890b122a237442c8eb305e2084410698591d3d42c6098866f17ca5a02740c66f001e4634c1c81111d013d66943928317cb004ca2644c391662ff2098c099098604c45f2923d2eba22c43fd831d006219bc0a0833f0cce445c07d8f590a86457caa485090b424ebc2188435097235ec858841503561f327acc0fb001e3d64b6c92412f4e421291ec4c30262199c337923c97cb130c09886670cde445c04c923d259600848e48be524664d94c2490f0a597130c09886670cde445cb70523da5ae445e9698b6d222d3c1e78392d325c14516016806321fb1f2c9d850d1a84a4f02852c773302a5db282ed389276141662ab844d889a10e23aec7730dd504c682e8141228e130cbf28099156e1d7482e8141214a4164018831d2162045c09890d103be018cc1a801f210a55243fd975ca1a300c407d8fff003e6002858c31d006203ec007923d21625f7c14c88330f8621541b882ed2dda0bcc10d823d2072007c02e8dc0a14b02649699117212b193484a5059a0ba02642618ab70eba5f9407d90a5228a4b94868920502620c842a19059003e5d62852c1410132003cc0f8be9259a303c15592d1022d417604c84c3156e1d7482e92fca12b195cc0f92caa0bb5f9407d821f222e4294088905d00424abc3e88859212a0c7c9dc958b06e20bcc9c8951aa12b4904c0190fea0bb003c82e970b1d2a) (ReplayFast.packedGroup 6 0x12062d88067021e0de4bfc881510b2052ca10447fa80e193c0ec442780625c0a15bd787055a0adcb3d415580e609fc132867f0cfa11fc432412980363f3a093c40b292503be26e8c4a8017049c90a8129024e055400580fb01de12049149657247247c4291853f090e547c90188ab115a4e3444a8afd084e48d43348be50519109e24d8427270e1044003845e890304a4093800b002658848f88f3124650c6e1d3831284831dcc34041298636090408c812702aa002c754812924650c6e8f88127824e0c6a094c00f04fe4b4c3ae8481267a098c20286970df1049e00582410252049c00788af26c63d2ca068be9097522be08c800f17d209fc2b284810df31dccb2f412781de04a400786ab05aa049c37c475d86a6120237cce5525a641da25dd6e306fe22ba1a9c27f05eb1dcc33e416b86065aba094c4ff0482046408b85230042002c00980fb212a05ac09496fb253614fca8f88ab11664e34baf8afd24fa4d34bfb8475092a126c86183530cd21be2094c12924a905ae94a82410a464254009800b023204a492a96fb253614fca8f88ad101e008417a84ff022e003c0b585a108e21be432e90c1253212ec33490708df3003cb428741002651348fc8eed0eb90d4e86296b9209505ae0b583530df2411a3aec2ad21611be69e083711dde52c48634353a07a4f041b88eef24b504a600582410a46008407d9095006a38740939047252a05ac93e4127806a13fc1208119022e148c01080fb00be06f4bd381292a961f1cbd882eb0a721fd418a93d7024e07740bc81748483055412042f58a7e00bc0318eac84e30cacb4b42258d921d720f7c00303a1078eb53966b0496573c13a8224833f47c413f923282ab067c0aa9214833f050427f914701f6067c2a081e302aa09c491c885711ee0c84ac986f905da0d4c1c382ff286223f439885870b064f120f1c1550016078c00996fb2405078e0cf80fb001e0c74138883510ae4e5a0cfc1ef02ab050407d84ff01de078c0cf82f502aa07460f180330a820744aa542f581f63a6417a419f81de078c00580132df60b540cf831a82ab017c0aa41ad8ff206b40ac41b5806606d2756c0fb001e1f3ca7788b327e53a6601985410642303c74381af0356550cac94e8780661504b3e938482ab003c08b815520c260b49324e8585e64eb2485d24f1df25b6482a48af8702101a243c53f090e141445588b3271221643c9958a90b751e40c3483f863a0bb43c982f089a3081c268479385e60bac10d823d276d13461048126890f14fc24393b88017002c8f88edb246512b610d821d04920a1a15bc333056e08ea077c0ef1d65125e102820902a5105676090668637499418bd3071e264b4a17bc4e3089251dc35942f5a5363d4c969936485ab12b492a4271910a22c4a6c8413292d08965f6840683df03bc90f41e3883a105c9e241d1882620fa005c00b253a3b6c9b341c1910a22c4a6c8415292d06d603388af2785067e01985412f51002e00592651db64c1a0aad06524d23c5cb6c400b836a09c41bc80fb0b662ff4459885905e222b4487874d077a0084866975f101e148c75682f727c204640aa81d1001e13fc88b81e30a7e1e443c981c100ce002c0cf934083c70de407d85b317fa22cc42c82f1115a243c3a683bd101e4f0429193e10ed23ab417a82f3023205540e8821f219a13fc11283292fee219c24d892b27d906d60da83790b662ff4456880f278203ec29193e10ed20744866911703c63a1c74c41b59d5e05560e8821f219a03ec27f8141022e04641bc85b30a824e14459885905de22aca1a8155006645d4456890f101e3ca418d83171f4e06d20f1d15f1db64d8a0e8c2d5219a078c24b837901f616cc5fe88b310b20bc4456890f0e9a0ef440793c100424334baf852327c21da475682f705e6046416a81d103c6003c27f84d110b614fc3c981c100ce002c91e819f892a067a0e0c3790b665dd40db81ef03822094430c9190ee1216e92e8edb25c9134608c90cd002613fc37785ab044a3a1c78344979d0a614216ad0cd0b660de4268803503a203ec27f8271023200842918bfd1d5a4f8470e88b305e61da48ba8225801e0b54112922d2545089676d9285044a413a16ac00f0d8e242c70f4271a19a078c120d0ef2e31078e1bc85b301f613fc0a08fa70a8200ccba78117270a3ca408c88ab115a22cc18b831b101e243c42c917505de03eca1a81550a8216cc0dad4f30e961ebc1c982ff10b621844319431286e1f5c41e8845103e21cc46481b7036a018c0f193eb2c464ffc13884970d1a1a1c22280df04820b528bac01f2f713abe75781112d023b6c8ba523da6b24b1a8c0d44927d53a669538edb26e5074686681d11d323c2492d92d325c53a661bc85b301f600d475781111d3200842918bfd1c3a3ab49f088ad05e61da440793c122be1204bf5821ca2bf4a84941822520993a66b408e9925a645d2783cf0724b1074627f8141022e43341bc85b32e9e496c0e892e2844b0a141125117801e0a4c157866904ce3c6c11d50cda19a03bc994463f8d8e18fa858c00f2161439ea3d81e4a19b3b6c84a50b1adee584a84ac0ef24e53e9e19097529e370f141c14edb801e4b4c13f8fa69c3f3ccc99f92d324f9067e9d7969d282a387c2f785cf0c3a30040d4819f1b6e51445c64ea99d52466a757d1d51d5e)) (q (ReplayFast.packedGroup 6 0x3d142918e96811b02349f98097074a0eb437586ed0d8e167cadc4097811a025c0e993f2812f080c04b8207040a01ac588894900292c460358b110406025c9ff866100294ffeb7886ea9623080c046835f040e0814187883d080e2f0c1e6825f03a62c4212fc06b04fa097a9f9c207040a2c465818b091207103c582483d84ea1cc61278218812f0d7c007815d1636025c18781e312b60ce45e183cd04cd025e37486cb022d02361af864107da0fa41038205006e4ffc0ae81971636193c046804927e62bdc3988b10811b02349ff815d001e081c1058205134e015404b88ff04c51cc63988903107a09129ffc207041608149ff806b002a25240498934a7ff2fa41038205091a4ffc27a848b0bfa17ec4a4946d29ae49d433e53ff840e082c10297bd134d02361af820b040a1104025804f09e22c0c49a964b0bfa057400a8be9011a122a9f9c09303a947ce1e791f2a7c30ea420382df27c14f8e1278407075208729f0c2e100a1125ea9b8496a7ab19bcc0f53cf8a5648b25e1c35b17854f1608687cca7871dccbb687610c3617b42e648e1a9d61e4447053b385725bda9d6c1892e414eae10e821905e608f4a405397826e04ec2fc81d8a72301bcbc18014a70f17b430d865aa6f704d40cb50d580c6041486a4151856605429aec6692d221aa29add35923f647bc2d791eca6b350cc2da85b324f54d3626596770c4e56a4a0552d580e65b8a906c2e7043147fe8ff92d5240216d496151ffa41a16cc2d791fea41b61a4906515fa8ae457a99ec5ef08ca174297ec07304c523863a6891111c14b3696685d2a5c719dcac248dd91262374a7552cd8b9e17bcb4e52cb85c2024414a52c78d8a1ab291ec24724794af606492b3af860332952c38725494abe2ff81d890d721ac49847b98f7217fca8b81d8a54f17f40ec52a5869e21c294fc13303ad4a2e31380c103f549d617480f4a47b09d410c522d8d96146a4a9c2ed10a24e344a951f9879a0b74203517d8b361cda8bac6c90dd61b942cd83670e79457e2c695f0a28f17b42c686170cb5445e030847508c143be1ad83610dcd43362cf836d0e79430e2d99854a163017487e5095a7ee544283fc66b17dd41e6186821a83a304240e8507185e64196b028dc0a0ab20d442b983304554106335929a9fbf221c45994189f8f0434a144fa78cda569a78bc6d12ffd3bbeb35953a9d33184ca544dc58c1a3712743c10d269938f6032940286471ed419147e380ca1f8a6d6c7af1b5935d6205951897af1b4471e48ab880235d23ecc7b10fb11556206951884ef19ac2aa41ef8cd259420dac06b04ed06b65e08bd683571fbc070414d829a043c0f781ab181e05340878e99036a4d140d682b721d106b6087814d036a0a9460780330a82002c03181df0f82594ca1a851f0a465e148ae934302f20c3409d41ab8356006c010801f054a05340d68f012286415c7e992d70fd65c8c1488251049e0c1cb0e84068357303c0a6810f036a06ac96242a5981e05340198541054a3a1c00f904724fa4f0c455938d270e4a5cb0f92949d0f303c0a6810f036a49f215bc06f056d313ea2d9046854b05340d69254829b0a94204814d0036008400f800b189e19bc00a8f1700d63ddc72a90172b820aac150825b2a75313e15284090016516c6274131863a09fc10e81310431313e1528409001651b4777814d003e000c000810f189e41b4743831d0b62077c3f197a520f20de4333907f289a41ea7a5c2970e2d3c5e15284090016516c78b4f31854e3f1a78bc14d1e0f007c8234eef854a3ab6204890b8016528a355c01b1f890a96152814d0036007c939890b0cbe0044c0f86ab1ee1242e005945b20d123de1578669046d1206a8a978729620adc1e29530854b0a940a6801f021e1204035827d2dda098c1b882972bd6242a240c14d003e41a2152c14d003e0004087924f20820c7415392748383102ca0e41a9adbe1aa20a8c2a5080d0536607814d035207047608eb302a219bc47b802b21e907060d4866f02a2019c2408ead00163abc0879371038243e276dc2e728453ab60d4866f081250740d481510cde12042048eac9d831b244ba4151835205447604eb397823aca760c10f268a3ccc2a183212eb243a4759c06f300d3abe204946c835306a4757802b06e53abe20481a91d5e002ca3690ce9d5f00c41b94ead97de4dba0d4d2c502a206a49a2415182a222bc3358409283a4d1a0a8c409001651b4874414d82a23ab4757814d06e2043c997854306425d64a5890e29d5f303c98e4ead82a24cbc0d492c0915b1dcc3af4151981e4c749398373006200949608fdf0cda607a0a6c5b100ce043c0a6872f0f8a45f43e3414d8b62019c087814d0372203c42988ad05e20544a38414d829a59fa743d45b1ff90ade33682ad17825c4c15b4c4fa8b6415a607c00b17d301cc205801490bb09fc9ee4373821e387420c93a6838300ac607415f863a057a0d7c0310f960c749049831045506b60d5801b0042043c18e81c1106a215c9c193b705e20bb41628373069e091442e8838835700cc2a0810f063a06b474381af03565bd20d6c31d0066150408787c72eee06b490448f7a8425fe2457c10f30ad1d7603586aa8353150c0878031189e303c42b9593035206bca1a88ab27091be613f937a8353043c01895490352303a25dc4090029) (q (ReplayFast.packedGroup 6 0x5c411b895a825f0814104820b1316202c527812f2b6a194427a81d907520eb43418e751e6a127c24e8f571ca23c9a097c2050412082c4c5880b009a5324b9083fd28ba076452a85fd0bfe293434181c2825b03b4074806f00d601cc007808d0412082c1e796e703fe191c325861d0c4e56cc0ec95b107fa0eb407a89a30ec6014c4d0899b132a1d1ca088f3d08b62662076c0e900de01ac039808d0412081c1058205144226241e796e703fe202c51f86470c9618743138a3b01ea28e4519868705b61ab479c845b091628c2074c2070412082c04680e9131224f409780ed079e190c1f683df0c6605740968167251607e40fe8a33014602fc30e8629144e28e49d78a3f0d1a123c14e8a31109a116c44784a882bb039c137412d81da081c104808d01d224f41378207041224f4a3640e981da0574096816701d104b61e781f903fa039c05f86472b5e099a074c15d01da0f3c046820303b604b41cf81d303b24e5c3238bc301d207fa0edc0ed02ba04bc1e7808d0412039c04981ff04de1874313840b1282251c4a181c388b63cd2096c3cf04ce0b6c05f94c900ae0d74096415d811a082410580ed12660f3c0ae81db1342070c097820300a200541ae816703fa18a431380cd2ec20e7cb4183ad03c23d6a0edc3cf0c3a52740fe41c3811a03b41e78209041624cc122415d81da0f3c046820300a20d749f0412f811a03b41e7812f2a2e099c132828305ae080c203835d02ba014405f94d70ca2192c0ed93ad0401057616b8209040e082c4c480bf29920572097c0ed011a08241038203041604bc141828504f22f0c15181c313110a8e1e781d92f6e56c432395c30275070e07683cf025e0a0c12c808d07da0f7c3198209040e24f4513826f01460304519801502ce07f41c186290e8228fc346884b0f2d05761038209145e59e44dc8a37146610e4588412f81da0f3c0468209040e098c097815d017e070c49e826f879e0916a4e81f8838702fc1e7944f03f207fc1ae81670c965accb88801482bb02341f683e907ca0824103820b006e26244c7944f06ba26341368843026720ec122412f8412081c10582db054624cc4c481f903fe2ffc323945081db0234104820b040a262c099815d025e03b4104808d040e0814510839f0406513c5e1836106ba291c52c8a410386290c12c8a450412081452c8a470c8618ec1f683e9006e091441c883b123223ac46888cd14b619d452b41c38412081c1028a21073e18ec1f683e504da211448f88d1255e296a076c209011a081c1028a21073e082c4c586430c760fb41f483e504060c5401b807501ce03b40498091287e513c5e18a4d14860a5c1ae972304de29044238843114220ec7318479047e00b4032822b27f202da0aec209011a081c1028a2102660e7c0e1815d254e29320aec08d02660814104820714420e7c105898b0406057452182e12596513c5e196ae82bb11cc0468133040a08240e1820b131609a413196d72d3a057479a41c38412081c1028a21073e082c4c5820301da0244a278bc306ba085c774415d88ea395a099c1330416023410282091316080c1038a210256190431d83e907ca545c132812d06c20d6c52c82f70e8205740e18a5a85ef08141048a4714b2081c51086410c760fa417b8a5b11a2560448e42f787521ee20aec209040e081451083a9255d04ce1048205011a080c1038a210416262c0958265025a0ea4965835b2d5d04ae1e6966e811b080c046815d02560fcc1fb96cd079a0f141e882670c82081c102803700d601bc099880b137203d4356865103b22c0c5878b0715f62c543448f391cee127417b4133840e082c10289a728ba07644e085fd0bfe07844de87631e7a11d472d412b840602340ae818906be081c105820502560e944d3813304b60ea420382df03a904ce046820b040605741028207074a269c099806f00d6016c1af842527c6085a212c08d03120c5474e8eb51cc63904082802b003e125a1d2c06f00d602340c4835f0092202c19c81d50542096c07a8eef09ea19fc77441d586720cf433682368257080c046815d06be081c10582050256252449a812d289e04be17082db04c504b6133826505b60ea4203412b840602340ae818906be081c1058205062a075400a812d01f6044c097812b067a269c5818b090cda012411b97871f4e0e94212828129ae13d44814425840e0814aed82172d064d6c2e98b0c874b08141b8839d06fe085c7788ed91d6a398c76f80630b665e920eac08d03125afa0aec189079e07e41e7818906be01bc0ae92b3055a0ce2046c08d079e2f7c0b0864903f9057603780bf01d25372046d4c506be081c1028037011a147c2cc819702ba2fa41d28049009607544a48b0b16062bdca36801500b601ac34585f906e21fcc212480b89f649d23f9c6430c8218ec1f683e90c66081c102803716c2394c7488e7104863b2400e802d1015109610282070fe610947298e911d920074405c0ff27ad1fce10382051d123af472580ff0362007440587f309a12c462118f228d1701ac10382051616190412d82e129ae2bec4dc84fb160e2c3c211868b05ed17e610382051616190413082db2dae03d421c8b0709f6108c5878e6b1e3a127c17b41d58bf2075403580ed0122513c13243a5840e082c1028935134e00542fc806b03a902360468f4e812f) (ReplayFast.packedGroup 6 0x14c220883728da03ec26380c9052e5d3424a88a108d25d7418e825911624f2c01c87191e5d190e0768213041a2eb405282111206190cba5823d00a6110475188eb1ded190e0768213041a2eb42018405042210245b6805128da094c3ab864292072334468c4092839233641b941c88d311a4450c0a51d4a228446693d288d300c4468904881db084c1068bad08d203b45b680c91dca223c78080250426083c9ef829708123ccc72a8061002e240c41a89350455240e0129558911f029420183ff080a0fe475540ed814a100c1ff840507f203b475548378816131a076c641111e20dc2348213041a2eb4052840307f203b419c893c81db029420183f90a720ce4109820f01da3b949ef8903126b0c74789490380523bdc75c8e47020e005c02f944a9143029445048cd814a5d4449a8ea6906f11a4109820d175a029420183f906723c3c0528ea51df20c7432080ec8e3316840528ea50b923c8475f8543270911a60528e29041a11a47158213175a38b4717831d0e3216842e488371c65131e3268213041a196406584c7019120de0528e290062084c10680cb0192125414b822b28024e7238cc0a51c52084c1068bad1c5a38bc18e8e2b020a00c401c837129ea0322234c0a51c52084c1068bad1c5a00c420183f9042238d4084846900720dc419c8e2f1c560c7417888590e3238cc5b68e310a823f7a38cc10905e2215c45880670b6251c4bd28145155511a62d08e35042608345d68e2d014a38a432686531c5617345b68e3108d20dc4ba78e2e88d302947148b6d1c621504109820d175a38b42d0803104ce0a5c38c846904551c660528e29063a38ba341c05f2a7d011e48180468c7700d43e58b70898f0ad426345fd81fe4f62234c82f270910ae07f80210f9d02960528f12823f2cac5128121166503b632b84030cb2101422a82552e51029607680a51b8e3c92076c6590cae02946e3844f01da19042158e4d022a0834107821102e214e428581390c76047c341944a823f029408a820d042205c42b186590cae371c22780ed08d2047a215c0a51b8e195c32c844f01da0ffc01c83f9014a04541c195570ac611a43688dc7081a193432c842b00e64ebc4da84cf109a098c35186628a0f1b442068932885702941fc83ff00720e0c368840d022a555c2b184690856198a234c0a5022a100c109820d07f208445d69572885702946e386410cb2195c227811507f20ffc01c83832aae158c29c83710c9a100c10682110992047c215888310aa55cc0528115041a08440b78233062a17f4178810b1cc1047e014802f1c4503b6109821100a502967a880a5084211a408f820d04222524234816f02e21c6c0e0820d04222524234816f02e21c6438d83370cb2195c0528421089e1b24326820f0ca61734a26875f00221dcc283864101da25344bf81a31d99141e32686530b9a00e41b88211041a05c429c816f062a02944a18837119a4ed2234c00b1e810296234800b014a3c9208fc6570c9a0834108856b02e1029605284092bd219bca268948814b02940888958814b3a4c76784690426083c4a08eed1e5602940de93df1cb1029677686530cae14d40878213041a083c20283f90422148c4d98b09146a047c05285a10b623cec5b693df275e39e472c84b70152035459e8e392cd60afa052c20f041a2c2410989b30c9a194c5c785071c9a17344598b6d0f9e029473c494187fe100c18986530cae14d42918940928f55ac1774941841a083c5a48bc7034606849de4469841a08447908469062a02640b7446988d23a3404c8f470ec63b82234c9471282040404c8f470812005402d8bc11cde256c17682f308d1256e010810110ae1f340118ee12cd638d2234c6530cae046429981010c9a100c32c82f106e23b8401c966b0e7a5bfc37686e908d21d542e549598cae194c298820f042204e24a4c64d1de9251e04c95e892870834108816f02e20c5419b85390ad23bf47908837842608440288053047a110441b4941841a084497b856902e124f61068211127a2a84525814f157d24f649e8d7b028a2f3a49ec14702862fd249ac5410a8e3d22499c6690cc5240e3ee87c091d73c3c7a68f1891a30c741928f18919b3bec77e85b11d7122867588ea1063e3a8a447c6570cb211523dcc40307fe10141fc87b8909b196432996d51dc9212e1428eea90730414c2a47fd8d9a57723f9c10921851ee673780831c9d1d8e18695548e8f010c4ce45fd842608342fe468b8cae084c32c8211061a5554029800b0226113c04c8f108d07042c0808e7c884f041c213464380163d0a320ce37088a3c9231dc01b004238922fecbbd0bfa18ce4f680b5137517f6109820d274517e62d08371007112ae1b584a985be095224bc61f0add10be2cb952c884b0f7c0cb43ed8ffa10aa1f4c73d2c92165c28c43e58f0e5b949e7878a87bf164c2cc8518874b16649bd42f78b1a17dc32d41fb879e05cc0fd42a3874e1e2214ec6110f5e0b4c343943a84df05cc0fe424589d2122c24685fb0cf9080e22d85db10ee231c2dd41e1884612aa0edc6870d6a57143cb41d380da00520e1d39703a50576279848a825f1b2c375412d8a0216e2076c959002903a604992a6811b08241058205011a03a4007807300d601bc076812d131604bc27789b92dae56d41fe82e503b2191c264842f0862)))) (q (q (ReplayFast.packedGroup 6 0x15dc3248655041214e40d3811b023a326c6478c971922327430181a50b2e1ed43228879193e2084a3787d511160d640e5890100ea262c0c285470891069e2bb86550a8a202401b81a719c626843da80f701f201d4625860f0c162eec0608cd2834f00dc2bb86550412180c4ca8b390c8a01d441080f92912069c4ec499582f21ed465a8ce9034a165c09f8e7e901315dc10488090c06265432287b507d632d40d294a6932b2084a379489030e0d4464748098aee19241048cb31936330c67183510f6a529c0c381a1100a51bc5d987d71b4607fc66980a30182278c394c2d301c515162bb82090f660d643948187100e200c48288790c06330c480854510111ca63d987290a7215dc3248655006e262c03a8c4b1672183c3058bbb1342334c06080f69317082401b80f9131626544d085df0c06269c3d9887727ce26dc08d8c91007e275a4dbc91b028205140e481fd1765269e663803f13cd2686661803f13c526564ca8cc509ce276a4cac03f09c627924c5ccc1007e27824bbc6192ca9256e3378b6b2a1618641ff41c3801e062409b808b0752070a4acc02d2a8e077c9fd420d82e205dc2cc820c929f00c411593db02b1237624f88dd08c525364268be8929304440c4817083af17fc1d681d692871b34be0436387f60d8c9cb4941821e019424e9522927b003c066493589d613dca33490992ee198a01cc039302d054601c815085ef00e417b4903807247e2475c03922bd233601c92d4914300e49c3488f8072451a440c039178512b601c84ac90fb00e4968484d80724b4a425c0392fad20de01c8f1688fb00e423e480f80724fa23dcc0391ea90a2e01c828a8ec700e4502428780720a1a38dc0392dc50a2601c82888d1700e4bb0465b8072533232cc0392cf5195e01c96728ca700e4608464d80725b0a321c03917d5190601c96128c7700e448445f98072556a203c0392985101601c9460880700e443e43ff8072196a1fcc039080d0eee2d7817c868301c41dd42a58f5e0ef4a4d4095812a5df2109ce0b1c1a1d146dc421180ca127401788812c21083e29f8c08841b0d7c0cd41b38f9a215cac941b1ad2a1724007847082ab1274a3540a58da2145204dc49b29f900e64478ecb020a06c401c8155090602945b68e4d1caa39cc00f809b037a3a4c01c884d1ea24f747724155807219643298154814b00e432c8653014a0556ba08492824b30343fa8124814b3c947658e4d111e00cc0d880390906041442680a5003e006c7218e212cd639240aa8e46814b223c01981b10072120c0828e55014a512c44781050f8e1fd40d940a5911e041401987c70fea196432b844f0a72151c7a980a50367190401c884d1ea2104c772868b1d263a1410e40a58362102c44780a508060fe449e8f510c7e0ce20d8c039109a194c32c848b00d63ada0aac31d275503b633395188137223c01587c7102206c201cc039003e1c6a01cc09b007226d4b4e80ed0b4239342e4849502aa303c7374155911e0554039840307fe10141fc802b03661f3c7638887041a59a475f420d87f20ffc20184051d5a3b1a0d9c83927021f9201ccecb0136223c0528403041a083c1fc8211020a18ec38d805f0f8a203c0768039036611d415282131cbe06f44a78b05146239e40a28143289a2e045ab97310681084e23a888f041a083c0ef8213160a190c0de827f1d2906ce02f888f020a3a2c73681bd0363077c0d885f903650a96732888f041a083c0ef8b05037a3a0a01cc71b013600e47a842138426083410782a5160a01e44de42a584260834107807f00fa269a01cc039054a090479b42a59dba09fc79b40398d9203b403a888f020a195c20183ff080a11d441b82690ec60a543b98039022614bc2aa85190dca1c2439e403981da223c32686530b9a00e41b88ee1054a16c441c8e688ec71d8c345811300161ee471a483784824f74775471b8426083c38d93df1ca91c6e109820f1c8a212c050463b813603b4447802b004a00c431d8e6686831c6c1a047578b6a20e238cc0712df11a8e2a194688c87084c106820f176e2be403d89b6836700ac0ef81b28c77388cb358ee4898f42543e2409b87f20ffc1c1864d0ca600e42e8951b052e5a7424a80731c9a223c109820d0422131c75d81050136007c3f28e69175a2db477b8f0f2f2218ec2208445047a0164717409b8426083c04d8e48898f0fe41ff83830c9a194c01c85d12a360a5caed969d092a39342d08949111e029420186430d96131c351883706725d0c71f87571c8e0de438c831d083635ba41bc6cb0c9a084c1068659175a0abc4ba84ce8d470a5c3268659080a0fe400f8719156e1a8ca5584ce8e33223c0838213041a2eb4a7c8f0504fe3b52263c88f020e5a7424a8213041a3b44ba18e5d003e1f94263464387f20ffc1c1864d0ca600e42e8969d0c861c623abc88f1c7e611471d4719ae863962321c88f020e0fe41ff83830c9a194c01c85d12a360a5c24a8e4d0426083400f8ecf1ec21f941bc8e7924122eb478444c79cf62eb4a7c8f0c81db01bc076443182362af20aac109020a3b12076c213042203b4ba68155098e10c402944c784265d2407641558aaa190c0aa846988120264a3641558c86084c10680ed01920ad432c84050d862eb4201974b106e131c4668253289a2adc0aa8f0501da084c108820d175a) (ReplayFast.packedGroup 6 0x323c64d81a50142275c03d84e1156e04fc8044ab7956e2bfe0cc819b022204f255bc037009e03941678c16911304645b6819b15fe00dc0258c1713ae01ec27082cf01c9209e0e581c900f604645b689d70096066a400c5950b3a2db2287c3ab074e20940e38c950742323c1da83ad165606843d9820712c60e141fe85d70c6a17942f485df192e324c64d861908ca223c1ff8c990b32165453a8c91028a0d640f588271046200c4388ab7006e00fc02189d7182e03e407b808901860054641850f0592172c64e87551002198a412c3ab07420e9c64783b5075a2cac0d083f30c9620942f485df1926326c27a84f309d2275c64e8c95015607b441488ed2e361a143438ca30ea21eaa412c4d307560e841d38c8f075a2cac0d087b3040e0fec1c2882b1112209441193e7109e07242c3857d0b1604646488c9914ea13c4a598b0f192522262698651191e0ed40d087b3040e07b444493e710ee161c2be8c911932101c27c8c950156275a444cc8f076a06840f681eb0056134c3d983850396072402e8119003a03f4054800d14ea1f7c11180d713ae538427c8411192120ae64781a10f66081c1c28c970b0621dc32293e70fb6072408c80a916d9071e1d583a1074e323c1da83ad165606843d98207070a0ff40e38c99111220ac40b93e7286e208c46281ed014602ac4eb80f7006e2eac64b858311b621dc53a84d7009632425d5c3ab07420e9c64783b5075a2cac0d0888f05ee326c3108ca311ff1d243cb849f0b7522261d383ab038e32641d68b2b0bca22242c68c9690570e9c1d581c719320e8464783b5075a2cac0d087b3040e0fec1c281c9023220ac64b8b6d0b0652cc054814111fe2c544eb482b874e0eac0e38c990742323c1da83ad165606843d983fb070a17dc447858d05ee326c3108ca31056162c53a94b3028215745dd482b87560e841d38c8f0e920ed41d68b2b0342081c1c283fd105626543cb8c930d0a1a1c64e888d8ce61b020e3c3ab07420e9c64783b5075a2cac0d087b3040e0fec1c283fd0afa071c411888d109e136426a8bb696372c6c649488d87fa0e141fd83a707560eb459583a1191e06841da81c7104e23042be83f30bca177c64b8c9b111219242cc859514ea32440a284230a9e1bbc3788ca30ea21ea2444c3ab074e0eb459585df1936175c5e083fe838f15f43d9820703da07ac05180ab028205144eb8a7501ea03dc03a80370096324426b84230892222444693e7119e071c2f281192b0e325a415c207125224bc9f3882b11ae072c0f684db00ea028c5d54bc187560e841d38c8f076a0eb459581a1070a0ff430b861b1932328c3788bc127da24a449793e7105607b40f580a3015605040a7814513ae323453a80f52ace01d408c81c697830eac1d383fd0d0a1a1c3618c9c89330ffc300814109322ec40d083b503d6209c41588c1125e2f0c64a8bc109fe157408a8c990a3a15f42a688a10de2328a5e1c6010c4a186430f8ca3193632643a486f10f292f061ff860103d620ac4978bbb0bbe326c44788a11932328c37893ed0d0a1a1c3608c9c97775cec08c853289331ecc300820703e6187431486270c462ee464d8ca3192a32642ef83b70e9215f437890b524961e54b16892f244e126446b473b8dba1cea587c14107560e841d38c8f076a07ac41293e70fb6208c32a84d30ca20eb45958207070a17a4b9d81cb023201ec4eb84fb09f213bc64e8c91192a1ed46d1884f1932161c2c48c9f14ea1b7458785630a692ee60d081a51762326c5d3c61d03fd23fe1c2882527ce072c03a87db10460eac1d381230a3e2db408c83fb07fa23fc0cd804b192216045dc86450f6a327427d8ba70bf619cc2494bb987560e9c1fe84dd09c62ede6498bb3993a2c6e339958891ff19542cf859d0b2603e464f8c91193201243d98c171b460d5c64a88712dae0b1464140a9991e0ed40d0820507f60e141fe81eb03da05040518197032a2c6ca5986550aee167464f8c9919221ecc0a78c8d0152275c02480f5182e01d41ab81cb1036207c41087d507e2368c39682c5192a1bbc3788c832b76328a054c7b3191e0ed40d08205070a02a42728c8310ee4f9c0e580d710f60d5c47f8c16975f137443b93e7039601d403d8bab81ea275a5d3cb6d0246324c41293e7039601d407c804b081e32425b6cb3d14ea047464b4b3d8246046c53e4b3981520b1c0714b15840a136c055861329192c4631481fc812b13d404a4b0f8b3e0db439d4a418dee1e520a1ca41028629bc0a78a648287050c0a28c4894832eac5208147174d078630581e0961b08242c588d6960f17b4582c50b0b9d2c0e382964895f71ed41db86870e8a1844392472989ce1ca24e0c35113812be627a849295ef222c2244a598242296255bc1450309296627283512bb117762ee877094af0e6c1e383f894ab043c0869210949b0abc133866903de0f143204a47879a00e2522c10d28d1290e02f97be9477006c00f8f6a946701bc0f880c704ce5a4c1c14a27a90a564a502c31d063e44624f3c6230ad5279663985e118c9278e082921a83f707ec0ff49d9af1a4a3a4e0c121030d26f608782ee93731a143cb49b787e2207c0e449a7808203924d0c6030a0215e47818878932b181426a8202931715fc43b480981ee202406080c3175d20265dc80bf19111516164972c834f)) (q (ReplayFast.packedGroup 6 0xff43238649063201dc64980d901421ebc65184050c36325464d845b08d63b0a06cc64907560e9c1fd85810b0e325c64f80a78dba1cfa050c4dd063218041038baf0c8a028c3ed8ab71762187431486271936328c64a8749040501de1d383ab0742323c1d68b2b063219243008647009a3244103838507fa01dc4eb80a117620ed4053893101b2036c32284d709c6325464e84050c3219cc6518c9b0d821d244dc40db874e0eac1fe87b503f10366324860107560e841d38c8f07f616042c3857b192e327c64c873b0c2e18843778c9b19461d243ca40a7870a0ff441087db03962adc03a80a301e9028618c82070c3a18a431386231936328c64a8c990e921ebc1db8da310da0df203bc3a707560e8464783ad16560c64300804d1922081c1fd838509ca01dc0508a750b12029c5d886290c4e188c6518c9519321ebc2118af710f1029e32486010c8e0ed405380ab192a101430f8ca319321ebc0a295d0814f07b441488230fae213c1f780e281430e141d683ab074e2cac1d08c8f0632013464880a1039204641fd807709ca180410383fd01b22ec405480a7048620a206cc6490c021874314862317be326c6518c99191a1d243d783b70af6525452040a789ca19243008647040e02ac0548c951046101430f8ca319321ebc2bd884e814313946478b2b063219243008647040e205c41080dd286e23141638bb101563254202861f194632643d7857b0c8901de6478b2b063219243008037007e29d4a03819b028204640e4881701ba50dc41188c5058e2ec41da81ea809b0eb41d583a716560e8464783fb070a028402689d701b60ffc18c82f90392072c08c807500f6324c03b803703362db4af28781092501de1c283a707560e8464783ad1656081c050804d13ae036c1ff831905f207240e5807700f6324c053860107fa03646518629080a2ec464a83b503da136c41487d70e522ce464e8c830d36223206cc385074e0eac1d08c8f075a2cac10380a1009a275c06d83ff06320be40e481cb00ee01ec64980a70c021ebc06c861d0c32196c5d88c9519325cd40e384db1046327c42785790afe325c1bdca750dba2d4a06cc385074e0eac1d08c8f075a2cac10380a1009a275c06d83ff06320be40e481cb00ee01ec64980a700ea180464d874901b216ec22c848f0f021dec92440d987560e841d38c8f076e0ff446588a70fe224bc3948797193a1a1444640a7803a01d41ff860101b2101c5d8861d0c52189c3118c9b1946325464c83b70e92029c1d988cb114e21b4497837b14825cba203c3ff0c020ed40558c95080e101430c8c991946326c3d787490766232c46288a70fb6213c49781eb0a7a1e521d9c5b90b76140422c9411192d0be66478b2b07fe0c643008817286e208c46280dd058e2ec41da80ab03d6325420384050c3232646518c9b0e921e542a185b8858f180430e86290c4e326c6518c95076e23fa06ec817118a208ca1b8821191e2cac18c8601040e2bfc64c8ab71762187431486271936328c64a87af076e1d243ca84db0b7214ec32240db874e0eac02689d7075a2cac1d08c8f070a0ff41f986490aee166c2c7859d1002327c64c8a7506b2037405180db290e061c03d88051926090e3eb872903f332740ccc6730d8903765dc81c91036200c0c188d5028208045d840db874e0eac2ce8a750b36327c1ac87b30b1e32641d68b2b100215dc32482070742323c1fd838507fa0fcc051819900f6036c06e8c9303f20724a4481a119362ec40fe81411236182c3068c9519461d4499e41f99036207c9f3880307e221dc46a83b30c162ec464180c7192906662ce8a75007a305c01b859b193e0d642c78c99100215dc0e688171036207442488030fae060ca478147193a3234a2982552d52320c10f868507660b1c14f404d875a0eac1d38b2b040e0e846478963070a0ff41f9819914ea07e432485770b36163c4008c9f19321ecc1ac804d006e03e407b8075039a206c40f8821100623545d880bf0182320c64a85450c16327432284d5163501361ac87b3294e521c0d0807517722ec407c80bf03fa01346418141182e0ecc16282f883f30e9c1d58963033229d405083ad16560e841c283fd07fe07e4a6480f9014600dc0268c1706aa126408c824316d912666478b2b0632529c0e4857f102e32644118afe863306840d28bb10c3a326a121c3ab074e0ff40fc80f9009a305c01b94c90142258c0cc8a75111214dc1d383a101420ffc1d683ab1656081c64783fb070a0ff41f987770f021b7436c8c9f09261264649858b0f660d54300844f0d8a13042ad8c9d16d6137c1688339048633fc18c8c8c9113028429941f981420ffc1d383ab12c6066453a8075111200dc02680e7182e0d541d583a7070a0eb459588e3192e0e8464783f31772072c40b881b286e208c4628803161e2ec431181f9193205042bf8184961f18041d583a1074e323c1da81eb03da051464c861f17563252444c3fd111203da57fc601191e188c30b8bb10e1e2ade1da81ec911301a41d583ad282e027a0ccc3fb07fa1674025819901f2066c07b8111271d02861d683ab074e2cac1d08c8f07f60e141fe864f0bf617dc2f88c9319360694413881b103a200c3eb80a11112012c57f48899656325c53a888901f203dc034809e911300dc0268891182d02865958c931112) (q (ReplayFast.packedGroup 6 0x29c65181a50bbe1944103896309f213bc6488c950b0e116c4278995118a1d042db87ab0f5213fc33294db0a69031e3da820700f6072cafa93e7014621dcbb5858b14e9030e2ef8207023252249f388770afa162c64c8a7502c607f2053c3ab07420e9c64783ad1656028464d81a50bbe00ec32a865107f60edc3a48607014e327c36e873b0dde1e5449493e7118e52242dc8119017f13fc29a40a78c0e0eac1d083a7191e1d241db83ad1656177c3da803b09a6081c1fd838507e620945d880a7023202fc49788d7161a15f453a81eb193102fe3ca87970de21bcc34386891932323464a8c83018e59e2053c6070e920edc2ef84d3040e522406193e70f2a21dc37786f30b16323453a81610679028601d86550ca20eb41d583a716560e846478077193e02843a087770ea2328c1db80bf192617a405395cb1931030e2f484d3040e24a449793e711ae52f42c389d709f2324205fc4d309ea13a44eb8c9505a618440ed40a187560e9c03b8c9f0076192c269865107e6028427a84f109d2275c6488c9505a6161c05f878508f61adc2e588e909fe142c45f8c990846182c2a486ef0de21ea465140bf87560e9c03b8c9f0076028427a89d705a613a464a864b09a60eb459582070742323c4b183fb070a0fcc2d694db19460edc3088687104a4f945d8834d06ae0d646468c1714ea0584118833881430eac1d380770076192c32883ad1656324c2f480a1160a0eac1d38c9f0076192c4b183f31932029c2d68ca2814f15f43da803b09a60eb41d583a71656081c12140a187561ac401d86510cfe1e1203bc03b0caa0fec053404d89d2325201dc3a707560eb459583fb009a179464b803b193e165c053403b87560e841d3807719460eb4595804d0bbe326c2f28c97111e17a464986390c56175c1c283fd07e6143c5d8861d07fe166453a8bb319321bc464783b700760b4c16489d7190602fc0ff407787560e9c1d68b2b009a177c64d85e91926179464b83fd114216542cb85991922327c53a8bb306b20fcc1d583a7075a2cac2ef8c9b0c361d443d587a90dde1a1431b8223120101360e383ab074e030c651804d1922028464e84e300ee0eb459583a112c60e141fe83f301b216442cf8c9914ea069c3a887a90e061bf433140d987560e9c06e8c970aee030c651804d1922028464e84e300ee03641d68b2b040e0fcc64f818111ae1914427890511e220844628199193204b43d587a90d0a1bbc35a83e70e5904b61d683ab074e2cac1d08c8f0e821d4464d81a5025906661d683ab074e2cac1d08c8f070a0fcc2c98a7516da04fca4481990ea2326a0c0c3ab074e030c651807712c60fcc0c086850f561eb43a787511936180c64c87150cc506061d583a7009a028464e8c9f01ba030c651807701b20eb459583a1191e0e141fe83f3030232642c98a7516da04fc0cc8751193618140fc41998f5245c43778be711fa45349f38379039106061d583a7193e0eb4595820712c60e141f986030c16183c64d8c9517621d445b387ab0cca1a9464182c90dea60f464640dd87560e9c0618ca3009a32440508c9d09c601dc1f982f70b2e06642cc8c99193e1d4453a87ab0f521a1437795ef19fe0b243058c830d4a3252061c3ab074e01dc06e83ff0186165c1018c9e818701dc06e83ff07560e9c0268c910142327427180d9075a2cac1d08c8f070a0ff41f981810186327a111d5ed0d6506062bb82070b22167c64c8a7516da183443c86451896200c4108075039206845d881fd0282060401b803f01f2275a06ec0d907560e9c0268c91075a2cac1d08c8f070a0ff42fd85f70be2324c64b8c9b0b020372061c3ab074e0134648858700ee03641d68b2b0742323c1c283fd01860ffc2fd85f11926037464d40c387560e9c10183a1191e0edc0268c910b0e028464e84e301b20eb45958207070a0ff41f982431932164c53a8b6d0446184430a8c95176258f464686f300762f9c16982c911fa275c64193e701862ee40e4422386b2081c43c82231896200c1698075030e275c01b80f88487183437888d7120a1caa101c3ab074e013464880a1193a138c03b85f705ee0ffc64c85990c1a1bc467f8a74838f0eac1d3804d192201dc1ff85fb0bee071c64941f9992e15dc6478b2b193606946488c9d09c6081c53a8b6d034e522464c881d27ce16444768877193e5c6c386860911b6275c0f6c037101106661d583a7009a32440508c9d09c601dc1d68b2b07420e141fe83f305ee32642cc81a714e9028603b83ab074e0e840508ca303321a6c13041eb82c652ca0ccc3fd07e61eac3bd86c081430eac1d383fd0142066464940a180ee0eac1d3804d192202843068c9905ee071e2078c9681430eac1d3804d1922137403b83a1191e0edc0508c9f0b0e03641d68b2b040e213ca1b81c70d0a4fac37886f31932323417b882b2c7a2ec20e3c3fd0d85037626e8207034a1d244ca8607175e325432280a310421f6c55b81cb176201ec06089d681b7181ca9e40a181b20eac1d3804d19220eb4595820712c60fec1fe86c30d8a02843c0867319461cfc5a98739192615dc2cb859114ea2db49fa870109ba3264646860d0696051c3f640d9874e0eac4b187b50f5e1ecc64e8ca3193e02861fe83fb0d861b1434987810cc61bf439c407787560e9c0268c91075a2cac1d08c8f070a) (ReplayFast.packedGroup 6 0x53c227bc0652d1513c602f80350bf913ae0ee853902ed138e038960289bf19ac2af851d09b7146421f950b0c3217b4b8383fe89a70b2c1c783f089831954327848a896f0d2c0a381828347068c0e444af878e195a253c209131511f6036847c89330e6c440448f8c1615fc10484d70846213c45f854a88b7186427483fe884b09d41fc83cb07aa099a203c06d101d07ae33281ea83d350fc0f496632b7d1016477950f2b250fbe294941e87d7199c25b864c87cf127c23a946a87b70d6ca8d95db2d9a18ea1dac35b06760fcc18842338466291a1d9c66f04710e2e13f8e9b06fb0994131821d2d620b6452b437b918224aa1bac3c310590d66b92821c86af10f44a48171031a115a1a6c073101d0ce602b805109f2113a09cd5b302710c6621f950b08090be62e4851a85a7043402f80170f8d0b2631e86372e6d0b1e40c81cc853b0f5c588424385ce0d741fc4223871606840a2973a840704742f2962b039107f61cd8f1a837f52ec03c81be83f30b9c503964283d71e6c35441db834207220e3c34904420ca20e2c4d703c1069e3d783870e921c920ccc03f069616240c241818c3213320bfc383078e098a0b0c31f2a69056e1e28656825b0e841fc40e589ca162401f83510236526206fc07b02363d9206ec0130c4e187c0b840d9ab6e0fac1f780c78aea061a061c38107f102fe365852f28bd02a61cc81c4814f1844050c4d711ad01de10385eb2b8e234a026c2e72d5100ee1d583a7007601dc64b804d13ae13e427a80c6809b01dc01d83a707560eb459583a1191e0fec1c283f3014e013431880a1192213c427584f71926325464e807b297a1844305860505a620746518c9919361f5c3a88b03291e58ec64f80a3191a0d345dc83b1182502861f9838507f60eb41d383ab0742323c01d8077014e01345958c970bca02845dc81c910361f5405f8c9509d202a205fc03b0c960e9c1d583fb07e6184430586050c26328c64c8c9b17621d4458196790f52327c64686ef069a2402050c3f3070a0fec1d683a707560e84647803b00ee029c026864b09a6194459582070146028464a86110c1618146518c9919361d44581963b0f56327c6468685069a0ec405f8c9d09e61c642e840bf85a64f92050c4e909da324c64e807b2be652f2026cb2b0186325c2f2864b09a619441038963014204fc06c8c9d0f6a312c427864500f6228c4108c930392522427881a11772326c6488bb1014607f40ad816317e2326422c804d0846129a050cb2b0186325c2f286550142066c53a80bf0f6a389c64e803f09ee324205fc65509a6081c625864500f6208464981c909e22ee464880a3017e56da050cb2b192e17942698207006e036464e87b5119e19143eb88210e5202840e440d981b2325a053cb2b192e029c64e80d989ee13cc063cc910153103c64940a796da0fec32a8119033600dc0cb814107e60e1464780c3192e179426982070f6a029c03d8c9309e213a46488c95018e213c41188bf01522ec40b18c990846148c2a540c78c16184c64c81631761029e16987b5192e179432584d30ca2081c4b180a701ca19143f493e7039606840d28bb91762326c0b1815b19322fc430584af1929030e64b85e50caa18b42c085830b0a15e46488c9f14ea326427884eb09f213dc5818c93192a275c64e8ca3076e1a1c0618827297a068408c81eb1761030e40b943707b64faa03bc03b07560e9c03b8c9d09ee324406185870b120dec64f40c3875a0eac1d38b2b007601dc64e84f3192617a42768c9509f6275c27b8c910c96134c103838501860464a5e881d10421f5c06386451b4618443028c991946326c3a88b06818f0eb41d583a7165600ec03b8c9d09e6324c27d89d700f613dc64884d30f660fbc64f80e50dba22740208c1681870fcc1c283a707560e8464783ad165600ec2698077193a13ec4eb84f3192601ec2f483fb0caa13dc64880bf014e13b464a8651040e578429986dd193e1ecc3228da30c0a32642858c9a814f20843f881cb01be02860518bb880ef00ec32a84d3075a0eac1d38b2b040e0e8464783fb0f6a028464d85df00ee13d427884e913ae324464a8605014e32646d1857b0846208443c94891116046422480bf806e00fc0cd8a74814f0eac1d380a1193600ec03b84e9192a18142788c9109ea275c1d08c8f075a2cac0d285df0f6a195432584d30ca2081c1f980a7291204640618c9f0b0e235c42788f1118a5c6c342868719461eac3a08777017e16e2061c3ab07420e9c64783ad1656028464d80a72912046401d807709d2325430284f513ae177c3da865509a6194410383fb070a1b7439d8b030a6a1bbc37f8ca30a1a158c1db8687084a0a74a2c817f14e9029e1d583a70142326c01d807709d2325430284f119220eb459585df0f6a195426982070742323c1fd881727ce50dc43b8587193e1cec58186ef06ea328a03bc3ab07420e9c64783ad1656028464d81a50bbe00ec269838507e6324c03b86030c0a182464c8c95176213bc27589d7192201ec16981cb2bea207405187d72856039401f8a7480ef0eac1d38c930742323c1d68b2b0142326c0d285df0f6a00ec32584d3040e0e141f98077193e20945d880c3014e275c03d80c70396511c64c40a787e60e9c1d583a1191e0eb4595803b09a6192c32a87b50142326c4128bb10186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2402188e28aff179430685ad27d624a449593e71006153408e8203039a01fc692454d952a0f8e2078a928407047425b41cb952e351c5a48d291abe34f410485e9077a050e3d7860d028503be09f80ef13b22d645ca8b23146a2d941bd83bd0f5e0824a1b8b3305964a92077c13f039627641018c6318f229b462a85e900fe1ebc306811b01dd080e10382cb03da2b946e28aa683db046c89a41cb840e04fc5b681cb13b216e20e5ca77150629ec53e8a790f5e18341de81a38bc2050e26e9458823f165436186850b1619d43398b5311f61bbc3c488b70bae193c2fb85ff2c861cfc09f821707ea0d141f181430a9a047c5128a7f14fa2a045b685ba823f082408f8ce1166a326466a8cdd19561ebc1de839116da161430393eb28b20674494892b126213544f093e7100654940d18891058a07b208fc57f023e328c5958c8d06f62db40e5411f827e080c5998b37023e16ea101c57f07222db489982030b7332a41648cda8b33613c1bd42038406140465642038afe051c25b82030ffe50dc1c1837b19ce069465c454d982e308c60c8c21162e297c60f8b3d0af20b261bd81cbb09e12da0a1c58b0ce619d445b87890bae193c2fb85ff07c60d141fa8217027e191c37781cb028630fc58c8c3b186230e4b128a630f5e0e5403f860d0af2051c302414382862c9c5928b230bfa288a0a1c38f0d0a01fc1648123039a205c40d94371006103c0a18a6514de29c41bdc3bd0f31050e2c281830282050c1009399089e315c25b8c428593081c63a8c4718e631e45368607077a051c2bf87af02360b24a2c41cb8b1619cc33a88b70f12175c2fb85ff07c60d1410b813f0d0a0b2c2dc87af03960e3c1bd820700fe09cc4239445103e21cc0e683bd0246046c553437b871e0b2c34289d916b228d42cc8b8c83971bbc0e58b4d16962d245148b410c0e15e428083bd028e4fac1bd854c83971ebc1a283f50dde081c1ca807f0c12072c0e683830b5a184ca92811d1262356c30393ea8c272a6c0d28a908c131db440e45b9827e16e46b48d5f1aca2d4454f8d2d0af21404301839500fe04740a38e8f0c0b0b2462545b9859616e45d18b95173628fc2fec501024244ca2dcc38f00fe09cc423881f039a048c08d8ae487c7085c09f83e31be22e1c6a78df50bfa37aa1f1c345042e04fc342860507c61a8438c880b0c1216e43098079208d184e4ec8a148c130b2c16689c88c0b04fc6498b311996333c59e85bb19990f8e09f83e30c0a2d1c5c08a3116ae0e3c2cc4605840e0e543028d491a4a351c54a82a50af2047440184b68c0b0e5410387af0c0a361c6f38ded077a048c9ac89b68c0b081c6e28d891b0a17f609185bb8a0244ca1f1c13f07c60b2c6328c35188a319c6318b1f14d2051c09185790a02080c8ad85b522cd16e65a389b117022d5c1c7820b1b8916561fe840111e9162e36283fd0f0d161e03c890c81b7036c39c86d50cc5036e20083fb068a0db41b3836b06c21b1436186730cea1a1433182170daa45f439b864f0aee16442cb878910ca1d043a786d10eaa161c06d858b1a8a353c2078d5e8b17162c6c08d8d081e36522c5c58b1b7a369c2078db08b170bac93440db8b16036c2ca85b90b761bdc7af45bb84122a9c55585011dbd16e61c7860d0b720b2c6e285bb1ade103c6b845bb8f5e0edcafe92a48b731ebc2dc8797125e24c4a9282c30b76177e2ef85db0bc231d22efcc670bb2318a2ddc7af11ae029c26e8c612cc630aa2dcc3b7077a31022cac60d0f5e16b43cb892f0b72165461e8c350bb6137446b45b9841216de54a840f152d1656165860d0b5a1e5c49887af2a4a0e2454880430b2916b61db83bd1a41165630687af0f2e24ac49888032a4a06141c481471a41036e3d780db059616546b08d49153234cc30385db09ba08241db838910f5036e3d78c4918ca27945378c7b077a137410480da8b2b0e3c16585951ae6365c55483b70c0e08240d345958f5e0ef42ca8dbf1b562ad430385db09ba082443d459585d649922c5c7af0b1635ec69f8dd1157e368462b820902420b2ca16458b8f5e18342c58d231a5e30cc54983bd07120b2c10487248b1716546268c4318aa162c62c4595871e0b2c2d685951af2166455e45ad9afa2b042ccc2091b891656306850125223b7c37b8d6d076e069a2c3c58719a233242078cda8b0f161c6528cbf19223304657858b1985161e3d7858714fe33546108ccd19ba326410480430bc21374303948b1381161e2c38ccb199e329c6588c930b17140437b82eb2605161e30687af09ba103c6548a7d19ae0ef437b82090bb651622c1c7592dc915f61b386df06210f0e1e18794892f2db424b45758c9619542b6454b881a4fd22a4c6c9115912ae18693dd20f212ac37441bf859a06fa242c291090a090224bc6e92c6e047a22ac6cd0cc619ac22a443b887a125c21d4545831205ba29ec5f507fd141629f85048467197411c821b046e08cc10c453b87525172229c01b003e3ddc03584528117003c9ee830d0a5e022c09e45378b4238f2229c4530d5514d620d841d1d0d13d615c94cf07a208ea229c01b003e114c7be801b003e114c29493dd04fe3de2229c45304fa098a229c529247a0aac43e40f788a603dc27a867e8a53008400d8fa48a1f008400f801b1ec9143616c821889f71954a2044f981fa) (ReplayFast.packedGroup 6 0x3961648a6d185a30e460f8c7306a20e3c0728c630ce61af43c586850d261a543a08c79064e1ebcabc40e5939a00fc2728c3906a2307c03e949901ca04640eb8b22854b01fc866826b04da09bc07782c904061b1436197690ce619d434286930d2e0a9432786490b220b1c1a28c6318f229b46168c3918d6307c63984dd0f5e0f0430682c306a2108c1c79525026624c445485df0f2e12943a084590ba10d16866826b058e0b24101840f186a30ac5348c61183a31a4632835102420b0c26b838f0f5e0f040998dc5293617946228803163e0d8446a83ad17520f3c1fc43278c16183463842c7841229b42078a68854b433413582030e7a1cdcadc83450efe0ffc1528327058e08242078a6c864f1ebc2078c78858f1374164840f0c02071c63c8c2d1872307c1c782c3058e21ea164c5810b1229b2163c5e10bbe311c30b8dc513c90a9630081c718c630d46158a6918c230746228c690b02082426b82c3071e37143d7887b18ca185c2ef426f80fe166c3dd84010d86199c227426d80fe080c17386c50d8619d433481cc81df01fc10190cd14ce30cc104835101de314433995892d8a1af416083fd05c630a434286930d2a306c62f8c53071e1ebc1e08871286e17ec3c5861103471d043cb40ef80fe4334533826b18aa161410482030bc2068c36286c32ed219d4349869701dd09ae36e942684070d9c36f8738839b0dac10e825281df306c6298c5f185230cc533861109aa1ebc1e082c306a203ba0d1c3f70582100417182dd05d20b9cb24873d0f7630a460d8c570c9215dc2cf8c33138e299c1a8838f041613840998c5f03331a4c3d641338f5e0f04306887a80ff1bbc38187090cca19b4335870b0d861af416082e305ba0ba4173867300fe23ec2ca87330dba1dfc22783ff0c0204cc0d181c7039a306c6198c5518be310c62b89c7068e0e3c2f087af0af2082c0cc41cd838e068c30084dd081e307c6398c4718f230b44e68c390af61ebc1058347071e21ec6e285df0d1a186463541c7984e0ef41dc8c2e834718046288c63139230d46158c69188a319460e8581041613941a3838f07721ebc43d8dc50bbe1a3430c8c608267085c16081a3040604cc13581c7039a321a0e3c3bd0f5e18042f0840f13b63304642820b09c215e4a2c88d70d1a21a465e81c70c4e053c5da426b9992103c66841338c0204cc13581cd1a2109ae20785e10692284c6a28ddd1a16082c270838f0af20ee41108ed710f504ce1a486010f5e0ef4099826b0bc2103c4f689f3141e08841c785791da621ec43984770fa509ae0e689ee82670ef43d783490c0209ac1368133039a33b2099c04104160d241c78133054909b60e68d0284d7082c2f0807d081e09b42bc8d3f071e09aa136c07d09c2082c46788d70fae227c26980e108f233ac05180ad08b2132c69d4203840634942078d228407080c653840f1949080e1a7838f04da080c67b840f19e909b66c0840f1b19080e10189ff081e2802101c3c10f5e082c0e5c873288a09b20d1c1a31b2a32a46c28cf9140634a43d7838f00fa0f04105834f04d5068e10b81a3039a33ba0d1c1a30396322c0e6c22124a9072e1c79255044234644f883bd0f5e0d241058041054a21cc41d9445047e09cc110807d1a19068e1a48cbf1bae37245068d3d071e1ebc1de807d041609aa0ccc4e110f5047e0208fc481df0e3c43d407f8cca1af436182e705d20b7417184010e161c2438186ef0e821dcc5a9873f0b2e166c03f80ef18e6311c63c8a6d18aa30b44e6860d028e0ee40cc984f0f2903be2cd80590b2e025c10c8fca81b724f41374097812e1d1c5064097808200f455e407f8cca1af436182e705ba0b8c384807f08021dcc39f85970ef258040528b5307fa08642be943f255e04fc4ec407f8cca1b0c16e82e304c100ee06d941d01b61bbc47d86630d8e1b3c37f86fd0e022d4c2c586730cea16543618685023e0fcc1c283fb07420eb43c1873f0c9215dc2cb859b027e03bc0e5803b00fe025c0918121146d025e8a9809705d636842078daa812f361c2078d7a80ff025c0d181230592103c2f281cd19922b1c6c0807f058e12da0e6c5e50c1a080c6528d6d00fe0edc8c081cc840717941bd892912564f9c40181cd040601fc53c42c982460ddc1938ab9059235da1bbcad11b1a36c41a884b7028e0ec417583770ffd0c9e2f281230f5e18341938ca7154635bc1a883b7124e4faca2c8223140224a426b8bd127ce360c06081cd00ea202a193c7af0bca048c1bd8dc5125224ac49793e71006029c1018ac914f62ac4b3185cf0586522468741a38346103c5c38a3116ae048416441a396fa2d545af8327145d00ee04b83ad07420e1401d85ad034615fc6a785b9881e35122d6cd4903db103c69f41cb827e1a140f681cb1ab107b634281ed16b22e345ca8a3516ca0c9e1a3837b077a051c175892b10ce0c9a0f6c68503da16ec08d85ad0b7116ee1038abd15ca2b2c55984dd0f5e18342f483b728b116b6342811b0b5a37ac1648d848b5b046c1a885e900fe0734a43881b006e200c12a8bf7096e2354b52814104022f520f6cadd1b2236dc08d82eb229903be1d6813f042e03bc4ec8d59171a07b456e40ef875a04fc1d0838501de00ec0e580970b76068e5a88b47168a1ebc30685ad034516ee2bf8d4f187e2a7c6968d4500fe)) (q (ReplayFast.packedGroup 6 0x2e042078b7683332e1c2078b7c8267082c10389b2823f048c46c40e58c1a03ba06fc0df01ca178c2f28b8481cb037c5bf85eb1bd1037e2f085e70bd22e4a04ec60d0c2a294c5e48bfb137e2c2c5fa803f01bd015e1b582e70d8a1b0c02b803b0cee004404e82e705060fe204ec3f32d7a027204fc65f1e290276526825280ff004426281f7057a034202bc01105ce1b0cb4781cc807700ec32f8199040608fc1d0805706d60b9c0e683f9078a579a02bc1990076004c03f842f0b36167c20580e50406004402b809d05d203e40eb809e813b01fc2cf859b007606642cb840b01ca080c04e407f847e01fc01d8203074200440bf409d8022027402a821d002604eca9381a3023e07842078fc5008224e208fc0130276015410e896912ba24dc1a2803d127d01fe0e3803b081a088403f8409089e08fc20580e50332080c10e865f0e82072c3ac81ab0ee65b1436286bd0d4e59d4160840105d2187c39e80550dde09ac099811f12f504ce02a865f0cc209b408f8965121225744b38937130225f41c7834f041613842bc813284db17842ec898484d725a44b6896b12de25542c084dd0bc236b20d5c03b081a088403f8409089e0664101821d00262d4c19c813b023e06aa0e3c3ff038e1dd43bc873f08021b120e3c3ff0be200ec20681990406087420580e50812113c110935b038e25fa11fc03b0022080c13242218dba17dc29840e58bf603920e3c985081e261a03fc203033200ec32f836b05ce590c0e6873d00fe1b0c15c81c70475080e17186750d8907864b0840f12bd072e3ce87a10e7a100436141c786c2066417386c500fe19d419981cc823f102408f41ab881a27644bd41a380ae25444bd8945130625b44b0893b0086037a0ccc03b074e0d9c47d86df04061cfc3278591068619d40cc821906210666324864f081a198420582e70d860fe43cd8ba1078a5f52077c7af28b103963398488811b0b9c129407f8d8a1e041fc407d940a443a01dc03b00fe080c136826f01ca03bc36286c30ce619d434986970cce19a410b807d033202320cec3c504c1066602181991f890236866808d05960b14539408d84d643340468a8b081e2a22046c08d023f3f142229272811b09ac866808d023e29ea046c26b040643342db90cd069e0e3c92a8221033a103c572808d154d0676110838f069e43345688aa3011b1ebc1e0808d039501f6136807f040603bc3628675042e09bc13586730d861a5c349976901ca433403e8199a19a015a0c3c7af0c22191204bc585138101f603e8d3d083234e203ec07d030e06641658096833332fc4ed8cc9190a32f465d8585024200f405684d50c22178406c40979f8a082404b4187965a01d40cc82cb030d066665f84191975061e1a7838f04e6211c421884510be061c6eb812105fd061e10487af0f7e0f046838d031a0a16142f084d50c22235a03ec34f150e29e45638abb15720b141e0838f0f5e01f44cb8b2d00ea09cca228ee310e501f626a82c5069e082c056807d0356134a077c0e504de09b403f826b0406433432e83f705820ff420082e305ba0ba4b24873d0e72085c02c864f0c9215dc771819901de07840c3834f033a2a1c53c8ac7071e0a9442f82c905fd06760ce8097864e025a0cec1c7033a068c4ed41c7869e375c6838cbf1ba21ebc1e086e1071e134c6bc82a5100e20ec0c29797047d068e4e087ff100650dc0ce8cc11992321430687af078234040d18cba833b0d3c1c781c6830f066469e8a9319d634fc4f98d4519220f0430687af059200f41aa8187033a200c1c48d011a5e34e433986bd0912124c2c1869500da11c20f0c1e1012e0d1c5e58a92868f0d3c1938a79132e28bc09185e50b0d0c9e1a7803d0242284c4f689db0f5e0f041c7942e83c30c9c4cb89f303c2276a193c13f064e0d1469e8a93168a0d541ca807911c50d167ce834516ea04845174345824610c2193c13f14f232446648c85092e2cbc3d783c10722067208fc40f14f903be072807f219a080c135826f0802592413682e3042e0ba402c873d0c9e19242bb811f01dd0b2608c81d681df0fdc0cc82e305d23b8c16e83fd01de0d5402182c903c227f44fb89eb13f218341e08327023204740eb89aa864f061c20787ff13ea50dc0d142c993be275c4ea89e113d2270430683c10ffe50dc20789dd034719cc35e878b0d0a068a152c7af0782526a0f0c355071e071c42d81190236075c4d941c7824251e44e040ef85d20b7417183fd05820fdc4cf8993133a263c4c8834f071e03bc34286930d7626943c5860d07821d0416340ef8d7a1eb433989a513321ebc30683c109ba178443d40e584de09b403f826b0406433407782a508020ba4b24873d0c9e1924072820b04122632072c2e905ba0b8c1fe82c101ca103c16083fd05c60b7417480e50592071c5378c651876273c3398b9f14b1071e17482dd05c610041fe82c107ee0b240e386730d7630d46158a69183a27243d6835102420e3c2728a5918d2249c0998075163e51742ef41c78d7a1e2c34286930d2a199c3348741064e071c6128c37187e07844e241c78e820d1419382c9038e308c60a89c3078200fc3cb984f13810d161938a6b14e229844c681e189ae02b41e081e12b7a1e5a0e3c38f00b20d440e38c7113a6108c01f8fe0838f0c9c3a082c70676071a163c7af0e49) (q (ReplayFast.packedGroup 6 0xb1c49182130152513c5c74117822e33641c78d5c822f0e5c1c98c968113045c1048088822f2b9408b8ae28113046c66d8e111abe34643d885dd06a20b0c4919525075e0efc19e8089180d046e30182e70d861a143d7811719b2357468b835107820b0c1f881a7100e36ec1e2944f067a2e4c0a08bf6822f180c17386c30d0a1d0c2ee8917286e079c3cb83af07820cf45df808982ce0222072ce0719aa35647048add1a26380c1cb820906a20f0416186070e860b1a049c6490c9e3b9a044c2e70d861bac32e86af079e4e4c32481fe80a70b9c36186c50d025a9404e821d04ae56a40ba805301ea02240498015027e045a06fc42309ae1292060c2e70d365b1c04ec21d023d02461b5809c80f7015c17386c306d6024403d8577013b590c2d5873c81230dac3dd85ab16b901ee17386c50cee015c361836b0076071c04e80e50dd6089432e86c70d961cf4b24864f0c9243340488199027e037c03d8d5d1a8e2a5c69e8d5916921ec41cc87710412137449088d70c1a182c6af86991aa101ee17386c50cee1b0c0a181a100f62b945718abd146a2b745658ab30f5e1d1430684dd00ed01ee17386c50cee037c361868503460e1c0d28de91baa38445c98e0709ba1ebc1db86f70c1a046c6258d93044601d403d81e1180a286435780c101e906961c38771122e2474a1b880310be06947048b8d0e8a046c8b841a5834a2e541db87450c1a1e5a0d2c38706a2046c5fb88d905fa150c1bc91668347037c5b28dbd1b5236dc6dd8d9f07221ebc306877109ba246425341a181be1a6434d8b672d8e06ac2e581a1034636a46db8dbb17c636cc67d81450f623a620d1c3870346218c42f881f123a1dc46028b930236076a0d1c38706a20bfc17d811b05d62d620a1c6770d0a050c34c8b672d8e06ac0ba85cb0442068408d8b5917262c245b2921d171d06865718a5115662a9c90e8ade828719dc0a18a350b762b720a1c67701be08240a1811b22dd050e5ca8143076e2d920ccc0e50dd60dac0ad84af0cba0662072c36b0dae165c9fa873c813b071c17386c50cee1b0c1b5803b0a3e1bac112865d0d8e1b2c866873d2c92193c324809d01220394257815b03335af408fc23b04a502461d481d92e460244029825681cb147c09f80df01ca06640d081a315622b3c08f81a50b9e2b320d1c1990a3e04fc06f81a102460e441a880ef1b5e068c0d285cf1be5068e6e594a7088a10f48ac41a1834203bc0d1840f1bb5068e0918391081e36940d1852522ce452c45e8379104207220d1c5010b9e377a0d0c26f0246081c3d887d90b9e103c23b8abf13422b020ccc54d0a3e037c08e81990342068c0dd88d91a6606942e78d608343353c6988d4d16ce23640d08bc48377068c05488d9123a22e42e785250e1e103c2808b671bc1066628f80df033235340d1c40f1a8506663d7811d01521f6448e89191172173c292819903da11dc30684a68333352c2808d4881cb147c06f81a301ca5b1c0cc87af0c1a06ec5a38b4f168a28a45a184dd071a218425341bb84d603bc5c2840f16f503be0908351294a0e4cbcf891c81cb068c28f813f01ca1bdc0cc869916ce10dc0d581750b9608fc0778a39147a288490e8a2c81df051c09091110a7e444a072cb57081e2d5204ec36b038e00ec17386c50a3e1bac363873d219a197411286c3013a0ebc144825304ae0394b5280ef00a5039628f82e7075e0fe41d4813f0d8a19243d486570cee07848b780e50246047454283c1153d03960cc83b707822cea04ec36b038e00ec17386c50a3e1bac363873d0c92193c11280e52d8e02741d4828503b1027601d82e70d8a071c28f86eb0cba1b1c1b5964901ca10f4112873d0c92193c36590cd0b9e056c33b86c3013a2dbc0dd41e192060a3c48341bb89f61abc1418902813b147c09f82a50d0a1c6423786a12b6a003c029916f03f606ec0cc809d27d624a448c823f0242529451e41bb840e048c08e81f7153103961b581c700760b9c362851f0dd61b1c39e86492c924334365865d044a19dc36180e50f522d9c1f9817503760dac39e864f219a09cc0f081d884e7147c09f8221047e0484135ca31081e28ba11fcb47081e2d120ddc51f037604fc1108123023a1532110d16522aa44640a691288357173c23540e58c92193c17386c50cee1b0c2e780e481df0b9c36186c503c203d2072c685035600dc152822104e60394077826a81cb08fc0728607294a24949f5423f859208fc2dc42c9881e2b1a139c2a504420b24139840f1bc109ce07294a5122e2474a1b880327d6025c13942c9854a03bc70c41c785ce015c361836b00762d4c39c866527ea1c040e342a58bb2178c2f08df284e7183457340e587c60824072862f09ba4fac69f8d231a8224ac28081472f3903963d780e528b2181c6b040ef84da4fac495880304de082404b80ef09ba350a137c40f158909b6303860d1c2509ae2078de4844308846a78ad1047e37da110c2211a9a37bc5678d8b0b32025a110c2211a962b3411fc0972f565292110c6070e864fac494892b1232200c3b794a507c2352454a8d25028e06120ebc205041229420a1cb7f171a2e540a18b74838f0b9c36286770d86075c0f094d72d4a071a0fbca951526050c54f41e1ae460a2c69a825283af0b9c02981aa838f5af404641ab84aa095c69a82888347) (ReplayFast.packedGroup 6 0xc3a03cc2410ee619f427986c9044a01e41fe839b0d861d84349866280f3089436487730dca19f402580ab289a1b243b986e50e6616442cd859f0aee09042f7867d09e608941b3874103921d84a28807907f25da424c8a570d860f2434280a71c0e382466a8d131ba22b745c68df91b2230041cc82c30bd60382053c1db039a029c5cc8b9b16ee28dc59a8b3f17122d6c58583970586038626b834b1c35029e103811d157e2bb45758ad50f5e1dac053892080f30b0417382dd05d203840ed80e91bb6337c5758c7f14362e641aa804300f20e5408e948681d31ec43b5891d123e248c45c87d70a4a03a451b8b35164a2cfc104839706aa54941e08b9a81d3047455f8a7f133e29bc03c84e5134d038670381331c1233546398d1315ba2e343d8839706aa0f04aca88d281570d9c36485492eda0f2c1cd83f90d76198c046c7030e7a1924852404b8ee61b24372822506ce02342bb804b0a9206ec39e404b811a18d43168577044a0c2c08c82410ee619f427986c90dca0d9c3a085ef07fe186c30e86170096381c6008e090ed6245ca1b873d0dde0f0a025c4f30aee17bc1ff85c70c2e187422d863d0c6a0d9c36487410b021614025876b123e24843eb881f091601d446481ab253e03a453f8a5315aa267c05582cd01c106ae5bb8663143e1eea025c3671bb6337c57587bb08aa4a7c0258037173206fc50d408d83560894186830b023209043b9867d09e61b2437283670e82071c2f783ff0b3e1644399945f0cc607243b085cd08ce585c24186850cd21aec34b945d011a0fe41d783c903ae07340edc5e50bc62e620e6c1cd0a49075e68981d71c0e30047048c7315ba335416283970c2a0d5416341cd916a22eca1b89210ed6302c0f38e1683931dcc33e8b130d261eda0e3c22506161dcc33e86c90dca0d9c2a4976d07960fe435d87ad03771c0c33141ab84821dcc33e84f30d921b9432481ab039615220d5c6490c8e09043b9867d09e6069e36486e5044a0d9c2e3848b0e7a281c16e943e834b185c2b9864f0ba1068e08685b130d50686199832d07f1067614c895883333d64ac9418782121a8a0c1c66b02cf102cb9e414389e64b8a092c6cf0a39047e2d990d12a19046e1b283a4822f00a4222849b2b4903bea8b8653287d0396186813c812b0ad40378263012a033206fc06901ce4af2060c40901320052050c01902f603f4092409d8cde08da04bc029002e1f32049c31f04510246065966701990226206973e80f714fc9e44057955e053c52e405385ce1b0c02b807b00a60244157808881230b9c0e6408986d61ce4173866501120dac04e40898e024fd2029c2e70d8a1b0c02b80910b36167c2cb85910aee192403d868506d600ec39986eb044a0734340865d0d96030402980890142025c54c8abf15d652942f18917124250dc072966301262a3406f8ae681cb1ebc3578ad50576029c10295a914a5025e05086810aee1924327868501ca337c6b18ddb071e048404b86af1bfa08b46cc80ef0bb2173c70940ef877a135c308835104121ebc053818728b2218ca3782fd0642060a04bc351071e08243d785772cc6024c68d8e1304da0f0416185d907e221ec4038447012d039610487af0aee178c0778c991a7e0e5ca5c8917124250dc0538d532cc6024c6788d6101bf0f0430387430f2d028670b8d6501de2bb2044c03b06d6015c03d82e70d8a1b0c04885910b2e167c2cd8733039a014c32482250dd619740608b61043e1b2c2bb864f0d0a0224b31822d05720aec1fc838501ca046c08b811f0142379470c8d6b1c02172c090860b08b2037c25b40a184121ec42f194b901de050c4908d570c16028208fcd2d01de367208bc3f9070a183408b8167033234ac08f8d8f1b3604841a885cb0306116406fc7ff1146037a0ccc7af0412178ca5c80ef1242029c69341679afe03bc69141178dee0ef41a58147022e21ac194411b8236059c5508ac5022e2494a5c41678c1a059c48b94b9155a2bbc08b85cb125a116445280df15b1059e30694371146045c5528aab0846135c2e584590949046e5788af502862b6c2e585e30ee2182c21184d708b2245c45184a4822f1bdc1bd40e587f20e142ec850101ca046c3d78117158a2ab456c86f708464c9a08bc11f022e350c2478d54823f05040a2814704022f6a08dcd9d1ad62bd40a3811681cb180c28085d90f6217744908919023e050c0b388d7094e3c7c2118ada81131a0410f85770d0a1abc04e809301121764280860301ca046c3d885dd1242047c0a181671e7e235a0b3c4432645050e6a280ef158d047e3a193568237140408d8261289e04fc54e91608237046c0ce833c823714042ec8141022e046ca2782608237140409f8a3d0246458208bc12106a214942d2818281cb0e141fc83c501ca045c1c78387196d045e0728ca1071234da072c39707260e346474089811203941cb839319350396672838f1acd022604496071a3a2bbc70c8ce51ace0f04161820906a21ebca1740898aee1ec42f18771122e246442480891a822a6c6798d69193608241e082c30c1a21dc14f84e5014627ec27d848301e902260778a8f15e22a041e082c30535014e17386c30c921b1411286eb0cba030436586810d0a014c11686af0126039408b808919ae2b7c7058d5b1c1a345410487b106a218341e082c32a4a)))) (q (q (ReplayFast.packedGroup 6 0x256a109c38d15f5082e9e1803c841300cc4a94207820e53e20f3c02d216102a60f380a8833b018c0ce42058cd213d2100c03309f107fe00e84f083f309ec21241f780ca23720f6c06f0901079e0a0920a83c30414bac41db821a4e9a0ebc10d1c3906d60da87b883ab019cc1241cd80220df20e5c40b0b55072601687e2838f043c17641bf806260620ddc6d105f106c608983ee8357004c33141a785424d72070c66901c1056e1ae815a830b0e842c141758cd24eca0afc107107d052e003814a829f043c243414782165e920a2c10702bd04e60839208826748f443e411d8e46188438f40f5adfa0272074c84d0029038e393871f2c8215d4311859107fd038600781ef055e5a3c11b977902b6099a06dc3d3079a05ba06cc61f0c421aba063c16f0ae5012e06584c5009502b6817831d20cd02ae8db831f23c102a68c1831f231d029e2d0939a811b042c087923080af400c427404b89660ffa01ec6c90ee60894372836700960e8c01e82e307f20e0402b403f98a6272c01f8a6a80af1dcc364805680f30f541e3876080ef1874a1c40598c42604a021d565078a0cea020c3c70c7500f63b9867b011a089402583a30d921b941b3874101d21cf4866980922ea19543248577027201e40a380db090606c4a2180c7007a010405386852d9e1eb2020d6cf080500f6a21823d00b200f40208209008602a403b80e301b2182c26b80ab015a287206ccb8b01c237fa056c2090c1602ac5d28d1f0bca047405680d881c72e5c70a80e191225eac4694077942e2e447078e051bf613943d880768153010c1aa94cb1fce3eec7ee88f1029a201c0c24041847a01640a784e5008228d45708ae315ba2b4c3da80778c1601da020c4e5041601045798ae901522b5a020c04109ca0b3c10587b529963fbc7f38fbb11e214843f7886f11ae038c22485a9005e12849e3403da88600f40a78abd158a2afc5618abb041604ca063c2e101ea0fe403883d701a100f61049443018e05d401e86630cd2463206dc2250d921dcc37283670096195432780e109160f2c14540c78412510c0ba803d07ae5b9c19d80da807b00f46e98a0d1ba237346ea8d0717e61ed42f580c6807b179408e803d142237646f18dcf1a122fe43d880c7877e051458a403d8f6a00f44f68a0b137613641df80b5141e08243058145291900f61688355007a2ef427380c682eb26bc5bc8b7316ee2dec5ba813389ce02a63058132814f06ac05389c718ba315c62d8c530bd605d2053c0a7034e13943d880a900ee247c476971b18fa182c63640a7939e272c05389d083572c8458e89a916462c94594860b09ae082c05541a798ee31fc6378c810bca05d63058322829f267c4c4899b132e029c4d141478ee603a411286c90dca60241b3873d0cf6051c3b2846501c3089402583a30d921dcc372836709820a44187945f01c1051e09c86c90ee61b94112836701d21cf4324808d07961eb434f86628273012c13c87730d921d84112804b07461b941b380c281d31dcc112804b07461b24372836701d20fe43cf83810ec104ce2bc80ab8f62178c05540e984f2012a046c22500961b243b986e506ce004404640e18eca1d8430d85cd0c9e19442f7873d0cf61e6c17186c2815721dc48c876a811b0e8c13c83f907021d84133807987aa18ea02bc7610f461e7c36186550e79012e36487730482012c205840d00ae01e4314808d0eca1f842e6408d80ae0904025840b081a01e41eb86290ee619f45b486c90dca0044112836707360fe416e82e9019a07fa03cc5490bde504a02bc6c90ee61b94120867d09e6012c204840d011a004c008822506ce01e402b80ab0ec20f44383833c81570e6c1e289030486075203cc4f30ee61b240bb81710b3e02ac3b08079093102ae38395b8811b164404685490e0a5342046c5ef0c2e0ffa02bc6c90ee61b940258057081a10242b885912f161c142a4405780ae012c206840b048202342f785cc811b012c00882410ee619f427986c90dca08941b385492eda0e6c1e583f900f31aecb0b40578096197c12087730cfa13cc36486e5044a0d9c32480570e4e1cf2025c24100f215242f7804b0ee619f427981a707fd012e025800b0d921dcc372824100f21524112876100960e6c27f867d06ce0234187821905ce030a046c59f0c9217bc2e68483027101e612087730cfa13cc36486e5044a01e42f7861b07fe1ccc0e4866280f309043b9867d09e60d9c364976d07360f2c1fc86bb00ae06ec852404b8d92012c33140578c92072a025c7730d921b9402587650ec21c0c0e4404b8d921dcc372867d048213cc025859f219a1c0c503854905ba17bc1ff85c7287e122a025c04b0a721b2403c945f044a0c341cd87730dca19f412084f306ce1d0404683f707960f2450397690a921cf42f786490b9a120ca2e83c50a7205d402b9198811b08941cd86c90ee61b9433e824106ce0fe435d82dd015602342a440ab89e617bcb0b943f001e04e202bc5770b36015a03cc241044a1b243b986e50cfa0e6c1b3830f00f21aec061405780ae053c0a38a4f149628840538a5a80af28ac055860f028a015c5508aa5155a1ebc26b807681572f4c5e78bdb014f182c26b87b100ed01e6279920d0d85012e12087730cfa13cc36486e5044a0d9c02580ab0bde01e41ff861b0ec20e6c39e81f90432) (ReplayFast.packedGroup 6 0x516c12640af863e041c2a380ae8aeb00647df4557820e040488a4425821610922a7c10523e1153620493908a7b103400a41bf8a8606fc41794708a07147c281420b8d9201bc01e877304160e0425a818f21de05cc1a482fe8a6f16c48f840c5818a12ea299d1530a464c02298c5f50a6514b612082f508e61ac4a6a4059aeda01642a440798d921dcc03c40eda5d603b498445258f9e226c88e4521893e51aa28bc10501fe422a285c49b07c114060858105213908363688be10ac2171428c8361041a5e241fa8ba6858b52dc16280be89f3199c2aa44f58fa2216426d44e78216139a14dc49f053513c697a84f7261107ee3688be10ac2062427485c503f513a62b0894887af1b441eb41d38c3e074a273c1df2f4513963b085f10f1900ee5d08b9d062a4e0c14b81eb0d5e13b401d84c90c321ff2270d6e702ed137620493fc89b70c7cbed93b889b31b241054137852e04da269c06700c63fea232c46508fb11f426944d58c3e10d426744d3869a119223ec6d1035511966079288889335d4368806d07d611f42328448896f0c742a093d2812b12f404a8718896b5a141fc868b2c2912ce04c8be8895f05348ca44ad803e3fda24bc497059d129e85d83eb2189129602f80631fed1286820927285c30b847b580192015125e45888850a7e5062247c51f007a27620d5c2a50355122e089834c8913042c07f9090890f017c0318ffc878719941e144838a3e1412240c53f148911f633581c088f3155c0c8836088ef009c7c4446b80c600b4233c7cd059d11262e4847d17ae079435086490891119632e85c908b611c4bb78435096a20da22dc5512f011156b84876688931eb41f983cb0f79111e085831f03cd110e03782b504c510de91a8667243d07de14c81f6886310c43358665244110c69228667244910be901866924690cf62d08be085f314bc01e42cb822a0be2053d4b7014e02fa095d7872a2a01bc1ae812a834f0abc0ba96cb2d22069c1659754825704ac19e4425821e48aa0f6d78703da5454156806f06560cc432c440f821e041c8c340a78a72029a201c94b066e4bdcb1683290c4e56aa200c6d107550fc62d7950087df0ab403795152d2604ac32043a7aa020e9ca3443e3874e5a6a1f0d4ef2aba54021eed49f03de0abc76d82c70d510f5e2df852c87ab0c84a9a43d3864200aca9a43c3a7124e343cd8035276e2dc418a82971742539435743c180de2ffa1dfc0fd020246121dec41d04210ee6bb9959a876f157c36784db07b9002624d8008876b23cc3e043b1a74a445a1d7c6cb23ed0e662b08398875b53dc41843ab8ac22f8408a84da838700b4164413b8e2e07f410e413780d606240e18137027656c413043a982de5aec0b943a7892a58e21d2c53f15f90b8e171821a84130c7ca9a87cd05e620d410d823d012502f6a3f8949079e0cec18081c32e710216190820880a325240c48bff28fe0f3c02883b5067602f409b8401010a5eca1d1c61d1291082608382088083092cae7804104690e8601690fc87331b2c08a84db27150e5e07e91aa85d709fc9d542258d9e0baa062c5692c5a08940628948872b0c04b5743938b7e4f3a1c8c46f2ede60421c7d4c128d10e362768052871313a429e43878a16591a1c2c561022a145a1bec6fb06fa4d0424e932a86fb128c24f931c86f70c7c18e91c2838b15ec0e241cf9ef211d47f1407d940a073c03e41c58c16108c0e288c30a9d0dde30f83fe86cf16bc2da921286c307ec0b843558a3207ec10642dd8c4a0b721a7c3cf174d0d2e3349520869357e42f6941302ed0d1e38e97d30e4d0d1625f93d086670eacb7289b4865b0eb495743298ad205da193c3fd057d0c8e1bc82ee862304549e6430f8a3a145c36595e486170a64a7642ff8eca01643af40f9812203e4ad183f72b210bf630b861f08d50beeb8085ef09c50be636883ff0bf2157428e42218cde1464110851c85d719b41ee855f04421462174c01f00363d9a171c23d037d0b8600e80171f390b7638896c685b7007c00d8f628213043c084918485af007c0109014846f170c11b4247848e09241fc42d1848e0924256830907f101c60388719068212f42f780d103e6173a167c31f20a90b3603380651fe90b2e31287a8859301943e642c7ac765b2421f42c58a7214da14dc2992fbe4fe414d42c3804244da096c3c70259074e204945482b30a040358264816b017c21540b38b1e15b2058c40b03a502be01580af129e05646da87f901661f1a057c0af110e10b405a80b10f964e0a057c7d12ee602bc9c142bb805200d47de42a5a3e2002c1529289238a49cc08a802124ca466c15d92970cd2199492a929b063e151c0f096d121810aee152927300164a2408a919b006649948e2802101f60aec94d866d24aa0c74bae8683208e0b06153929485771a148cd92730dde151c190867103c24304121c243296212541b88404854b002c94491c5022a4a5493291f123360a94337925500625d740f48683208d0a96005928900260a86331829f8d964a6214dc06300565732145c031005a4282141c5932bed09e6bf390a284e700743e3426f862a1e3a136c2ab07f109ae0d0876284a75b3c3d54243a75e5474b2694b0847f05fc13242378b7a0ffa116c6e70dd6165cadc42258ad258b44a481890c4e07ea111c2d705b658fa110c5ed2e0e)) (q (ReplayFast.packedGroup 6 0x4c1a076c065005a102421082c9074220d420a80ec82e301941d09372811f13e403ec28d00fa0d3c047866b0abe1b3c1d58171017e46c433586cf0756157c8e585570532127c032802d05920e84472826e82e301f4047866b0d9e0eac8e6408f869e0a340b8808f03ee4e2c2d081c9261107de047930a83930a6401684f70392224c0ee938929c60c4205dc02d00ca1f149fb83a101760c540ee8310811f05c42b0834f05420a34047938b017e16842aa810122d645bc0fb91708aab4e2c2d08065005a1f3c44d84f704124daa047c28d069e05c408a8561011e197428e936926de4db42d081f6811f15540b8834f051a087c22c808e8aab05c42b0834f051a4d8c9c580bf0b421554080917722e607dc8bc455580ca00b4a80849f26c105c61a7807d051a0a840b891b9237646d424f829929d62394473939f0fa2572411e91b30fd60f9c81243ad8216462a0b8c34f00fa0a8414683ad02e21554080885d2229155601682eb063e473a0b8d1db23c605c48f043ada3b2474c0b891d6869f0eb433384092a424c2c1a784dd8d9613721a7c34f084f042c91b434f851a0a8403e834e882b0584ac18092869f0d3c016936d063e0baa1a7c667005a01943e7889b23aa4de4a3284950b2d01f603e82e38d9e19acae9407d85c60504150828d084e155420a80fd00fa15f4987407d805a0a641a78227276208f483c807c869f127c41a8831273e237c27b86910b4252dc1a787910af115f642e9150882b0a34171842705420ff6032802d0f9e226c164883507fa08a4192931507ce1054ae443fd87fa0c949884555851a0b8c2138554845300b42c082288aab155408292188aab00b41648835263260bc9894427851a019421382f320ca0a82250d071084d0b8e17183ad88125cfa171c2e30cce153c98542e3851a0a841d68065084e0bcc09c8379005a041c164883505c61be410e43ad851a0a84333854f00ca109c179802d020e0b2441a82e3248d0a8686082a107e60eb205dc065005a127c05d43f38cd6167a0cec49f033a47c21d6c28d09420a84032802d0da20eb41f9926b23424aa45f0849f0b421614a8043f3a3e215549328065063e042c1d093ee875b0a342508065075a0a3425083f323e10eb693583ad2551128627c82a087e70194192810507424a5a150d265054243021c2c0611fed0a86146842105424fbc1c284a0875b0a6410342a188120a821c2d29d02e3127c14c83ad2591023e2048561022a542cb18946503021334ac683850c4e0c440b8835f06760fcc1fb87892af619ec33e808f2821052627b81c91126052482e43fd80ca0e84987434582724e04103428d87fa16941fe866f068a0a322bcc57923750d3e2be91b8851b0d3c14691b1020a48521a7c3fd051a16a433796310ac2042c07d91f1303e5ba4324859d06c10d16b188561051a03ec1a2981f2dd21674b19970702e20d3c1c245a9851a042c083918887fb4adc146810b24050a361fe828d0b4b19bc2cfc4092a31078619081e0851b0ff41ab828c8b3316d4a7e8379112e21544888f5c86af19bc36795d2851b0a341fe830f8cde1024a9090f4858f192426641a78cde51942b0950b022a069c26681810c4e0d5c187428d858e0ff4011802b0cde0d141468399303e3eca146c0230cde0a322cbd4fd247d04ee337923d04fe04ecabd9862858f0ff43378409068a548403287cf11364d8c077907b08ea0f9c22f9369092a0b1a09dc27f055e04ec0f743fd87fa433a2c0c23d1d350ff61fe85810b2b19ac468458187fa1b3c33583ab00ca4adc8d2802b0b010ff62ca86d124aa165c0158023234a3f4c2b0811517c217141fe92db106e4b5c225843909da0d4a2cbc0650f9e226c36892d709ba4b641f3852120ae11cc148824125b5165695b92550b2a00ac96f92dd234a4b6c1cc866725b2127c44c92028b031f3c44d85812405165603287cf11364b6c36592d709ba4b641f380ef20ad160696f94fd06f21254a32858080ef2f8418896e700ee1d822c9c47503a9163e1b88f4a87bb19bc1ee446b821611aa23cc02d2a110d5ea85835687fb192423c43bd88260ef2199cb010665088e1fe822286c70da41b144b580de12d2062c1110189162e30b897689bf1b3c26f445b8d96116a1dfc0ff077d103e085840e8213043408443878bda0e1a1a5c40d069514462068510859b0184166454f881a54822a2c1110a8910f6204907e80870d6c021435782220d5a0d7c107035d045e00d8116876b044c25d4345868a153c1da4345868a11642b0811524aa19bc5b5950b030213349a68357061d0ed61a2925524ca10f42af929d0a72466c860929b252e019401583b4887b2dac24a91f102974a7403385b506f253f4a808897102221540a5919a868b199c21e80fb0a9e15841a2454f8b0a153c8d84585821647c221ec6670b0a158408a834587561b3c92a81a7868a199c21e949f034e013c1b04585a4aa163c29c855f0b0a46c498690db00ca00ac16387c523e2125444a94fc8b0b07bc16391f1062a12542c58584858f199c0f782c71705163e94e8b6b092a49942c5c1ef23e20c542c4c37928e653f22c3c0670b6a54021dac3b52d8116168e881e121f1160e8e58feb2a7245aa2c0d1a5219e1d5c96f457f805658ba2bec0fd22a915e607e91568a4b019c08685248aef0a6c8f8424d8812) (q (ReplayFast.packedGroup 6 0x22e03a86d112ea044c03b807509f2015420480510116516c256408b82261024a2d8055003e408c81e8577209501de02a852900ea1b4402a8409011602fc1d6807728360dd203bc05505b601dc00d8f81028a3e4203bc1130da215841108076817f022c03a805508a601dc05f801f00361d747b740bf8eba007c00d82e9041a05c414d84f91ef5022e02a813d14760014000801b08a63ef47e6831f1e6101d602a84ff011619ac2af86cf075602fc26f843f022612540d393d5067a0f7403a866b000a0084848834f212d0cf6045855f0cd602fc21f805509be12540d393d50d9e19ac2af843f092a137c08983ab000a13fc010801f076e0cf480743b782261b3c27f834f229244ac88d829b011245ea1a7c5992012442c88f81452245069e08986cf23e2001401095610b3244fa05fc0550a52022c3358113076d02f6010908e8117015404581a7017e102408a80150042007c03593d50812045400a8561017a405a05fc40900aa022c08a80150ac201ac28780bf0036007c7be41a7881201540458115002a0d3c0d3805100d65eea028c1150ac2102402841a7811611640d3405189d251fc05f91f300a10d3e20480550116045400a806b147504f600d8fbe8117022c851834f01160efc9ea90cf21b6015409e814521e104f609e801f1ff104f61ee800500020c749d5813d21e90f76010801f1fe50efe045805500363e3a1d6c01b1f0d0dd600d8f84869f015404584ad23e201d400280032172432c864802106f216d4ac9885710a6204c48781b70fb21d2a07ecf830032423a047cf83002e3fda045c08b2362022c07e8055069e0dd49ea91a5000a000404791ce86eb022c02a801f20510d3e04580fd00aa0d3c1ba83ad00363ed21d6c0050002023a1bac08b00aa114c8d2434f81160ba402a42a1803200747b341499f36005c803408b81fa01540a482a100424c2c045914c867b1024a2d80ef229d0a860a482a100a90c4609e93dc8543007c830414981fa0154002800102920c44150408b8226022c25d4311863a02aa09ec1130a5e52dc186853b02790a8602a831d000a00049d5827f04dd0a3600f907a84df007c83b42298d9614bc255420d803e3da20fdc01b003e3dfa0e4c1c91efe00747d541c9802e006480f414981fa05240e493d525bd072602a801b08a63f6a0b8c01b02e1052607e814903924f5496e41c980aa000c190813127aa480a0a4c055039205242298fd88393015400183210262052402a84531f7105c600f84531ed9052600d8054826b01ac25d40fd80aa03f427f84090042007c99d945b204503f602a80fd0812008400f814881fb03f402a8409026a008400f913f277e414209ac00323e2077c1bc85b502621f24190849f255103f607e80550812008400f8135029344bc9df903e826b199c18e80050002102409a82a7028f54849504135803e000c82891f10263077c1bc813081fb015426e80fc826316d40a340fd803e03f4098961f209904c600f84092f264efc81e40fd87ba496a05dc1150029023e13e807d863e4eaa02ac0550d9e19ac1d5807c80ab015404780bb00fa43dc9c585a10ac202fc02a82a1051a436c849831f020203b6077827f1ffa54a488b407d80aa01f485140bb80aa43d205cc0fd212501f60a08055017201f41468055054204c486d407d80aa050403e80b9820e1404856407d80aa43741468055054201f4030831d00623ffc055c27d2755023e02a90f080fb0a3415084a121ba015603e859500a901de08a86d117c217142b083610a3207ec09a405581560a34047807d05421b4402a831113c60ff202ac0ab051a023c03e805505421b44032821f017202ec3b9804300ee477424f829904fe14b205dd36b0392478205cc5811b8102ae146808f00fa0154368821f017203b405580bb05f21dcc0218077077e443a021c043045902ee98981c9236102ae07680b9051a023c03e8055054205c418a80ab0ee646c403bc6d100ed02ae98980bb015503b605c828d011e01f402a82a10e8213fc18f80ed021604040a4924305f244920a4c31f00ca127c14c92c908f220d4418939f11be148427b86910bb60dd2076c02d05d502e6146808f00fa015415084090da2198c192814901da05c407e80b90af905261468325011e01f402a82a108121b4433180ed02e24c4c05cc0fb0da20194016849f053205249d885a1106a20c4aab851b05fe1f9c9cf88df0ab610d421982f70172148434780d308e61ac427e4171805a0b2441a822881db0c94016810705d50156047807d0da20a3402a817101da0834188810b0202463c2b080bf225105c602a808f00fa1b44146817104de0c4698a91b903930cf40e4426f851a01f4368808f00aa05c41068421021647842008be10b420724218420da6ea02ec8eb417180aa03b604782a1051a03b4083931081db00b4164883526ea5f7c1fe4055811e01f43688065051a00b40b880ed04de158408a8be10a3202fc1c985a10b8a083429381c907fe112c21c849509de118c02a8893047a4e24049930e84df09bc1d691b284df00b4164883523664b248e5417182e203ec076807d0da20a84146821f081247542b08be10a3217141b083df2a8a005405e8135826a062c0fbc21b095208720b8c0ed011e0a340b8831f03ee02ec98741f7863e46ca076c28d064a01f415080ed020e) (ReplayFast.packedGroup 6 0xc8a028c40901220454a3680508157006c106409185c60242050c1bd0141024605580910812014405bc06f01d24c1a055d265012303e406b80bd239e02ac028806f016e0242055c031063a041c175934500620c7408392330156019c13784a0817b035c07c812b2342014403780b7268a00c418e810700a201bc20482a7017a0d14030907c82730c740189048825703e495140d781f20144037840901ae3acc07492e48123014403784b92e02138c17d809081af03e402880d724b903e6028806f081203e409580e9239102462e180910eba2be2095d19b01f303e418f805100de041c018812b054e02dc824827f00a201bc93e9047003e01841a2412b81f200c4083831f00a201bc204929527e202ac83b90190062041c082c20900be48ca07cc05100de102407c80e9020902de02884b9016d04160288eb324a903e60288eb325ad035e337812a817b005408997ba816f11b427195bf08f6170c11b80f90aa21132052cbcd00b101de173965e80a301dc08a8be900a101de028818300ee02dc8574077816e436c05b8501017a01441f5807701ae440c86990a70062029488283792b26215cbd39001028a43ea06bc0b7017a01441f5807701ae428c1bc874102a643dc03987910176066429c90f50b421b2c4da976f0a2a14acb6a40d7816e035c05290a881af014405b8501017a01dc05290d72212557c01882cf01565e9c80240bd816e0c3a05dc791144d02de05b8051014a0fac05d819f02a502ee05b80a500ee19bc2a7813b247d02de028818300e6102405d807700a20fac05280bd02a609fc13e80b701ae46cc8eb837902160fac082902d2352007c23541058616469a06bc0d726220fac98792b9044a007c83140d7820a00ac03183eb06f2050c972831d2c16422409c40b7817a0cfc052805107d6035c98b91df016e4df20a9c07325fa576c1e3832702fd050e1a7801f129a1d7483b40d7817a0cfc052805100e6035c8dd931b257e089401083b522ad035e052805100e6042c06b92e723ca0c748a28021076a45fa06bc10b014a014403b80b7235a00b4235831f0156007c81840b782160294028807700560c8405b846b01560dd481040b78642077c015810b00c6029402883eb00ee3c2c1ab8297034e1f940d983d30f8a1f0424a837127ee50d49d7969d2bb65bbc05b81530b86565c0a1827f0666417c1a8825317b62f6406b821317b9069e0528051034e0dd60898be886af4bf4a8d827d06e2417c00f81b2861700b418540a580a201cc03b84490b920d34b2784712ee221346ba8493086a17d405240bd80a201cc03b866f0b4a190c42593d50a9e0a5c24a813b08a61f948ea405180a202f20c0c10b06f2059a028c18100a20b8c9a243118042007c80942c78036007c7b9418180a24bd4028818100ee00b418f9343267e078442e810122b90786175933e8303060402892c500a20d5c9a2418183020144962834b03c10606028807703021584962866f303e01d20c0c18103c101d6337807516d50786028934283030144962807700a24f540c08539238248a40f092f4830319bc5b596e92a16060422d41e188a60782112c06304490b0e00f9050853704d4be44225820a0c941d04167805a3bca03bc07700a20fac93e40bd80a243a203bd26502ce089414d80bd2556496403b919d022a2fa203bc421094e2fa40898077062247d205ed0c1058602f45f480fb022a466c14c802d063a1f0c1bc91f0817b10245f48113022a479c8c882c701790d3e083806306f206ca161d25f05322fa40898115227e47ec8d1802105850cf642c82f08623018c1bc8138858f19acb9e42c380c6081a0f2c31f2289059e0b389750d9649a20b3c167044a2fa408a919a82cf059c4ba86cb218d059e083822505360b1c0b38be9022601dc8fa806306f206cc4ba86cf2551059e3378be902ce044c05e83af12e902f6015810700c6077c1bc80bd107206cc9eb85a1227a4a8c0de81e5209d02f6bdd80bd05861e440f285a103310b1e5f4800f022647ec89f802110965e84321422580a2089416380fb022a47c497a919721d24a049288311063a5f248a242c7844a014409a97c9058d0c46016810705d30c74150c2a724fd089614d805109fe0a84be49261208642f4943805d044a03ec08a97c723da465c0de83790056077c9eb422580a242f43378225250a47c408583790366465c1cc9282836700ac0d942a180a204d408a9197026a03ec8f8866f0536014427f840924c25f1c85e928700c600ac01083790f9a215c33195930d9e4a1214dc4650da20a6c4ba82a08537014414d97c90b4a0b1e85e91f109be4a0493092852086111c92842a189fe014415091f1217a018c07d8115232e00ac3e6883525024984bef925085430084be3429b8892014493e405580aa006400e8f7a82930a840a442218042447a0d3c021229101d6a8582c72dd1014603a83f300a1067600d8fc8817f02fc00c801d1edd02fe7cf8017201d022e2ba912e80ab406c00b8fa880a30154028808b0042007cab0875d201d022e02880550116008400f901681171d7403a84f9011502f6010913c811701548f88051017e5e4c03b80bd09fe102414d80212676516a03bc0212271014602a805100ee0c4414640778eba014603a807709f2022c85c80bf00a249ac9269267033a464a05fc5a500e9))))) (q (q (q (ReplayFast.packedGroup 6 0xd40d5946d216d06ae24d91f100ce042c1f0802f2182126c8f8806702160f8401981171f8a466c1389294829704e4105814b0da20ca20a5c13904160d3493e4139841613fc09c8021238a082c09c8147803e1034627413984160c9c07d81150272126c8f8814b0066051c8c9414b80ce03eca8085b52539051e24d814a827349941058327022a03ec0078147035604e413941ab828e095c19981aa828f082c193814724fd06ae105832704ae0adc1618e1f022a044c20682a503565484367822a858712541a482c884af082c193811501f6003c12b827324fa04e40a3c2a5028d09ce08a8345058606ac365827286934ebc28981aa868b06cc07d87cd24aa5d748cd42c3858647c212bc25707de1974194c1ab24f90c9e9328329064e082c1a2840d28b50d161a290c123e2042c2da9764868b432c82884752f9647ea199c42121ce49f2194d27d04161034a514147881a051a09cc28524aa04e48cd432780de14f4105425784ae49fa191cdc314925402187c06507090a561bc80ba84e7413402f91f684af01bca5882ad25fa5a4c1c183f507ee2fb41e48257052a039c5d6420ba52e09cc105928886171f3c208959a841749941058be905924304185841708364e5493e430b821e00bc93e806504221f3c208953285770ef4aa942b7894a290c8194253936a4ebcbb796d3099d082e944926504160adc185825317d249f2105cbe9061e0c641918035057606cc92b820b24b50c8e037832304a7126c12991f08647043c942925109ea221c45995410826141218cc06f29d207b2187cbe9253a4a6c004927c861700d492a4271a9620ab41c0827109690bee00b904285c7007489f421380ba084a167c6192c36173a04bc05d012d0b2624d84a3217909de01a82768587017c8214277821e01cc24b427380164a2205dc5470175016636895570a36016417f85f72c4d09be475851c84a714d4292420f8836083a128c7cf110e14fcb6d84132a95054e0a981d6849b043408791e8846f070c9318103225d08ae89d92ad233e08ac82641258ac60492115c01d0401089618a84ea8427005c263420d99fa47c20f2c019227d077e085810f23dd070e080810f226506ce01a9794833f017c0cf41a780be09ca0cfc5b30901066686587912191060e0878379204d05fe0328023071e54020b3c66b00a210245f7928e828b008c1644043818a010c90a40c5808603149144137803e0ec206bc0ed2521031609b8051013203140218409084a051400a805b247616bca2d946d206e42bc00f80d7222d05160288043245504de062804300a20264204842123e210943ae946d206e42bc166801f005a1f3c44d83e7086e513491b40ed8f9a20d442b84da818b03140219202818b010c9ea91f0809b16bc1d34043809a4bd40268043087a4d0a021c043009a031452a80ed0812014404c945b267e49f49a2934720da013c1bc801f00be059c8744043809a03b409b80510132087c0289343267e1b24a568042826f0134062814d2381010e01e87730416010c1a4854900b2138208fc52306f2047a076c04d258a4f5493e40c5809a014499c40b785565bda026c0c5009a102405b80ec81f301a42f785f30b8103b693280c5809a0144234404f909a51b2026c0c5009a013c076866727aa043403397f90a6a4adcc2d90da81db4f5408685b100ce14d495b90db09e2035e01693a4809f013402892fa809b031406b80f9026e2824076866b08125074179814d00a20264a5f97f910b226f404881c706e2051418a804d01de3a6c38b8251009e0544b50984321525ed4c01404d8cd652fc204941d17de3a6c13f804c81db031409b80f901ae03b2095c37127125e3c38b40ed825605842d8810b21ee0c7c0764161805a14d41b941538832076a095c05114120bcc0a98667219e16c496d816125ba4b6409592de82c300f428184d882a71024bfc885925b60244a2692de809b0134b32414390b21f44049413781f2050c0a990f10cd604da0a9c0d725ad050e07c80d721e24b5c0a18667026d050e9b2831f0216019c29a83a126c104debfc85353005024ec25809281f303e4028843d26a503e602890eb018a035c09b80f91412019c0289353295a0c349aa92cf26ae45840108180826f014406b80c501f22824875805102164d4c1869355259e4d448b0831f0042451207cc051269d035e9ea80c5a4ca035c03380510216026407c81430b62053409b866b018a0de4bfc881510b206e417881dd062a0ca48cd40c5829a16c4033925f2346432c062802d227e2ff421588b2828b46b4b1680c5092a5fdc8a4413781ae03e40a18137218214d4033925503024a6a09bc0d701f2050c0a680510132042c033840924be468c95890cb005a0c7ca2d82c30386075c0b0883510ae148c179822b09b604dc89f41438216019c028935b24a642fc9498131005a466409d92912c5a031424a91330042540209dc051013209340c040f981ae02f42d8866f00a202640858067253a0de4a5f97f9102a21640dc82f103ba0c541d9804f02de03e2098c067063a04c2095c49f1131035e06b84092c4202f406b82770d9a19ac20480f90ad258b4ac68319289a0d1a07cd265029a466a06bc0d70cce102474f40d7817a499406b810d24aa4a6c29a929703ca430206bcec1253102f60289288814b029401e40918216) (ReplayFast.packedGroup 6 0xf8494c802101c1048609086cf0a9604e2057c31f005e041c05782a72f91048614f92950162048494d929d24ca49f40f482b71e0e05160c091f08243499494d929d024244d416292988243019424e84ff0042040410081812f9e0352070c2c5226902c6001925480f7192c249404d8d721a74b7f400980123e2a022d0f904f201348744003a4ca4304001804502720d2c94c4003a51201ec0588145008a114c01080050006052c93e929d024244d40708940829749f4107929a81634a240a2801f001602c4823414580f601140a281df25124a7405e927c828b011403d8139018b19a403982af0526546c1c196cd047502f601780c480f7011409c850702960514022802f23e2109405e802124fa4a2489a849d0b62002c0a6807b233606e494d40bd80c600bcbbd889b24fa4a2424e80bd0b62104422e414b88a601140a291f12512018c017927d1f8a127422280bc828b011409c866908163a7a090d27d2512466c94e849d0241048e171905082431504a9141198b4205fa08bd21501fe4532070c539066e51fa06ac49d00ca00bc19140c580ca12741f840bd821a569204cc40b126502460338116811f00a47c0408b805e00a47cc4045a4e60114932407581164a5a022c04500a2102404c945a808b01140288099005501160488045017a043c1f581ef01aa0c548f890bd20863f041bc80232a9e0b4a022c05103be024403a8045017a0c3c090891310ae16bc33791f106f25fe43a682f1062a502c14b80e1023243140478199009a100c0624119902a47c41bc80bd0b5e19bcc0290d5002e048c0c1904a81c33e0c7e4849f02890116048804502320adc07080bd217a3f040d991f1004622bcc0287cd0f8e465c77f817c81c319bc02886430c9a0a5c24a814501c242fc25390ab0b660de4470825681c319bc32684950c860a5c02880e12096411481985b306f220344708122828b01447e18f831f923edc2d98379101a2384109409180a201d4865929320a23f3c04892ab07d64a1c0118017021e23dc11e91f1008e58d4397409180a24a4c087801700a24a4c07081a3250d0116045804500860fac94b404580a2070c04580750cde0b8404880bd0296035402241218b5e4e7c45883e308c5035605e866f03de0c5418c91f0808b01d433780510116070c1708091017a052c18790cb20a244fc7e7802301aa05143e088570fba02f447b81ef047a0c548f88045038e04840eb414ba55643140a58fc881230b8402881c300ea08941f580bd250e42f48988fc1012247c2112c0510386022c94090c51f92038482541b98312252c19b83a882cf204442a816682b70abc47b81ef2d1e056c133417f8d9609bc91640e1804619bc0704167a776059a0bec8b310ae20440b3c10f06f216cca82816705e1011e011804682cf08940dc404780ba011a070c64302fe1932023c0d5008d03162bf909a80eb499403a80c101c20ccc089811123d612bc93840c1801e01440604075a4e608ac337840917d202f4062810f28b628ec03a82af03de23dc8f882b7062a059c01193c510ae09c4178407588122fa4a2d8a3b021e19bc8f88075300a5fe493e4075856e47c47e08f6b0b6211d40be853900e909c61b8827104c106ce17d8fc080572fa40214025805600947c441ad861601440d681b28667022c93b4329aaca08d2185c30b017a06b4185820a864f022c9464319aff20de419e430b80160c62164c03307a90b0e23a80610775082e105927083db197c0f64273a5e255bc8dd427185be5b2a11bc3ed072d079624f802d0a49022e342808a8277501488b4125822a0492045c13b036607940218465011507960f281b3046e55a48608fc5017a068e0d191f0846f06dc045422b9d82431a07ac66f01ea0b9cabd41e58366022c75980bd036e55a48f89295091e075c92a80271f8906de232927c82cf3b047e541478b6a051a09dc1390275051e88b96ab2781022e09c808b02770144939408ba4ca06cc11b91f1036e4a740458147217e494c031813b02ce4a420a3c379028e423c8968299005a1f0c89d831f087a44f20a3c5b30812051c04c802117fa047ca2d88b3300640f20a3c4090132047ca2d8ff6811747c494e81b70366022c021866f0c86193414b849525120de420485b311c2095c406809928b6048c08f82708247408c201904e81fb5c1c1c4408b846e048c07e9263225e49b47df808b217247a401180630b661f3c26140fd824606cc11b827326b647c405e81472ad203f40f2822b1f7a05847e041e5aad242f47c1908f03ca0a9629181d681fb47c41bc866f01fa1fcc115821303063f02115c1a3012244c207ec66f23e242f407e8067074e060c2bf822b2191051e7e781472196068c9434273896606ca138d13d08064432048c06306f216cc0119805278a1f1c459885710220244a864257a1920534115c4032135084e7e684031f5907960118027216d048e0d981b724c644bc7df808b23d2048c930852303ae009c759924c836f11a40d941238972138c2c592cc812306dc0918090836704e493941ab8046084a0bfc297092a084a0a5c5af02fd051e0f28fce82734a5c10584ff0272052c0d58021238a082c09c814b028e06ae8f880670936103427f81ab01f6045411581b306165692115d6fb238a466c100929a835749948f880670936103408583e1005e)) (q (ReplayFast.packedGroup 6 0x4bba03ec047038602acc218395011a20f4186827f2cca07940a88717078a0e2c4ab810906e20bcc06c8035261609fc10f82eb036601f405488572f4e02b2055cc0f034d011e06c800b0302068cc15821b043a08f4134827f17d202ac02381e103560944988924121fe05849a541a38016023410f81a3034e055e186827f1d3603bcb3282e702ad069e18681c683470c344a69333061a253406c9307129a068a023cfe125da4394835810f008d068e13b9376833b46fc0a6922281b3002c0d380d900de51b432f866103860e54158826304ce07e41e283c90e3e1c9c0d195130b22074a06cc1a70016610c06c982b043a09fc0ce8be901b6078626982cd2451036e99481d1239103660d381c3107a002c046830d01b6036414b82b303c2096c9b181e783ca59920f0c38b03c1036641e81b900e6071c13f8e9b2cca1c5c0fe83cb03ca199435786b909f61324b2180d883cb1b0cb2d865105465af20dcc38b181e071a06dc1c303120cd40b780db0792097c0dc82150ba907866079349260e4ccc87891d5093a12da0ecc31d2efd03ce03780d1019213bc07941c7838e4cca0d3c21f011a076410e827f034e087413f9362815702ac16341d9860e0c04186808d043e07641fb81df84aa3a6c9b141d987060fe413a81cb84320b6438b9362838f4d24063923e80a7014c14441a7861a41e49ee86c7034d011e0418411008d069e0fb84ab06d626b20cec189272d014e36386650f4e1abc35484ed0406014c37340c7806a00ea049c47f28110236046848b0125025e31096e7018d024e049808d07ae1d74c2181d9012e014499640e58b420492049c08d07ae1d74c2181d9012e4c2c04683d70eba610c0ec809701ca024c87a808d0da2044c213812082a743c4859910704fe069a090c12101a9039604683d70eba610c0ec9343012f044c29780e4812701bc0a9408d811a4c1c42e930a811b024c046809701823abc0ce885d04fe43b49af922f005a069e085807c833b02349a740938b2a025a046c75d012e024c2ca80c11d5e02c40ce885d059a023401680271f29023613f821d05e63a6c11e810f00fa023441a8857044e163c4de419d818202c40a1c21f26c641e4186819c815714d40554093981e025c049810f01823abc145859506f60782049c0970812044400a806b012504fe14382188127025c204811100560f04204801500b62fa40d3810f058e1f3442b88350b2a024c9a24097812e4cb442e9328812f04fc42e8097269d04fe9a98097812e1b24c16885d20f20c3411e8143239200d409f41438d920c340a19079047a2174c16810f038e00d483b801f08ea01843e083b926c20f0c9b241c790ba4cfc205807317fd055e1b18254812f025c087803526c60bac18e91cc812f043c01a821f012e4d8c13f8e9b01de0bacb58821d039a0c5418f82f3078203a40e3805b04aa023416c88572eae1c5a04bc10f006a087c9b1894d04fe3a6c07782eb2d62087411e81cd062a055c17983c101d2016c0e3957705ce0b64b6e867d0e2e13043a983712c520bbc390885110ae14e49c687cd05b650f404b41c7822206241d485d48387610c41e839507f1068ec21883d072a068a0abc6cd038504fe18e957f106a20cc3fd88b110aa043c2a08157292e142417881790a3e16841b8813f065a1d920e1c66529f5050e01a8142829f13943b3408d83f602343e64143863e053c29f81430a3e23e4ad04121882e04820dcd3ad043106de18f93b90f260bb204bc85110ae4e24ae480968367103c17741ad83ea0f6206cc66501b21c820d5c10f021a485a0d3c02d004e3e2a0c0c02d0301068e1fc81f10a8906761b181f6830300d423b415f906a215c0af40979fca4c7c04b906e80c7018c0c0419980a210ea023c017008d060e0858588804b00cc012417f82720cca0bec0ff034d054e20693f0828b014482c413d9156000a094c1ad000502c622c8042815f0c2c00140758bea124a02ec141048500ee29a8152800b43040579289016200ec939800508ca017494b91f124fa119402181e502c204f2002c05d00ea04a40a28005005a04f451d817d29a60c741604145801600aa094d29900ba04a494b8c0f24c2043c0a2904303ce0c7c21e9284828b00b40be82e9232d04a602e845900ca010c0a28005033a04a424f841d2aa50516032802d028a0a6424f817f049a0fc20bfc459008601949368fcf021e081c0d591a302fa41420a2c065005a4aac93385af021e04c63e287cf112a22cc230841928c5017694c94ad07d64a64098800b05360fac2049261021e01742d5928480bb4a1c016831f0542410c02e814482630fac021817f027a04a4ab48a3b02fa04c4a69417f80ca199c016824d0f9e5fe48f8417d88122102098c13123e100ee057803b251104869ca841b042100ee0588121007605f4935849d041905f60878065093a00bc29b95010836105c9ca403b824205f409c92990f3600ec2d08549252900ee3cd866500ca127422c842108c638f44498539271200ea0bed265021e4a740a5c065093a0aea090c1b70296499409082772535052e93e813903964a62090d287250a14fc18f8f2923e1038600e80ec815f0144939812108fa048409c840d2c42000c0909265252a47c40708115029612749289285015e465a0a5d29b09ce466a070d1f10216018c93e802f093a) (q (ReplayFast.packedGroup 6 0x5bc8d2410d819a043c084c669256d033633492ce80e30ad45b780cd097a0d0403897d8820b19a494c801d25b5008600f8021201903360398719097a0d0415a84430eb61ab406686772af903ce079810b021e4802079d1fd021a4ad2075c5c506c1039623796f308d902e605c8517213102ee06391f081570e7c0344095857a0f24064407d8b5e055a02bcfc3003244ca027c01d24c9012e1ff80eb009500b600e9298804f4a5400ec75d004e253400e402b82d6042200ec02b22d2009c983801d01822fa200ec027003a015c607934e803b4ca40169307012a007401a8101020a4d92016c027260e0254016907304ee4212016c04f004e4c1c04a803500e604040169081210e421481c84f506f2245405d94ff2056045408c402da60e0404013802d00fa41f40108466812b4ca483b9307012a4d3c919811f26cd025601a9077003a009c983923326ce017c0be8379035e20449e080e5239101f62439036808f1a2c068402d812a0d0425e8b6f056a20f458980aa804f009c016802b22b900b601680ef008e087c027804301e600b2023c02b004e45640158027009e00b406d812f0716016c037807d0242011c16b83dd02964082090c12f005a00ac013807d009e1b2c1c5806f00b62134015804702420f72097c02b004e4532016c027005645a2013c21f009e00b402180f3267e009c0168043009e087c079c27f1d360874abb82e706120fdc16c82f507061c5a013c027005a010c0794027825e4c1c09d8019004e00b4080804f087a08249b2413b805a010c7f4412f80c2019c81b40ff8ee61fac14884850cfa093c36140778ee61fac14880770cf900b63ae802c81e7013c015821f294260ac18481a2805b03fc98e804f005600b406d80ff265100b609d8101005603fc097906926524cc401693230a4603ca016c84d081a050c016946d21c5050e03087cf05d6226c18e831f222e46f4072932e827703fc97541098512603c0a940ff821203fc09d805b07164cfa09dc02b06220404023933e82134bd407fc10901fe040409d8021008d04ee02d838a824b00441c540ff821200ac02780ff01b709fc01e812501b503fe0a1906108ea018401a930d01fe4852092c84d04fe0d4c1c9815d048104269838101024a00842919077006a018423a8108824b4c1c9a7802b203241dc206810100c211d41dc80350f9a20d442b9361009e16ac0db93648213552cbb981d1077214fc44d887f2a6605540e2841e80af01cc02b404f809e0582058d6b1063501d697e95db078e143415f406386d2085a027c04f129a4d8a02bc6d10b92203cb2793af2ede0e4403a85150ebe144430f96cf0cf1013e027802b0211013e9a1804f00c6015c013932d01623fb202bc04f00c600ac09d81250202051c03087cf0f8e22cc44d887f0fea0564291847517fa1344aa5841f08be168c2d38539088215ec26b849526c60bac21c831d063e3cb402b415980c24c949a7847505d6117c18e831f092a471cb16935e828f00ac027813b20ea148c0eb903a824b04ec980853303ae4862031c02b027600d4092810120f60184bb9887f26a6148c23a954b00c654ca023c03504fe011a092d301018e4862023d491008d013e9a1802b009e0426c1596ad06260e6c0ac404fa6160404028802b027641ec092932d0da20184206803526c62134175850b01aa0c7c0278108824b0144092933524460de40a3412580c2040401a97731136069c175831d063e48dc23a8124834f48fc2c99378824b11842d080ff23c604949bf40479d3608f4023406980d25d120afc019003a3dc2095c12b02be3e8a07fc0ff0f8a22540ea41978caa065a0d1c27d00d655dc172963e833b3e8400b9010830300d4acf4161805645b20afc12b003a3dd20abc5b32451054e1fc82890e6105461be842c8287007c010900e8277007c010901c825f007c010901081b7036c120412b8032005c80a4109a202588488340f38b5e04eca3140db898214c206cc48921590236080807d82164482031c423083d00ae031802b011a02b498540638eba0234015805100c602b4996406380fa018c046802b015a044c206946d01b2036c1c58e9b00b608f48e6828d1b81036e01a934923aa43c4841810702be019406d40adb086044c42e83e5015903660319843006a00ac089808d129a01cc1f280ad23aa48fc84181072f4e0762031d843006a00ac089840d28da02340c4939717d20364186808d02a60a349b6936f00c648da06dc01f0f99036609296450ac60e8cad640ad8a5e0c3409740abad3a02ac963407d8056044c03e96ad015102ae27986ac80fb087c015822903be087c0158229308602341fb82750706072a024c6bf099613f2023c7c10256251a015c02b008e21749a94047a69e00ae3ae800b008e00ac046821f0092055c5044049808e002c0158142808f1d74c21804700de0e2c00580a90d1601f40e1812704ce0f2406481c720f20c34024939680fb002c0549843008e023403e8093061a02aa049c093272d02ae023806f037101f6037823f04ea01f2054c30106c6086a03ec68b07f207c407940478016610c0238c0f00fa60ac10e939703c209fc0c480da80fb303c186807d01de071a03ec30d181e011c1ca81c3107a610c06c808d015609fc74d838b2cca08f40f281510e2e0f144ab807d033a483c97491af037e) (ReplayFast.packedGroup 6 0x247cb4017884200e4015804521c23e1c86c8ff921be00a400b819f21590116001824b1d35010633780410922187c32496e8807343d4001804d008a00e4334981f0696014c1798309028e091c05c808f00f23e3c84990f721d6436c851817b00b101e604f863e80b3150c03640538006013402c80530696011401c8669303e438c7c7909321ee43ac29181030a7e033c1d240538492014c10e40598006013412482b905120874001804d0572091c18490f4809b3a6c0014045800609fc00193dd21e900f6a07828901c2086201cd0f5000600e4b91803d0cd2607c154829101ee0fac09f9127061205d405c85292c7e016c022403980060aa41f5897500a2102401e8669303e00e404e940b09625bfc25f82dd0d52016402684c101fa5a1cb7487130ade051c36983091d010166c0f96ff00a20a3c10a8109040606841c686d30dda5c1c22b8198809b00e4334803d2816000c4ba981f09625bfc25f8681009a2d84389868112ea01440a6821d0ade5c9436d864f0f11013601c84b1000625d401e8669303e115c327821d0db60a8a022c051008a43aa01cc0030cd2607c01c8059009a19fa02cc3eb00821a741224041b036598201cc2b9000619a401c8160807b0164875803d1d8243d201ed0db0082438c0018669303e043c01e90f680835bec3cd8011028500f67c78029088a5b6c87a8883007a4eec241402ba1c6029487590f7012e14fc87a802b1f1e0e9444193bb2a3e436a015c0030d921dcc07f802b0496520c09e83f700f2010419440978a3e025a052c0032df619b40e0981f08a2132ca6f837d12f1025e01e90f48123126c2c34087a15e10340288059003a433c0568087022a0244a0690db0a52023c007809701d218fc38d875d06e2121c3e688572392564c9b24091810e0074867940d001e078a043c059015a0074867840d01220294a4195cf04960c0c00a811f010e59b2052c01d219e01640568091014a19b42068bee814b436c87b805121c63e3c028808f088a428c84980998a8e0c8411b4091a1b642bc02890e3003a433c3658097081a0264878893321e6029404890e8814b016400e80d3219d026602c90f9003a433c1bc8f8f29065a9c17981472bfe215c9cf90f301362fa4874409780b202b403bc0d909120404846406d86421fda030c061026d016600281930da2103428380590b9235d4b7d806d022a06ecb4a858d05fe01dc12582490462025c0d1819a812f04543688051012e11540b740778bee086410d96a30dc60d0c43a8109075208d2036c0590b92141c03b8051011e092cae79483013201b4350976f08e2583cb8784ce813304f4b90811f0236044c0dd4063845e098202cc6d100ee0484028808f01321d7491e80f1081a5bec2838451014a05ac13f940f00c60162052c05108a201dc047811501e24d8c07583930595016608a86d1247a0144052855d032e146c17f805901d60bda0cbc0a50aba045491e80510bf20e1c075803d02d61cdc1fa82490656563c1b740eb891a0122052c11501d6555a04cc1150c9206c42a983df06a9023e012808f213d01de03b805121c501de0c980030242029404c805106fa43d40d38197014a064c00194df0852424c878888700ee42bc166842a834f43c417c90f4832f026487440a58a0e064a04cc1930da2026402890e3014a065c1a641a3a96e43d20cbc115214502960c9819700a2172436890f71aea029400781132ede11c424a84cf09aa189432485150ebe1d9cab183710ee6101498340a5828201442e486d1080e06ecb4a858d05fe15cc2fb864b05fa124c05290f4832f1034b7d4193a19e05f600e800482d748f4061815282c3086c10e828f048d054e91e81530e2e5a7c136415da586007493d4159855a578a0abc75d0251055691e813301860aac38b4153855e1c5a0a7c095070505360a3828f06b1052e0b781772b32018e1b28062828f0aa40ba83f9065619a40ba82470471039624980e4827f5034168813e801b06f4006414382520abc33481a9170504b612581e3043604f41ad82ad0469034e91e80730aca09fc97e95db010204b412482170606079a040c27f2cba5af2006c05f001a4f5c3ef81dd0102034c064413ba47a030c466412f8e36030e1bf80c282430484035813d04963a6c119923d2b9e5a9c12d825d07f208d41e88331029e41e408f412183c61d7409e411facda5c840cb94d68213300c198828881c3091c144952a81af607c057404189320102016c10d004f009c00e813901c2116400291f1021600d401692890b620422016c01d0272038401a802d019a00740028b6f070212d42218285056a47c40379693007a2f9428f80d72f7628ec1828193272d035e0858067003a001403781d701ad038600e8139000a110c14291f10216019c01a811f005a0be4070411f8da2152a086c10d02330074939410d81820074757800481c30074002806f208e44d4070929a82130ad422184ff019a1b343cd81eb0d5e19d424a84c50ffa4f242e685390c9e17b401e8346819b033400e866724e64a2408480bb24f9042600e810580e20012066c6670cd24b0408280cd0cbe242a082c109020a1a1421741058cca19a408680cd020a1974962811925ba4b7c29f82c324aa1d7482b4119a5ae019c2d8814d001600f426c87730a3e0dc47e393bd03ba0bcc373822d219a)))) (q (q (ReplayFast.packedGroup 6 0x2a2041c00b1d5d01e6005816680eb002c06a40738016516a036c00b0a1501a600583e480cb002c9cb4061801648b202fc00b07d1004e005801280bb002caab4057801651b2029c00b02e5013e0058518809b002c28e4043801605ba01cc00b02ed00560058014806b002c9d440318006253492a40038252000c03480088007000c878800b024d00b60578044804f217406d402384ea00d200dc42100a500660a38128801f103401c400d80163abc002800d04fa433c134827f001e002c5f4400f80864b148b18051003203cc007401982e2458c0ed80231fa9003e7dc80832069003600290cf001a003c00c801b27ba4b6a00dd2c500ca008c00d95750f9e226c01395750b620184152900c804f4b140328051206a04dc1f391ff240e52b496d400f801e4b1400cc3eb00e9003e22c8072801b04d4005c00b001a013c006801d02d2044c0288027028205fc00296d1001a00740b491f1000a044c028817f004e0c740078b6f08860ad41b8839d011200643a083830792034424a818324de1014942401982d2044c006801d00a205fc04491f1004e0c7401880fb001e4a5494d927d054e019c016812301d900360b4808b012a0b5404f808500ba01e409480270066003c0ad805726d63fbc00c800d21ee601425188872d31003600c805701f6003c156804d043a0234c15826926e241f41bc800c809b015c01382f3009a055c83e405d80f204a40138033022603ec190854700ba0bcc176806d10ae05ec341875d1eed0176007815b004e151c190812902820234c15805d2a72160c14a8ff080bb019c02f848700ba41b203cc0790251021604f816901160b5409480950142026410d82f30252009c01980fb2472151c042806d088205e40bd95d51f75026609480270066092c7dd9239088a0262050c2d500ae04a204fc2d502d2044c094884d22d1025695b83170251022e04580512581022e03f884d025101fe028932880af003c91e8035043a011c1cd8264808f48f4336826a806b19b403f4027808e00740058ea9022204549318327018249c401a8026808f3aa408a800b01164b3a01ac1050415009e754801d23e20454005927b00ce00d400281112266498c07d800f004e2dbc221935b06e20e740ff8383208a0fd404a81f1008e039c24a80572a01025e00e927c811f48f4097408d801e087410d82df049204ba045c00b1d520454057800f07164d3a03cc00f00f204b203fc27b04d50096012808e8007028c034800280f3092ca50407380863f4a004c27f02b20022034c0690276092474d936300d2503409d4025814600bc01280231f6101a6051875d00e6102c06280d300f2092438d806900a2094c0c285bd01ca195403f863f0a9e1b2c39e822f0dce085497e407f81a64d8a034c07301a603143ae80a300d2051425d407980f2086a03dc08d022d01e603c80d300e648f403d807f0e3650349b1407f84b208d2034c07300d101ee24c83da80f301cc11f960d042d01de5de8633141501a612982cf2d3a4b342f7807a80b7057c0ce4059820e0b22029c18100663eba026c05f0141012e033984080274e3c3ae8013081a00e492a40458272493a009c04f02fa014c00980450096039c330865f009a0164197818f00ee01a4a83871e809b039c00893a114660322025c04502fa039c008844316de0a040a7404580f2004c0be8053008a58642cd970c808b014c0098045066a05f400881b501ce159c0b2816d2ec6032402582d901f201344a14045802605f407380530812004402280790ab2016c2b3818f0312058c064804b057a088c07c83f90efa1ff202dc05b2bed01e609c810c80b7102449a844e808b51fc5d0817e802705f40738053081a00e4204840b00b6063c0c880450026279c03c815d24de4a1429f831f12e101e6016840b23e2103420485d326b625cc18f9279018e4a42009c40d0026102400880cb02ee187c2b5405b81ce103401c80132ec657dc034971702e6016c022c045067501a600881f301ba032a02dc013031e0d740b9405380b601a4029800480ef10241b5836d0e6a0ce2029c40d0cc2102432f807700a61c8c08e856d01660a0a03bc36b06da5d8a034c40d007210242b8833f00d201dc034840d00720cfc8cc840d081215c403f4069a342103401c833f081215c4034808b24f101a6206929080b7103401c840900b615c419f806900f24684948840d0812102c04592ef266e4c8418e85af0ba625ca045c54112e20c749354079881a016c01c833f081215c403b807900ff465429f8971063e464a03cc40d233101de2068409064a25c42a3854324e101a60be806900b2037a034d1f102fa1034204804f00d204e4257820a80d3039c20686610022102c15e807f0f460324be8876701f2173202dc05b000a103433084090022197c07380df0192011414e80e280b7001402cc0110d160a040558264809b0134029c35f06ba5d8a026c3c5289e0fe41ce8068808b00441e683cf019100e632f80d680575ba4ace8198801300ac00490f5010e000a015c04521ea00e4760802a8083582433796ff099a19241bb96e880130024871402b81ea000c06980412db9002600190f5001219b400bc12517dd002600190f5281a10840228039005603bc42e827f01a60e2c0a9821d0012016c03b837105e6005c16d8946801300a40458f931f1a) (ReplayFast.packedGroup 5 0x34001800904fe03bc0408e9b1412054c00b816b2b9e1da43c086e30db6091c179837103fa0f244ba800b004a00d43e68913006e00bc0188032806f013c0d28060806b015402d81c9017e0524251840480671f3c4a38887262e4c6c13992f8806301f43a5402f82561f344a38913260a4c0c97f92f306ce53fa015c02900564d8a003c0070001004600980010cbe004404782492e4e086a016c32b06620fe2014c001002648f415781ef0052087424c82608053000433482af2ef2004c91e827b04fe00a41fc402b80320004009923d04fe02040588a08804f010432a802a8047006403d4017800219b400b8012803f011c011980e8033004c00c80ef305a4d8a00cc001000e004cc218013005a00bc0188001004e48f400183f900ca006402382ab06625bdc0c4818d219a502c32f821d006a09fc00f86e730461dd401083ff0f4a06b2018c3fb03160192017c0010026503c01680130002610ca418088804f004c000865d004e0214c21981f011100b6009830d003f007c9b14029840a000200fc013000248f413f885d007a282400f96b102d6054c0f283c503dd009e00980010cba02dc0994021891a03c42288048803f004c000827f10ba6194b58815480375964acb804c802704a4000400d8002055c000800303c2001e0f6805680034b6c92a800125be1d74001802725ad000600f80f3004200342108003258a1d0400080bd005e433c003803300de004c00d802c8027008400f80f300064b140068001017a433c037802f0066001c3a08013003703345b782b52d260e0c1e283cb07921abc24a95230a7200e48d24013800200bc0038021003e03cc00192c5001a02f486780290e82174c0098fb91fa23f5c00d8079112e026a009c06f00064b1401085af00ae004c1c580308003000c9628021000200ec9014031891a458c4c24029801a00dc014802f2ae214a496d982d02e100be00192c5005e019c025875d23e100be010801f01e6000c96285af02610036960800d00434b3c00fc0512582008400192c525b61b2c92a92d70eba09fc42e90570886450c00f90cf00ea040495b4021a5b60114045802123fa00840178003258a01b4018402f881a00ba018c6cb014e088488f8101006101b600192c5009603bc90240318936540401894ee8043000c9628067081a1d74046810b005e029c0108067012201b496f408d881a00bc3ae8003258a019c053806720a6450423a80b52b35022e02292070116416c07792e08117000c95d92c5081a11d400f97cb011501160288044805f00bc045c057219d00c629c85a10099000e001803125ad002e005814a8113002c04940858016)) (q (ReplayFast.packedGroup 4 0x1bc206801480030004009923d0056503400d800f00160044a2680c30006018c10c40038006001c01480010056004c00d800f00160044a26866f281a023c91e875d01861b240048019001a09ec12d83f9003e2d8c0108231002e086a010d40d0d920094011823507b208543d286e90dce1d44012850f00420bdc02e802e8047017c287802e803f00b411a821500461ba4373978900a6010c311802105ed003e0098001005650340038019247a003c039824b2d4e086400a811f04b600b411a401b8056004c00f80008017002400980010056503400c923d001609ec1fc82ab003600b4b7b82350cba0854c118023ac6e5924029401b8002004c015940d247a002c13d83f9055609f40048019001a006c11e821b013a005e17980168037004c000802b281a00640ca923d001609ec1fc82ab000e09f407880290012008c0068003004e132c012850f091a11443e0938d005e1b2c034808700be006c03f86e700ee054410a842318c200fc0e7402fa69e472499f923326ca16c40c3400b800200a40038003001600bc013c66f00a2009a005c001002648f4015940d043a0c241fc82ab003200b413083c9001500be0098219039a0054035821d05e6002400c800d002f143c98391c9265201649b2400980260004015940d0052001c0118019247a) (q (ReplayFast.packedGroup 1 0x7400280030272020c00440038006000400e800500e2025c0018001003a4a24000801d000a1534003800982320002003c01d0175000e000801d000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34352 : (runProg 6 (evenMask 217) (s34352,get4 s34352 0) p34352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h77 h85 h89 h98 h116 h117
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s34352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,Z6897,(R u1 Z3 1)⟩,⟨Z775,Z4840,(R Z7416 u77 77),Z775⟩,⟨(R u96 Z1652 96),Z5292,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩⟩,⟨⟨Z268,Z3644,(R Z7027 u54 54),Z268⟩,⟨(R u85 Z1129 85),Z4961,(R Z7542 u18 18),(R u85 Z1129 85)⟩,⟨Z1959,Z5413,Z1959,Z1959⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6178 u18 18),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7167 u58 58),(R u1 Z414 1)⟩,⟨Z1347,Z5062,(R (R Z7715 u58 58) u89 89),Z1347⟩,⟨Z2084,Z5541,Z2084,Z2084⟩,⟨Z3029,(R (R Z6426 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨Z587,Z4588,(R (R Z7293 u18 18) u77 77),Z587⟩,⟨(R u85 Z1507 85),Z5159,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2253 48),Z5671,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3202,Z6732,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3458,Z6916,(R u34 (R u1 Z44 1) 34)⟩,⟨Z941,Z4904,(R Z7457 u77 77),Z941⟩,⟨Z1765,Z5321,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z5954,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3677,Z7060,(R Z299 u66 66)⟩,⟨(R u85 Z1175 85),Z4992,(R (R (R Z7558 u18 18) u54 54) u58 58),(R u85 Z1175 85)⟩,⟨Z1995,Z5441,Z1995,Z1995⟩,⟨Z2831,Z6242,Z2831,Z2831⟩⟩,⟨⟨Z475,Z3878,(R (R (R Z7196 u52 52) u77 77) u116 116),Z475⟩,⟨Z1376,Z5080,Z7774,Z1376⟩,⟨(R u34 Z2141 34),Z5587,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3048,Z6574,Z3048,Z3048⟩⟩,⟨⟨Z621,Z4746,(R Z7318 u18 18),Z621⟩,⟨(R u96 Z1549 96),Z5185,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨Z3251,Z6755,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z160,Z3528,(R Z6950 u18 18),Z160⟩,⟨(R (R Z1013 u18 18) u52 52),Z4921,(R (R Z7481 u54 54) u77 77),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1818,Z5352,Z1818,Z1818⟩,⟨(R u48 Z2467 48),(R Z6045 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z335,Z3719,(R (R (R Z7089 u18 18) u52 52) u116 116),Z335⟩,⟨Z1201,Z5016,(R (R Z7599 u52 52) u116 116),Z1201⟩,⟨Z2021,Z5467,Z2021,Z2021⟩,⟨Z2890,(R Z6318 u77 77),Z2890,Z2890⟩⟩,⟨⟨Z512,Z4088,(R Z7216 u89 89),Z512⟩,⟨Z1411,Z5115,(R (R Z7804 u52 52) u116 116),Z1411⟩,⟨Z2204,Z5612,Z2204,Z2204⟩,⟨Z3105,(R (R Z6630 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z678,Z4779,(R (R Z7371 u52 52) u116 116),Z678⟩,⟨(R u32 Z1581 32),Z5230,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,Z5743,Z2329,Z2329⟩,⟨Z3319,(R Z6798 u18 18),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3568,(R (R (R Z6986 u52 52) u89 89) u116 116),(R u1 Z201 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4938,(R (R Z7514 u18 18) u89 89),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5382,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2518 113),(R Z6110 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z377,Z3822,(R Z7127 u89 89),Z377⟩,⟨(R u96 Z1241 96),Z5038,(R Z7623 u54 54),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z5498,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z6374 u18 18),Z2988,Z2988⟩⟩,⟨⟨Z544,Z4288,(R (R Z7272 u52 52) u116 116),Z544⟩,⟨(R u96 Z1446 96),Z5139,(R (R (R Z7833 u52 52) u54 54) u116 116),(R u96 Z1446 96)⟩,⟨Z2230,Z5638,Z2230,Z2230⟩,⟨(R Z3153 u117 117),(R Z6706 u58 58),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z736,Z4807,(R Z7395 u58 58),Z736⟩,⟨(R u32 Z1632 32),Z5260,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z5782,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z6851 u54 54),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R Z6902 u77 77),(R u1 Z9 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4858,(R (R Z7420 u58 58) u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z5842,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z277,Z3653,Z7032,Z277⟩,⟨Z1134,Z4970,(R (R (R Z7546 u18 18) u52 52) u116 116),Z1134⟩,⟨(R Z1971 u98 98),Z5423,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2796,Z6197,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z421 1),Z3866,Z7172,(R u1 Z421 1)⟩,⟨Z1351,Z5066,(R (R (R Z7719 u52 52) u89 89) u116 116),Z1351⟩,⟨(R (R Z2109 u33 33) u57 57),Z5547,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3033,(R Z6438 u58 58),Z3033,Z3033⟩⟩,⟨⟨Z593,Z4733,(R (R (R Z7301 u52 52) u77 77) u116 116),Z593⟩,⟨(R u32 Z1521 32),Z5166,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z5675,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z6739,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R (R Z6926 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4908,(R (R (R Z7462 u52 52) u77 77) u116 116),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5330,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z5966,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z308,Z3688,Z7067,Z308⟩,⟨Z1181,Z4996,(R Z7562 u18 18),Z1181⟩,⟨Z2001,Z5447,Z2001,Z2001⟩,⟨(R Z2835 u117 117),(R (R Z6270 u52 52) u116 116),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z484,Z3882,(R Z7200 u77 77),Z484⟩,⟨Z1385,Z5086,(R (R (R Z7782 u52 52) u54 54) u116 116),Z1385⟩,⟨Z2166,Z5591,Z2166,Z2166⟩,⟨Z3052,(R Z6582 u54 54),Z3052,Z3052⟩⟩,⟨⟨Z632,Z4752,Z7328,Z632⟩,⟨(R u96 Z1559 96),Z5199,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z5718,Z2308,Z2308⟩,⟨Z3260,Z6760,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z184,Z3536,(R (R Z6954 u18 18) u54 54),Z184⟩,⟨Z1017,Z4926,(R (R Z7487 u58 58) u77 77),Z1017⟩,⟨(R Z1843 u52 52),Z5357,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2473 112),(R Z6058 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3739,(R Z7093 u18 18),(R Z347 u67 67)⟩,⟨(R u32 Z1210 32),Z5021,(R Z7609 u58 58),(R u32 Z1210 32)⟩,⟨Z2025,Z5472,Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R (R (R Z6325 u52 52) u77 77) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z524,Z4124,Z7226,Z524⟩,⟨(R u32 Z1418 32),Z5120,(R (R Z7809 u54 54) u58 58),(R u32 Z1418 32)⟩,⟨Z2210,Z5619,Z2210,Z2210⟩,⟨Z3121,Z6646,Z3121,Z3121⟩⟩,⟨⟨Z694,Z4790,(R (R (R Z7383 u52 52) u54 54) u116 116),Z694⟩,⟨(R u96 Z1601 96),Z5241,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z5754,Z2338,Z2338⟩,⟨Z3324,(R Z6802 u18 18),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3578,(R (R Z7003 u52 52) u116 116),(R u65 Z221 65)⟩,⟨Z1095,Z4943,(R (R (R Z7519 u18 18) u58 58) u89 89),Z1095⟩,⟨Z1912,Z5389,Z1912,Z1912⟩,⟨(R u113 Z2614 113),(R Z6126 u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,Z3826,(R (R Z7146 u52 52) u116 116),Z385⟩,⟨(R u96 Z1247 96),Z5043,(R Z7697 u89 89),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5503,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u114 114),(R (R Z6381 u18 18) u54 54),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z551,Z4432,(R (R (R Z7278 u52 52) u54 54) u116 116),Z551⟩,⟨(R u96 Z1456 96),Z5143,(R (R (R Z7837 u52 52) u58 58) u116 116),(R u96 Z1456 96)⟩,⟨Z2235,Z5646,Z2235,Z2235⟩,⟨Z3158,(R Z6716 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z740,Z4812,(R (R (R Z7400 u18 18) u77 77) u89 89),Z740⟩,⟨(R u32 Z1637 32),Z5264,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z5800,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R (R (R Z6869 u52 52) u54 54) u116 116),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3446,Z6908,(R u65 Z30 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4864,(R (R Z7436 u77 77) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5305,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2409 48),Z5852,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z287,Z3660,(R Z7042 u89 89),Z287⟩,⟨Z1140,Z4980,(R Z7550 u18 18),Z1140⟩,⟨(R Z1975 u98 98),Z5433,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6209 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u65 Z434 65),Z3870,Z7179,(R u65 Z434 65)⟩,⟨(R Z1355 u89 89),Z5070,(R (R Z7725 u54 54) u89 89),(R Z1355 u89 89)⟩,⟨Z2125,Z5558,Z2125,Z2125⟩,⟨Z3038,(R Z6506 u89 89),Z3038,Z3038⟩⟩,⟨⟨Z600,Z4737,(R Z7307 u18 18),Z600⟩,⟨(R u32 Z1531 32),Z5174,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z5687,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z6743 u54 54),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z6931,(R u1 Z102 1)⟩,⟨Z971,Z4912,(R Z7472 u77 77),Z971⟩,⟨Z1797,Z5340,Z1797,Z1797⟩,⟨(R u48 Z2459 48),Z5994,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z315,Z3704,(R (R Z7077 u54 54) u77 77),Z315⟩,⟨(R u85 Z1188 85),Z5003,(R Z7566 u18 18),(R u85 Z1188 85)⟩,⟨Z2009,Z5455,Z2009,Z2009⟩,⟨Z2840,Z6286,Z2840,Z2840⟩⟩,⟨⟨Z491,Z3886,(R Z7207 u18 18),Z491⟩,⟨Z1403,Z5093,(R (R Z7786 u52 52) u116 116),Z1403⟩,⟨(R Z2183 u98 98),Z5599,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3078 u52 52) u58 58),Z6602,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z639,Z4759,(R (R (R Z7347 u52 52) u89 89) u116 116),Z639⟩,⟨(R u32 Z1573 32),Z5209,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z5724,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6770,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3555,(R Z6958 u18 18),(R (R Z188 u66 66) u67 67)⟩,⟨Z1029,Z4930,(R Z7493 u18 18),Z1029⟩,⟨(R (R Z1867 u98 98) u116 116),Z5373,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2478 112),Z6076,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3759,(R Z7102 u54 54),(R Z352 u67 67)⟩,⟨(R u32 Z1219 32),Z5028,(R Z7613 u54 54),(R u32 Z1219 32)⟩,⟨Z2029,Z5480,Z2029,Z2029⟩,⟨(R u113 Z2936 113),(R Z6346 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z532,Z4164,(R Z7244 u89 89),Z532⟩,⟨(R u32 Z1425 32),Z5126,(R (R Z7819 u52 52) u116 116),(R u32 Z1425 32)⟩,⟨Z2217,Z5625,Z2217,Z2217⟩,⟨Z3134,(R (R (R Z6662 u52 52) u58 58) u116 116),Z3134,Z3134⟩⟩,⟨⟨Z715,Z4797,(R (R Z7387 u52 52) u116 116),Z715⟩,⟨(R u96 Z1605 96),Z5249,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u77 77),Z5768,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,(R Z6807 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,(R Z7013 u58 58),(R u65 Z233 65)⟩,⟨(R (R (R Z1120 u18 18) u21 21) u54 54),Z4951,(R Z7532 u18 18),(R (R (R Z1120 u18 18) u21 21) u54 54)⟩,⟨(R Z1923 u117 117),Z5396,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2626 u116 116),(R (R Z6145 u52 52) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z400,Z3831,(R (R (R Z7158 u52 52) u54 54) u116 116),Z400⟩,⟨(R (R Z1280 u17 17) u57 57),Z5050,(R Z7704 u89 89),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5515,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z6397 u18 18),Z3005,Z3005⟩⟩,⟨⟨(R Z560 u67 67),Z4492,(R (R Z7282 u52 52) u116 116),(R Z560 u67 67)⟩,⟨Z1466,Z5147,(R (R Z7842 u52 52) u116 116),Z1466⟩,⟨Z2239,Z5656,Z2239,Z2239⟩,⟨(R (R Z3184 u54 54) u58 58),Z6722,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z767,Z4819,(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116),Z767⟩,⟨(R u32 Z1642 32),Z5269,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z5806,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R (R Z6873 u52 52) u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3452,(R Z6912 u54 54),(R u1 Z37 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4887,(R (R (R Z7441 u58 58) u77 77) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5315,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2429 112),Z5868,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3668,(R Z7053 u77 77),(R Z294 u66 66)⟩,⟨Z1167,Z4985,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z1167⟩,⟨Z1984,Z5437,Z1984,Z1984⟩,⟨Z2821,(R Z6222 u58 58),Z2821,Z2821⟩⟩,⟨⟨Z459,Z3874,Z7186,Z459⟩,⟨Z1369,Z5075,(R (R Z7730 u58 58) u89 89),Z1369⟩,⟨Z2133,Z5571,Z2133,Z2133⟩,⟨Z3044,(R Z6526 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z616,Z4742,(R Z7313 u18 18),Z616⟩,⟨(R u32 Z1535 32),Z5181,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z5696,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,Z6747,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z146,Z3509,(R (R Z6941 u54 54) u77 77),Z146⟩,⟨(R (R Z986 u67 67) u81 81),Z4916,(R (R (R Z7477 u52 52) u77 77) u116 116),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1813 u67 67),Z5345,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2463 48),(R Z6018 u58 58),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z323,Z3710,(R (R Z7084 u18 18) u89 89),Z323⟩,⟨Z1192,Z5012,(R (R Z7583 u54 54) u89 89),Z1192⟩,⟨Z2016,Z5463,Z2016,Z2016⟩,⟨Z2869,(R Z6298 u77 77),Z2869,Z2869⟩⟩,⟨⟨(R Z507 u66 66),Z4016,(R Z7211 u18 18),(R Z507 u66 66)⟩,⟨(R Z1407 u89 89),Z5100,(R (R Z7797 u52 52) u116 116),(R Z1407 u89 89)⟩,⟨Z2189,Z5608,Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z6613,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z644,Z4773,(R Z7351 u89 89),Z644⟩,⟨(R u32 Z1577 32),Z5214,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z5733,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6780 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3561,(R Z6966 u54 54),(R Z193 u66 66)⟩,⟨(R u85 Z1070 85),Z4934,(R Z7497 u18 18),(R u85 Z1070 85)⟩,⟨Z1871,Z5377,Z1871,Z1871⟩,⟨(R u112 Z2485 112),(R Z6090 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z357,Z3763,(R Z7121 u89 89),Z357⟩,⟨(R u96 Z1232 96),Z5034,(R (R Z7619 u52 52) u116 116),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z5492,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2978,(R (R Z6357 u18 18) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z538,Z4216,(R (R Z7259 u52 52) u116 116),Z538⟩,⟨(R u32 Z1432 32),Z5131,(R (R Z7824 u54 54) u58 58),(R u32 Z1432 32)⟩,⟨Z2225,Z5632,Z2225,Z2225⟩,⟨Z3141,(R Z6682 u54 54),Z3141,Z3141⟩⟩,⟨⟨(R Z721 u77 77),Z4802,(R Z7391 u54 54),(R Z721 u77 77)⟩,⟨Z1624,Z5254,Z1624,Z1624⟩,⟨(R u48 Z2349 48),Z5775,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z6816,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z261,Z3618,(R (R Z7023 u52 52) u116 116),Z261⟩,⟨(R u85 Z1125 85),Z4956,(R Z7537 u18 18),(R u85 Z1125 85)⟩,⟨(R Z1948 u54 54),Z5402,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2780,(R Z6158 u58 58),Z2780,Z2780⟩⟩,⟨⟨Z405,Z3857,(R (R Z7162 u52 52) u116 116),Z405⟩,⟨(R Z1328 u18 18),Z5058,(R Z7711 u89 89),(R Z1328 u18 18)⟩,⟨(R u112 Z2074 112),Z5525,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6414,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4560,(R Z7286 u54 54),Z565⟩,⟨Z1485,Z5153,(R (R Z7847 u54 54) u58 58),Z1485⟩,⟨(R u48 Z2243 48),Z5665,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3192,(R Z6726 u54 54),Z3192,Z3192⟩⟩,⟨⟨(R Z771 u77 77),Z4832,(R (R Z7409 u18 18) u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1646 96),Z5273,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z5817,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,(R Z6890 u89 89),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R Z6898 u58 58),(R u1 Z4 1)⟩,⟨Z777,Z4842,(R (R (R Z7417 u52 52) u77 77) u116 116),Z777⟩,⟨(R u96 Z1653 96),Z5293,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z5838,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z270,Z3647,(R (R Z7028 u54 54) u58 58),Z270⟩,⟨(R u85 Z1130 85),Z4965,(R (R Z7543 u18 18) u58 58),(R u85 Z1130 85)⟩,⟨Z1960,Z5418,Z1960,Z1960⟩,⟨(R Z2786 u114 114),(R Z6180 u18 18),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,Z7168,(R u1 Z415 1)⟩,⟨Z1348,Z5063,(R Z7716 u89 89),Z1348⟩,⟨(R Z2105 u33 33),Z5542,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3030,(R (R Z6427 u52 52) u116 116),Z3030,Z3030⟩⟩,⟨⟨Z588,Z4596,(R Z7294 u77 77),Z588⟩,⟨(R (R Z1515 u77 77) u89 89),Z5160,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2254 48),Z5672,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3204,(R Z6734 u18 18),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R Z6918 u18 18),(R u1 Z89 1)⟩,⟨(R Z957 u17 17),Z4905,(R (R Z7458 u58 58) u77 77),(R Z957 u17 17)⟩,⟨Z1770,Z5326,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z5958,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z300,Z3680,(R (R Z7062 u52 52) u116 116),Z300⟩,⟨(R u85 Z1177 85),Z4993,(R (R Z7559 u18 18) u54 54),(R u85 Z1177 85)⟩,⟨Z1996,Z5442,Z1996,Z1996⟩,⟨Z2832,(R Z6250 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z478,Z3879,(R (R Z7197 u54 54) u77 77),Z478⟩,⟨Z1378,Z5081,(R (R Z7776 u52 52) u116 116),Z1378⟩,⟨(R u34 Z2145 34),Z5588,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3049,(R (R Z6577 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z622,Z4749,(R Z7319 u18 18),Z622⟩,⟨(R u96 Z1556 96),Z5186,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2300,Z5712,Z2300,Z2300⟩,⟨Z3252,Z6757,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3530,(R Z6951 u18 18),Z161⟩,⟨(R Z1014 u52 52),Z4922,(R (R Z7483 u58 58) u77 77),(R Z1014 u52 52)⟩,⟨(R u34 Z1819 34),Z5353,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2469 48),(R Z6046 u18 18),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z336,Z3721,(R (R Z7090 u18 18) u54 54),Z336⟩,⟨(R u32 Z1203 32),Z5017,Z7605,(R u32 Z1203 32)⟩,⟨Z2022,Z5468,Z2022,Z2022⟩,⟨(R Z2891 u116 116),(R Z6319 u77 77),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z518,Z4092,(R (R Z7221 u52 52) u116 116),Z518⟩,⟨(R Z1412 u89 89),Z5116,(R (R (R Z7805 u52 52) u58 58) u116 116),(R Z1412 u89 89)⟩,⟨Z2205,Z5615,Z2205,Z2205⟩,⟨Z3108,(R Z6634 u54 54),Z3108,Z3108⟩⟩,⟨⟨Z679,Z4784,Z7375,Z679⟩,⟨(R u32 Z1582 32),Z5236,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z5744,Z2332,Z2332⟩,⟨Z3320,(R Z6799 u18 18),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3569,(R (R Z6987 u54 54) u89 89),(R u1 Z205 1)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z4939,(R (R Z7515 u18 18) u89 89),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5383,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z6113 u18 18),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z378,Z3823,(R (R Z7139 u52 52) u116 116),Z378⟩,⟨(R u96 Z1242 96),Z5040,(R (R Z7624 u54 54) u58 58),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5499,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,(R (R (R Z6377 u18 18) u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z545,Z4320,(R Z7273 u54 54),Z545⟩,⟨(R u96 Z1450 96),Z5140,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R u96 Z1450 96)⟩,⟨Z2231,Z5641,Z2231,Z2231⟩,⟨(R Z3155 u117 117),Z6713,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z737,Z4808,(R Z7396 u58 58),Z737⟩,⟨(R u32 Z1633 32),Z5261,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z5784,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,(R Z6858 u54 54),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z6903 u18 18),(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4860,(R Z7421 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5301,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z5845,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z281,Z3654,Z7037,Z281⟩,⟨Z1137,Z4972,(R (R Z7547 u18 18) u54 54),Z1137⟩,⟨(R Z1972 u98 98),Z5424,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2797,Z6202,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z423 1),Z3867,(R Z7173 u77 77),(R u1 Z423 1)⟩,⟨Z1352,Z5067,(R (R (R (R Z7720 u52 52) u58 58) u89 89) u116 116),Z1352⟩,⟨Z2110,Z5550,Z2110,Z2110⟩,⟨Z3034,Z6445,Z3034,Z3034⟩⟩,⟨⟨Z594,Z4734,(R (R Z7302 u54 54) u77 77),Z594⟩,⟨(R u32 Z1522 32),Z5168,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z5678,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3208,Z6740,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R Z6927 u54 54),(R u1 Z99 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4909,(R (R (R Z7468 u52 52) u77 77) u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5331,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z5970 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3699,(R (R Z7068 u18 18) u77 77),Z309⟩,⟨(R u85 Z1185 85),Z4997,(R Z7563 u18 18),(R u85 Z1185 85)⟩,⟨Z2002,Z5448,Z2002,Z2002⟩,⟨(R Z2836 u117 117),(R (R Z6272 u52 52) u116 116),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z486,Z3883,(R Z7201 u77 77),Z486⟩,⟨Z1394,Z5089,(R (R Z7783 u52 52) u116 116),Z1394⟩,⟨Z2168,Z5596,Z2168,Z2168⟩,⟨(R (R Z3073 u52 52) u58 58),(R Z6590 u58 58),(R (R Z3073 u52 52) u58 58),(R (R Z3073 u52 52) u58 58)⟩⟩,⟨⟨Z633,Z4755,(R Z7329 u58 58),Z633⟩,⟨(R u96 Z1560 96),Z5202,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,Z5719,Z2310,Z2310⟩,⟨Z3261,Z6762,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z185,Z3540,(R Z6955 u18 18),Z185⟩,⟨Z1018,Z4927,(R Z7488 u77 77),Z1018⟩,⟨Z1851,Z5362,Z1851,Z1851⟩,⟨(R u112 Z2474 112),Z6065,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3741,(R Z7094 u18 18),(R Z348 u67 67)⟩,⟨(R u32 Z1212 32),Z5022,Z7610,(R u32 Z1212 32)⟩,⟨Z2026,Z5474,Z2026,Z2026⟩,⟨(R u113 Z2927 113),(R (R (R Z6326 u52 52) u77 77) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4148,(R Z7241 u89 89),Z529⟩,⟨(R u32 Z1419 32),Z5121,(R Z7810 u54 54),(R u32 Z1419 32)⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6654 u52 52) u54 54) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4791,(R (R Z7384 u52 52) u116 116),Z695⟩,⟨(R u96 Z1602 96),Z5242,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨Z3325,(R (R Z6803 u18 18) u58 58),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3579,(R Z7004 u54 54),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R Z1116 u18 18) u21 21),Z4944,(R (R Z7520 u18 18) u89 89),(R (R Z1116 u18 18) u21 21)⟩,⟨(R Z1918 u117 117),Z5390,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2615 113),Z6133,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z386,Z3828,(R (R Z7152 u52 52) u116 116),Z386⟩,⟨Z1255,Z5045,(R (R (R Z7699 u52 52) u89 89) u116 116),Z1255⟩,⟨(R u112 Z2061 112),Z5511,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u114 114),(R (R Z6382 u18 18) u54 54),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z554,Z4436,(R (R Z7279 u52 52) u116 116),Z554⟩,⟨(R u96 Z1457 96),Z5144,(R (R Z7838 u52 52) u116 116),(R u96 Z1457 96)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6717 u18 18),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z747,Z4813,(R (R Z7402 u18 18) u77 77),Z747⟩,⟨(R u32 Z1638 32),Z5265,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z5801,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R (R Z6870 u52 52) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3447,Z6909,(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4867,(R (R Z7437 u77 77) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5306,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2410 48),Z5855,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z288,Z3663,(R (R Z7047 u52 52) u116 116),Z288⟩,⟨Z1141,Z4981,(R Z7551 u18 18),Z1141⟩,⟨(R Z1976 u98 98),Z5434,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2818,(R (R Z6210 u52 52) u116 116),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z441 65),Z3871,Z7181,(R u65 Z441 65)⟩,⟨(R Z1356 u89 89),Z5071,(R (R Z7727 u58 58) u89 89),(R Z1356 u89 89)⟩,⟨Z2128,Z5566,Z2128,Z2128⟩,⟨Z3041,(R (R (R Z6510 u52 52) u89 89) u116 116),Z3041,Z3041⟩⟩,⟨⟨Z605,Z4738,(R (R Z7309 u18 18) u89 89),Z605⟩,⟨(R u32 Z1532 32),Z5176,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z5691,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,Z6744,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R (R Z6932 u18 18) u77 77),(R u1 Z103 1)⟩,⟨Z980,Z4913,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),Z980⟩,⟨Z1799,Z5342,Z1799,Z1799⟩,⟨(R u48 Z2460 48),Z5998,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z316,Z3706,(R (R Z7079 u58 58) u77 77),Z316⟩,⟨(R u85 Z1189 85),Z5005,(R Z7580 u89 89),(R u85 Z1189 85)⟩,⟨Z2013,Z5459,Z2013,Z2013⟩,⟨(R (R Z2861 u52 52) u54 54),Z6290,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z497,Z3976,(R Z7208 u18 18),Z497⟩,⟨Z1404,Z5095,(R (R Z7788 u54 54) u58 58),Z1404⟩,⟨(R Z2184 u98 98),Z5602,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3081,(R (R Z6606 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z640,Z4761,(R (R Z7348 u54 54) u89 89),Z640⟩,⟨(R u32 Z1574 32),Z5211,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z5725,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6773 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3557,(R Z6960 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1037 u116 116),Z4931,(R Z7494 u18 18),(R Z1037 u116 116)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5374,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),(R (R Z6077 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3760,Z7103,Z353⟩,⟨(R u32 Z1221 32),Z5029,(R Z7615 u58 58),(R u32 Z1221 32)⟩,⟨Z2030,Z5483,Z2030,Z2030⟩,⟨(R Z2942 u89 89),(R Z6349 u18 18),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z533,Z4172,(R (R Z7245 u58 58) u89 89),Z533⟩,⟨(R u32 Z1426 32),Z5127,(R (R (R Z7820 u52 52) u58 58) u116 116),(R u32 Z1426 32)⟩,⟨Z2219,Z5626,Z2219,Z2219⟩,⟨Z3135,(R (R Z6666 u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R Z718 u77 77),Z4798,(R Z7388 u54 54),(R Z718 u77 77)⟩,⟨(R u96 Z1606 96),Z5250,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2346 u77 77),Z5770,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R (R Z6812 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3615,(R Z7017 u54 54),(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4952,(R (R (R Z7533 u18 18) u52 52) u116 116),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1924,Z5397,Z1924,Z1924⟩,⟨Z2774,(R (R Z6146 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z401,Z3852,(R (R Z7159 u52 52) u116 116),Z401⟩,⟨Z1307,Z5052,(R Z7705 u89 89),Z1307⟩,⟨(R u112 Z2070 112),Z5516,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z6398 u18 18),Z3006,Z3006⟩⟩,⟨⟨(R Z562 u67 67),Z4496,(R Z7283 u54 54),(R Z562 u67 67)⟩,⟨Z1472,Z5149,(R (R Z7843 u54 54) u58 58),Z1472⟩,⟨Z2240,Z5657,Z2240,Z2240⟩,⟨Z3189,Z6723,Z3189,Z3189⟩⟩,⟨⟨Z768,Z4828,(R (R (R Z7406 u18 18) u54 54) u77 77),Z768⟩,⟨(R u96 Z1643 96),Z5270,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z5809,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3454,Z6913,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4892,(R (R Z7442 u77 77) u89 89),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5317,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2430 112),Z5883,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3670,(R Z7054 u18 18),(R Z295 u66 66)⟩,⟨(R Z1170 u21 21),Z4986,(R (R (R Z7555 u18 18) u52 52) u116 116),(R Z1170 u21 21)⟩,⟨Z1989,Z5438,Z1989,Z1989⟩,⟨Z2822,Z6230,Z2822,Z2822⟩⟩,⟨⟨Z471,Z3875,Z7187,Z471⟩,⟨Z1372,Z5077,(R Z7732 u89 89),Z1372⟩,⟨Z2134,Z5575,Z2134,Z2134⟩,⟨Z3045,(R Z6530 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z617,Z4743,(R (R (R Z7314 u18 18) u52 52) u116 116),Z617⟩,⟨(R u96 Z1546 96),Z5182,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z5700,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3248,Z6748,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z152,Z3510,(R (R Z6943 u58 58) u77 77),Z152⟩,⟨(R (R Z988 u67 67) u81 81),Z4917,(R (R (R Z7478 u52 52) u77 77) u116 116),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z5346,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2464 48),Z6030,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z326,Z3713,(R Z7086 u18 18),Z326⟩,⟨Z1193,Z5013,(R Z7584 u89 89),Z1193⟩,⟨Z2018,Z5464,Z2018,Z2018⟩,⟨Z2870,(R (R Z6306 u77 77) u89 89),Z2870,Z2870⟩⟩,⟨⟨(R Z509 u66 66),Z4024,(R (R Z7212 u18 18) u58 58),(R Z509 u66 66)⟩,⟨(R Z1408 u89 89),Z5104,(R Z7798 u54 54),(R Z1408 u89 89)⟩,⟨Z2192,Z5609,Z2192,Z2192⟩,⟨Z3101,(R Z6618 u58 58),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4774,(R Z7352 u89 89),Z671⟩,⟨(R u32 Z1578 32),Z5217,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,Z5736,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3563,Z6967,Z194⟩,⟨(R u85 Z1071 85),Z4935,(R (R Z7498 u18 18) u58 58),(R u85 Z1071 85)⟩,⟨Z1873,Z5378,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z6097,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z365,Z3764,(R (R (R Z7122 u52 52) u89 89) u116 116),Z365⟩,⟨(R u96 Z1235 96),Z5035,(R (R (R Z7620 u52 52) u58 58) u116 116),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5493,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2979,(R (R Z6358 u18 18) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z539,Z4236,Z7265,Z539⟩,⟨(R u96 Z1440 96),Z5132,(R Z7826 u54 54),(R u96 Z1440 96)⟩,⟨Z2226,Z5633,Z2226,Z2226⟩,⟨Z3147,(R Z6685 u54 54),Z3147,Z3147⟩⟩,⟨⟨Z723,Z4803,(R Z7392 u58 58),Z723⟩,⟨(R u32 Z1628 32),Z5256,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z5777,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z6817,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z262,Z3619,(R (R (R Z7024 u52 52) u58 58) u116 116),Z262⟩,⟨(R u85 Z1126 85),Z4957,(R Z7539 u18 18),(R u85 Z1126 85)⟩,⟨Z1953,Z5403,Z1953,Z1953⟩,⟨(R (R Z2781 u114 114) u117 117),Z6166,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z406,Z3858,(R Z7163 u54 54),Z406⟩,⟨(R (R Z1329 u18 18) u58 58),Z5059,(R (R (R Z7712 u52 52) u89 89) u116 116),(R (R Z1329 u18 18) u58 58)⟩,⟨(R u112 Z2076 112),Z5535,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6418,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4564,Z7289,Z567⟩,⟨Z1489,Z5155,(R Z7848 u54 54),Z1489⟩,⟨(R u48 Z2247 48),Z5666,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,Z6727,Z3193,Z3193⟩⟩,⟨⟨(R Z772 u77 77),Z4833,(R (R Z7410 u18 18) u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1648 96),Z5279,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z5819,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,Z6900,(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4854,(R (R Z7418 u54 54) u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z5839,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z275,Z3649,(R Z7029 u54 54),Z275⟩,⟨(R u85 Z1131 85),Z4966,(R Z7544 u18 18),(R u85 Z1131 85)⟩,⟨Z1966,Z5421,Z1966,Z1966⟩,⟨Z2787,Z6182,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z417 1),Z3863,Z7169,(R u1 Z417 1)⟩,⟨Z1349,Z5064,(R Z7717 u89 89),Z1349⟩,⟨(R (R Z2107 u33 33) u57 57),Z5543,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3031,(R Z6430 u54 54),Z3031,Z3031⟩⟩,⟨⟨Z590,Z4604,(R (R Z7296 u77 77) u89 89),Z590⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u48 Z2255 48),Z5673,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3205,Z6735,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R Z6921 u89 89),(R u1 Z90 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4906,(R Z7459 u77 77),(R (R Z958 u17 17) u51 51)⟩,⟨Z1774,Z5327,Z1774,Z1774⟩,⟨(R u112 Z2435 112),Z5962,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z305,Z3684,(R Z7063 u54 54),Z305⟩,⟨(R u85 Z1178 85),Z4994,(R (R Z7560 u18 18) u54 54),(R u85 Z1178 85)⟩,⟨Z1998,Z5444,Z1998,Z1998⟩,⟨Z2833,Z6258,Z2833,Z2833⟩⟩,⟨⟨Z480,Z3880,(R Z7198 u77 77),Z480⟩,⟨Z1380,Z5082,(R Z7779 u58 58),Z1380⟩,⟨(R Z2159 u58 58),Z5589,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3050,(R (R Z6578 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨Z628,Z4750,(R (R Z7326 u52 52) u116 116),Z628⟩,⟨(R u96 Z1557 96),Z5188,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z5715,Z2305,Z2305⟩,⟨Z3253,(R (R Z6758 u52 52) u116 116),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z162,Z3531,(R Z6952 u18 18),Z162⟩,⟨(R (R Z1015 u18 18) u52 52),Z4923,(R Z7484 u77 77),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u34 Z1822 34),Z5354,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u48 Z2471 48),(R Z6048 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z341,Z3733,(R Z7091 u18 18),Z341⟩,⟨(R u32 Z1206 32),Z5019,(R (R Z7606 u52 52) u116 116),(R u32 Z1206 32)⟩,⟨Z2023,Z5469,Z2023,Z2023⟩,⟨(R Z2892 u116 116),(R Z6322 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z519,Z4096,(R Z7222 u54 54),Z519⟩,⟨Z1413,Z5117,(R (R Z7806 u52 52) u116 116),Z1413⟩,⟨Z2206,Z5616,Z2206,Z2206⟩,⟨Z3109,(R Z6641 u58 58),Z3109,Z3109⟩⟩,⟨⟨Z680,Z4786,(R Z7378 u54 54),Z680⟩,⟨(R u96 Z1599 96),Z5238,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z5745,Z2333,Z2333⟩,⟨Z3321,(R (R (R Z6800 u18 18) u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3572,(R (R Z6989 u58 58) u89 89),(R u1 Z207 1)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z4940,(R (R (R (R Z7516 u18 18) u52 52) u89 89) u116 116),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1899,Z5384,Z1899,Z1899⟩,⟨(R u113 Z2612 113),(R Z6114 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z379,Z3824,(R Z7140 u54 54),Z379⟩,⟨(R u96 Z1244 96),Z5041,(R Z7625 u54 54),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5501,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u114 114),(R (R (R Z6378 u18 18) u52 52) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z548,Z4332,Z7276,Z548⟩,⟨(R u96 Z1451 96),Z5141,(R (R (R Z7835 u52 52) u54 54) u116 116),(R u96 Z1451 96)⟩,⟨Z2232,Z5642,Z2232,Z2232⟩,⟨(R Z3156 u117 117),Z6714,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z738,Z4809,Z7397,Z738⟩,⟨(R u32 Z1634 32),Z5262,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z5788,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,Z6859,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3443,Z6904,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4861,(R Z7422 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5303,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z5846,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z282,Z3656,(R Z7038 u77 77),Z282⟩,⟨Z1138,Z4973,(R Z7548 u18 18),Z1138⟩,⟨(R Z1973 u98 98),Z5431,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2807,Z6206,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R Z7174 u18 18),(R u1 Z424 1)⟩,⟨Z1353,Z5068,(R (R (R Z7722 u52 52) u89 89) u116 116),Z1353⟩,⟨Z2113,Z5552,Z2113,Z2113⟩,⟨Z3035,Z6446,Z3035,Z3035⟩⟩,⟨⟨Z595,Z4735,(R (R Z7304 u58 58) u77 77),Z595⟩,⟨(R u32 Z1523 32),Z5172,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z5679,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3210,Z6741,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,Z6928,(R u1 Z100 1)⟩,⟨Z967,Z4910,(R (R Z7469 u54 54) u77 77),Z967⟩,⟨(R (R Z1791 u33 33) u51 51),Z5333,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z5978,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z310,Z3701,(R (R Z7071 u77 77) u89 89),Z310⟩,⟨(R u85 Z1186 85),Z5000,(R (R Z7564 u18 18) u58 58),(R u85 Z1186 85)⟩,⟨Z2004,Z5449,Z2004,Z2004⟩,⟨(R Z2837 u117 117),(R Z6274 u54 54),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z488,Z3884,(R Z7202 u18 18),Z488⟩,⟨Z1395,Z5091,(R (R (R Z7784 u52 52) u58 58) u116 116),Z1395⟩,⟨Z2169,Z5597,Z2169,Z2169⟩,⟨(R Z3075 u58 58),(R Z6591 u58 58),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z634,Z4757,Z7331,Z634⟩,⟨(R u96 Z1561 96),Z5203,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z5720,Z2311,Z2311⟩,⟨Z3262,(R Z6765 u18 18),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z186,Z3542,(R (R Z6956 u18 18) u58 58),Z186⟩,⟨Z1023,Z4928,(R (R Z7490 u18 18) u89 89),Z1023⟩,⟨Z1853,Z5363,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z6070,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3756,(R Z7096 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1215 32),Z5024,Z7611,(R u32 Z1215 32)⟩,⟨Z2027,Z5475,Z2027,Z2027⟩,⟨(R u113 Z2930 113),(R (R Z6330 u54 54) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z530,Z4152,(R (R (R Z7242 u52 52) u89 89) u116 116),Z530⟩,⟨(R u32 Z1420 32),Z5122,(R Z7816 u58 58),(R u32 Z1420 32)⟩,⟨Z2212,Z5623,Z2212,Z2212⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z6656 u52 52) u54 54) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4792,(R (R (R Z7385 u52 52) u58 58) u116 116),Z697⟩,⟨(R u96 Z1603 96),Z5247,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2343 u77 77),Z5761,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3326,(R Z6804 u18 18),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3596,(R (R Z7010 u52 52) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u54 54),Z4945,(R (R Z7521 u18 18) u89 89),(R (R (R Z1117 u18 18) u21 21) u54 54)⟩,⟨(R Z1920 u117 117),Z5393,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2616 113),Z6138,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,Z3829,(R Z7155 u58 58),Z391⟩,⟨(R (R Z1278 u17 17) u57 57),Z5046,(R (R Z7700 u54 54) u89 89),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5512,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),(R (R Z6390 u18 18) u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4444,(R (R (R Z7280 u52 52) u58 58) u116 116),Z557⟩,⟨(R u96 Z1458 96),Z5145,(R (R (R Z7840 u52 52) u58 58) u116 116),(R u96 Z1458 96)⟩,⟨Z2237,Z5653,Z2237,Z2237⟩,⟨(R (R Z3180 u54 54) u58 58),Z6718,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z748,Z4816,(R (R Z7403 u18 18) u77 77),Z748⟩,⟨(R u32 Z1639 32),Z5266,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z5802,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R (R (R Z6871 u52 52) u58 58) u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3449,Z6910,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z920,Z4869,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z920⟩,⟨(R u34 Z1727 34),Z5313,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2411 48),Z5858,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z289,Z3665,(R Z7048 u54 54),Z289⟩,⟨Z1147,Z4982,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z1147⟩,⟨Z1977,Z5435,Z1977,Z1977⟩,⟨Z2819,(R Z6214 u54 54),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z447 65),Z3872,(R (R Z7182 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1360,Z5072,(R Z7728 u89 89),Z1360⟩,⟨Z2130,Z5567,Z2130,Z2130⟩,⟨Z3042,(R (R Z6514 u54 54) u89 89),Z3042,Z3042⟩⟩,⟨⟨Z612,Z4740,(R Z7311 u18 18),Z612⟩,⟨(R u32 Z1533 32),Z5177,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z5692,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R Z6745 u58 58),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R Z6933 u77 77),(R u1 Z104 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z4914,(R (R (R Z7475 u52 52) u77 77) u116 116),(R (R Z983 u67 67) u81 81)⟩,⟨Z1808,Z5343,Z1808,Z1808⟩,⟨(R u48 Z2461 48),Z6002,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z320,Z3707,(R Z7081 u77 77),Z320⟩,⟨(R u85 Z1190 85),Z5006,(R Z7581 u89 89),(R u85 Z1190 85)⟩,⟨Z2014,Z5460,Z2014,Z2014⟩,⟨(R Z2865 u52 52),(R (R Z6293 u18 18) u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z501,Z3984,(R (R (R Z7209 u18 18) u52 52) u116 116),Z501⟩,⟨Z1405,Z5096,(R Z7795 u58 58),Z1405⟩,⟨Z2185,Z5603,Z2185,Z2185⟩,⟨Z3088,(R Z6609 u54 54),Z3088,Z3088⟩⟩,⟨⟨Z641,Z4763,(R Z7349 u89 89),Z641⟩,⟨(R u32 Z1575 32),Z5212,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z5727,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6777,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3559,Z6962,(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1040 u116 116),Z4932,(R (R (R Z7495 u18 18) u52 52) u116 116),(R Z1040 u116 116)⟩,⟨(R Z1869 u116 116),Z5375,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2481 112),(R (R Z6078 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3761,(R Z7104 u58 58),Z354⟩,⟨Z1224,Z5030,Z7617,Z1224⟩,⟨(R u48 Z2032 48),Z5488,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2973,(R Z6350 u18 18),Z2973,Z2973⟩⟩,⟨⟨Z534,Z4204,(R Z7246 u89 89),Z534⟩,⟨(R u32 Z1430 32),Z5128,(R (R Z7821 u52 52) u116 116),(R u32 Z1430 32)⟩,⟨Z2223,Z5630,Z2223,Z2223⟩,⟨Z3137,(R (R Z6670 u52 52) u116 116),Z3137,Z3137⟩⟩,⟨⟨(R Z719 u77 77),Z4799,(R (R Z7389 u54 54) u58 58),(R Z719 u77 77)⟩,⟨(R u96 Z1607 96),Z5251,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2347 u77 77),Z5772,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3333,(R Z6813 u54 54),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3616,(R Z7019 u58 58),Z247⟩,⟨(R u85 Z1122 85),Z4953,(R (R Z7534 u18 18) u54 54),(R u85 Z1122 85)⟩,⟨(R u34 Z1931 34),Z5398,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2775,(R Z6149 u54 54),Z2775,Z2775⟩⟩,⟨⟨Z403,Z3854,(R (R (R Z7160 u52 52) u58 58) u116 116),Z403⟩,⟨Z1310,Z5056,(R (R (R Z7706 u52 52) u89 89) u116 116),Z1310⟩,⟨(R u112 Z2071 112),Z5522,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z6400 u18 18),Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),Z4536,(R (R Z7284 u54 54) u58 58),(R Z563 u67 67)⟩,⟨Z1476,Z5150,(R Z7844 u54 54),Z1476⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨Z3190,Z6724,Z3190,Z3190⟩⟩,⟨⟨Z769,Z4829,(R (R Z7407 u18 18) u77 77),Z769⟩,⟨(R u96 Z1644 96),Z5271,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z5810,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,(R Z6886 u77 77),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3455,(R Z6914 u58 58),(R u1 Z40 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4899,(R (R Z7443 u77 77) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5318,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2431 112),Z5887,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3672,(R Z7057 u89 89),(R Z296 u66 66)⟩,⟨(R Z1172 u21 21),Z4989,(R (R (R Z7556 u18 18) u52 52) u116 116),(R Z1172 u21 21)⟩,⟨Z1990,Z5439,Z1990,Z1990⟩,⟨Z2823,(R Z6237 u18 18),Z2823,Z2823⟩⟩,⟨⟨Z472,Z3876,(R (R Z7188 u18 18) u77 77),Z472⟩,⟨Z1374,Z5078,(R (R Z7770 u52 52) u116 116),Z1374⟩,⟨Z2135,Z5579,Z2135,Z2135⟩,⟨Z3046,Z6569,Z3046,Z3046⟩⟩,⟨⟨Z619,Z4744,(R Z7316 u18 18),Z619⟩,⟨(R u96 Z1547 96),Z5183,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z5707,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3249,(R Z6750 u18 18),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3512,(R Z6946 u18 18),Z158⟩,⟨Z989,Z4919,(R (R Z7479 u54 54) u77 77),Z989⟩,⟨(R Z1815 u67 67),Z5347,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2465 48),Z6034,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z328,Z3715,(R Z7087 u18 18),Z328⟩,⟨Z1194,Z5014,(R Z7586 u89 89),Z1194⟩,⟨Z2019,Z5465,Z2019,Z2019⟩,⟨(R Z2887 u116 116),(R Z6313 u77 77),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z510 u66 66),Z4052,(R Z7213 u18 18),(R Z510 u66 66)⟩,⟨(R Z1409 u89 89),Z5108,Z7802,(R Z1409 u89 89)⟩,⟨Z2199,Z5610,Z2199,Z2199⟩,⟨(R Z3103 u116 116),Z6625,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z676,Z4775,(R (R Z7364 u52 52) u116 116),Z676⟩,⟨(R u32 Z1579 32),Z5225,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z5737,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6793 u18 18),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,(R Z6968 u58 58),(R u1 Z195 1)⟩,⟨(R u85 Z1076 85),Z4936,(R Z7499 u18 18),(R u85 Z1076 85)⟩,⟨(R Z1893 u33 33),Z5380,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2512 113),Z6098,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z366,Z3820,(R (R Z7123 u54 54) u89 89),Z366⟩,⟨(R u96 Z1236 96),Z5036,(R (R Z7621 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z5494,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R Z6370 u18 18),Z2984,Z2984⟩⟩,⟨⟨Z541,Z4276,(R (R Z7266 u52 52) u116 116),Z541⟩,⟨(R u96 Z1444 96),Z5133,Z7829,(R u96 Z1444 96)⟩,⟨Z2228,Z5636,Z2228,Z2228⟩,⟨Z3150,(R Z6686 u54 54),Z3150,Z3150⟩⟩,⟨⟨Z724,Z4804,Z7393,Z724⟩,⟨(R u32 Z1629 32),Z5257,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z5778,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R (R Z6833 u52 52) u89 89) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z263,Z3620,(R (R Z7025 u52 52) u116 116),Z263⟩,⟨(R u85 Z1127 85),Z4959,(R (R (R Z7540 u18 18) u52 52) u116 116),(R u85 Z1127 85)⟩,⟨Z1954,Z5404,Z1954,Z1954⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6174 u77 77),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R (R Z7164 u54 54) u58 58),(R u1 Z408 1)⟩,⟨(R Z1330 u58 58),Z5060,(R (R Z7713 u54 54) u89 89),(R Z1330 u58 58)⟩,⟨Z2079,Z5537,Z2079,Z2079⟩,⟨Z3026,Z6422,Z3026,Z3026⟩⟩,⟨⟨Z573,Z4568,(R Z7291 u58 58),Z573⟩,⟨(R Z1490 u21 21),Z5156,Z7851,(R Z1490 u21 21)⟩,⟨(R u48 Z2248 48),Z5667,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3194,(R Z6728 u58 58),Z3194,Z3194⟩⟩,⟨⟨(R Z773 u77 77),Z4837,(R (R Z7412 u77 77) u89 89),(R Z773 u77 77)⟩,⟨(R u96 Z1649 96),Z5280,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z5826,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,(R (R Z6895 u52 52) u116 116),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z6901,(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4857,(R Z7419 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5297,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z5841,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z276,Z3651,(R Z7030 u54 54),Z276⟩,⟨Z1133,Z4969,(R Z7545 u18 18),Z1133⟩,⟨Z1970,Z5422,Z1970,Z1970⟩,⟨Z2795,(R Z6190 u89 89),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z420 1),Z3864,(R Z7170 u58 58),(R u1 Z420 1)⟩,⟨Z1350,Z5065,(R (R (R (R Z7718 u52 52) u54 54) u89 89) u116 116),Z1350⟩,⟨(R (R Z2108 u33 33) u57 57),Z5544,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3032,Z6434,Z3032,Z3032⟩⟩,⟨⟨Z591,Z4656,(R Z7300 u77 77),Z591⟩,⟨(R u32 Z1520 32),Z5164,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z5674,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3206,(R Z6737 u89 89),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z6925,(R u1 Z91 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4907,(R Z7460 u77 77),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5328,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z5963,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z307,Z3686,Z7064,Z307⟩,⟨Z1180,Z4995,(R (R Z7561 u18 18) u58 58),Z1180⟩,⟨Z1999,Z5445,Z1999,Z1999⟩,⟨(R Z2834 u117 117),Z6266,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z481,Z3881,(R (R Z7199 u58 58) u77 77),Z481⟩,⟨Z1383,Z5083,Z7780,Z1383⟩,⟨Z2165,Z5590,Z2165,Z2165⟩,⟨Z3051,(R Z6581 u54 54),Z3051,Z3051⟩⟩,⟨⟨Z631,Z4751,(R Z7327 u54 54),Z631⟩,⟨(R u96 Z1558 96),Z5196,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,Z5716,Z2306,Z2306⟩,⟨Z3255,(R Z6759 u54 54),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z164,Z3533,(R (R (R Z6953 u18 18) u52 52) u116 116),Z164⟩,⟨Z1016,Z4924,(R (R Z7486 u58 58) u77 77),Z1016⟩,⟨(R u34 Z1831 34),Z5356,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2472 112),Z6050,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z346,Z3735,(R (R Z7092 u18 18) u58 58),Z346⟩,⟨(R u32 Z1209 32),Z5020,(R Z7607 u54 54),(R u32 Z1209 32)⟩,⟨Z2024,Z5470,Z2024,Z2024⟩,⟨(R u113 Z2921 113),(R Z6324 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4104,(R Z7224 u58 58),Z522⟩,⟨(R u32 Z1414 32),Z5118,(R (R Z7807 u52 52) u116 116),(R u32 Z1414 32)⟩,⟨Z2209,Z5618,Z2209,Z2209⟩,⟨Z3115,(R Z6642 u58 58),Z3115,Z3115⟩⟩,⟨⟨Z692,Z4789,(R Z7380 u58 58),Z692⟩,⟨(R u96 Z1600 96),Z5240,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,Z5746,Z2335,Z2335⟩,⟨Z3323,(R (R Z6801 u18 18) u54 54),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3575,(R Z6990 u89 89),(R u1 Z212 1)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z4942,(R (R Z7518 u18 18) u89 89),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1906,Z5385,Z1906,Z1906⟩,⟨(R u113 Z2613 113),Z6118,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3825,Z7145,Z380⟩,⟨(R u96 Z1245 96),Z5042,Z7632,(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5502,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u114 114),(R (R (R Z6380 u18 18) u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z550,Z4384,Z7277,Z550⟩,⟨(R u96 Z1452 96),Z5142,(R (R (R Z7836 u52 52) u54 54) u116 116),(R u96 Z1452 96)⟩,⟨Z2234,Z5645,Z2234,Z2234⟩,⟨(R Z3157 u117 117),Z6715,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z739,Z4810,(R (R Z7398 u18 18) u77 77),Z739⟩,⟨(R u32 Z1636 32),Z5263,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z5796,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3388,(R (R Z6863 u52 52) u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3445,(R Z6906 u89 89),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4862,(R (R Z7435 u77 77) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1723 34),Z5304,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2408 48),Z5848,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z283,Z3658,(R Z7039 u18 18),Z283⟩,⟨Z1139,Z4974,(R (R Z7549 u18 18) u58 58),Z1139⟩,⟨Z1974,Z5432,Z1974,Z1974⟩,⟨(R (R Z2810 u51 51) u53 53),Z6207,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z426 1),Z3869,(R Z7177 u89 89),(R u1 Z426 1)⟩,⟨(R Z1354 u89 89),Z5069,(R (R Z7723 u54 54) u89 89),(R Z1354 u89 89)⟩,⟨Z2116,Z5554,Z2116,Z2116⟩,⟨Z3037,(R Z6498 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z599,Z4736,(R Z7305 u77 77),Z599⟩,⟨(R u32 Z1530 32),Z5173,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z5685,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z6742 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z6930,(R u1 Z101 1)⟩,⟨Z969,Z4911,(R (R Z7471 u58 58) u77 77),Z969⟩,⟨Z1796,Z5339,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R Z5986 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z314,Z3703,(R (R (R Z7076 u52 52) u77 77) u116 116),Z314⟩,⟨(R u85 Z1187 85),Z5001,(R (R Z7565 u18 18) u58 58),(R u85 Z1187 85)⟩,⟨Z2007,Z5454,Z2007,Z2007⟩,⟨(R Z2839 u117 117),(R Z6282 u58 58),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z489,Z3885,(R (R Z7204 u18 18) u89 89),Z489⟩,⟨Z1396,Z5092,(R (R Z7785 u52 52) u116 116),Z1396⟩,⟨Z2172,Z5598,Z2172,Z2172⟩,⟨(R Z3077 u52 52),Z6594,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z638,Z4758,(R Z7344 u89 89),Z638⟩,⟨Z1572,Z5208,Z1572,Z1572⟩,⟨Z2312,Z5723,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6766,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3546,(R Z6957 u18 18),Z187⟩,⟨Z1027,Z4929,(R Z7492 u18 18),Z1027⟩,⟨(R (R Z1865 u98 98) u116 116),Z5368,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2477 112),Z6074,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3758,(R (R Z7101 u52 52) u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1218 32),Z5027,(R (R Z7612 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨Z2028,Z5476,Z2028,Z2028⟩,⟨(R u113 Z2933 113),(R (R Z6338 u58 58) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4156,(R (R Z7243 u54 54) u89 89),Z531⟩,⟨(R u32 Z1424 32),Z5125,(R (R (R Z7818 u52 52) u54 54) u116 116),(R u32 Z1424 32)⟩,⟨Z2214,Z5624,Z2214,Z2214⟩,⟨Z3132,(R (R (R Z6661 u52 52) u58 58) u116 116),Z3132,Z3132⟩⟩,⟨⟨Z714,Z4793,(R (R Z7386 u52 52) u116 116),Z714⟩,⟨(R u96 Z1604 96),Z5248,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2344 u77 77),Z5764,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3327,(R Z6805 u18 18),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3613,Z7012,(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R Z1119 u21 21) u54 54),Z4946,(R Z7531 u18 18),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1922 u117 117),Z5395,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2617 113),Z6142,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z3830,Z7157,Z392⟩,⟨(R (R Z1279 u17 17) u57 57),Z5049,(R Z7703 u89 89),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5514,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z6394 u18 18),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u67 67),Z4468,(R (R Z7281 u52 52) u116 116),(R Z559 u67 67)⟩,⟨Z1463,Z5146,(R (R (R Z7841 u52 52) u58 58) u116 116),Z1463⟩,⟨Z2238,Z5654,Z2238,Z2238⟩,⟨(R Z3182 u54 54),(R Z6720 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z749,Z4817,(R (R Z7404 u18 18) u77 77),Z749⟩,⟨(R u32 Z1640 32),Z5267,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z5805,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R (R Z6872 u52 52) u116 116),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3451,(R (R Z6911 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z4885,(R (R (R Z7439 u54 54) u77 77) u89 89),(R (R Z931 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5314,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2428 112),Z5862,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z293,Z3666,Z7052,Z293⟩,⟨Z1148,Z4984,(R (R (R Z7553 u18 18) u52 52) u116 116),Z1148⟩,⟨Z1983,Z5436,Z1983,Z1983⟩,⟨Z2820,(R Z6221 u58 58),Z2820,Z2820⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3873,(R Z7183 u54 54),(R (R Z455 u77 77) u89 89)⟩,⟨Z1363,Z5073,(R Z7729 u89 89),Z1363⟩,⟨Z2131,Z5570,Z2131,Z2131⟩,⟨Z3043,(R (R Z6522 u58 58) u89 89),Z3043,Z3043⟩⟩,⟨⟨Z614,Z4741,(R Z7312 u18 18),Z614⟩,⟨(R u32 Z1534 32),Z5179,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z5693,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,Z6746,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R (R (R Z6940 u52 52) u77 77) u116 116),Z141⟩,⟨(R (R Z985 u67 67) u81 81),Z4915,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),(R (R Z985 u67 67) u81 81)⟩,⟨Z1812,Z5344,Z1812,Z1812⟩,⟨(R u48 Z2462 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z321,Z3708,(R Z7082 u18 18),Z321⟩,⟨Z1191,Z5007,(R (R (R Z7582 u52 52) u89 89) u116 116),Z1191⟩,⟨Z2015,Z5462,Z2015,Z2015⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z6294 u18 18) u77 77),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R Z506 u66 66),Z4012,(R (R Z7210 u18 18) u54 54),(R Z506 u66 66)⟩,⟨Z1406,Z5097,Z7796,Z1406⟩,⟨(R Z2188 u98 98),Z5606,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3099 u116 116),(R Z6610 u54 54),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z643,Z4769,(R (R Z7350 u58 58) u89 89),Z643⟩,⟨(R u32 Z1576 32),Z5213,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2317,Z5732,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6779 u18 18) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3560,(R (R Z6965 u52 52) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1041 u116 116),Z4933,(R (R Z7496 u18 18) u54 54),(R Z1041 u116 116)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5376,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),(R Z6081 u54 54),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z356,Z3762,Z7106,Z356⟩,⟨(R u96 Z1229 96),Z5032,(R (R (R Z7618 u52 52) u54 54) u116 116),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5489,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2975,(R Z6351 u18 18),Z2975,Z2975⟩⟩,⟨⟨Z536,Z4212,(R Z7247 u89 89),Z536⟩,⟨(R u32 Z1431 32),Z5129,(R (R Z7822 u52 52) u116 116),(R u32 Z1431 32)⟩,⟨Z2224,Z5631,Z2224,Z2224⟩,⟨Z3138,(R Z6673 u54 54),Z3138,Z3138⟩⟩,⟨⟨(R Z720 u77 77),Z4800,(R Z7390 u54 54),(R Z720 u77 77)⟩,⟨(R u96 Z1608 96),Z5253,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z5773,Z2348,Z2348⟩,⟨Z3335,Z6814,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3617,(R (R (R Z7022 u52 52) u54 54) u116 116),Z249⟩,⟨(R u85 Z1124 85),Z4954,(R Z7535 u18 18),(R u85 Z1124 85)⟩,⟨(R u34 Z1937 34),Z5401,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2776,Z6153,Z2776,Z2776⟩⟩,⟨⟨Z404,Z3856,(R (R Z7161 u52 52) u116 116),Z404⟩,⟨Z1313,Z5057,(R Z7710 u89 89),Z1313⟩,⟨(R u112 Z2073 112),Z5523,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z6406 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4556,(R Z7285 u54 54),(R Z564 u67 67)⟩,⟨Z1482,Z5151,(R (R Z7846 u54 54) u58 58),Z1482⟩,⟨Z2242,Z5663,Z2242,Z2242⟩,⟨Z3191,(R (R Z6725 u52 52) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z770,Z4831,(R (R (R Z7408 u18 18) u58 58) u77 77),Z770⟩,⟨(R u96 Z1645 96),Z5272,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z5816,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R Z6887 u18 18),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3456,Z6915,(R u34 (R u1 Z42 1) 34)⟩,⟨Z936,Z4903,(R (R (R Z7455 u52 52) u77 77) u116 116),Z936⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5320,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2432 112),Z5951,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3675,Z7059,(R Z298 u66 66)⟩,⟨Z1173,Z4990,(R (R Z7557 u18 18) u54 54),Z1173⟩,⟨Z1993,Z5440,Z1993,Z1993⟩,⟨Z2830,(R Z6238 u18 18),Z2830,Z2830⟩⟩,⟨⟨Z473,Z3877,(R Z7189 u77 77),Z473⟩,⟨Z1375,Z5079,Z7772,Z1375⟩,⟨Z2136,Z5582,Z2136,Z2136⟩,⟨Z3047,Z6573,Z3047,Z3047⟩⟩,⟨⟨Z620,Z4745,(R (R Z7317 u18 18) u58 58),Z620⟩,⟨(R u96 Z1548 96),Z5184,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z5710,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,(R Z6753 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z159,Z3515,(R (R Z6948 u18 18) u89 89),Z159⟩,⟨(R Z1010 u18 18),Z4920,(R (R (R Z7480 u54 54) u58 58) u77 77),(R Z1010 u18 18)⟩,⟨(R Z1817 u67 67),Z5351,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2466 48),(R Z6042 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z334,Z3716,(R Z7088 u18 18),Z334⟩,⟨Z1199,Z5015,(R Z7587 u89 89),Z1199⟩,⟨Z2020,Z5466,Z2020,Z2020⟩,⟨(R Z2888 u116 116),(R Z6314 u77 77),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R Z511 u66 66),Z4084,(R Z7214 u18 18),(R Z511 u66 66)⟩,⟨(R Z1410 u89 89),Z5109,(R (R (R Z7803 u52 52) u54 54) u116 116),(R Z1410 u89 89)⟩,⟨Z2203,Z5611,Z2203,Z2203⟩,⟨(R Z3104 u116 116),(R (R Z6629 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z677,Z4778,(R Z7367 u58 58),Z677⟩,⟨(R u32 Z1580 32),Z5228,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z5738,Z2327,Z2327⟩,⟨Z3317,(R (R Z6795 u18 18) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,Z6970,(R u1 Z199 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z4937,(R Z7500 u18 18),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5381,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2513 113),Z6102,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z375,Z3821,(R Z7126 u89 89),Z375⟩,⟨(R u96 Z1238 96),Z5037,(R (R Z7622 u52 52) u116 116),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5497,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,(R Z6373 u18 18),Z2985,Z2985⟩⟩,⟨⟨Z542,Z4280,(R Z7267 u54 54),Z542⟩,⟨(R u96 Z1445 96),Z5138,(R Z7830 u58 58),(R u96 Z1445 96)⟩,⟨Z2229,Z5637,Z2229,Z2229⟩,⟨(R Z3152 u117 117),(R Z6701 u58 58),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z735,Z4806,Z7394,Z735⟩,⟨(R u32 Z1630 32),Z5259,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2352 48),Z5781,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,(R (R Z6850 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z267,Z3641,(R (R Z7026 u52 52) u116 116),Z267⟩,⟨(R u85 Z1128 85),Z4960,(R (R Z7541 u18 18) u54 54),(R u85 Z1128 85)⟩,⟨Z1958,Z5406,Z1958,Z1958⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6175 u77 77),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R Z7165 u54 54),(R u1 Z411 1)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5061,(R Z7714 u89 89),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨Z3028,(R (R Z6425 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨Z581,Z4572,Z7292,Z581⟩,⟨(R u85 Z1501 85),Z5158,(R Z7852 u58 58),(R u85 Z1501 85)⟩,⟨(R u48 Z2249 48),Z5670,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3201,Z6729,Z3201,Z3201⟩⟩,⟨⟨(R Z774 u77 77),Z4839,(R Z7415 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1650 96),Z5287,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z5833,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z6896 u54 54),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34352 ok34352)
