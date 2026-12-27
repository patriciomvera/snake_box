import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s27517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896026197850478526480) (lf 57349) (lf 57349)) (node (lf 12685058213) (lf 9298077849736501100602) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262509879364) (lf 9076680864566774104072) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1117028513516011702) (lf 8707745998485074772004) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198828687) (lf 7896017195049270280216) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 10805673996) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1125977980355690510) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 137452510462026) (lf 2105597) (lf 2105597))) (node (node (lf 12684861581) (lf 7379535384781250838556) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857246212) (lf 1157532867514368038) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16242262244) (lf 134148203429910) (lf 16242262244) (lf 16242262244)) (lf 3424553)) (node (node (lf 11342766217) (lf 9371864810638310735902) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082829) (lf 1157562559026380908) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734767) (lf 1107975676205760538) (lf 17114734767) (lf 17114734767)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 6346391613663047041048) (lf 4764917767) (lf 4764917767)) (node (lf 104465954168998) (lf 9298239989218691383372) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804653068487) (lf 882782497342177292) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936701104218) (lf 107763280150566) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7674638256168252850316) (lf 7822320290746845429784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341879) (lf 1098966829294845966) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 9002758783581515202574) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1126007667169984562) (lf 3449251) (lf 3449251))) (node (node (lf 122058542678175) (lf 8855419025868775440412) (lf 122058542678175) (lf 122058542678175)) (node (lf 117661570236615) (lf 17248600134) (lf 117661570236615) (lf 117661570236615)) (node (lf 16175112361) (lf 909818389160312854) (lf 16175112361) (lf 16175112361)) (lf 3277107)) (node (node (lf 130303739076749) (lf 7379517376979811090472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 891787497707847688) (lf 1695823) (lf 1695823)) (node (lf 1974481) (lf 15838576666) (lf 1974481) (lf 1974481)) (lf 3244397))) (node (node (node (lf 109961364504713) (lf 6420223625954293252120) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622839) (lf 9372063014101892137072) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 107761535320076) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 9076689888258703278118) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 47832447000599) (lf 9372026936926361485336) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 141303619682326) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 1062927584633176078) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 891820483862380612) (lf 3457297) (lf 3457297))) (node (node (lf 1315075283132653572) (lf 7379472335485979164702) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14564270279) (lf 141300398063666) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 108856349179926) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 11745419407) (lf 9372026945722454507560) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 6125057697579801018376) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576181) (lf 111056177938458) (lf 139104664576181) (lf 139104664576181)) (lf 3424633))) (node (node (node (lf 94568470151309) (lf 7895981166252251250712) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451705696443) (lf 88519813513224) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 882783596853772302) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 111063828348996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 50029859676187) (lf 6420223628153316507676) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 1157516374705487908) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 9002920913168100835342) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 9076707920249398837318) (lf 3277083) (lf 3277083))) (node (node (lf 3691307015) (lf 7600896314765679738910) (lf 3691307015) (lf 3691307015)) (node (lf 128656686547147) (lf 108862456348742) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104396091621) (lf 1107996566926999574) (lf 139104396091621) (lf 139104396091621)) (lf 3260747)) (node (node (lf 11879686289) (lf 9298140896832749518900) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 107761266884616) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 111061680865316) (lf 69827109511223) (lf 69827109511223)) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 9372026932528314974224) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796951) (lf 9298122885732774887482) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804037) (lf 1062924286098554888) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393817) (lf 9076689887159191650340) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 927837191354318991) (lf 7600878297068635340824) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058205) (lf 1098966829160628236) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 7305649321597894688782) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 16778215506) (lf 3187075) (lf 3187075))) (node (node (lf 17044242358287) (lf 7896044218846057807900) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 1107976778603741222) (lf 116561924391109) (lf 116561924391109)) (node (lf 1876133) (lf 11006148630) (lf 1876133) (lf 1876133)) (lf 3375405)) (node (node (lf 6789194545579406164104) (lf 8855419026968287068190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 7305541231908302716936) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114456239) (lf 891803990382395418) (lf 17114456239) (lf 17114456239)) (lf 3424599))) (node (node (node (lf 22541129293829) (lf 6862900447727854010392) (lf 22541129293829) (lf 22541129293829)) (node (lf 3825655861) (lf 9372081008709192351820) (lf 3825655861) (lf 3825655861)) (node (lf 135254427492550) (lf 6125057699778824273932) (lf 135254427492550) (lf 135254427492550)) (node (lf 140204713140459) (lf 129753513033766) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1482905) (lf 9371846792941266337816) (lf 1482905) (lf 1482905)) (node (lf 12819325111) (lf 141298250317846) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 1098987168514752562) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 9372026939125384740892) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 1318994) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 1107976775717404694) (lf 16712081609) (lf 16712081609)) (lf 3424565)) (node (node (lf 1062952877965025420) (lf 9150404808059149271080) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 43435743043599) (lf 1098953083653898248) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 107756703334426) (lf 16846348531) (lf 16846348531)) (lf 3408241))) (node (node (node (lf 1155085) (lf 7379454317788934766616) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 88520216551438) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 129751768203276) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 1062940778772971558) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10256777031044749778950) (lf 6641539521041959993372) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1056829) (lf 141298250317850) (lf 1056829) (lf 1056829)) (node (lf 14966972575) (lf 882783597793673230) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 9224263857341322543172) (lf 3211543) (lf 3211543))) (node (node (lf 125905692598437) (lf 7379481342685233922078) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 17247649842) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 134148203626518) (lf 1941613) (lf 1941613)) (lf 3227973)) (node (node (lf 7583703087) (lf 9371864818334892130348) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 8707601867903835865096) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461525) (lf 1108019656671526938) (lf 139104664461525) (lf 139104664461525)) (lf 3539321))) (node (node (node (lf 918828892453732493) (lf 7379481339386699038744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548349) (lf 1157559253780561928) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1062927584632946702) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889002893577273406) (lf 135253084520516) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1270064574955225115) (lf 6862963500321660567580) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105529) (lf 141298250432548) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 1107963581578231822) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 1107996566927065162) (lf 3391773) (lf 3391773))) (node (node (lf 12215189671) (lf 8855274911780210950174) (lf 12215189671) (lf 12215189671)) (node (lf 59928551710789) (lf 1157560357452955718) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 137447141425174) (lf 139104127590605) (lf 139104127590605)) (lf 3391821)) (node (node (lf 168228903354419) (lf 9371846809433940754486) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 129751499767816) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 135250937036836) (lf 140204444672243) (lf 140204444672243)) (lf 3441023)))) (node (node (node (node (lf 1006706695) (lf 6420169582758764707864) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 9298140900131284402234) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 9224434961141814099976) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125068344) (lf 9076707901557701165092) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 26939175854089) (lf 9150404799263056248856) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 747686058359308302) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 9002749776382260445198) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 135256305746036) (lf 3252619) (lf 3252619))) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 1056818) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 90165456699414) (lf 16443547845) (lf 16443547845)) (lf 3506477)) (node (node (lf 11068316686594672459788) (lf 9372026940224896368670) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306960629957) (lf 78074452492296) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084542638) (lf 1098969576328445978) (lf 139654084542638) (lf 139654084542638)) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 7822131139562495524888) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639449) (lf 9298140915524447191126) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 738667310205927436) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 882796790993535014) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1745077) (lf 8043708241229526974488) (lf 1745077) (lf 1745077)) (node (lf 12819292335) (lf 2105366) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 129751902421006) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 1107996566926999602) (lf 3178765) (lf 3178765))) (node (node (lf 1319071) (lf 6715371534432717832222) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039095364) (lf 17248911468) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136355549839560) (lf 13288128534) (lf 136355549839560) (lf 136355549839560)) (lf 3506487)) (node (node (lf 1360121175547961358) (lf 8043618178033072422952) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12322848423588720590862) (lf 747672307484540936) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867061) (lf 135247849472026) (lf 68727597867061) (lf 68727597867061)) (lf 3506545))) (node (node (node (lf 42334217707533) (lf 7895963151853741735960) (lf 42334217707533) (lf 42334217707533)) (node (lf 33539064487963) (lf 137449759055994) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 882782497342373900) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 13288128562) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598984) (lf 7600770212876601507868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788214909369626001440) (lf 107762944606234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 7453376396575170412558) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 9224281871739832057924) (lf 3408153) (lf 3408153))) (node (node (lf 125355869667493) (lf 7822230222052832739358) (lf 125355869667493) (lf 125355869667493)) (node (lf 1663051) (lf 1157533969039278148) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 107757643005974) (lf 68726792233005) (lf 68726792233005)) (lf 3211591)) (node (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 7231871349203642138632) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513076) (lf 7231871364596804927524) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277179))) (node (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 76974471200780) (lf 8389107771) (lf 8389107771)) (node (lf 122060556427466) (lf 738668406630465550) (lf 122060556427466) (lf 122060556427466)) (node (lf 17114783967) (lf 129755660517446) (lf 17114783967) (lf 17114783967))) (node (node (lf 33537051025421) (lf 6862972507520915324956) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 90170758676516) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 90162369609750) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 9224471026222716846154) (lf 3490079) (lf 3490079))) (node (node (lf 10920724715757726105608) (lf 7527172388865490616350) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928820162629) (lf 141303082745938) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 11006148634) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457359)) (node (node (lf 31339638579237) (lf 9371909859828724056118) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505596499) (lf 882780298319118344) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 909817289648783396) (lf 140204444672183) (lf 140204444672183)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1543626759) (lf 7895909108658213191704) (lf 1543626759) (lf 1543626759)) (node (lf 65424633159703) (lf 9372026963314640552008) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 738667307118837772) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 1107975676206137380) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849072140) (lf 7600896311467144855576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 1157532865903755278) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 7305658328797149446158) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 909834881834975282) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431767) (lf 9371864809538799108124) (lf 52231030431767) (lf 52231030431767)) (node (lf 5839118407) (lf 17248583748) (lf 5839118407) (lf 5839118407)) (node (lf 974887) (lf 1125990074983677974) (lf 974887) (lf 974887)) (lf 3211569)) (node (node (lf 130304007577765) (lf 6715425583125804515368) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 738665108095549448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577380161132188794928) (lf 13153894426) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 9150296712871999160344) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639513) (lf 9372081014206750490710) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 91268860657676) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 9002893904764476096550) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14295670941) (lf 7896161310237346398232) (lf 14295670941) (lf 14295670941)) (node (lf 17114325167) (lf 10805198870) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 882783596854001678) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 137447141425202) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 7822176178857304195102) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 17248993398) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355549610152) (lf 16375513110) (lf 136355549610152) (lf 136355549610152)) (lf 3408193)) (node (node (lf 11879702695) (lf 9150512894450206359592) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 1062924286098096136) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 1098986069003108378) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 9297915701458217795608) (lf 95118293082253) (lf 95118293082253)) (node (lf 67623924949019) (lf 9127075848) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278171) (lf 738668406630432782) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 16375513138) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393353) (lf 8855148809891132719132) (lf 12416393353) (lf 12416393353)) (node (lf 1564833) (lf 134151224066074) (lf 1564833) (lf 1564833)) (node (lf 1056861) (lf 9076689875064563744782) (lf 1056861) (lf 1056861)) (node (lf 3522841) (lf 1126007667170099268) (lf 3522841) (lf 3522841))) (node (node (lf 30239321546759) (lf 8043600158137004769310) (lf 30239321546759) (lf 30239321546759)) (node (lf 181425459003467) (lf 1157559257807093828) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441399271468) (lf 1107994367903711254) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490121)) (node (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 9002758780282980319240) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040562678857908) (lf 9224119724561060380708) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3391869))) (node (node (node (lf 9961593105863934074886) (lf 9371729699350954491928) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094009373) (lf 1157515273583230988) (lf 4094009373) (lf 4094009373)) (node (lf 137453853434058) (lf 891790796242763790) (lf 137453853434058) (lf 137453853434058)) (node (lf 1056893) (lf 13556662346) (lf 1056893) (lf 1056893))) (node (node (lf 10478164982626875817996) (lf 6863008536317934354460) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459212463857270853) (lf 11140382753) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 108856348983318) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)) (node (node (lf 101716168335525) (lf 9150485867354883948574) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 137449758998610) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 909817289648668698) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227987)) (node (node (lf 11363464596172608782372) (lf 9372062982216054931510) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 51132995625029) (lf 1107960283043086344) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805995245751) (lf 1107975676205875236) (lf 135805995245751) (lf 135805995245751)) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 17314136068) (lf 9371765723749927010320) (lf 17314136068) (lf 17314136068)) (node (lf 16443154597) (lf 8043708259921224646714) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 891787498513547272) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371592886) (lf 9076680879959936892964) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 95668115996815) (lf 6863008534118911098904) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107357) (lf 17248124940) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 6125057700878335901710) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 15838576722) (lf 2105593) (lf 2105593))) (node (node (lf 14832345229) (lf 7527109337371195686940) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 141298384912422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941733) (lf 135247849275414) (lf 1941733) (lf 1941733)) (lf 3457321)) (node (node (lf 11879653541) (lf 8043708244528061857822) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 630578716099051528) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174932143) (lf 1125990074983677978) (lf 16174932143) (lf 16174932143)) (lf 3424597))) (node (node (node (lf 1122313) (lf 6420178589958019465240) (lf 1122313) (lf 1122313)) (node (lf 1107989974287311014) (lf 9372026965513663807564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 76971317084172) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702428837122097210) (lf 108862791794726) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252850312) (lf 8855337958876459368472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228243487) (lf 1107974028549603342) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 9076545759876487626766) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 909835981346619442) (lf 3482023) (lf 3482023))) (node (node (lf 999903581619609742) (lf 9150566931048665137180) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13826064583) (lf 13556596769) (lf 13826064583) (lf 13826064583)) (node (lf 16711983305) (lf 91264968343574) (lf 16711983305) (lf 16711983305)) (lf 3309875)) (node (node (lf 130304812884109) (lf 7600878305864728363048) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 909801896485765128) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974449) (lf 16375513114) (lf 1974449) (lf 1974449)) (lf 3309933))) (node (node (node (lf 109962438246537) (lf 6641584554839210524696) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416622761) (lf 9372081028500401651824) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 108861046964236) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 9224263840848648126502) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30238650327047) (lf 6198817663272125448220) (lf 30238650327047) (lf 30238650327047)) (node (lf 516145) (lf 141303753916438) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 1107963581577969678) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 8707755023276515573828) (lf 3490065) (lf 3490065))) (node (node (lf 1315079681179164676) (lf 7895981169550786134046) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119310502125705) (lf 108862456250418) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056427) (lf 111055640870934) (lf 2056427) (lf 2056427)) (lf 3547567)) (node (node (lf 12819226767) (lf 9371765739143089799212) (lf 12819226767) (lf 12819226767)) (node (lf 13893197967) (lf 90169080578056) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028053) (lf 1098989367538040858) (lf 139104933028053) (lf 139104933028053)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 6641611576436974796824) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705696443) (lf 141296371646472) (lf 137451705696443) (lf 137451705696443)) (node (lf 50033349713947) (lf 891790796242731022) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 13154009156) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 6862945485923151052828) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105533) (lf 11006148641) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 9076707889463073259534) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 1098987168514850886) (lf 3293467) (lf 3293467))) (node (node (lf 10846928735012546469894) (lf 7822257243650597011486) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 128657491853515) (lf 141300532396102) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104396091597) (lf 1126010965704917014) (lf 139104396091597) (lf 139104396091597)) (lf 3293515)) (node (node (lf 16174686381) (lf 9372026952319524274228) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 108860778528776) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 11006525476) (lf 66528440148023) (lf 66528440148023)) (lf 3539325)))) (node (node (node (node (lf 2483134469) (lf 9372080975723843518480) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 9371909862027747311674) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 1098953083654389768) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393785) (lf 909817290185850916) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113261375897743) (lf 7822239225953552613400) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091061) (lf 1157559254048997388) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 7453223274187839537166) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870935) (lf 8043618171436002656284) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358017413317) (lf 1157560355305472038) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443613413) (lf 90163309215766) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 639585915353808904) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084772046) (lf 909818389160312858) (lf 139654084772046) (lf 139654084772046)) (lf 3539287))) (node (node (node (lf 40133315338245) (lf 7379409281792660979736) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825655849) (lf 9372026966613175435342) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568621101254) (lf 90169349013516) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067163867) (lf 134151559610406) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1745049) (lf 9371864807339775852568) (lf 1745049) (lf 1745049)) (node (lf 12819325103) (lf 270358) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 108861181181966) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 1107994367903711282) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 6346436652957855711262) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 1056850) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081577) (lf 1125991174495322134) (lf 16712081577) (lf 16712081577)) (lf 3359031)) (node (node (lf 8707709976289488437388) (lf 9371765736944066543656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 1107960283042856968) (lf 52232104534031) (lf 52232104534031)) (node (lf 137455464251635) (lf 108856349179930) (lf 137455464251635) (lf 137455464251635)) (lf 3441009))) (node (node (node (lf 15944059559941) (lf 7527028270378879615000) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622825) (lf 141303082745889) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 134149814779916) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 1107976775717765158) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10256777044238889312262) (lf 6862900449926877265948) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 466993) (lf 1318938) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 8707745986390446866446) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 909834882371895364) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 8043564129339985739806) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490495625) (lf 141303082745906) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 135247849472022) (lf 68727060930637) (lf 68727060930637)) (lf 3260741)) (node (node (lf 3288703017) (lf 9298140892434703007788) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 9076536749378697986056) (lf 14966972559) (lf 14966972559)) (node (lf 139104664461493) (lf 1126034055449444378) (lf 139104664461493) (lf 139104664461493)) (lf 3187075))) (node (node (node (lf 1171471) (lf 7527055291976643887128) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 1107974028146950152) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 1098956382188781582) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893308837950) (lf 137452107808836) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1270064576834273307) (lf 8043555121041219354652) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1450145) (lf 882795697723179044) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9003074035555431710734) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 1126010965704982602) (lf 3440925) (lf 3440925))) (node (node (lf 12215238823) (lf 9150422816960100646942) (lf 12215238823) (lf 12215238823)) (node (lf 42336231399437) (lf 111061479604298) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 1099008059235991574) (lf 139104127590573) (lf 139104127590573)) (lf 3457357)) (node (node (lf 168229171789875) (lf 9298077847537477845046) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 134149546344456) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538391) (lf 137449960325156) (lf 136905775538391) (lf 136905775538391)) (lf 3473791)))) (node (node (node (node (lf 1543577607) (lf 6862891440528599253016) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258007) (lf 9371927876426256826426) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 6051171644292049518604) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 9224281854147646013476) (lf 16712130805) (lf 16712130805))) (node (node (lf 44531361898505) (lf 9297978751853001097240) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 9529729038) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 9076536752677232869390) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 137455329034356) (lf 3260675) (lf 3260675))) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 5302198343) (lf 2105394) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1062939679260966934) (lf 16443547813) (lf 16443547813)) (lf 3522861)) (node (node (lf 11068532865974057410572) (lf 9372080983420424912926) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793800333) (lf 7231763262812585050120) (lf 121509793800333) (lf 121509793800333)) (node (lf 139653681889454) (lf 1107976775717404698) (lf 139653681889454) (lf 139653681889454)) (lf 3408225))) (node (node (node (lf 79790579942186610048679940) (lf 7895918115857467949080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8120639541) (lf 9371927891819419615318) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 8707601870102859120652) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 909818389160411174) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12147990681) (lf 9150512885654113337368) (lf 12147990681) (lf 12147990681)) (node (lf 12819292319) (lf 17247387670) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 134149948997646) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 1126010965704917042) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 16375881844) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136355549839528) (lf 13556596758) (lf 136355549839528) (lf 136355549839528)) (lf 3359035)) (node (node (lf 11142112670088899641358) (lf 7822320299542938452008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 9127018504) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 137447141163034) (lf 66528305913909) (lf 66528305913909)) (lf 3539313))) (node (node (node (lf 42334217805837) (lf 8043537104443686584344) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624059232283) (lf 725156514947497992) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 76971317280780) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 13556596786) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330573028833030774806) (lf 7822131141761518780444) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564861) (lf 141300398063642) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 891790797048430606) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 1062957271447388228) (lf 3424537) (lf 3424537))) (node (node (lf 125356406538405) (lf 7896017198347805163550) (lf 125356406538405) (lf 125356406538405)) (node (lf 50033081294923) (lf 107762944720964) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441600868428) (lf 1126007667169984534) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342663)) (node (node (lf 7583703081) (lf 9297996778346138517550) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 7305658325498614562824) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618382004) (lf 7305658340891777351716) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3309947))) (node (node (node (lf 43433863553039) (lf 8043564126041450856472) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 141296639623180) (lf 4094074925) (lf 4094074925)) (node (lf 137453853442267) (lf 747675606019424270) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099733975230) (lf 134153707094086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069837) (lf 8043564128240474112028) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 1157554857613033508) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 91262015455254) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 1099008059235991634) (lf 3178789) (lf 3178789))) (node (node (lf 10920724719606218145800) (lf 7822320294045380313118) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388872717) (lf 141303619682386) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 90163309215770) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539279)) (node (node (lf 64325255864371) (lf 9298140897932261146678) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 891787497708077064) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 90165456814116) (lf 136905775308983) (lf 136905775308983)) (lf 5829873768000938803216)))) (node (node (node (node (lf 2617368583) (lf 8043483061248158040088) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 9371900864724097204300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 747674506507796492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979451) (lf 9224434976534976888868) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849072136) (lf 7896044216647034552344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 891801246435426318) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 7453232281387094294542) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 107757643006002) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 8043708243428550230044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5839052807) (lf 13288128545) (lf 5839052807) (lf 5839052807)) (node (lf 581671) (lf 11140382742) (lf 581671) (lf 581671)) (lf 3162419)) (node (node (lf 130304007577741) (lf 7379508369780556333096) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 747672307484508168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657395039200477232) (lf 13288128538) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 9297870665461944008728) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639157) (lf 9298239996915272777818) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 7231871351402665394188) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 9076680881059448520742) (lf 2072701) (lf 2072701))) (node (node (lf 116560313417880) (lf 9150548914451132366872) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325151) (lf 17247649814) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 891790796242960398) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 1099008059235991602) (lf 3375377) (lf 3375377))) (node (node (lf 29140078370853) (lf 8043537107742221467678) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 16778215457) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664285675688) (lf 16509747222) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3440961)) (node (node (lf 11879702671) (lf 7896161319033439420456) (lf 11879702671) (lf 11879702671)) (node (lf 13893198023) (lf 1098953083653931016) (lf 13893198023) (lf 13893198023)) (node (lf 1675407238955171892) (lf 1098987168514752538) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 9371702677753190219800) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 10805641224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 747675606019391502) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345131196) (lf 16509747250) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877001) (lf 9150296715071022415900) (lf 14563877001) (lf 14563877001)) (node (lf 2105535) (lf 141303619682330) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 9224263827654508593166) (lf 1056857) (lf 1056857)) (node (lf 3162395) (lf 9003074065242245660740) (lf 3162395) (lf 3162395))) (node (node (lf 3691323431) (lf 9371765731446508404766) (lf 3691323431) (lf 3691323431)) (node (lf 181425459019851) (lf 1107993271278157892) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104127639757) (lf 111056177938454) (lf 139104127639757) (lf 139104127639757)) (lf 3162443)) (node (node (lf 11879702697) (lf 9297996781644673400884) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 9076545756577952743432) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 11006263332) (lf 2023543) (lf 2023543)) (lf 3416479))) (node (node (node (lf 81605370723245044590043142) (lf 6715425574329711493144) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8389107757) (lf 747686058225090572) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 909805195020681230) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 129755928952906) (lf 1056889) (lf 1056889))) (node (node (lf 10478164998020239958042) (lf 7896026204447548293148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11953868503918762827780) (lf 11141390374) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925349) (lf 111055640674326) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 92919941079177) (lf 9298059819944828796958) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1157559260491448428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734827) (lf 90165456699418) (lf 17114734827) (lf 17114734827)) (lf 3277139)) (node (node (lf 11363716799950966136882) (lf 9372080996614564446262) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135158341) (lf 7305793433487435923464) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 7305793448880598712356) (lf 140204310192311) (lf 140204310192311)) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 872488965) (lf 8043618164838932889616) (lf 872488965) (lf 872488965)) (node (lf 1098981675520925860) (lf 8043735281518988918842) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368581) (lf 9076689871766028861448) (lf 14564368581) (lf 14564368581)) (node (lf 1144050111280234678) (lf 9224254832549881741348) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113260302041231) (lf 7379517368183718068248) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091067) (lf 1157532865769537548) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 90169483231246) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 16375513170) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 7600896313666168111132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840344261) (lf 1157554857747251238) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 137447140966422) (lf 2007269) (lf 2007269)) (lf 3506473)) (node (node (lf 12416524453) (lf 8043735266125826129950) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871749) (lf 630578716367486984) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114685647) (lf 11140382746) (lf 17114685647) (lf 17114685647)) (lf 3539285))) (node (node (node (lf 13745036271623) (lf 6641539518842936737816) (lf 13745036271623) (lf 13745036271623)) (node (lf 135252682408119) (lf 9298276018015710412876) (lf 135252682408119) (lf 135252682408119)) (node (lf 122060287959238) (lf 1098955282677186572) (lf 122060287959238) (lf 122060287959238)) (node (lf 1702429936633724986) (lf 111061815083046) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7674638256168252833928) (lf 9150485864056349065240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 1125988427059118094) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 9224119712466432475150) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 108857154650162) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 9298140883638609985564) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14362935495) (lf 17248632906) (lf 14362935495) (lf 14362935495)) (node (lf 16711983273) (lf 1062940778772611094) (lf 16711983273) (lf 16711983273)) (lf 3326259)) (node (node (lf 846773498580074636) (lf 7822239234749645635624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139599) (lf 74772293795848) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577896691) (lf 16509747226) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 109962438312073) (lf 6715371531134182948888) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622745) (lf 9372081032898448162936) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 111060070252556) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 909818389697478694) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 137449758998550) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 1125977980355887118) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 9002902928456405270596) (lf 3522833) (lf 3522833))) (node (node (lf 1315079681447600132) (lf 8043555122140730982430) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13490512009) (lf 141300532297778) (lf 13490512009) (lf 13490512009)) (node (lf 1925323) (lf 5503336470) (lf 1925323) (lf 1925323)) (lf 3178821)) (node (node (lf 855780697969049742) (lf 8043618180232095678508) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 738665109035188232) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028021) (lf 1099008059235991578) (lf 139104933028021) (lf 139104933028021)) (lf 3473785))) (node (node (node (lf 112161729937549) (lf 6715398552731947221016) (lf 112161729937549) (lf 112161729937549)) (node (lf 16778756283) (lf 1157554855733985288) (lf 16778756283) (lf 16778756283)) (node (lf 67626072694811) (lf 909805195020648462) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893577470014) (lf 129755526299716) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 50031738740763) (lf 7379454319987958022172) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 11007172644) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 1062927584633438222) (lf 2105567) (lf 2105567)) (node (lf 3326235) (lf 1107994367903809606) (lf 3326235) (lf 3326235))) (node (node (lf 100617059377319) (lf 7896044219945569435678) (lf 100617059377319) (lf 100617059377319)) (node (lf 128657491869899) (lf 1157554859894734918) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091565) (lf 129749620506646) (lf 139104396091565) (lf 139104396091565)) (lf 3342667)) (node (node (lf 16174686377) (lf 8043618185729653817398) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 111059801817096) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 129753378816036) (lf 8523800663) (lf 8523800663)) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 5829873772398985314328) (lf 4630618117) (lf 4630618117)) (node (lf 34638307680279) (lf 8855419042361449857082) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269854716100) (lf 9003074032256896827400) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950812216) (lf 8707773020082839044132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 7896026202248525037592) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 1107974028415385612) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 738668409717555214) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 135255768875116) (lf 3219847) (lf 3219847))) (node (node (lf 52228882915351) (lf 8855274910680699322396) (lf 52228882915351) (lf 52228882915351)) (node (lf 125358554284229) (lf 1125991177113255974) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906676933) (lf 882795691481792534) (lf 15906676933) (lf 15906676933)) (lf 3440941)) (node (node (lf 59926672416805) (lf 9298140884738121613342) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 6051171642093026263048) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084772014) (lf 91264968343578) (lf 139654084772014) (lf 139654084772014)) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 7526983234382605828120) (lf 40133852209157) (lf 40133852209157)) (node (lf 3825655833) (lf 9298140914424935563348) (lf 3825655833) (lf 3825655833)) (node (lf 135254830145734) (lf 738667308058443788) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204578857179) (lf 135251071254566) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1482909) (lf 7822347312344609701912) (lf 1482909) (lf 1482909)) (node (lf 12819325087) (lf 1318934) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 111060204470286) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 111056177938482) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 6420223629252828135454) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 2105426) (lf 48933166964805) (lf 48933166964805)) (node (lf 16174882985) (lf 409622) (lf 16174882985) (lf 16174882985)) (lf 3424567)) (node (node (lf 1433647) (lf 7379535391378320605224) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720623686) (lf 1125974681820774408) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2007157) (lf 129749620244506) (lf 2007157) (lf 2007157)) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 7600815246673852039192) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 141303619682337) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 135249326424076) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 1125991174495682598) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10256777044239291965446) (lf 7379409283991684235292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056825) (lf 2105370) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 9002893891570336563214) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 9002920942854914785348) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 6862999530218191224862) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270217) (lf 135250735710258) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 891820483057057814) (lf 68727060930605) (lf 68727060930605)) (lf 3293509)) (node (node (lf 3288702993) (lf 9372026947921477763116) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 9224110701968642834440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 1126035154961088538) (lf 139104664330421) (lf 139104664330421)) (lf 3219847))) (node (node (node (lf 17043571204103) (lf 7600842268271616311320) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094124077) (lf 1125988426656464904) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1107963581577740302) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114816759) (lf 111063962566726) (lf 17114816759) (lf 17114816759))) (node (node (lf 1270064576834289691) (lf 9297933718055750565916) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105521) (lf 1157532867380150308) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 9076861011850404134926) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 9003074068540780544074) (lf 3473693) (lf 3473693))) (node (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 59929625469003) (lf 141300800831562) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127393965) (lf 1126034055449444374) (lf 139104127393965) (lf 139104127393965)) (lf 3490125)) (node (node (lf 168229171806259) (lf 9371864823832450269238) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 135249057988616) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538359) (lf 882795691481907236) (lf 136905775538359) (lf 136905775538359)) (lf 3506559)))) (node (node (node (node (lf 2617319431) (lf 7379400274593406222360) (lf 2617319431) (lf 2617319431)) (node (lf 34638307581975) (lf 9372026955618059157562) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 78074720927756) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 1062939679261343780) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44533509398537) (lf 9371765728147973521432) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341815) (lf 17248141326) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 91268994875406) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 137455463252086) (lf 3285391) (lf 3285391))) (node (node (lf 34636696838159) (lf 8043681221830785957916) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839069255) (lf 13153894433) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 1098968476816801814) (lf 15369543845) (lf 15369543845)) (lf 3359023)) (node (node (lf 90673421238059478307602444) (lf 6641611585233067819048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 7305550239107557474312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1125991174495322138) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 8043492068447412797464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541145) (lf 9372026971011221946454) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9002749775282748817420) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 91264968441894) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295474329) (lf 9298086838244058185752) (lf 14295474329) (lf 14295474329)) (node (lf 17114325175) (lf 141300398063638) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 135249460641806) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 129749620506674) (lf 3162383) (lf 3162383))) (node (node (lf 1319065) (lf 7379454321087469649950) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039078920) (lf 17248977012) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131956697792680) (lf 671766) (lf 131956697792680) (lf 131956697792680)) (lf 3350935)) (node (node (lf 1360121175480778766) (lf 9150485872852442087464) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027448523) (lf 909801896485797896) (lf 14027448523) (lf 14027448523)) (node (lf 68727329169461) (lf 891820483057057818) (lf 68727329169461) (lf 68727329169461)) (lf 3178869))) (node (node (node (lf 9887797112474236461060) (lf 8855193843688383250456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34638576115739) (lf 1157502079175065608) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711884953) (lf 1098955282677645324) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 671794) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210760) (lf 7895918118056491204636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564857) (lf 108862456250394) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 8707754993589701623822) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 1098986069003223108) (lf 3473689) (lf 3473689))) (node (node (lf 125356406571173) (lf 8043591150937750011934) (lf 125356406571173) (lf 125356406571173)) (node (lf 1486237360290627659) (lf 141300398178372) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868396) (lf 909835981346619414) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408201)) (node (node (lf 7583703057) (lf 9371783754641110941742) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 747672310437429256) (lf 5436448785) (lf 5436448785)) (node (lf 9150688575524852891828) (lf 747687703600218148) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3342715))) (node (node (node (lf 9961448981879765196806) (lf 9150368770466037219352) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4094074909) (lf 738678858970333196) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051466) (lf 9529671694) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105473) (lf 135253218738246) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569883) (lf 7896017197248293535772) (lf 51131384569883) (lf 51131384569883)) (node (lf 46734412161093) (lf 1098968479837356068) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 213014) (lf 2105553) (lf 2105553)) (node (lf 3260709) (lf 1126035154961088594) (lf 3260709) (lf 3260709))) (node (node (lf 10920724719606218129416) (lf 7896107270340352737310) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59929625468997) (lf 135250735710290) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368015970476) (lf 882795691481792538) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162451)) (node (node (lf 64325524299827) (lf 9371927874227233570870) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369477) (lf 909801896485994504) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310421719) (lf 1062939679261081636) (lf 140204310421719) (lf 140204310421719)) (lf 6862891436130552741904)))) (node (node (node (node (lf 4764852231) (lf 9371648634557661675544) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 8855419052257054507084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9395453964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 9076897052742051069988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849055752) (lf 8043618169236979400728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 88520216166414) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 747675608972312590) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1062957271447273522) (lf 3350935) (lf 3350935))) (node (node (lf 104464343359630) (lf 8043735265026314502172) (lf 104464343359630) (lf 104464343359630)) (node (lf 12027664488512367419398) (lf 13288874054) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712081637) (lf 882796790993436694) (lf 16712081637) (lf 16712081637)) (lf 3195187)) (node (node (lf 103915460010125) (lf 7600869298665473605672) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 9126985736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577380161132188794928) (lf 13556596762) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 9371657641756916432920) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639145) (lf 9372026973210245202010) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 8707610877302113878028) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9224254833649393369126) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30238650343447) (lf 9298122867041077215256) (lf 30238650343447) (lf 30238650343447)) (node (lf 9371806279240076607646) (lf 129753177489430) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 909805195020877838) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 1108019656671526962) (lf 3408145) (lf 3408145))) (node (node (lf 10773132750418941878276) (lf 9150341752166807830558) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 110514274869385) (lf 16778535034) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 16778215446) (lf 1941739) (lf 1941739)) (lf 3473729)) (node (node (lf 105015105872015) (lf 8043744278822639026216) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1107960283042889736) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 1107994367903711258) (lf 139104933028083) (lf 139104933028083)) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 6420241640352802766872) (lf 112711552868493) (lf 112711552868493)) (node (lf 12752224443) (lf 17248092168) (lf 12752224443) (lf 12752224443)) (node (lf 67626341195859) (lf 9529638926) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 16778215474) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878685320454280) (lf 9297870667660967264284) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 135250735710234) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 909805195557945358) (lf 1056849) (lf 1056849)) (node (lf 3195163) (lf 9224480030123436720196) (lf 3195163) (lf 3195163))) (node (node (lf 2751782919) (lf 7379535385880762466334) (lf 2751782919) (lf 2751782919)) (node (lf 120410416455883) (lf 1157560357318737988) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639725) (lf 1062960569982205974) (lf 139104127639725) (lf 139104127639725)) (lf 3195211)) (node (node (lf 11879702673) (lf 7822320306140008218676) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 9224119709167897591816) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 107763145932836) (lf 8523817079) (lf 8523817079)) (lf 3441021))) (node (node (node (lf 9961593105864873598982) (lf 7379508360984463310872) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8389107741) (lf 1157516373094875148) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1062927584632979470) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 134153975529546) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 8043600157037493141532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299652) (lf 17248337958) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1990885) (lf 5503139862) (lf 1990885) (lf 1990885)) (lf 3260711)) (node (node (lf 11342766245) (lf 7896125284738862252062) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 1157560360003092588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175161519) (lf 1062939679260966938) (lf 16175161519) (lf 16175161519)) (lf 3293523)) (node (node (lf 11363716799950966136868) (lf 8043681238323460374586) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544200349672429731908) (lf 7453367386077380771848) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371822294) (lf 7453367401470543560740) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7895918111459421437968))))) (node (node (node (node (node (lf 2483101701) (lf 9371864802941729341456) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 16443449557) (lf 8707773004689676255240) (lf 16443449557) (lf 16443449557)) (node (lf 2039929) (lf 891802891676336164) (lf 2039929) (lf 2039929))) (node (node (lf 113261375783055) (lf 7527091320773662916632) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 1157554856002420748) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 7231862345302922264590) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 16509747282) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 7822257242551085383708) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1157559255793827878) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 747687700647411734) (lf 1876165) (lf 1876165)) (lf 3522857)) (node (node (lf 11342749833) (lf 8043744273325080887326) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 76974940848136) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114685615) (lf 882796790993436698) (lf 17114685615) (lf 17114685615)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 6715326495137909162008) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515577) (lf 9372062994310682837068) (lf 1515577) (lf 1515577)) (node (lf 135254830153943) (lf 1107962482066145292) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204713140467) (lf 11140743206) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1286297) (lf 9298059816646293913624) (lf 1286297) (lf 1286297)) (node (lf 8523341855) (lf 90170758299670) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 9529868302) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1062958370958917682) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 9371927859933582409756) (lf 1318945) (lf 1318945)) (node (lf 14362984647) (lf 671777) (lf 14362984647) (lf 14362984647)) (node (lf 15369576617) (lf 1098969576328445974) (lf 15369576617) (lf 15369576617)) (lf 3391797)) (node (node (lf 1062952877965025444) (lf 8043600163634562908200) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232104534087) (lf 1062924286098063368) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846332147) (lf 16778215450) (lf 16846332147) (lf 16846332147)) (lf 3375473))) (node (node (node (lf 900812294652559497) (lf 6862945483724127797272) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622837) (lf 88520082333708) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 9395912716) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 9224281855247157641254) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10256632915856673923078) (lf 6420178592157042720796) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499761) (lf 90170758299674) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 7305793436785970806798) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 9076689904751377694788) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 6862972508620426952734) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 141300800766002) (lf 14027399365) (lf 14027399365)) (node (lf 16846250187) (lf 129749620244502) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 3288719377) (lf 8043699245025388494892) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 738665111182671880) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 1108015258624950298) (lf 136905641074869) (lf 136905641074869)) (lf 3506553))) (node (node (node (lf 112161730035853) (lf 6862972505321892069400) (lf 112161730035853) (lf 112161730035853)) (node (lf 16778772667) (lf 1098966828892192776) (lf 16778772667) (lf 16778772667)) (node (lf 67626072629275) (lf 78070828679182) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 134153572876356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270046982769180699) (lf 8043537106642709839900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515681) (lf 17248321572) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 1098956382189273102) (lf 1826977) (lf 1826977)) (node (lf 3375389) (lf 1098989367538106442) (lf 3375389) (lf 3375389))) (node (node (lf 11678318759) (lf 8043618172535514284062) (lf 11678318759) (lf 11678318759)) (node (lf 1679437) (lf 1107994370789785670) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 134148203888662) (lf 132507057627309) (lf 132507057627309)) (lf 3375437)) (node (node (lf 32439284441139) (lf 9297996782744185028662) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 9127477256) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 134151425392676) (lf 69826975031351) (lf 69826975031351)) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 6198808653873847435288) (lf 4630814725) (lf 4630814725)) (node (lf 30239992635415) (lf 9150566947541339553850) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 9076861008551869251592) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 9002920925262728740900) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9346855575561) (lf 8043600154838469885976) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 1157562552583929868) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 8707601871202370748430) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 137454792163436) (lf 3227907) (lf 3227907))) (node (node (lf 34636696870927) (lf 9150422815860589019164) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358554316997) (lf 1318962) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906676901) (lf 909817289648668694) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 59926403915789) (lf 9371927861033094037534) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 6124958618387998687240) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957100495022) (lf 1062940778772611098) (lf 131957100495022) (lf 131957100495022)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 7600770210677578252312) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639543) (lf 9372026969911710318676) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134042) (lf 137450094542886) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1745053) (lf 7896134288639582126104) (lf 1745053) (lf 1745053)) (node (lf 17114325179) (lf 1056790) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 9530130446) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 1098989367538040882) (lf 3260681) (lf 3260681))) (node (node (lf 270353) (lf 6641584558137745408030) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 15839010924) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711753897) (lf 13153894422) (lf 16711753897) (lf 16711753897)) (lf 3473719)) (node (node (lf 1360121175547961382) (lf 7600896320263237877800) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 100948774286038799349235726) (lf 738665108095582216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 134148203626522) (lf 68727597867093) (lf 68727597867093)) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 7822176175558769311768) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 134151224172660) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 137448349712396) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 13153894450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 7526983236581629083676) (lf 1253401) (lf 1253401)) (node (lf 1056817) (lf 17247387674) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 9224254820455253835790) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 9076707919149887209540) (lf 3375385) (lf 3375385))) (node (node (lf 98967590600869) (lf 7379508364282998194206) (lf 98967590600869) (lf 98967590600869)) (node (lf 7969930299079227113608) (lf 141303753916466) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 909834881834975254) (lf 62129722466349) (lf 62129722466349)) (lf 3342661)) (node (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 91268592222216) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513108) (lf 91270471270436) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3244411))) (node (node (node (lf 25840603766799) (lf 7822203197156533583896) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 88520081489932) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051466) (lf 1125977980355657742) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 17114816703) (lf 13288226886) (lf 17114816703) (lf 17114816703))) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 1157533966891794468) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9076897040647423164430) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9224434997425697816650) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 9371783745845017919518) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 1157560357721391178) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 747687700647411738) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359055)) (node (node (lf 1482805) (lf 9371900852629469298742) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 137448081276936) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 891802890870865956) (lf 140204444672215) (lf 140204444672215)) (lf 3539327)))) (node (node (node (node (lf 4764803079) (lf 7600761203478323494936) (lf 4764803079) (lf 4764803079)) (node (lf 65425170161687) (lf 9372080998813587701818) (lf 65425170161687) (lf 65425170161687)) (node (lf 65427317907479) (lf 1098955282677153804) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056315) (lf 1098968476817178660) (lf 2056315) (lf 2056315))) (node (node (lf 82209907356971112272592904) (lf 7379535382582227583000) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341807) (lf 882794047180668942) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 7231871352502177021966) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 891820483057057842) (lf 3293443) (lf 3293443))) (node (node (lf 52228882882575) (lf 8043699236229295472668) (lf 52228882882575) (lf 52228882882575)) (node (lf 4899528711) (lf 13154656324) (lf 4899528711) (lf 4899528711)) (node (lf 974919) (lf 1107975676205760534) (lf 974919) (lf 974919)) (lf 3457327)) (node (node (lf 97318390243469) (lf 9150368779262130241576) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 74768535699464) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657395039200706608) (lf 409626) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3473761))) (node (node (node (lf 79791760605869319544422404) (lf 8855148807692109463576) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8120639529) (lf 9298276023513268551766) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 9224110704167666089996) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 882796791933206566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295670937) (lf 9371873814539030609944) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 141300800765974) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 137448483930126) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 135247849734194) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 7527028273677414498334) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 16509747233) (lf 114912455614661) (lf 114912455614661)) (node (lf 136354744303784) (lf 15838576662) (lf 136354744303784) (lf 136354744303784)) (lf 3375425)) (node (node (lf 97318524477583) (lf 9298059825442386935848) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 74772293828616) (lf 14027448519) (lf 14027448519)) (node (lf 1675407239156768820) (lf 107757643005978) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277173))) (node (node (node (lf 9887797121270329483268) (lf 9150341748868272947224) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 67624193450011) (lf 738678858701897736) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 78067070582798) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 15838576690) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330573028833030774792) (lf 8043492070646436053020) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564849) (lf 111061479538714) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 9002902898769591320590) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 1107993268392181828) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 181424653697099) (lf 1157554859760517188) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639371844329504812) (lf 108857154650134) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457353)) (node (node (lf 91882494582086001678942224) (lf 9371765743541136310324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7583965257) (lf 8707610875103090622472) (lf 7583965257) (lf 7583965257)) (node (lf 9298262528114529304756) (lf 9076545771971115532324) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3375485))) (node (node (node (lf 9961593097067841052678) (lf 9297942723055982067736) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8389107765) (lf 738667313360044044) (lf 8389107765) (lf 8389107765)) (node (lf 137453719216330) (lf 78068681228302) (lf 137453719216330) (lf 137453719216330)) (node (lf 1056895) (lf 137452242026566) (lf 1056895) (lf 1056895))) (node (node (lf 10478020867438799962124) (lf 8043591149838238384156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 42336097181701) (lf 1107975679092113444) (lf 42336097181701) (lf 42336097181701)) (node (lf 1712289) (lf 3355656214) (lf 1712289) (lf 1712289)) (lf 3309861)) (node (node (lf 97318121824421) (lf 8043681222930297585694) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551661581) (lf 141303753916498) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 891802890870751258) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195219)) (node (node (lf 64324987412517) (lf 9372026953419035902006) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 74772294025224) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421687) (lf 1098968476816916516) (lf 140204310421687) (lf 140204310421687)) (lf 8043483056850111528976)))) (node (node (node (node (lf 2617434119) (lf 6198817661073102192664) (lf 2617434119) (lf 2617434119)) (node (lf 135802505322663) (lf 9298140910026889052236) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 76969169600524) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 11140481062) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 79724190736521) (lf 7600959361861928157208) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 1062938032275816462) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 8707610878401625505806) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1107993268392067122) (lf 3416479) (lf 3416479))) (node (node (lf 122056529404046) (lf 8043744272225569259548) (lf 122056529404046) (lf 122056529404046)) (node (lf 118211393167559) (lf 13288611910) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175112393) (lf 891803990382395414) (lf 16175112393) (lf 16175112393)) (lf 3227955)) (node (node (lf 130304812884133) (lf 7896017203845363302440) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 882780298318888968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 671770) (lf 1974509) (lf 1974509)) (lf 3178861))) (node (node (node (lf 92369178460297) (lf 6346436649659320827928) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639129) (lf 9298276025712291807322) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 9395650572) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084829) (lf 891803991187963942) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 47830836387863) (lf 9371909843336049639448) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 134151224066070) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 78070828908558) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 7453376426261984362564) (lf 3440913) (lf 3440913))) (node (node (lf 1315079681447624741) (lf 6862963501421172195358) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614601) (lf 17249026170) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 107756703334422) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 12819226791) (lf 9150548923247225389096) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1125974681820807176) (lf 14966972619) (lf 14966972619)) (node (lf 139104664576213) (lf 1126008766681628698) (lf 139104664576213) (lf 139104664576213)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 7600833261072361553944) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 88519813251080) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195803) (lf 78068681195534) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 108864805060676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 141303753916442) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 8707773007988211138574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 909835981883523142) (lf 3244315) (lf 3244315))) (node (node (lf 3691372583) (lf 7527109338470707314718) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173398221003) (lf 1126007669787672644) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307900154029) (lf 1098989367538040854) (lf 130307900154029) (lf 130307900154029)) (lf 3244363)) (node (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 9127215112) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 108862657576996) (lf 69827109511255) (lf 69827109511255)) (lf 3473789))) (node (node (node (lf 113811198713999) (lf 7600869289869380583448) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 9395511308) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1098956382188814350) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 135253487173706) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958028) (lf 9371765730346996776988) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463588810756) (lf 882796797234806822) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1990891) (lf 129749620047894) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 101716168335497) (lf 8043699237328807100446) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 1126029660020228204) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734799) (lf 1098968476816801818) (lf 17114734799) (lf 17114734799)) (lf 3342675)) (node (node (lf 12416622757) (lf 8043699252721969889338) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 882780299258789896) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371822262) (lf 882795692421578788) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8043492064049366286352))))))
set_option maxRecDepth 524288 in
private def p27517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e607781091ebe207c4158a791eb20c1e4108f4b185e30dc05d8307060614b46194a799ebe20ac0778a79104a09d453d828f107619e424780ff0dde1a943f0864d0b622a16297883894f729e454281df05e229ec0be8a74950b20943408683150a20ec41c80bb0b62102c5454f65985e05f461d4f59950608046154a83950630e454082f102ee30aa619c82d106e153c619853f0ae53d5e28a815494f3077c143814714f229d41784e0583be0a1c0a381a48c5703d4084802b004e00a4048812f00d60024002800700463d6431544d984ea1362315c08d01de018c030812f00d622c43158f5f103e20ac16d82d705a603bc7b28f5701de02ec24c8e049ecb3d8c0a38f53034e14142af85009ec70f9405d844b09320c0c20685270a5e1744280856d0cbe151c1cc4f5f8f3e3d7c054845304ea253a7b0c1350f3e13c4178462b81de3ccc13780e31ebe207c415883503be124c3158e0501760a1c7abc1471eae3d561ca81a69c0b112c1818e21081a05f47aa462b83be18ac14381471ea602c40d385050ada14bc2e7462b892602ec22583031c421034293852f02fa1744280862b1c093d7e3cf80a90156114c22a894f12e625e411984890b663d7607f81fd0dd61f0c3944f5b8b521402458c06b026222c408e4f59844e0b5416e8f4904ba3cfc1378f51103e090c11e882509b2209a458cf4501c622c27abc1471ea63d562d38e049ea7051c14382049ea309bc1138245049208fc497893109b3079c14a84d903f13d3e29f8f4d8a0614027a0c28703be0bc2799cf491e660a047a04f4b8a120552458c2d900d6047c15b84e3097e13243cf887300e622c27a4c13102393d1e29f85009e8b0b64035811f055a0adc27184c90f3e3d0e44c807310cd3cce12e8f33023a3d0641480dd12b93cfe499824910513cd637782d10d4a1cfa799c131026a20a2795c49f0cc126de42c80dd136d2bf65898b0f05e12bee57d8afd05e13c7e154825c9293252406e88229e1b0fc4753cf2b0d913996283850081bb04d422980dc8f3f04d406e47878f9a1d7207ac109004e001407a87870f3e30fa5b4c3ef16230d643e7c6f90ef11e7e12c879e8f0f03d43c3479f8002083c06386c90d1a1c740f647878a3200240028007189e31046268c2b0db716a436d476f84fa106a3b3c7bb0d711b6e28a86b78a861402302c66d0c0919ae33b84b30cd51ad633b866a883719e424782d101fe1ce41d6c7db0dd1085633e859b02bf0b443d687af0e7903d60778109004e0244049812f011a002400280070002085407a807302be083c06386c70d921a24346879f0e3a1d740f6825101c60d6c1d6806100c6106c0d0838b1bc1106e73d83871cc90eb61d683538cf219f42aa415f81de009c097808d02be09f40038009011a0d4c20d806306ce0d5c799875a8d2b03b437086950ec20d6a20dc0631c9e0e1c729415f800e0024077835316220014000815f018e1b1c36486890d1a1e7c3ae83ad06ae0d9c03143ad875a123c07f86e90dda1a7c35187a90ed6166c1bc8556875b15642aa848d06f2166c3b487db0f5108663bc820b8f761f3a07ac109042a03bc0138029011a002400386fd041e2c44105826f04ea09f407a86b701da08641a9c35300d2393c1ca8e5686a7376c0d08e568433001c01480270dfa083c5888219012604bc00480010a360d4c03e86b50d721a24348879f0f6a1b2c2aa80c90b2a129c20d8e4f1bb6145436d43538012001400083a109521e1c20780c90d8e1a243cf855906a60de41d6876f0ecd1e1e7278e510ebf0cec19046db9c9e396c7288e590c263c7a35bc029004e1bf4107808d000e000436d86dd0d121a343cf86b70d9201f406483a10632103c03080631d4e0d9c2ac420b8052009c08486fd0432083c10a80ef0122024c097808d00120014000820b0e6e1ce439e86a90d3e1a8c3c386e90f5a03fc26684d509061224246848f0a362da479a8e5306b21d743af868d0d221b243bc8f0d01912da60008b690ab203243cf87cb0d8d0856077808d03160182105c20b042a0b4279ec5130a01106e2db85bb08660fa426f841b0f223cee3f387868edf1f9c3b74ea7864e3a9c0d08dee9e730fbc3bec77d0b761a643dc4f378f961e7a79ac063070e0e2c74e4f318a123cc2799c6890f3e1562798c20302a93c361f7841a96d3146c2cd841b0aa60fbc3cf87cb0ee9136639387290d3e1a8439c86eb05a2136407f46fd8002058c06386fd0d9b1e943664b639e1a0d6a347c68f00051a5e00186990d2d2d162a186850d061a0433f84eb09ca2da42d4862f0c62162c2fe85ff08ae093c238840f040e0eec5a28f1d0a362d8a5a2c51b16893cbe3e686b696d3150c342867f0b160b6c2a186810cfe0b8c5b4825d0c692da679683bb0a3614645b44f2d89d6139423847518ea23cae3e687768df31eec3af469d8d3a1be2794c387061d3c9e78287749dfb000c77e81449e4b07ac78c83ee9e471e3c3be4f218f4a1dea78fc33b0a613c761f88f1b83da3c663be878f0e453c5e1078ac29e2b1c6c789c7cb0de53c460fb81ea8d631f2c35847218f4a1c82787c3591e1b000c3af8f0b8f761a3a783cf0705f91d8e3c787629e130da41ac4f078eb63c163e587449e07027c0434f0182863bfe0018efd8de61f2c3434efb8f9a1d4277cc7cd0df53bde1eb81d30b35) (q (ReplayFast.packedGroup 6 0x1c24082849d094220c40ca882c855f07941698109004e008c0038005001204bc0498091005200ac07a8307023a20340998a7910620af4082847b092e12842518835105a20ec16486790b6a0abc30e864d0fba1f7c35086a30f061dac200846306f10af60848027023a008c0038005001204bc0498091005200ac07a830714f220c441581e50bce2524039882f07be0b6c40681330002040c02f882d090a0b24157824f0f3220f415e8677040e031c364868d0dba03a425583fd1066111426084f887fb10c41f484df07fa2a0e3c989758fb61e023ccc3df05b60a4c15a84c7104e13e40f384510cf620e2157c293000220a407382a9055e1b74413883d0d1a08a433b86c905a2032439f8431095e1a56352879909bd179e155897510510b2624281e5052604740118007000a00240978093012200a4013802b021203d41838001059209ac41480e705520abc15586dd104e20f44a4868d00e61b240648431095e179c26f87910f261aa434f87e50ed2199c1bc84670d2929e608480270046001c0028009025e024c0488029005603d4183811d015e20324bac29305620ae4413883d12e719dc0f341e58212009c0118007000a00240978093012200a401580f5060e047440680ad03c90656242854f03291db627183cc860b149c18741e58212009c0118007000a00240978093012200a401580f5060e0474412882b103e20340f28269051a0a44080882110760df4416876d06060c1441881550b6a30d429785d88edb30bc29381548e2310bc2228451089620cc41c8831046616cc243841686fb122c2a88195832a0df4388870f8f361db20f2c12f0122009c08480f50046001c0028009012600a40158307023a20944b9880d026620ac40f808d05e2077c0f281db104220dc4a482730cfa01cc41781910e12041423d849d0942128c418882d107616d42a881950ca21c3c3d787de8e1304cc0818974832319f41398005000e000425284bb098e130441a883d10660a9453c80c70d921a3436e80e70c3e064433489790e1129e611485e714ef0b4435a897b8e6e25e63f387e492eb0f7c41284f9085e1114228844b106620e441882330b66105c032847d106a0d742384973800e000433a867f0d021a0c41e883b107209dc2d8823303fa1c9c34f873905a20a6c15080e7018e1b744b8c7cd0d91253e33a867f0d021a0c41e883b10720a9444fc277046613662d884d8823b008c0038005001204bc04980910052009c015810901ea0c1c0358131023a047c15982b705763d1414984c90e1a205c458867703ce106e056881083f321a4039889e83cf09ac11481e705a2106c0fc49418fb61c9a458c87900e622da40bc86500e62222408c86300e621fa386c81100e6205a183c06b026a1e7c21784e309d213c4227845308aa112408f893512ea25cc4bc88cd0cf602cc4a785b304660c1c20b8485090e25c44bd829105e20414149805f128209cc26cc1fd05a2106e39387db0e71105e33d84030f021a7c3c987bf09be105c306430783be250413981fd0e521a84386819081eb04240138029012204bc0358005000e0c1c30b80f5044e0b5416e8f490836207c121823d104a209c26c82631e7d106e16e82d504923d44131893281eb0c1c07a81090056009c0148091012604bc0358005000e008c4588f5f103e106c4158617001200140038a7905a62a0c6168a77185e2bac297883110722bb42d68204985b2a0c16d82d3028e3cac4104a8385b60b4c30b80ef017630ec5758f5894f300140038a79150609fc100882904b230b253cc0ef000a001c01180bb07e629e46168c3104b21194799c3ef186703b43bc86df8f761b7a53ccf4b1e66096461f441b8046009c45881090056001c0028009011a04bc0498029060e3d7c415881f012229e416d82d3052603bc20d852d0a5e20dc41c867d016220c457680610b5a3d4a576c4390912100c3c087830d3e1a843df86eb0c220b1407f4aeb85b60b4c204840b1866197413e883a883703bc41280bb04ea112c619806100c63d8c24c840d0a5e16fc41c883b0466106a53cc023004e22c4015882b0052207c077808d0012001c53c8f6915d609fc41482591bb52bae30b80ef15d6077c0304aeb8a4e2bac7b68f29061e0e4c1308f6a95d72bb457582f09edb03bc18180629ed711dc41480e310693da640f80ef1ecb051c0304c2984b2393a53cc027005620ac014881f011a00240038a790176018403181df06062bb45758ded05e20964140882894f3185c7a581df033a098c414825915f918ae283830c860f03d407781090056009c0148093025e01ac0048005000e18ac18382d505ba0ba47a48a79103e20ac121882504ea30ec0bc8c29185d30ee412827501de30ec614cc33017529e617282dd048a092411f8a79029e05a46144a79834a054c28781a8860f18ac07a80ef021200ac01380290122024c0978009000a001c01188b114f20b4c16d8f5f103e20ac7b28821060e3cae13c80b11062122407f86eb0dda1a8435187830e1e065479582050a5e16b441c8f678872100a795c14b040605f42a48c3b061e14b479588370a9a20ea7b2ce0502123d7c415882504ea0b6c16980ef017630cc7b24f5982fa30ba619c4090606102c416848d01fe1bb4351876b06fa1524330883b0a9614b441b4a7b881608123c3c7870d91) (ReplayFast.packedGroup 6 0x90c124824b10fa20ac40a8455114903de06e82e505aa089c08f80f5004e00a4048812f00d6001407b829d103e203c037811500e22104426870d042e09d4421823b07f91c3633b858910b50a76113806b048a08fc126829d05ca0b541fe46c98a12054a346c2dd05aa097214ec12f053a01bc08a899511c20b244cb429d918624bc49e8931125a09d433d829d042d115608a82c984ea19ec10b414980e601c441140f781ba092411e824305ca0b5408f80f5004e02340358009000a001c05d80f700c6306460f86c902f2071207bc303030a35d206ec11f01ea00ac0138029012604bc002802302920374424893511ca1e7c08b842f089e11544d989b5091219ec16440dd8292047c07a8027005204bc046806b00120014003802301ba207c0378115022e01c442080f710990abe15582f081f3169c28040f781ba203c40f80f701f10ab60ec81a881f329bc5398c19184229c428a815302a206fc10081d910a60bc460f848305720aac15880f910b6211c42286e70c3e084c35487e50ccd03de06e80f707be0b6416d82b1108a0314428844509820c7c27c834f079a141c2048f2881ef037440782af0e1a211c13780f70dce1aa43f2806100c60764156828707260e1c346847110a6160c2c4885510b619f430f86688e1b09fc12e46fd86060d3a157c0bb055e018c0ec830305591bee25d84f884b7096c25241bf87be12ec0df879909f20d7436ec44b061d1a3627284e705e10b5e181849907350a4e25d83df05b60b64249835d09f20d041e6425b80e601c44a441bf8922124c18741778b521ada0a4c149023e03d40158027012204bc0468009000a001c0bb882b00de045443481bf0162096c15d41bf855e087c43e8815037e02ea10fc2b905560ac436e41bf84ea03dc374869f0e72076c15684a30812102c44282290ede0b4445386750cfa0a3c3308565114505de14981ef02ee052408f80f5004e00a40468009000a001c0df82d71842307c611821f0d920ae4611852f06920cec34684c108491b2637e873285af0b5c16986c8837f0a4c0f78177029203d401380290012001400386fb183e308c10f870d035a06fa386c8170dfb083c0b58c1a8df70b5c169808d0d93018403181471eaa35d2252c82f00de21b220dc73905a10a4e0bb82db05b20a4c0a480f5004e00a4048812f0012001405d844b083630845388c1f184610242058c250a5e1b241ef84f9094a12ec26384c10d1a0aa410f81f303ea0b4439b87390d521a7c3f286e901ee206440e881b1026105430f86668d9303d4002841b0292307c5388177004e00a4048870d035a0ac40dfc6c9037e306a20dc1490176002404680f500c60c0c6cc41778292047c07a8027011a001400386fb0dfa106c0308c1914de307c100817705e11bf65648f6514e51bee0038005001203d404682af03be0ab40a480bb0606018c60e42ad95a635d46108ad105591b2610786fd00e22222346c6031272309a10fc001040e07a438e868d0d921bec06580c7082a01bc6138163043e306a408c0c511111c36149812f0e1a204413a80f70dd21a7c39c82d1046622a23ccc3df112e13e20bbc1db02ee306c110820f0e67209c03788648837051c5638f40855b0674178414981ea0024002800700461e7c22784530576023412d82af02920ab212dcf6504b50aee3158d74855f018460c8f5718410ab61868d9884b73064610814b061908be33381f992f60b4208fc13100d6047c0fc879905760adc15982ad055e009c048812f000e205c4588f430cee079c20d41f98f320aec15b82b3055a0b6c14982af026203d4015802700520244097800503f22124407885b108e2114420867704de01cc07b884d0dce1ba426483df0d521a7c399873905a208bc104885704b6114430f861b09f2214c24a885883f31e64157813101ea00ac013809100d600140fc811f8992047a0fcc2bb056e0acc156829303f124e620a8213111924de2d285fe83f304bc40b81f911623d0c386867704de03dc374869f0e720b4411788a98a5e22cc03988748dbb1b74454492b8262047a44bc339079920de2a2858c8f3301ac7a4476b92f21b9a385c6a70f391b7633b8400894705941104401910a21f40f38896855f01ac01182af05aa3d221fec16903890c1e35087c0859303e415ec4df0dd21f6c3c942af82621e7c271811e823b11f408e42179e6a03da0f2c7db0e15047625383fc81eb04bc04980910052009c08480f5023a01ac16a8f4903ca207c12588390002001c1218825047a209c33d81e701ce1b7434686c9019210cc4068227042e06442d980af1061079e14a81e6842f04bc04980910052009c08480f5023a01ac16a8f4903ca207c12588390486209440682dd044e0024000827304d6208407381950dba20b434686c9019210cc05788310b66121420b41e585ba089c004800700020914124823f049a230c498892f127a02d449c85b308720644139826b1256039c0ca86dd126e1a3424286c9082e03220c8c67b03fa1c9c34f87390f7e0b4410b860c823b04240138023000e0014004812f01260244014802b01ea0c1c08e880d015a06420cac1330942017c08241918046001c0028009025e024c0488029004e00ac08480f5060e047441581e5104a179c4a48073105e0b6c169880d0266207c04682af104209cc29688370322))) (q (q (ReplayFast.packedGroup 6 0xc3bd87a50d25047e3e586aa823b11841f741178cfe131c27c40f783be051c0c440f581ea09c413688ec81eb23a413d891081bb0b4430783070e75024e1f286fc81230af407f402b85b6139409140298056009c0148091012604bc0358009000e008c07a811f01ba04cc07b822705d2052c0a4881f109201bc08a811700e22104426870d07be05e44278283085e138c274844508a2214442b80c5023a2114429823b108616cc20b848510960d743cc839b00be053c6ba417987be0ba4099849d089613e412d84c70982214c42d8851018a2114120823b10ae210c2ef822f108e0b7478f4149829604bc0358243047a092c0a481e700e205e4452867b0d1a10020bcc24b047a090c1748227015e085c0ca824509b2223444088bb087216cc0c8827304ee218445e824b117608f444682e505ba0b540e281790b1206940d38603117e017c2b585e1061e380a122c44505390656125823d04860b9416e82d5044e21fc44488b3115a10e42d9819104e609dc42f81951169085e099840f018a1364444887b112210e42d9841707be19ec23d8487090a125c449888709760d743cc839b0732162402f85690c0622540aa85df1b01079e035824b047a090c17282dd05aa089c0978825104e20e40578831087216cc0c8827304ee208441d8195838a05e40d281a700be15ac1878d74829308f40a5806b02921ccc252819500de03144348871088a0c120cac14b0292129411e87330496090c17482dd044e04bc4158825107219ec0578831087216cc0c882731042079c2228833032a105a0f3c3df042e096c419811d1069052e0978245049208fc126814b022e01c4134899b134226d433d81e70d1a26b2134c24d047e092412282e9044e114c05a829107be096c15d8269133e26fc4dd89bd0cf610e42d9847d05910aee06289a7133226944d4847d087216cc20b4291937226744d1867b03ce1a344d7414b849a08fc1248245125e24c449e867b03ce1a3479f40f781ba047c07a802b004e00a40488093025e00240028007004603dc053881f00de04540388841109a02b40a541b98a1205420a5c843029619d43408683136e227c42b414b90862124099870d0296213c141842f088a11444288857018a08cc2d98845082e0ac4243885905220bc40dc82208507213c1ef825b04d2214c08e885082972124225814a84d30f7c09984c1063e13e41a784a1043f141c187414b90920f7c099849d09f2130442880c5108a0ac40a582f103b2053c6ba8d7b08260cec6bb414b909209a41468291029e20fc4db837d10960c0c6ba40f781ba047c07a802b004e0244049812f00d6002400380a701ee20ac0378115022e21a410f814b0cea1a0434188a7114a02e422a88a082970a240ed813305e20ac444280b90576052c1868da902fa083c6c3421f83b604cc43e821f05060bc433a86810d06229c44f88a48507087c0ed82830522229c33c83fd080103de06e80ad01ed115621c845489b3222c06288b8892f0314445811d111d11562d784870593137c54184028527137c1498666855f137c35a829392f21e4212dc133092d03de01180070012024c04880270056047c06e80a701ea04bc03580f7022a045c038825b09b210bc278844508a2112c22a85e70592076c0998293111a22ec45c82290cf616cc0f38191113609a4157429383b604cc0628891111619ec11986910b6604741788417111e121414988868bcf22bc164881089b3076c2f384d907be14bc14e82c902661bec44688bb0cf6079c44d828305560bc433f8603117e178456f46fb818a224434886fb0cfe225430185df15bd1bee09982f105720aac44a88830bbe08bc4478497892e1bea348c2330cf609a414882d111261ce42d8869f0cd71c9c0fe44d983b604cc1648889045219ac29788b30cf6079c44c828305e21a0426c88b48cd70ae415588b712e622622f3c87f053a115644080c510f60b261588454853b130418f842484b701bc099812f00d6096c43183df053a10bc27184e909e21114228844b10e221d4437867b046616cc08e841710e6121c242887710d60d743cc839b0732017c2b481551ae90a761ef806f022e0454097806b0a5e21d433d8233060a21c4062873305920a74340887709b309dc26c429d82660a7427c42c9892e1274439811d10dd0a76119867b0976131c43988790bbe08bc43382c903be0a7442e422f846619ec117430587be130418f8217079a19fc342883681ef008c003800901260244013802b023e0374053812f00d6209407b81ad03b6179c22a8827150a0374099811f004e02440978007000219ec11981e7060a20a403e82830d720bc434886810d9620ec06482770b6210cc0c8445583b60ff60b281c4860b08cc33d813303ce20a414182f10cfe1a0441e883b0542178413b81f90cd503de097808d04b62524412894f026614bc41c823301ee10bc27184e9088a112c3888833106220ec2d98291020a105c3848195890a065441640f7904a253c10b80f6845f09ac30f822e859304cc14182a905e10a761398a76842f0f7c09984c1063e13e41a7849d09420c1207bc8250266253c29788390cf608cc1ef8833086602bc41885b3082e047423d86fb1069037608f80f50056009c0148091025e001406e822701ee085c424893511ca0914126811513360b244da4217844e) (ReplayFast.packedGroup 6 0x1eb2126c57909f615d2117c2ed05c6069a0e9c0ef031615340268069150d073e341867f0bfd04662ec84fd0ba502ce281853080bf19fc34289f703a627a41eb868313f21a044fd822f1386153433a81cf0b3a1eb435187970e7a1eac35086d304f602cc5bd85b113ae093444a8239025a017c21e80b901a6046447f422f8cfe1a0c4fc81d301661a044fd82ed05c608bc2d889d7034e1a14341814d028e14ea139c6a70e0d08be33f868313f2093444a823904f61a144fb81d313d210f41eb80b30d0227ec33a84f509d62dec308854b0f8a27b43518757045e0cd413982f3073d08be33f824d112a074c4f48023006208bc401424d80be19fc34189f903a627a421e80b30d0227ec33a82ed05c60aec14180b7016a275c47f82770466184412687bf03561a7c09c866a8507017c33f868313f21a0414189fa857709ec02f867f0d0a27dc34189f901661a044fd89c30a9a2dec141c5b1016e275a13dc6850d06074c1414273809219fc34289f70d0627e40e989e9087a0f5c33a82390c221f04350824d025a1afc47f80591006075404e424d809219fc34289f70d0627e40e989e9087a1a044fd8675049609cc2a5880300ba27b202fc1d30c561a0433f89fb0d0627e44f785af0d0a27dc0e989e9016613d427582e9049a27b41cf8049053a2dec2a689c300ba017c40188ff04f608dc11989ab1ea6275a14ec6850d060a0e2828530849b152c17a8b5683a702cc33f868313f21a144fb868113f6074c12689ed0a960a0c4f785af16f60a445ab85050a6600242ec816d03de2d2c0f4871b04061a2457986f302850a46288830e850719fc34289f70d0227ec12689ed0a961a0c4fc82bd05390936342868309e213ac1268283060614cc282840c850719fc34289f7049a26ac0e980230d0227ec27882e9052215344e1822f100600bc14142918d0219fc4fd868313f227bc2d7836701662dec28282e4849b0934059829116f60d9c29382bb05cb074c19480b30cfe1a0c34084f109ca17642e781ef0b4a2df45b88b4b03d21c6c344874505ba2d5c19d8b65084610444f842dd80120bf215dc24d05220a7633f868313f21a044fd8675053a02c405789d711fe08cc12542918cfe1a0c4fc868113f616bc2d882bb13dd09360e98023016619fc34189f90d0a27dc34089fb09ea13ac2a68291138608bc401824d073e012402f88ff04f627bc14e8273057b16c415dc0b113ad0a7633f868313f21104055889484e71a0433f89fb04fa123c34289f707b60754097868313f219d4177827284f71a0433f89fb04fa123c34289f707b60754097868313f219d417785af087209ce30887bf0f821a7c35086e90d7e1e5407e809909be0444035802b12b5093633f868113f60a4434189f90cea0bcc18189ef0b5e10e424386110f7e1a7c3c0840282331a0433f89fb0cea139417782db091e09f426f82d1023204844ad41d3816619fc34289f70d0227ec27a84eb04f615342a589c313da0a440e98273073e012402e805f100623fc09781d5091e09f412686bd0d3e1ba407f42918cfe1a0c4fc84f105d208e414882838f3e22520e9c67f0d0627e44f784390d0227ec2d7868513ee09ec2a589ed0a9a270c059867505da0b8c30887c10d421afc0e9822f14d2200c28281d50bb209340d581470a65074e33f868313f227bc21c868113f616bc33a86110f821a8435f868513ee09ec2a589ed0a9a270c05984f509d6074c126834b073d0936024805d100604bc126427b816619fc34189f90d0a27dc34089fb0cea29940e982830f561a843e0829104f627bc2d784390c2109ee33f868313f202cc5328291068a1a144fb81d305061eac350870116ca09ec2208895007a26ac28d8172852308dc11c89ab007a225213dc0b314ca19fc34289f703a60a0c3d586a10f821b4c525868313f21a044fd86750c22183c2d8827b13ae035405b8894850719fc34289f70cea165a0e9c1d303aa26ac01d880284f7176c059867f09e213941a28b65085610644f84273816619fc34289f70d0227ec18189ed0a960d2c532424d87b60272059c5030a7a19fc34189f90d0a1a0427884eb09ca15bc0598433087210f422089f113de27a444a8303081a02dc2e885a5084d02ce34286810a7a15bc2a4867f0d0627e44fd867509e213ac27280b30b5a16bc2d889ef13ae103405b80b905e60e14181889511fe27a4096848f04fa093434f86e90fb203ec327847113ea11942338b6c849b19fc34289f707ae1a0c4fc8239025a19d427884e50da21d543df80d30662183c20c85db084e27c2059c5490cfe1a0c4fc868513ee1a044fd867509ea0bbc17680b311fe04ac247827d04961944165823704721f643f089ab112a1a7c35287a90dde167407f83d707b601244f48803007a0292059c6850d0214f42b785710a9219fc34189f913ee19d412686110f7e1f043e3869f0d421a943ec87ab0dae02cc44a812d01ae008c117880304d307541ed859c81671a0433f89fb0cea02d405989ef13ae121c12dc2770ca1093611c8233112a02cc4eb424b84fa123c308865104931efc122c7db0fb108be27a82ef05da017405242278d061a1429942178dee079e3c7874c832b1a9c36c419189fe13ec3418681040617420bcc48f01fd041627582ef05c604120a7c5430c69052e34286810a7a15ba0a4c3f10247)) (q (ReplayFast.packedGroup 6 0x2e44f185b10bce264405e805f05d20b6c11285db0c1a1efc34f87d90e4e09dc17181fb060a02bc56d8a2f090e193430b82590bc102e611086850d060ba417180b907fa105c10244558f5e1c0a0c8c12d032102e617480b904420b8c1fe8204817305b40f7867f0d0a179c4c886831482029c4608239088204b43408a430cea0ba416d85ad040604f434c8455017a017c11285db0b4a18343df869f0a0a02e4494848f04fa13a222ac67f0d061a145208239088204b433a80d315662aa455a86d7001e1a940a187c70de6183434485db0e3611540f446998cfe1a142f38991014e2304341868105d20b6c28882270b9e1694112805f017a1152348c6830cfe24da22ac67f0d061a1452084f109ca2b0c21384548d1b0b4406a873b0cd71f0c36946359252123c21982bb01a5180e39d82d08bcf139417782db024117861308a14844319fc34280a711822ac4342867f09ca0bbc17482db024208822efc2e905c60812110c991017a088402f45d98a0e14c22e9c12d01ae02742cec6d30f861afa2cbc467147915e6340867f0d0a290c3418a410b5e16c451780b713c515d63f3872a814f012417786810cfe1a145218683148219d427584e505b602ac05480a7024228bc4f181191252264424385af04ee29342198adb0dde03843528a3d0fc214ee23986170c9913a633a84f509d61ba43ec84330ca201242a4839e89b31f1c252c79b0dad128629e857088a71a1433f81c10b1910f629e858a886709f407f425b8b62096a059c6850d0602ca211c4df08031b4c3e1879486fb1a8c36043318a7a163215ec50d061d064606b82bb01fd04f60a6813d0322141409241cf87da3c640f4419180561a14340822f00be073c27e84ff0b4a15bc1be84f109ca109c0c88422839f08bc02f802b09e213940e784270846064415e837c845f0ba416d822083231a14341867f08a504f601586850d061a0417482db0a0a14cc298816d0652052c0c8813d080217442d28b5d045e0ff41118331160108be5ab822f042d100601585050d0a1a0c29985310652052c0b68191027a2d5c25082178d0a1a0433f8401087a290a09ec2ed02da141401586830d0219fc27a82ef042e17442e780b903de080c1f9822f00ce02942198af3150e04f402980510ff1085e01584ff0b4a169c10b8b3088670bb417181ab080210ca10bc36909d6139417482db08e608941b1805f16de084c55b419180561a0c34084eb09ca2d2c5a08369042e2d1c5748203032217441b185a708e5085e01586850d0219fc007821707e60bfc3a686990dee05045a5854f0aa2290a10bc6830d0213ac27285cf09fe169c5a58369168e11cc1b1413d801e04f410b82fe86fb2d2c5be82e905b60df2250c203045d12762898152892f2d741b48b6e88f710942fe445388a6152c52084558bc628d2229c6830d0219fc52285e3147102e634186810ba202e42e7443d8a9e273a219c6810cfe1a1452184f505de0bb417180a50356202c4e780510a9e2a1a200c6850cfe1002217c6850d0614e2211cb4f1e2e2c2a200c54b0aa22732182c6830d0202bc056811885231a1434184f509e20d3c298414d88160a42015c67f0d0228a401582830d0a288c0a6854d045e27220a6c02b05061a0c33f8a270d0228a417482e3029a08141828b7a829b10040b6814c882f14142994401850600ac579867f0d06289c3408a290802286c2d78b7b02320a4414e81ef16ae0ca4007817905f910061418b4b00562bcc33f8683144e1a0451483f308022d5c007830103721d140f785b10d122dec38d87750a0a17442d285a716e22df45c083ed07de178c30e81ec88030a0c01586830cfe289c3408a29044e277c2d8840b16f5089e17482e314f5074e1a5830a83730c040bcc217028505362828226824b1a1434181810a65045635386c480b30bb4015867f05061a04514868514460b8c0d589c90a9a2cc2015c02b0372016401586830d0a053202cc6c90057074c33f8683144e1a04514802b0b6216bc4ef8a1b028e02e4033402b83a6012409c86830cfe289c3408a290056201c02c891900ce123c13e814713be08cc05ac12b1eb901660e982830cfe1a045148685144601644e4854d1e622dea015c2830cfe1a045148685144600ac0a389c90a9a080c5bd402b8d0a19fc51183db03aa04bc0e9804902721a0c5138681145219d44ef82770466045445581fd0e4e1ca434f86a10d7a1ce4375809905a200ac0bc8918805701ac34186810cfe0bbc05a802b023226040878ada822b1a0c33f8a27088208cc3408a2904ee1a1451183db03aa04bc0e98049027219d427282ef05b607f4393869f0d7a1b4439c809901a60b440358115024a26021ebc4f505de0bb401d80a483a70a0c341867f144e1a04514868514460f5c4ef8401082e051c0e989c9123215345bd80b90b5e286a20bc509044d100633f83d70406277a0e9c67f07ae277c141868114521a1451184f505de0bb40a38187139202940e9880687fb1424342868302fa14ca1ebc50905061a0c33f8a270d0228a434282e905b607bc2d883d716f617445a585a50a662df40be837d86fa2c121ebc2e305060bb433f868514461a04514854d035227221bec2230663084402f43058b62277a0a6c14d0a650b9617e821702810af6285814a85771ba43ed86d08507140c0a5427b8d46) (ReplayFast.packedGroup 6 0x100406940fb8d0219fc17784eb09ca0b8c16d825d0242285c4c980fb049a16a4318813d0c650e7634286830676176211bc23702e90e6e1c3806286f31e6c361437383aa0f6c04c43058b4a096e2828500849b1a0433f8683148a13c427282e905b6109c1128a3900be178c0628ac28493123c21982490ca1092e19e830a84931f84119c79b0ddd089e2d28500842f0b8c16d825c83fb144428040a7814e249c48980e511bd029e053896f01c2284a09ec54708e10416181839e81f72b3459f82591625029e07180df131d016612c8f1c80a71a1433f858a80731a1433f80a7007204144944039814e1a0433f868514861a0c52084f505de0bb417482e305b601640528f611012230401c802b009e295401789c1027a2a2c2d889e31c0a093410b8a86807319fc341868514820bb416d82e305d201647b088c10472110427a82ef014e029440480390d02290c13e848f01f616bc517823305ae2864018805281f713d4053803909d60e742a4867f0d061a1452082ed05b60b8c17480591ec2230411c84410d02290c33a824a80b319fc3428023044e28bc07d88c10d02290c247827d04661a0c520844100b1014e095805281f708cc01c86810cfe1a14521827d091e04ac0538683148219d427a84eb05da0b8c2bc80b713c603ec37586ef0d421a9439487e103fa194409c854903560de2119c0390d0a19fc27584e505de0b6c1194227807219fc34284eb09ca0bbc16d8227046704844c880e108e228f2113c67f0d061a1452084390d02290c2d7803904fa123c09580a70cea13d427580fb0dd61bbc35086a50f061f84201865105e60e6c015813d06ee2a2a02cc12b0472014e06b82bb01f500f617182db04bd00e61a886850cfe00e451e867f0d0a0b6c27282ef0242264425680e10d02290c13e848f02560b8c07d86e70d521e3423486170c3a178201cc6810cfe1a14521827d091e04ac01c803d118215e407d8adb0dde1a943f08052807b19fc34282db09ca00f4177812113221a0427884eb017e02f451a805f00b211cc21385470bf218c202cc03d0cfe1a1416d84e505de04844c880bd017e1a0c52084410072115c3408a4304fa123c095824f04b6016451785af01f61bac56786a11e3a1e0c1ff40598cfe1a1416d84e5007a0bbc09089910d02290c3418a410cea13c42758441047202fc05e8a3500be109c23985db0bf2185c28080590b5a16c420689e30a2a089a02cc27d091e1934124860c807319fc34282db09ca00f417781211322037c50a810d0d02290c13e848f0d06290433a84f105c6098430b8039145e02c405589e3118216c41198441017e193451a87d9084e1a7c2ed87bf0c1900e6340867f0d0a290c13e848f0256029c3418a410cea13d417782ed0b5e10e432687d90fba1f8434f86a10d4a1b443c987830dde137c201843306e601641ae8a2b07a20f3c4048a19014a0f5c01c80231382230411b80d684b70b8c16d854704c503f62fc850080a709f4247867509d613942d6853a807b1a0433f86851486123c01e869f00a619d43418a410fb203f42a4825b13c609f432885ad0bbd03f601e869f0dd20c14598867f0d0a029c17182ed00a606ac4e6818f15cd014e342867f0d02290c3418a4104fa00f434f87d9091e19d402985490ca216bc517825b0162278a029c0fd007a1a7c3c086810cfe1a14521848f014e1a0c52084f509d6014c1cf82f3060628bc2d78f6680a700ac029803d0d3e1ba41824053814e1a1433f82ed05c6014c0d489cc885f14541864379873a085c01540fd81fa061c21741fd8b6208cc0fe40fd807a1a7c37486810cfe1a14521848f0256029c3418a4109ea0bbc17680a5101213a42d889e3086601344e68147085e19fc342803d0d3e0de407e8a2e89d31a1433f803d0d3e0de451787d90dd21a04521827d091e19d432686510a92185c33f868509ea0bb417780a7014a20243408a4304fa123c09584eb09ca10cc07d804f00b20e7c205847316e6119451e43798cfe1a1427a82ed05de029c05288090fb21e043748681148609f4247812b0d06290433a84eb0b5e10e432885490866100c02782f3073e0162182c67f0d0a1a04521829d84fa088624780b881fb0ff433f868509ea0bb417780a7014a202401e869f0ed21ba43408a4304fa123c09584eb09ca088417983030056013c1ea80fd14fa0de45a28351151e11d42cb42218a1219fc34284f505da0bbc05380a5101200f434f87d90dd21a04521827d091e1a0c520867509d614cc05c804d009e273402c8147073e278c2a4825a817304ac07f403d8cfe1a14095868314821b4401e88c1088208e4069403d8cfe1a1405c89e30f7e1a0c52082ed05d20b8c16d8f610af202dc5608a2f0872088411b89c1007a0a72110c67f0d061a1452086750af2184205cc6d10cfe1a143418a41017223041108439015628ba110c67f0d0a1a0c52082330d02290c2d887bf0cea184205cc2330256110406940a78d0219fc3428a430d06290402480a7118204b42208239044218d411086810cfe1a145218683148202e44f185b1060a2b02110c6810cfe1a145218683148202e44f185b10bce264405388c104721104024867505d20b6c05e805f044a176c30687bf0d3e1ba420b82211251105e096848f0865088633f86830d0a290405388c10472110433a86811486)))) (q (q (ReplayFast.packedGroup 6 0x304414486b8c3225ba434c38706c1213601f8527008112860d380608663191c35342e58bb6199a141c5a9084d052e0078300824b05ec0a840b3824a0ca405941258d0a1a0417682e3024a14341ce853d0ae215bc1ca81a507fa2c8417682e905c60b6c42641258d0a1a0c34084f509e2140c299853102da0a0c092834f030e14f40a5857106ce062c19882e515c2146c5774331824a2d4428d8b0085070a0c1b38b190d061a14281853306620ff4298834502da1a04434818b09410b9600782e490d32974573800905c9219e79383ec90cb003c78348638a161402198c3310d0a19fc17682db038a14f41e4858a90c314f4280484b9096166242fc6850cfe0bb416d81c50786162a42ec6850cfe0eec2c5485b8f2e1d2a42ccf2303ce0fec17f8857902e0faa42ac50f0a01214e122869a90a311841f8484f87420d523dfc4610f7d213628d8afa909709ec3f5484982f6059a423c54107160d82198c6850cfe0cc2422c54106c1210e015861906b1210609786c50d860df4335809b0596035a41fca97153213e23a6c1ad0e9920f60be881102d2054c11d82b1044920ee19483249073091420d4837840e05a2419c019100520c634486d901d120be14381d905e120b631c8631092a1f622ddc3fb0b7520ae10881e8903f0fec3e0c81f0e921be41ab83a10f820c9a413c0031e0a2022412c3070c2107e60fc866890471be41ac482184061b22050c3e70141207e17c8329064a1f0620787c0903b00243dd481987da205e1948815881e0c92408c17d02cd203e1a5862a8a4314842c7480b8012004c347480986d20c02403c01310071a3c3dd86f90e591fe60f687e78e421a223f2c3b70f410a1631c862f050a19823edc47d06011f6614586608a73160c29c47d1848218523e6c21303d90a3603181d9051a069a3e5c78906011cb639683568f873c1417e47c187da1de43ba86f91e0a0d5c39682f88f7f2c441f847bb8f120bf23dbc54304b51ed61ad87cf07dd07f62a181fc84b7169c12d473d88c61cf23d7c7cf06b51eb6109878c8f57048c1f647a584721a9a3d0c33706451e7619d83228eab05bc3aa4737800e1cda3cdc7770f3325c406647979e420fc23cac6f105a11e4e19d83248f23141c315830b0886126427c478f801e001c5e8478d83ee07a23c4cf0500051e0e00884008f03004434b477b8d2e1c8c0f4477184f610e232ac5a70a8618e431b866f0caa0bc23b7c20102a91da631385008eb31efc122864c85bb0da416e4757973200246864755800e05023a6c20702d51d16383874386b61d0620783a1064d1cfe2318323064a0e84207873d86b61f3c383473b88c61c5219ec33d06111ce61d086f906b51cde00986968e6b07040b3473387920c8a396c32907420c8a395c011011e001434786b300ad1ca60fb81e91e2a0512393c00b028107f62d381fc8e4b150c38847198d2a1fb238bc515061d1c5658887068e270fb479383008e23169c79e470d86de0d5a385c1ed0df61d92384c3a106b51c1e23183f08257166413d86c4812304ac04844e987b213a209ec12d027909260958248816b09d405a470382561dba29dc43b0a750ffe33c83fe886704ac21944a3847a128a308c67b0c21183e33d860e8ccf19dc33346698cee19a2332c6770cc9025e09780968c1b19ec306464b8cf2192a04ec12f01390266097809881af04b406b40d3825a034a068c12d01a1035609680d48c9b19e432646518cf21942324c6790c91193e33c864e8b3319f42cc47018e861c4a37ec79b0eb11bc63cd86f088031cd420046fb8e6a1c92372c7350dc91b8e3c786e28de71ebc3b846ef8f5e1c5a374c7c30f111b9e3e1872c8dc31e943db46d98f4a1b8236bc7bb0f411ace3dd86b283af1f340eb46ad8f9a1ab2369c7cb0f69137e3ce84de8d8b1e5c26f46c38f2a137a34dc79309bd1a2e3c884de85a31cfc16846878e7a0b420ebc71903ad000e343800288031a6c00143e58d16000a04dc12f0135046e094811a84ef1a0420040a1826e0282126c27704990dce097837284d319f413440938896024a07bc24301ed0b5e1f282d68d83090c7a940a5826e0292051c1370145048609881208d7319f477b46618d02198230ac6830c2919ce33f86728cbf1a0432f465d8d02197232dc6810cb5196634086588d5705cc168873b0d531f0c38046a785a2137c38587408d4b1cdc16846a385a21d0c3a046a187920c9a34fc09f00c90a4604f8082824b049414846998fce1c52349c38703551a26349800280f3023c03c467583ee04fa31ac7a50fa1177e27584e508e9017e2ef85d90d02017c2ef861b13e51786340867f0bc217645058619141118ce233835a8bc31a0433f85e1140d17e62fc841108322aea2fccb7708262b0a2f3c62504320fc22f1cb0304222d222f0ca310c3628ca2efc68100be279430c89e68bb3187c30e80fa8b931a040158a010c3227fa2dfc9c50c36272a2cdc07100e6252a2cbca1f143a15344e345798212006403e80031e161ae229dc12b046a035a274c031039a01342e941e18b7e172428040a183c20282234c3e5092613e221cc67d0b3510062e6849b0cb9091e34082470b8a18521ffc27d0c9d074e28381d287af143418543cf8ada0af207fc12f009e123407f42ef825609e402680fe849b19e424385b50ca104f611c844109be) (q (ReplayFast.packedGroup 6 0x12dc09a889d026e201433b8127046a08e44d88a0f0a5628341ed852f087227f43d8843f0d2922be04d837d0d0d1e5605e822d0f2a046a456c1310266187c30d84e4915704c40998619092f125c4b644a185d60b840998137094122a619183270652103c42e48a7868a1cfa452cd991cc621bc735442589721092451c12d0252104c06448a18f6e19ca262c4c50241227e1c28362818f000408480c690c71694431489b851e06960ec81a4913316a429f86388ca721bc2328c328bc314fc2d386530c6d09de0d0850f10f60e542b982770aed127600485e085531d941ad42858a8e0a1211ec2a902aa08f424e48978a8a0d9210cc3ef0432188a44ac47b09760d8a06cc0d9007d018e27b84ed073204dc09980629127105478e489183ee223e31e8f38911b083c78e488b89ee13b473285010a060e7a444c13702620212443c13702620ef4042488595aa145c56e48838cd6180a15dc2bf05820aec05c487f84fa193243ec6ad07c908ee121823b02d121ee0d0815490df11941f8459d868a0c8a271c1d507b610e2216c239088203542ce809a885310b4271842890bf08e4306419f88ca0fba0ccc19f0332014a0cbc197033a014a42ec3ed108b3c9c17f41bd837a020c159816a8b230ef41b044c3864e163c2c885430985210e2a38f5a879f0f3c08c482f8a8a1e461e183608e8f104c1f6474182d20ac411d802a8e2f14540a946b787f61762349c14f0c72169c33042b5856a19ca348c5150e2e0d8c185844b097612441ef80b2837f0c8c19384b9037d1a161b582fc8d0711843da468190a6193233fc17b0bf119560e0816a8c5f126405945f982a20a1c0a945e3870a1a4a2f0c32f05f9132e23084ca888b06040b341bf888a06fa265c35b0f9e0fc2264c383067202ca11ec23d03bd0a0626484cb0b25077e0ef828100a5177e09b813502f600fa2ecc3010b933c9c1f745bf826e04d401f42778516158c13b87168b6715c42b9828b0b2f127c32e454f8cda17f227cc7d10bda3d3a27ac5f30fa113c6221842689d707940c944c389860ad42fd867288f70e144224469851e15b432f44538a4e14021fec65f0a860bc612d866085770aec06942ed8b820a2c28085430cbd0ae62cf82e90572162a174c59f0b1d0b8e2cf857285b715141c4836084cf0064797897100fa1d04066402b805620ba132c02b0ca9097e0158790837f00ac23440fb805606fa059c02b09f1014e01582f0807309941698266805700ac2298b20805700ac1888517167216a407d402b805600e43428683167e11ec27f885d00a60e841e180b30bb22c8454a801d165a097c1f887770a623bec194831c84bf11ec59684ff005621745908413156102ce0598b31005611ec27f86850cfe163442f885d167e1a0417682e905c60b6c59083fd0a2e13ac59c85a5166a081412f8afd0c7a07dc4ed44eb805611ec27f86850cfe163442f83fd15cd1396131898c892f0384488447b805600e42a2850088df274c4ea861913a105e6007817905fd114e015854510b90e761c381d2852712dc1538292845f0a9c334421787f61c4a07bc9790cd1017e48b897f01be27fa01ec8c5128a038c49f402b80561a0433f8f2d042e053a015c02b167d00de2d386b6805700dc0158b2510f60da427a84eb0166114c1ce83990c2e1a04272846f00be2cb201bc453073a2c62015c03705da114c592887b06d213d427580b3073a0e6401586190c2e139417181a708de165a01bc87b07fa00f401b80f7045e18f428c8b06845f13d427580b308a60e741cc8b2506d200ac341868108f503de229839d0a322c0201bc03d07fa21ec27a84eb0166114c1ce839900721a143418531068a14cc30b8b250d0213c4272803716b218f4237840d16aa118450f8a3b147e28b42a785b3139603dc4f04037964a114c1ce80390d0a1a0c298853302da0ca427a84eb01660e6443d83fd007a185c34084e506d208bc01b8b070c7a11bc02f8b02845f13d427580b308a60e741cc80390d0a1a0c29883450c2e2c9434084e514d218f42378a6300bf118450f403786d2002416e80150e8e1d2435686f9006e00d442186850d061a045108a25047211041ed81d50c1e10e413d87c4807b21ec22983fd045e1a4427a84eb01660e741cc8617164a1a04272846f007a11842e48b770056178c30c89ea807b114c1fe822f0d2213d427580b3073a0e64592803d0b7e017c1b48497160208445a0403d8c2e00f22e4c0b316e20da45aa447b8bba2892229c5c909ea139423d83cd0c5e114c27f8543167e2c8401e85df09e2139421280fb0bf21782317c2ed05d20b8c16d8afa88f70bb417482e305b62bec01c86850d0614cc33f859100a6059427f85ff08f62c822e4c51b164111d610781e884c7284406f8924807321bc5928039016621bc27a84eb09ca0b8c16d862f159a2cfc23a826308ce16fc28383988b7f1a040158a1f0c36172201cc0b3166221bc342868109d6139417682e305b60da401c8b190a2a14440d38b350c5e2cfc31e847504c62b342338a3b0a9e16fa317c67f0d0213ec27e862f10de3cb243dc0b31661165e34286810b2d21e623183ee90ef003c17e4875860e1b0a439c3fb05fd21c639081e890df13f427d885d164203ec23dc517167103ee341867f09e2139423d405988ca016201cc0390a9603ea436c96512ae) (ReplayFast.packedGroup 6 0x10d421f8441130a261c4bb898b073217bc05385cd0d261a8c0e881d5127614b44c44693826208d4297893a8b9b13cc17381310fde1f8c33385db0c2a16b42e185cc8bdf13cc27382e705b217bc332c8a10c290e660988133052a0a6c4ac82fb8966029a11bc1310182037c09b87ff04de20d4093813305f624ec01781d1046a0e640538693131219f41ed8665052a2564259898b0ba608d40e8802f026204cc17082eb0092013401e80d703561b5409c8455046d199611a86648d2704dc09887ff024e15fc2c089830112252c1e8859b052e29244574399906a08d409b813101be1ffc13781270cee0a6c33242fb8262030406f81370ffe20d404a812702660b84276839905f60b041168239046225644c589550a5626241ed84b3014e161c2ed85f3130e12bc33387ed0d2a22c42f8c5c50cc1161e09880df026e1ffc13784f3048e1f44458898d0b5a193434987de896713cc27382d90be222843e842fb8182037c098883502660bec14b82950536252c4ac80a702ca16044c485870f0a12cc3b989768f0b0b9c16c82228ee717dc229471987621982259c13702621ffc25986d50d2709ec27144b3826e04c437487fe85f7030406f8399026e04c43ff8095024e04cc17084ed05f6071c0ea894b131215f429685830b0225dc4c180a70d260f64259865f0cd222c438c42fb8182037c1cc813702621ffc1378835024e180c33586e912ee0bec297898a8b9b19344c642fb8182037c09882fb12aa20d409b87ff024e0e6413786030cd60b4437489770a5a262411986a30f0a1f8c17084ed0ee619842d685cd130a12243c542fb824e030406f839904de180c335883505f6035a3c5c0d701fe100c01280270f751dce060826f01be0254098813305c20bac458898d07fe19342d8854d12aa00f40d3c147034d1ba601880d6873304c433e867b131214ac4c542fb8262030406f82e109da0bec33c83fd13190bee060813101be20d409b87ff004a009c200874f006225dc0f7826f012a13cc093813309ee13b4168823301fe017c374898505f60c0c5af83990a8e096c20646e9826604d41f980ba8ccb00bc0e8888301ad030609980c108de2492322c5dd0ccd11be27682e107f90ec627382d90c520c1445040c1826204cc46b8299026e1fdc41a863b04e203044918239088211bc0a783b1038e0754479858112410ec631d814f047219e409981370fee04c446b81270d461a943b987b30d3222cc10a89210afe160448d88f3096a01c41d8851b036511be0998131012a139c16c8b7f08de19cc05381310266235c25b8679026e1fdc0938665124207541ed86a30d4e1f2432286108ccb04c409988d7096e19e409b87f7024e19a43f487ed0fde0c1c3518611038e191447986950b060f4448d446f8cf204cc09b87f7012a04c409385db0c1e1ef43e489790d46071c0ea88f31242160433280a6818318ec41a80c1029e11ba321c5c7123911be04a8133026e1fdc2378a6d006200bc48a852f11cd11be09b8135083a14bc01f441d826e04d4020421b808e00bc53640c18c7613cc27382e705b2030433986150a86169c31b40c1826204cc46b8835012a17c447e80bd0cda2b1204ac4e702660b6430b846f0ce6086c2f885ef012a107441a80c101be247c47e80c5155903060988959130e0304556441d826213b417086170cbe259c5088a0713ca031455e863d0c262afa04ac61709ce0b6433985db09da0b8432f8131024e04d422d846508be19043e284970cf20254070881310da259421a86c30dd2107204ac679026204dc093813311961fd447c8909017a08b414f8435083a2af43c58f3b0c860654352868b012a0352320c131026622da10dc46f09da0b8430b865f026204cc10d8641116f0394071861d11b9190630b84e705b219cc2ed813702662104320881301c21fd41ed83d1121a15fc48246418c821f1245ac13702621fec0ea8968908304c4099896b01c2243a24bc1310266125a409c13702621fec1ed83d112d215fc4b047c5826204cc09a881301c220a2320c45f08b6049c43a460d826e049c09981351216249449187f71036248412982570cf208e422081d507b61a8c3e487b30c1a18f42cc421b8c2e139c16c846f0ce6176c27682e10cbe04c4099884104b2094c12b8641043612c649180df1315086e41a85db026e049c099867b0472110430787bd0f8a1f242ba827b0d4622d443a88b701be12d4258810d0fee246c48f821b038e16242fd88ee916f04dc09887ff09c6071c4c48581129522d609b81311166037c3ff84e307a226242bf8982916704dc09987f709c60f44490857f1235190627682e10c2e197c0988133116224943208b2e9163037c247898c906b04c40998135106a037c40d48758cf608e422088750c1d210609b8131024e04cc09a8967100a2844485889d141e19e424782390882183c3e287c704f6138c506857f140612d41e8869488df13b417086170cbe04dc0988133026a029c33b88ad1156259c4028a111216227425b848f116207540e881c7141a26c4237852b0a5a160c50789fd1406110401883d900e22102458c133121613b417086170cbe2844247827d0262259c25b82a7026a227409b88050cee049c45886a30fde1ad44598a0d0bba283c29489fd07b210fc35348b3824e1a8c3d9813709c62012458c13112ce))) (q (q (ReplayFast.packedGroup 6 0x231c14b8135101a129c46a85ef11b608e409b87f3020a23641ed81d5024e0852082c0c100e6038c07281310266041425584a9014e15fc4684105818201cc07280e302ca0414098813308de237413884810cf204dc3f98135101a025427982e7024e1a5426f87e1032a19342d68175119a00c40d388db0a5618540238a6d0cda053a0d3c131026a04cc406823901ad05d60b28131026604dc3f98135101a14a429688db118608e401780d682cb04c409a8133101a10fc22088cd0a52236a082c0730262030407280e3026611bc46e82710cf204dc3f98135101a025409384d107a20f6446888cd0afe160c29480a7118e236c14d81c7047207e2039c0c1012a04dc098812702660b8427687c502ca232c3fd823702ea210411c807309a20f6c1e8896912c215fc2c183fd014e251c24b82a5038e09f40fc407381821f140ba8841088208e411b8131026605944658483026e1fec0938073014e12ac26f8195034e1ba4178895d005e14b44994073846e03043e2817510821104098813302ca232c24181270442137c0ca81150d2a1f1c11c81370ff606ac4b083310b0211bc4a38611092e071c03985af0dd202644b1810512b90cc60988165046e03043e281751082110409988cb0906049c11086950f6225a445a843885e3065406b422182ca04c406084a912c206ae2bf81a782ca04c44b480c10f8a05d44208441047204cc4658483026e1fec04a846f09c6125c3d887a904fa08cc122837307fe16bc2d8854b0a9a258c4a6895f035600f20bac2370262059406081330442069c0ba84a7095625942f780a6846f04c40b2809502660b8427686770cf22944053871912d9069e098816501821f1421d843f12c625740828529116a04c44b48221026e1fec2978933005e02741bc81a6820b04c409b87fb0266232c27b84ed0092013c082895e844304c409b87fb04370f6c1ec89690a5225720bac0c1026204cc0b288cb090604dc3fd87c5024e1a5434d84df0fc21c141d68975032a05d44b4852b0a5224cc4ae82350dd105d60608131026605944658483026e1fec3e2809505c213dc276859503aa086c2d68661092e0ffc2a5854d12be00f40ba89630356253411884170dd20124082895c835704c409988cb04fa06ac024822083570b8427b84ed05d606ac1cf8509028e0c0c29a4175826204dc3fd813311960b8417585b50866253402481ab0272051c499802f046a05d210dc131026e1fec09988cb05c213b443f896d0cc2170c2e28963129a08c413a86e90f15059609b8133018203843fa821b121a0f6c0ea8131046e029c0b284ad012a0a8e33487710fd5086e0988133046e029c33b8165026e030407087f5095a1f1404a813508de19a424b814f0fd21fb43f7848116fe0c1c15188410a5614a410d88e2854704dc09987f5024e08e422086110d2a191c1e886a3120a071c2c188f0846f059409b8133018203843fa84ad012a13cc1738131024e08dc48685810afe15ec23788f1120a02241518497038e01bc1e88a9f154a19e433687b71546185455088410c12182c19842378266030407087c5012a13cc27382e705b208dc42084b311f202f4562866d0cc908de09b813301c21fd41ed81d50cfa12b43e28127088208dc09982e109da1204488865f0c520a8e09982e109da120423e8911120e078433042378d2a069e3d8843882cb04dc09980c101c21fd43e2809502620b0c153810f02160a8c14f80a711e223e42c084b3121a21041ed842d004a00bc013869711c61bfc0b28163161a19b43c240c1826204cc0608967034e283411b8263854e0a8c053858113a108de09980c1121604c44b381a7141a11bc131827d091e04d444e8237141e110411c82f1026e201404a81270762029c25b86690fda1fbc34a86a307a2071c29dca030b0627421d8c137100a04c44b381270b0215fc4e88a03038e12d41e886a6845f12dc11743738eb218420d3c1350182227411b8a0f088208e41788133121604dc402813112ce049c17084ed05d607541ed829304c6197c3308373022609d413c80f113b227142e9802f034e26c21b9c13112ce04cc15383b1014d044e08983db03aa1a9c16880f306f212941b9810901a5044e0ea811285270754220823904fa0a4c089c113021a0b4425280d2852709f424783db03aa110411c86a7021604f211bc2f1018204d444e8133121604dc402813112ce025427982e7024e0b8427685f1046e08d41168231136227944ec852b0966283405383db096e14ec33086150a5e098c2ed89fd091e10fc149453b826a2274099890b0262259c09385ad0b8e17145028263091210ec34042f1818204c44b3809502660b8427686770cf2294405382630c520bc211bc0c1110617c411b8135113a04cc4858137100a04c44b38095024e0b8427682eb05a2106c3018379094a1ef412286a913fa204c4d8802f0a7628143b9866104c614a424783ff02ea283409c83db0a9a02744e280490355204e06088830be208dc40948838262259c09982a7053e029c25989e48be304cc060890b0262259c17084ed04ea09f44ec85f104c5204e09a889d026e201409382d10f7a14bc4fe47bd894a10fc37447738b5a170c131848f0c9908de09b880503a207544d8852b1419030604a81370262049c09988350182037c13787ff046e133c26d84d50876) (ReplayFast.packedGroup 6 0x3cc08786a71162123402f856302be16ba087cacb0122037c09881370ffe09bc0398549099a16642d7810f09c6193c04a857f0b02166c4c1410f826e04c4565809101be1ffc03981330aca0bbc01e40f3824e0244137841b01e21a1c13d837d026e04c456580df0ffe01cc2a4813301320134027803d00be159c10a85ae81e304dc0988acb0122037c3ff826f00e6152409983d507b6017c2d78567007a01342754091959601cc17381370262049c09982d9026a259c44e880501e20aec166846f0cf61104087850b0bc215a405382a7096e044c506853d0122280c2c189d110c6071c03786870f2a1bbc21c81b302ae088a048c127159604c44b38137100a04d444e82cd08de19ec22082bb01e204cc039810f0a1617842b480a7054e044c50684b7012215241e8807101e607344e2856509c6123c34a87e10ca103ce34386a706fa03cc04c410f826a2274166846f088219ec15d80f1026e20140988967159601cc093813305c213b41318a0d052607541ed811314220a9c087810b0cba029c216853f0c4e00bc01889b108a627f2131c13112ce2b2c0998263059a11bc33d82bb012203c409b880500e61524093813304ea1a8c29d87e3138a013454480690ac6138c247865084eb04d444e82cd08de110433d809101e204dc402813112ce2b2c0398549024e04cc0e681c7138a274413a85670b02138c4ff80a7091e19441ea84b710a50b3615d809101e204dc4028135113a2b2c0398549024e220c1668a4f02be283429585291362011c0178a66859b2b2c44182bb012203c409b8805026a2274098896700e6152409381330a1617842b480a70cee0a8c50681d502261a8c26a843b0fc6281432885c314210aee04880f1026e201409a889d0262259c56580730a92049c09982cd045a08e4118843908de276425980a7096e0aec2e285c709c62814247843b0ca209243f0804d009e1a544e2805f07b6159c50642bb826a227411c846f045a10e411a89b1059601cc27982e109da14ac27c8a0d0cba15ec2714091826a227403984f305c213b42d682bb14221974048822d047210e427c846e812304dc4028091138a07340788135113a2b2c093848909b6135422082ef08de08cc44182d0891313b42d68137100a02444e28135113a2b2c2798131026613a44fe85c1091a122402f8a05060610322e0c137100a04d444e8091138a13a44fe804d039a03c409889671596049c17781910dd608cc017866b1362034c297810b08de19ec16842bb826e201404889c5009a073409a889d0262259c565848f0b8211bc22082390e06042c15d45c1826e201404889c5039a15ec506867901e204d444e8acb024e220c2958529136227f411a87bd05a102460788137100a04d444e813112ce2b2c039827509c619e4247853b059607440ea89b1141a14ac2b3846f13fe11041ea804f01720244375810d0cd6034a29dc27509c604dc402813112ce01cc2bd8a0d0ace27fc1ea804f0b820df404c806f00e214ea2e0c137100a01cc13a84e30af628342b389ff01e21bb407f457b891e19e40788137100a04d444e813112ce2b2c0398549024e04cc14983db08de220c13487b10f6609ec1bc86a30af608b44d884390a5e12cc4fe80a7087e12dc362427581e204dc40280730aca15b450689ff009e123413a86ed017109d609b880507b607540398549027f09ec2cc40f1959604dc4028135113a01cc163827901e209d413e89c513b228442b28a0d0b8200bc09f89b10b5a1b022e0c137100a0f6c0398549013a0de43d88598827f2714039855d13b204dc4028135113a00bc0188027004a26c44fe8697028e1bdc09f84530b822bd2304c65107aa214a2f8c133026e1fdc4858acb00e607340ea88eb0aca16ba2b4c4e705b215a433945cb8ac622aa2d8cacb0be201cc2f085ad0a9204c409981350a9a029c2d881310266232c15384ad092e22ac24085cb0c9117c603985e10b5a2b2c2a481310266038c072854d014e187c255829b0b6a2374138864b0b9703dc3eb45b5826a04cc2d8c5c30b8a02ea0fdc13102662b2c03985e10a9a029c46b8299106a16b40938253115a09642e288f70462106c4a081fa8b5f04c4099892101be26222bdc02f046a027407886a28ad31694430454d89ce0b6433984e58a7a218a237cacb08de283a271cacb026204cc27244b18536199a237c131026612c221ccacb026204cc4f2895701c223e2219c1f70efa0fb220bc5030b3e14c21fec66d0c710ec62c4833086e714fc2b487688663140c29f859f1e9a0bb4313856e85db14f42cf858c82bf07541ed815f04290a8e2cf8072846f0f0c44b42218a7a3d3210ac1d50b3104ae0ea83db025506ae22087a4834f15041c5836280e701cc565403f826e04d40c3803e82cb0f0c4444105830e054206ec5050c2614ca060c2390882037204ac0950c3a186c4c7409590d6259a039c137026204cc04a80c100e6039407187f3020a23640ea83db02ca069c053829b0545069e0b28133018201cc07281370262038c3f9810511b20f6c33e812705c213b40ba84e30f621a54240847d11ba234c32f86610c5207820bac133026204d44068435088223542f788da82cb04cc060807301c6039409882e109da0594138826b11ba232433085cb05d9059603980c101ca038c09881330956029c25488d10b12)) (q (ReplayFast.packedGroup 6 0xb1c167813111ae152409386d10cd60914361864f096a03c448d40718212044421180d480df04cc09b87f703a2239c09a881b006214b448a405f826204cc04888d7026a206c09b87f712162b2c02f8099021201bc03888f31236162404982c504d623dc079846f0882034c0998091013204c446b81370fee01bc4798071123616244858acb014e02fc088829901ee1b3a049c13102662b2c048805f0132235c09b87f700de23cc038891b0b12029c33b80bf022204244858299026a206c27982e7024e043c089846f01261a9430189790cd6199c06a85db087618542e1891c8227110411c868c821f02fc09980910262235c09b87f701322b2c088805f12160a6409a881b00e6049c017803111ce2454297846f0cf608e4352860312f20c1c087853f0cd2044c05340bf8266024409888d71596017c4858299026a206c039812705c213b405f409980be04cc048890b159604c446b8299026a206c039812705c213b404c80bf8c2e094c32e85ad0a1615a4053867703f611bc2208239104a180a04cc1330122242c09a881b026e1fdc04c802f004e009447386970dee02fc136826b11d6050447b814715c902fe09a81330122206c02f81370fee026401788e700622454297846f047219ec485813111ae0a6403981270c060c1c087853f017e044e3138452817f01cc0998091121604c446b8299026a206c56582e7024e0b640538899096e1e5405f410f826a04cc048881b11ce2454297846f0472110417084ed0cba16b4308409980be043c0998091121604c446b8299026e1fdc03984f305ce049c04d83790132044c23786150126091c2f088f714a209ac1684113826604dc04887f7021e04c446b813510360b9c16c842d017a02fe11288fc813304cc09b80910fee043c04d86bb12f20de4485813111ae0a6409a881b1596176c04c846f085a02f405f810d11fa247c33385fb014d026602f81330122242c09888d7053201cc093809301320b44136826b11d623dc2ae856b01e617a42804099826602444858acb00e604c433e867714a216bc053853f0c4e15842804093826a04cc048881b045a08c447e88f7096603ca02fc10f026602444858acb0262235c14c81370fee138c08984cd0916121c02f891d02be024c053814f013206cc04d86bb023625e417241b3826a04cc40d81370fee00c40138025122a1eec0d5c30316bd046e089815f0266024448584e304e219e409888d7053204d440d80730a9213cc17381270d7a0de412282d10c9608e42d6861508dd026604881330262235c09b87f700e2246c03788f31596024c053811302be043c48580730a92160c117884b0b5d024e09981310122235c09b87f70132246c049806f0b1223ca049c0910266026448d84e30226121c48e81311596122c02f84cd121609c433c810f11ae0a6409a881b026e1fdc093879511fa12cc23782390d0e0b441be86f10136046c0118031017e245448f831f01250266099809109c6044c243891d02622b2c245805f099a242c1388679021e235c14c8135103604dc3fb812700e21e5447e84b308de08e4343837d0de6026c04c80230062012448a82d701260d4418883ae82bf138c09881330122242c565807309ce0b6430b861b0c7e029c339853d10c62cca089c1330122242c27182710cf2043c09888d7053204d440d81370fee2b2c09381130c36029c078891b00e212d43ca81ab11fa12cc23740f18c2e139c16c813102662b2c27180911216186c05386730bb601cc07885850c1a17a47a641138266024448582710cf2043c09888d7053204d440d8acb00e6152427982e7024e193c3eb87e10fc625e4351822d047208c447e846f11ee12cc05384b70cce1a542ed843b0c861852087c1330122242c09888d7053204d440d81370fee2b2c0398549024e137426b83d507b60f4402f85af1236159c2b184e301ea03c432787e30d4608d411c88e701ff14ac23740f1959604c4099861b01bf15fc0534091959601cc2a48131012220d406f80ff021e03c41608257073211bc220811309c622c41ff87dd0cd6035c565809101be04c409b87ff106a03fc08780f1058201cc2a48257022622c427183ff0fc21ef44bb87df04f600bc49d852d04d216ba089cacb012220d406f80ff021e03c41cc846f088204c4099829b014e0a5c4a581370ffe09bc0398549024e16042d783db022600f42b6897f009e12340af87b106f21c3c34a809906f60eac2c4898282bf04dc09882690ffd044e1ed804d032607943d48598821f04dc0988acb0122037c3ff8073026619f433c85af131a158c2b2897f00d2013c52340ff826e04c4565809101be1ffc0e381d5129616bc2c0813702622b2c04880df0ffe07542d780730266073401e856712fe159445884e304de152404a83ff0fc208cc07f40f182622b2c04880df04de20d4093813305c213b407884cf09aa10d421d8441087e261c4c2846f12ee17bc34980a70d46173430b88ad0b861972078c1311596024406f883500e6152409980f1045a08e4118895908de255425980a701e6138c45888ad07fe1f8408784af130e17cc15185870b5d043e09b81311596024406f87ff024e1a541ed82a30b5d03ce03984f305c213b412385c511321972078c13702622b2c04880df0ffe09bc0398549024e04cc34386a3083609ec3f183ad01e2) (ReplayFast.packedGroup 6 0x2034220867b024e1a2c4bc8644804f04cc09b81310fe60f541ed88cf0ac62362012c06d0cf6017c5658073026e04c409381330f8a110411c806f0a16178401280e109061fec2b480a70956025402f813102662b2c039806f0a16178401280e10ad2029c25581370ff6120c2d6806d0f8a110433d8127004e0f5434a87c70135009e02f8acb004a0384098813300e601bc28585e10ad2029c25581370ff6120c03687c50472110433d854912be009c0188567007a09e40268190806304c409b87fb024e25a41ed8092805f035c20189750da1009e098895d026e1fec220867b005e0244499402580e601bc2f08acb00be1f1409b81330fea01c40188027004a240404c847f08fa116c48187bb0356241a04cc05f159604c409988cb026e1fd43e2807300de142c2f08569014e0a9c25685ad00da08e4220867b024e026404e87c70f921a5435183d507b6240c48685670ac603d204ec4410137177442f4099826604dc3fa8acb00be1f140388031120200bc47181d50a5a2432038c13102662b2c039806f0a1617842b480a700be232c25681370fea16b403687c50472110433d8549024e026404d890d00e20b1c0e688e90ace15944818609092d01c609981270f8a04dc3fa8131119612b404d890d054e01c41ea809d0b96240a04dc1d507b601c204ccacb00e601bc2f0805f08b611645bc406f8266017c565806f01c21f1405f847f08fa116448380d100e62b2c02f806f01c204cc09b87f5013224341ed81d500da1f1411c84410a92026c08480d5027e1b52068c133120604dc3fa8031004e009448087bb06062d4a04dc13702661fd41ed81d501360de43d88268817f04dc099805f159601bc07087f501322434256806d0f8a110433d80730a92049c09540998266017c565806f01c212b403687c5088219ec039812701a202fc471809909be065409b81330fea1f1411c844101ae00c429689008133017c565806f01c204cc09b87f500da1f1411c867b00e604c41ea83d1120624142b388e90afe073405382a70132027205fc0731596017c07080d1026e04cc3fa84ad00da1f1411c84410cf604c409380bf07aa0f4448189050ac6125c078861901bd03c60708133026e1fd409387c5095a034405f83d51206158c24b856701ea00bc0e88549013a193c08587dd0cd60352068c133090211fc24b8563120502fe01781d100e301c426f81150135027609b81330fea152409384d707aa240c2b3856301ea125c35187e30c9d01be09881370ff62b2c039813300de22d40e681c7007a251c2b3895f07aa160404e406f80be04c409988cb090604dc3fd806d15961f1411c867b00e61524093806f014e026404e83d507b60f444af896912c2159c2b18583007a125c4a382790c9e0a9441c409d9596017c0988133014e026425588cb090601b43e284410cf601cc2a484f309ce0b9c09382e109da0b6409a86950fc20ffc24b865d113204f4112842710d9026617084ed0c2e19744554091826204dc3fd81270a5a024204ac03107b2024e17884de80df017c09881331196120c09b87fb00da2b2c3e284410cf601cc2a4812700de167c048c12b12d101be565805f00e604c4268854900de16642cf896880df04c4254896108be04cc46584830a920b8427687a9048a0ffc24b865d06e60ec2036c05f159601cc2a481370262049c099813500da038424180e30ff620a44b5806f0a5e14ac4ae821b12d210fc33e82690f621ef434a822d09560bec21c406f80be2b2c03680e10262038c4b58135105204dc3fd8073026624cc017806f0a1617842b485b5014e22ac2df8a6c80df2b2c02f806d01c604d409880e1105204dc3fd802f03a225ac039854909e60b9c0998615043601bc04e8049009a013c01e895f0ada157c44584970bd217b42f585a9012a21b4562406f826204dc3fd821b026a20a401781d1046a1afc1bc866b0f6216644b4852901222572036c05f159601cc2a481370266024c036806f0f8a1fd405f809907b60f6448685291201026609b81330fea238c01781d10132026a05fc13702661fd4471802f046a04c446585490212167c48682690f6212940684099826e04cc3fa88e3005e074411a86bf06f219ac3d88599121a14a44808091887e035a037c05f0122176c5658073026204cc0728099118601bc2cf88d880df04c409a81331596017c072880d026e1fcc01780730a9209a43d387b112f201bc0ba80a70c3e12c2037c4a5046a035a036cacb00be024c039854900de14bc05f81370262049c09987c50fea232c4868901095a19f40ea83db04d210fc01887b106f21bf434a809b013a0cd423f847d00da00343e540bf80be2b2c0398549026e04c40938133026a03943f9880d11b2233433e81d507b609a421f80310f6209ec1bc86fd013602741998335003a0034200874f01321b1423f87da8133017c5658131026612ac25380a70bde2352049c1310266210407288da8123017c27982e70b621852037c13300de14ac487406f80be2b2c098813301ca14ac46d405f959604dc099809112161fdc02f81d103aa239c2d780ff0122017c5658133121604dc3fb81d50b5e01bc0e888e7038e23cc165813111ae04d440d82d90882024c06a80bd094623f2049c09100be17c42718133026e1fdc0e688eb00e62b2c48581d50b5e159c48b848b07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x50c0a281e903d616e42dd81cb040e0a54138867b0c02030413788808463079c791823081ff140c27e8c5f1982330c01084130e8e026c30085fd0eee1de43ba8cc50cb2081c331897104163c1431e80cb029628dc310837106ea117407f422b8456103c13a8413062a315c62f81f713ba064c291809b18dd08ae007815709f60fb43ba877f1e263c1437d814b05fe0d9c197836306c212ec495827b03ee10cc0f481eb028605144a88679052a09c411581cb02521aaa13dc11318bd09e60b6883703d109d61378c63082a3362137c517082631b2136c181008909ae336816904c714942ff424988ae05d63368174847b1dfc3a7823187da0c5417f4147892212641b1413f828e092409f41d588021dfc383413f828e08c409f823d04c6075465a8519081e003c64d8c9d064e0c941d0832905fe1d2437c8c7304d3118c1ad41d584d2146464d8c9d07da003c3ba8f0510120752134cce319d2003c1f687751e0a20242818cec84c7326428c8cd8827f051c09f82498492146465083fb1939092667783fb19d104fe11e8231028e04fc124840f0a32098a132c1f71055098e27d8257154633641dd82db06ca0c841a0851f016612f42c54249827e13ec28c8cd919d20eec1b2836108ae0d9c12483ea827f13ec548813e847b051c11e4257876a0e041b0423d8a3608f2124c7751e0a052a11ec517194508c60a38c830a32324a0a3c503028d086e3a7823c828f07340a38249195e069c6598c95195a086c660823118d1086e007836910121d3c37d821b194d09266418c8b1912324464782491919094e1a2832484930fec1248009171a0d1439f8c708493316400f8826848f118c787423d90760bfa11ac01f080108c6007822f803e088e3f38214843707dc0dc815b82b607a210ac1f708e907ee65e8369198107e623081e590120da40f0c8230e91051e0a38cae83ab140c64f415f89fa13ec2c5851d0bfd051e0e6815f0cda05d422b8c95028e069c27d83ef0eea3c140a5836706c20eec655415f839a32540a3815f034f0fec659415f82be140c0d3415f801e13ec65d83bb06c2057c1b387890295051e64883fb028d069e27d81a708ae0d8c1b283670776052c66b8cdb19aa1d2c0fb863d0dc216ea0d3c4fb07de1dd4782814b06ce0d841dd8cd719b6224466a414782be051a0bac1a702e9073628d8c9482eb13f427d817506c506fe209805883670e2405941ab88e600920cac1f7032709642328f2482eb0e24142415f8002007c08a8c62829f0eec423414789f6322464883bb07f60d942ce8457171a0fbc00481228223115c088413f993204f61dd812b86c2049e0df836482370fec0078112822b0eec45441138042104c3d5411186ce0d8a087c36706521eea085c12307dd00be21d802e818304b406040ff825a21d207bc513047903d619b84c881e71a441b040f1804a0992071c27d0491038601088a281bf0e1444a40278882009a06bc541113d0356288840b0619034629e82e8817f12e427840a78a7a0ae204ec5a90c09026e2d4854e81330ac425140318a1e00c204ac2b30989024e287887a8123111c27a4073893e11a2038c515061501be147849b0cbd01b62cf853280d311e4270847680bf125432e405183b2071201ec12d0462106a018c1a102a1009e11c860e804b04c409980730a922b2c02f802501c6039401880a700de009c26684d10952234401e88dd04e2193c3ef827b026604dc09887f30afe085446c403d826204cc5658031014e017c01280e501c601cc09b87f300da14fc31383730a02233c2b5803d00d20144540406d85c213b4036406f85c213b430b864100db153432e4027826204cc5658031014e01b402f802501c604d4072880d088204dc3f9867b00e61524093806f057e0a5c4638071004e237432787e10d2a0f6c2c088d8804f01cc036867b1596017c01280e301ca04c409a8133101a110403782bf0062029c03880930e020b0c09b87f30a92049c01386c504f602544678099012200f204cc051032502560138549026204cc04a4071826204cc17084ed090211fc23e88dd119e234c2ad837303c21972037c13102662b2c036805f004a038c09a80e5101a110409b87f30cf601cc2a4806f0f6601c401e826d039a024c26b848108fe237446780958ac6166446c40938fc6152409881270266137c327802711b901c6099813702621fcc093807109be0f541ed88cf0ace2362038c1310266024a037c06d1596017c01280e3026204d409980e5101a08e409b87f30cf601cc0938071007a01bc049c48108fe23742b688ce80df2b2c099813100be0094072812700da19ec07181370fe604d4406823900e200f422080730a9201bc46e80918aca04ac46c407184da0734351406f80da2b2c02f802501c604c409a813301ca203411c8441026e1fcc33d80730a92049c138864f0d461f840ea81cd0d2a236401e83d50ace233a018c06d1596017c01280e3026204d409980e5101a08e422081370fe619ec0398549024e187c255829b0062237424082710c9e1f843f186950d460f541ed81cd119e23642b3803c8063009414d805f0956187c0368acb01c604c409a813301ca203411c81370fe619ec0398127006211fc46785630ada236401e81d504da07e2018c0731596017c01280e301ca009c14d84ab0c3e01b409881350266) (q (ReplayFast.packedGroup 6 0x57e00e869680cf141473340498a12019c18882db070e02b428d815f0b5a021402484fb07860d9417d84571a3a37443c78175882600840a4415f8a360e1c02485051c72036e1e182fa80cf142411680490a0e34bc024801d0a36145c17b850709f6104c084806706ca115c1f887770efe25c402d80cd040e036c6f68e31000e05a40c08bf081b7141c19680db1c76057c71e40db8a0e39a41358e6a80cf012428d851705ee0e8408484130a0e16b400e804900ce38c474f83330eee21bc1f882491d41019e03583bf125613ec12b83a10212104c28385ad003a0124188832100ce2bfc71d8dd10f1e0cb471e817508ae0d7423583f1057202cc3bb832901b63cbc020808d00ed0cb612c865280cf042428385030b5a01ac199877710de0fc422b832d16b63b74701842900ce07dc4a9432d8a0e16b40ba88a4864304240a483e508ae11941998e3d02ea38ea17bc5071b3108b628280490a0e399a024c5090091016e00e8400809308b4684822d09f6016c1b083a106c60c4419085050826115c00e804907e21ddc3bf8efb1e5e25c418e832d065e0cac20082f70366042406680c900ee0d0403e422d845a141400784fb00b60d8c22b831106420074200877f07de0fec69c422d8826003c27d805b06c6115c1888321003a052202dc50506220c8402d8d0908260c44190850500b60d9c00e8049036604246f383fb07da1ddc3ba877f1e5e25c478284010192033417c8009087e08b4195831300fa0cdc03b41b38a36104c6bf83fb07da3c843bb874b12e20be4194832f1ade2ebc0c0816904da081c06780ca80b70cd40078367003a016c18a87ba80b7003c1b3801d03660fec55f87bb06520cbc02d8ba8866b104c0078367003a01240d983f5066a04243dd86890d1e0cbc19583130d9a1d9c2bc80c9019a01dc1a0c22d066f071c2e9433586ce06cc1fd800f003a2b643dd8329065e016c5dd41b390ce052a02dc4fb08021a5c0a4877f0dee115c1f6836507e60efc0d980db0082011402d816d017607bc0a143339e5e25c403e874d01990c86282832105b602b4042800f07860bec27d836508ae0d9c28d82d707f62f6424e8d270e96104c3cb43218a0a0b6c1b380ad010a146c1e182fb17820c1e00b832f10390bee27d81c10a421cd216dc333015909e628385031c0104fe0b7875505b600d207fc3fb01fd03061fd8278815b14141908505015a141c18340ad815a021409f80c1070e32a2060c4fb06c6115c2838b9318c2005c00384130291021627d80c10f22027c27d8085109a0d9409a80db05f50cce27d879081830304190c0ad0a0e331a060c4fb06420d9c1c3838b07120e0418380ad199a31846658413018220fc1df836508ae12f423683f10b16333c3bc85950c7a1b5c2a940c181b60d3413680c0864313ec1b184570a0e0c1c0568c871972333463081f708260fc43bf851b0df6325c0f4831f830220da042c35d01090c1e0518cc886071bec3ea42fb878206ca0afc66d02bd0bc6010841303a9072e19783fb03960bfa085c46302150bbe2318b6285d30c74200875285cb104c39e428d813e0a3434f4085813e0adc25f808485b7062c0468064856f027c7818085056e048216bc4fb05a30d941b0845706ce176209fc507190d030628d8c968147030405680a3027d0b3e39c8326859b079c3b1872d10ed0a4e2ce818102ce05a40488292857f206417f40a3814602a41a2826c8147028c15f42cb86d2200a163cce107f6337214cc36506c212e42498472839b0d1402240ad818202b40e64289826604dc03042878e463c42051c289050e0a6416f8289050e028c03041a780421a5a056ccaf034e02b2160c46316d106e6230888e815b06e46554067815202b415f82df050e09fc033806105820e041c4846d014602cc1a6826c857f08ec10241b9990a003c0f782bf04761c6c3ba80ad040a0a1c0338367037205b40b48caf040e1d1c0f48c5e858b18f4311415b8df6056a161cf1907d907360e68caa858313f427d83630c6e0e243ec42bf801e07bc7898f05028a052c0c582a586ce02b403340c1854a0302081c3970206019a15dc32f0f750ae61b1836108ae0e841f8875106390a9e0108369048d0a960d38cae854733941fd8cea84d713f4135429980ce0f9c03041b3870206ca14bc18102d10a561a1832483bb07740514293863e14e2142c14310e21bd20d1c4950cb1066e0d1819b00a5045655185171535030609f80c10a060454642828519ba339c6728cbf03ee09d2142ca9d09f604f20fdc69d0df608aa08acc85001e04540fd8ce118fe118c39f83ef0652211213ac00f10120da43a78275037107ee08a8c850a0607ec3a7874b0df63c841f783ed081e0c942938169040e1e3465e846318ed07ee007814b05fe07ec19483250646103c1d080ff19be1cf463e4115990a003c08a427b83ee08aa13cc5c905fd09d637d8278818332bc09f8c850182003c281827519a23354404874b1e4209ea13ec46306b109ee1f7846318f109d6281800f04ea338467588090e963c843a38c6a84eb003c65381f7046209be37b8723045709e40a141cb8e963c843a340c1990a030465540ff83ee003c1f684330eea3c4c78281450aa2052a060c00f0182044c63540c18a2e003c17984fd09f608ac0a3840d0886113c22680ff03ee08c437b87230f72) (ReplayFast.packedGroup 6 0x9e20b9c81f02e50aee02185051b560cdc75441b381d2152417984fb03660aec00783351be10aee074850503ce3abc1fd82bf0802007c0098e3317ea09d6149825283cf15240e3c2f309f60cd20d9c0431ca106be17b82be81d314240d940b9812a364203ec3c9115101de6e78095190a042407680e900ee01f412882550172071c0d786ef0dd9021e1e481c10e6a021c01d83228367079c1b4827505760cdc1bb800f03650aee13a81e706d2207c15d427583ce0da40218275066e0c4213ac1e706d2010c6bb850506fa36ec00f83fb03ee09d46c4437d808635dc007850506f9031607680c503d90e0636c80ec86fb091c3e583fb1b750dde13e873f0eb60ca43e1437186e20c020f3c50903cd0c4e27d837504dd079e18981e706ee3782189c5090625036e44380da86bb100415fc77f0e9e0afa046c2530b3a103c1d083ed0eee3cbc4b88077019202341ae43778a920bcc27d83350086377a0f3c3fb008613ec00780ff081e10541bb81e706ea0bfc19483251cd90dde0fb84fd0e461ee4137821503d216e410386070c0238b21bac1e71e460dce0a5837182220fba04ac6a1038219541e4809501150cce12c8e7686270c4c199436d95ea04f2189c54905e613ec1898335877604f41b084ed09ee12841cf431380860c462828e7285ef0064200429586ee049a0c6c41f0649049e0c7872a8237107c14a40db8b220ef409340438a12010a02bc4631e11010e06d804300ae140c6fa40db8086036c02b85031a8d036e06d804300ae140c75a40db8086015c18885070236036a021c18d00ae37cc021818d00ae37c46b985050a0e37dc6f682a986d20cda0c6c507031909261d4805b0551063602b818d1a7e092417b836906260cdc02b8d44862733f400783fb04620c4a17bc04300ae350a124c0570a0a35220c6c0570086063474c8e9b0a92104c124800b000e31445f88da90e7a1cec1d083a906ce09cc65c424980421a2479080671b5106360c6824884f3141472c424980ae010c19a811b1d59085e2098216831b008418941738a0a36ba02bc5070a12015c0b98ddc81c3142413c40578a0e015c0b98d2e80af038402b81730a0e140c76940e181c2015c0b9851b1c42143471440e18826038402b802102e606340fb82f700ce118c39e87790eea1dfc0a483a90df23c4c37d800b000e0d640f48367040e05a40b686750316141c6208ca90d3e2f820c6c50704910386021817300ae39ec2868e6080cf104c383405782e6015c1b8837300ce07dc28d81730826118c383873d0eee1de43ba877f07460e9c4b886f91e261b4c37d80e106b23c440f4836d04a209541038209031a19d40b681690a0e38820c6c1f7031a154421985b707ee19ec353437382e60bda1b8c50702e6010c730435d819e2132033c1730a0e019a1a6c34d0a1e144c776434d9c1a142c707428d8a12140c68942298a12344205ac229016909ce1468f0283a3140c6b241738a060744007817304e50d0e2828e8a85b7140c2848e0c83a305cc0e885031d0507460b9804306860b6c1fd811303a10d0e2818e7a85b7012416d84630292104c1a0c5030a0a35aa12bc5030a0a3bb20b9c50902e506ce2828de682e706cc12b836902e6003c6f18d0908c6104c38a433788c62c44190c3fb10f105ce28481b304ae0c840b983690626091c6f1432186d20b6c18982470641095e28483350086378473c82571a650cd602183328367142419a8505008635e41b48cf1004206cc6bd4335866a008467a433580860c4c6ce417382e60fec11843338a0a39f216dc02105b50c4e00784010e9e1d941b48357062621da0b9c0211a69010e0218173063d0c8628285091c2d0c7e2848de28623140c2828eba85b7141469c4043808605cc69a41a78a0a359a0a0c18f1df9010e021817300af141c73140498a0614146e24043804201240a0817306421bdc281800f00063c1434786b31d6a0ddc0c787bb093a015c393832900862fda024c141009205cc62941418a0605040078049034e07dc391821505b50506188800f004205cc28285031de60ddc0c787bb034e1a3c194832f0dee1acc0a08c0a862305cc024850518a905ce283831102e6393a188c17306210c6e1fd8d48862f0fec3a3414180ae010c0a04311809230fc2828e5907f634b4006811284630c6c18b885c82e705cc02482310622003428485071bb90c460b985090a0e37740b980490a0a0c7c188850904620ddc1fd87130826342218fc5091bcd0c4628182738a123792118c509185505ce0b9800f001601242838c4083a3140c69b4173809205cc28281a71a7208c42838d2e82e7141c28d85050a060b6c0fb81f11cce312c7458173004234e20b9c7a30dee146c20080030e9e1ac40c783770282155c43b849d00ae074435c817304e61eca16dc6f704de0514714818f18710aee2828da284630fec1184257882603fa024c5070091036e2818e9c810b03b43718722809302140248e62810b02140248e54815b081c32a40858a121414188825705b60d9c04280ad00920aec18f851b01b63752190c00f0d2d0c7e0fb800f1a6a2f9c24e874f03ce1bec13782151c4d0aee70b8c0b001e005c15d42fb863e07b215cc01d04d71a5c13742578a0a01247428de3001e07dc0af826f0a36389a021c16d011a010a124c5050a063b6a116c51b1a39))) (q (q (ReplayFast.packedGroup 6 0x20c06c8d3306d20aa402b873f03ce1f043ad8f3707e601240a980a9175106c630985d4818f02a45df403d810600f46ce83690152079c5d9403d8106036406381b106d205ec15480570e7e1f043ae875b0ec225c477c8f370e420fe41f9804902a6396410781ed04b200f20a9c2031e62054c0c585590c7614bc08c41b183620fec74084650c7a086412c8e52836339f40248e8108ca394c107851904b239fc0b1cf1d0b4a103c2808613064e16142fe40c781b2020c024828d06d205ec15480570f821d743ad876107f225c477c8f370e42185c01e87251cb100f600f820f03da07a4128825503de054c0aa816d0316058c1a985570ab2072432687d7048a1a6401e80c703610a36024817704af146473f4229954e04f2041c08304520eec2a28299064d08a602480830a8e14042d4851915ee04f2041c0d90106343c1b48cf10e7e079c1a28b988107020c6b841d983da3c74391840f0ec6213c193408381b207646f884630106015c3b08f2107e2103c1298bc483b30364024820f03b2118c04182a900ae1d8428c87211e4207b41f88259081e08a41298bcc8453150c0bb85010b4e38720ecc20f0a3238440bb8e1308ca09640f68f1d0e3e103c10582c50c4a383c33181d18b4a184c2fe40d9809203640e8829303a2076406c8049015208a40048013021d07460e881d981b201240ec80d90092095c14682939a462ae40f0428d8092020c054822884af03640248d111baa020c5e3859d068a06040b3822f8b0614d206cc0d9077604f4117859d0012298206cc0d91b820da46bd80a903ce2eda06cc0d904ae356c1b481e704df02a45d2425784ae00240548be6839b119c1ac40a9830e1b2405481cc84af007c02482cb1d5a083c28c8ee902ee3bac11dc2590ff103666888df31c16007c107836903ce2f1c2ce825307420f2420780d883b30764705422f877604f4087859d002a2982087c3bb0a8a0c8c087836080df184c0aa85d500de1742114ca6103c22f520eccb6b03c239120bdc01f0595049633f884902f604940b4815303b20ac411d805283cf002400a880283cb0f242ce41e1902205f40a9874102a1030e07680c303d9018e0be806283a32bc409e41b787920704261865480c7054c0a885f902d2059c11d81d903520ac40318196827b151409e41a7809205da077c63b01dd05ce12c8dea81df07bc2eb4049808603bc0248d3082b3118c0f240ef8092056467b8159009235140db8d470a160c6c0b9800f1152069c0ac80491a8a06dc6a3850b063605cc0078d4911520e8407741b782b201246a28173001e14146a4831b055222a40d3c3bb1a8505ce02481590a12342a0acc04919ea01240db8173034e003c0fb81d108c60fec42c835d0dee1c8c137814303d2056468d41d1809234d20d3c173036e01240d382a90519069e024822882e706dc02481d1001e069c0b98340834f01240d341d18092078205ac0eb016a07aa0dbc1d105260fec1178257057601240db800f062631740de8d1a836f13f427d81e710aa08bc02481b683cf08bc0f3804909f62af409e429383ce01241a041d183ce01240e8425789f61dfc3a783ef056e0fb20f3c50903ce08be0248d3283c314242828d14838f093c0f641bd803610020dbcaa702790406107877a81b30d5c646875d02121e6204fc20f0ff1020e004801305950126024831f0092071c72a4061813e06f406c8083033606dc030810100a5071e0f0800f045e07840e3829300920a8c00c8257058f025465742a383ee003c34b826f0a0638a212bc5031c91088e34e86fb04f5071e0f0800f045e0784111829303ee003c02484fb058e095c0e34223801e0064111801900920a8a163c26f1c4d0a8e0fb800f04d6389a149c049008639ba041c09f1e06020c1e3812084e7140c1a1425786d20b32102c36710ed078602485051d09071e65780db1cf106be1b488328093140c02440e986521cfa042c08503d902360f08300809314241be80490012003c04680e91afa229c5e440498a120234074837d009216b41fd88a9057e0e84200801f002603bc6c78275177103be23187af06410126024808d01d203bc1be81350802004c00f837706ce0dac65883c9012a30f41398bd6826b118c09a414f88c6100409ac77f0eca1d12077c37d011a0064200877f0eca03bc231874481df0df400c8401057e0fec024c0e90091028e21083c5064d023628480e9071203bc00782db0576003400780e9011a323c609850b01450236004800d001e000407484fb026a0fec046814f14ea04f2046cd7d17920424046413589f6071a077c38901d206bc0778135069a322c03ec3fb00f904d61c481af01de04d20bfc2530a0a0a4a09ac13504ae01f209ac0e919be32f428582c719c20afc0fb869d0df6050c0f4821502da081c0b48c9a81df0b5c1f984fb026a03ba06cc17f01b103be07482bb0a0a0a8a05dc0ef017506be1c48205035d0db61fd835c835f095c0d741c7838e142c1b6420587120b5c1f9838909f60e2c09ac50b027a04d4170813305ce081405d438b838e0e2212bc0e907f6095a16bc3bb05ad0e26281837d81d2010c738431383ee0c4a188c28f0c6103a628480e885f3215c17c42bb89f6036a15bc40f08ae0c941b1832906ce0be20d9c6a10792108415b417386d20dda074c0e903660da415d8173066e) (ReplayFast.packedGroup 6 0x2b5c6bc80b30342040a05cc0a302360c8c19f80b902060a2405941e787f635fc0548bba82a72ed45d78b850f8206841528092817306846b8407d8092043c0378083009214042d285a903ce006403e8c8118f6054c10d407d809214042d485a503ce007c03e80490a02169405c41e7846610040f38dca8437086c454426187921a842cf85f50b1508ce0ca84011b86079e1fd82be832b11840a2c4010289031e0638d8282f300046be80a9177105160a487650e85044600981491016103c167410f8a7a00046d0406f80de003c004810f04de3442087c14500de012408885010b4a0124041810f0012003c00681790152229c687417980922e8c5d48b9917060cdc2cf81a106ce15ca0a2c06f001e00245cb80a919e104fe12c84650326067c79981f30ef21dfc36f86fb01d607b414f821d0e6208cc14e8218822301bc29e810f8012003c00082611a2501be087806f000201246b280771ad214f44318d6703ee044412c8f110e461c6c38f8f13041605140c5813f0106356a09fc467059a188c1b3863b0aed044667e810f99ea012408785010b4a01bc08881790106048c6af873f06520d145d4801503ce000c1b3836b023e3c4c09f8c1682f3012408785010b5234f2088ccf50092043c28085a50b5201bc0888d3902470fec0ca41119a5635b41fd81f703f61dfc3a7832107de052c0888d62821f000429e8d3680df01bc69a40778b523d1a037c0770092069c087806f0a021694041812308ca05e41fd819f11521de43bf83a10df206f41e4835b18c905e60008d1501522ea400a84010d121d943ea86d90519048e68c8d631ada02a41fd8bad002a042a037c54509fe01240378861000235ac6ae80e981d20a62037c4ff000201244308d13040601ba087c1a700ee01240bc85010b4a048c06d810f18ad048e0918d0484c302a45d3412399e233ec68080a908c20fec5cb83ef002a048a0bcc04909fe21840bc40c188ca030203bc261034e00040248d251a0e348c69580a919e60aec69383fb033e22a43bc877f07421be43198d21077a01da15dc8630b4a080c79886130aba174214cc3fb108a0c82130c1a701b20a620d5c2d909da0b8413081aa853301240348039004a0784684429388c6391a146cd33155e34f4231827d04b2038e311836b01c603aa10dc46107421ed20bcc00119fd056e68d82131c59049628c8d8481ff1bec10a4001824a03fc0ad8e5501fe000409c854905e60a6419a8e5282b703fc72a812501fe0a642a28e52824b365c07fc0490106049407f815b1cf20004007817b1c4d056e07f8e7901fe0494000800f0596006416341259a6a03fe146800102b605e40928213082a0a6402c80ff0092020c10d428d824a146415d403d8032042401e86888437140474085a71cf905e60ad829901b234ca0b1c5451a65056e092800102b633d420a80ff1b45056e02482930a02169c0ad80010272152417983351b39056e1468da6824b056c14c8163024a036473f415b82c63694092c001001e012428085a90b4a05e414c821b02b6000400781251abe3bc411dc01f041e08ea10dc1790532012428085a90002003c17c83fb03ee03fc454821b0326103c7238325077a0ca46528d2b05fe0bdc3a742f982f20a6402485010b4a036473e4179809214042d28001001e0be46d1815b87f607dc07f840f064a0ca417f817902b61d3a087c01b021d0be602485010b4a16a400082f9051a0bf418983fb03ee18f41ba87b90b750c4e02485010b4a368a17ecd8b1b860fec10d42f99b960fec10d8d94824b0bcc2a480010272049216dc3fb1b21058e2a281631b4a0a6473f428d88c20a320b1c00100920aec149829905b615142a1816303ee064c74042db85260a6402483fb0a8a058e2a18d331cfa3a04107846504b2058a15dc29305760a642a28e248437000400781f701fe07ec207821a85af07bc0fd42bb8532000400785450a8602546998e81195a0ade23282590547006408483810d110a66231828c85270a4c2a28d9c85270a3423085431b4d0a361b48001001e0a0c1d083550eb61d847828f2105fa205c1f8428386460c9c194840f10b621da0a9c3fb18fd00f636680cc800300f400082f30a9204962a28334807b00f400040fd8a8e0d9206cc049010501de62d8783173500f601e8049039100f602481e102fa0b641738169044a0eec2a280fd064d0006000807701b200f4000812519e6012406c803d00020a0c1b481250552015c39f87c10eb60fcc79b81531a4d0a0e03b81251a4107660f78192824b152402482f3024a018c1b481d906d2012423182a900ae1d6c3b08f051e6e3c8417c83f30e7e054c71541c7840e071a0ecc0a903b1095620a814883b309545d841258a92012417980631c4902d62ef812480ef152402482f300c5000606c80490002342c6878cf106d20aa402b873f0f8234543ad876106520fe478286d90e420bf4006807704b200dc68c407788c602d40ec40019ae203646f08369007a015c39f87c10eba1d6c3b0832907f23cbc78286d91e420bf43838001001a103c19383a11bb6118c03b42558012201a128c5a5036100f60248157007a07261dd8545027a0c9c28082d905d6139c2798887038a109c2fa859281070eec2a2813d064e140414c84e709e60a0a01ec03d0392020c67d83690152079c5cb41c9807a)) (q (ReplayFast.packedGroup 6 0x1641068259017a179c3118093001a0cb4075810d053a1dac35a409388ca05d202bc07d1ca201f404984650202015c03e80491bbe02d46988be3001202e202bc10f001e119403e80491a6202f473a84e5044e169473885451cda015c0ac80e50ec1043e087807d0223012458e81e11bbd043e03e81231ce5040603e8093021e01f4049846500fa01247118d31017a083c73a81ed09ca16943918e710a021d8c02b8100821f01f47398e231a620fec1078f1b033d04062a28e6c81cb0fcc07240ef8b4a184c2e740ed8a323aaa072c7210c6a03940f540e981d20fcc0ac40e98c2606c42e781ef0c7607ec3ea862281cb03bc31140bd8426224a049c2591ca1021e2cf856e80fb000403e8e53161e04f2041cea707d901f604180011b2e1cfc03e834517bd020e0008d2c8063167c29a4001810e00c400085191d0d00060498031010e02f40728e870426389c0008e83001e0124041817d1cf232bc00c8109007a0f944018267081e0d9c0d68327078a054a072c0871b3d02f60728519010e378c04380bd1c4d039604380311d0d024e69a8087810e14640438093003e0394007815700620124074814f039239fa074c0311b49024e0438519010e024c0188d0302ae046c6b0846302221cfa072c0870a32021c018809301ca007c0248d8101d2020c70840e98e7e053c1a280091795039628c8d1681c710541fd82c30f59036e20a82130d1205243668721019a03943e640d9842610540e7408781da00c4000804901b2069c0438e291c5a056c20a810f00b238ac0808e2e810f003c01880e3010e084c20a8059007a036c04a8cb681b70004024809519620404659408781c6003c00080491d1a3a440808e9504b211940438e7f0a82036c1518cb4810f01240008e8d01c63a440808e95001e068407480871969069e06c80ed0126373c04980310092020c04a8de91bc2321410984150e0e0064084879a81b303646c2410f801e0fec08787ac81b303b40498d7101c6003c00080491b4636840be810101b2369c6ce8c75034300640ca417d8b3e06da0bcc5a71e9d054e0b582ed06620ad2076c09301da046e2a283bb0452225c1b0845706ce0a0a080c53f01f103b668d809319ea0254684800f01c634e43db8d3d08ca34cc62e873f028a0d140088b9c81c7003c1fd8223057d024e06c80930062095c0498101006203b428c801f01c6053c004811a81c70124054853d0b3e038c1fd87c106ce0dac2b981a1184d03b628c80a901d9024e05e8e25020202f4018800102a638a47168213082a1c1c79187790e461be40f4827d03de0dac0498c3882a700046c98d8f082a02a45d88009002606542008d950efe14fc38882db07d9046e0548bec822334a408d801500120512080c031017a04046b085191a41040605e803102021cfc01880bd0222046c28c83451735046e1a28baa8223118c05e80090207051400a8d1a8203340c28c8cf281db0004607807d1b8d03a66d28bed00fb002403e40e3977a372400480130e4a06546e640c788e2009205ec031009220f2037c01f0201018629e8260807720440be857d01b900c60248083006201bc024803b00c200340078009017a01dc0638de30206389c10781ed0e461d8c73c8e89188e119c0d08093054a0d62063cde3016a2f9a061c10901d902f60308009001e00c40008e1501523022030c03b0062012405e807700c2040c037809f1c4d018602480bd00ee00ec0188103006200ec05e80c7009201dc6f18e7916563a240308697050e038a030c04900ee3a242338b2900de00640748caf00c2311c1b582cd06b21c8c3b086d90185038e23380010d2e1a3c40187d30dbe038a063c04900ee01bc0638e270206027a063c04900ee01bc05a80e9018e040e12c8e8881d3004c5f340c78d2e1c8c0f581ef012639e4623836b100502f6018806580023a0a01dcd9f00630124041803b018e019402485010b5201bc034811b01d20034007810307f600c47408de102223112018c0390e7e0cdc05e836704b205cc0188c4e8207012428085a5114e39f2074c0e9009214042d28e7d009214042d2873f029e0ca400f801902a6040c1b58b33196638ac0308c4a82a714042d28de7016a38aa08dc0490a0216942d4811b00122fac5f2803917de096405e411b809214042d2811b01d30fec45482bf05ee03a41e48cac823739f403e8bea8223076404940bd87f6118c1908f33140a1dfc05586fb113a02f40f6410f8df60afa032c10f00ca0034024850100de020c2d285a900023a2c73d8e8f18920fec231825903663ccc0848cb080cb012428085a90b4a043c011806f000201240418e8b1d1e048c00080651cf5043e02485010b4a16a403780010106043c0048be8821f00040878c0d1822301c1fd821a821f000403e810f1ddd031e063853d0012003c088800101523792088c00117d1031e2a2803b034e14f4063409f803e027a087c25908ca02e2081c86504f9031e03780c7000239ea063c00108c6051423181350dca1bec06180c584b23a3a032c00100ca2fa205cc01310161a240a486df0e42031203ec463022101960008049029e007c6f280b51c5100ee03e8009001e0034024810f0106012428085a502f2079c0a980b9018d00c60d0803100760192063c0a9183102e6051811b02f2012428085a9018e02e41d083b70d06) (ReplayFast.packedGroup 6 0x36820e7c0430a0106ae2d4854307f9066e1ee834706150666260830b07ba009207dc50706160e3c07d41979c3214646ea41938752132a0b2c58904c500960128192827b00940ef4137804a0762087c025021d04ae012812a8267009409e4131804a066a08bc025032d0456012819881ef009407b40f5804a03d2079c02501e500ae012802a81f7009412f40db804a03ea063c025022d02ce01280b280a70094029408d87f6023205fc51b1bbd013e055826c809b073c28480710ace14d201fc511044d00960d580bf110a031c0b280bf022a009428b8aad003200fc5b080db168500965568115021208140998137018e0e6c0d584f309ce02fc215803f02622d9c546802503ea00f43fe804f011e01344be8a6b1286079c2ef81f2822b06ac05f811483c30ea41ab40bf85c20b640f081ab040a1e4c05f81fa84370e142a0856e8357081428381aa80971e1c066403f807e04dc09982050736031a01fc205007e012c00580050436295a025c03f040a29d4003821b14a500fe540803f040a141c0d5800514c2297c55684f309ce0b9c16c8225084e29ac20a8213026e04cc47d804b1001039e40a80c8804b2ab400c86890db204240738025045108c623382a284530064084883084470e845b1407980f21a3a10ec00b1df907ce0f98b08806b21f401a421b869610720e5c005039508661c283d6842f001c0b78f00841b3c4400387e6835706ac42180c6840b2ca401b8b1683f70cec31541ab89ce06aa0fac41308322dd20f9c20f169907a62848176818f139c17084ed05b2097406341e785c20bac2f14101802a0402012c457049e00920f0c25d0049077e20284090165076628486c903be05520ebc4510fa104162848104839f14540a841cb80361a5a0e4c51b163506de11f84490f3d06d60da8e4d1b1a119c72241b5836a11942308d8a836b0a4c6ca41b3882a06c678680cc834f140c2cf85730ade0a3c24d865c8343141c0bb419f88c21882031c3fb00c5064e186830b088618ba03cc76700f105f61e182d081df1414077406d8a0601b206fc54101bd05c60f7806e82c70ca4102415b868a14da0acc3a905c9054e1d0854506bd04fe28b8bda8247145c6eb410f8a120782086c54704b5040677f875481d316a47a740e38efe1d3c1b840c1830e1b2205ec3030c4501f628b8e7e8077146c6e740378076150c01b405786ca18b42c5403780ae145c01b803b00923d6c69d4063801e217202bc07d1a6200de03e8057006e03a46d5403780c6003c02b8049006e038c060406380c602f402b80e981c60432031c0bd0a36145c0718057007601240318d930f6e03a46e440bd80fa015c6d5803780fa015c0718037017a35da01bc03b009200da071c04902ee00ea05ec07d00ae36f402480bc806f00dc02b807d1b7a038c6dd40578076150c080810f0a2e048c1fd803b00923d6c02b883d04b63872091c10f07f6040401d804902463d6c12d85171d79048e024803b1eb604040078123021e0fec12d8e908247008406d411b8a2e37e2087c101009200ec02b8f5b021e012441e81118a2e37a202bc10100ae145c28d8e2c821f003c0898101820201f47284101821e01f408081111c45043e024803b00fa015c01b810f01c639ca087c07d1ce9040601d807d009214647ad8e74817314647704057807601247ad403b80ae00ec6d34057807601f46cd8057001e00ec6b88049017103962de857081732b2c28d81e11b0902d673885411cd9018e6c9883d1b01015e01d8cf50076365c05c803b01d600ec05c8413016a13fc02482f30a36361429e85451b423674031846106d235c402b83f1042e0fcc6d1877f05ae06c205ac03b19ea043c08080b90076012405a80c18a36039441e8d70816b02e40878101007601246b883050182368c05a8d84821f00ec6cb410d8a2e36c2080c03b19ea02e401d80eb017200ec02485010b4a03046c280e91b4502d605a81cb14b60782075c5171b4903a618b82230efd039628b8d928183146c05c40bd8a3220f46c440b980fa00ec6cd40578b92202201dc0570076012405c800f001237ac5f780b5018102e605c84ff0076015c02480bd1d02218474782a71a7902f62a280b9807634f401d804901ca02e400780091bd602d45f740b980ae0084209803b017a039401d80571cba2cf402481e11bd602e474982270a2e3a5205cc3fb044602e2072c03b00ae030628d8e2e817b075474040b98e9e1dfc1b94057807601f473b403b80ae02e401d8049161e07846ed4057801e00ec02b8093812634b205cc03b00ae025e28d8e1e80b71514113403b80b602e407480e500ae012428b8d091a7600ec113405b817203940ab805700b6003404b83fb0a2e04fa04bc0b91a71016e05c80e901ca055c12c805708ca03ac1fd80c1033e064c11883150eee1dd43bf81f303ea01642f38f05017a016c04b40eb81d6015a05cc0b900ad03a602b80e50202048c00780eb021a119412c85171a7616940248227001e03a40b1410d80ae003c09180eb0202145c69d84e51a6d0406232800f02e903ae0498d38812f0a8412c8465043219e428b82ff06020874118832f0656122c398872f0aea1b9c08583790e1e115437787e9012e0dec0b881b50d6a15442a584d303ae1a92072c0570172146c68d40bd801a100205cc46508260fc43bc820b0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0xd142ce8505045d03be0c0815a818b145c6cd401f803e361204bc015042d007e28d801f1b350236407829303a5007e092801f1b3e36740d085070532369a030c305029a102c04b812d01dd007e6cc8d9f01fe04946b88d9d02e2007c14e800f03f211840b0808d0189007e00f817b08c2146c6d5827d1b7607dc1fd8f24803f003c0fc822100c2368c1fd8683023a0e843bf859d003e10020fcc00f1b66372c0fb806f1a0905c66b884e51b3a369c00780c503f20fcc0658d9702e233d2062c0c51b5a027c67f408d86d202320bdc51b1b7d03fe6cc8d9f1ae2049407480ff1b3905860078dc502f6340207fc7b71b42365c6d1836907f6052c67a80ff0e9d05760ae816105090a9e286886082c705b40c580838062058c0414125824a3692121c2ed04860342152c515022a16cc7ab42778a7a09da151c2031e62102c1e740dd8b3e03720ebc03103ae01b2150c67105d90a7e1f980ca853b146c6cd4243898e090a062ce57018a3682032c03700c90a66230833b061607ec149c36707e60d643e7811c851f1e4c3ce840f0742132a0eec54506be02061da808081af18ec2b7405f8a1a15040ee80d700be15ca145c3df018d017e147805e80e701cc32f828b1ead09f672883331b3506de21081b682530e0c0944101800e0402128c00f00122e62121c5f7056906a60a885f9035108fe28c8eb683bf39ac6148d9883530ab40ef81a884730cec3994225860607b20a3c147089602ca10fc263055906660cc82f504790286121822480bb017405040838a7a140c1714081877e02ca00fc083003e0202041c08318b600545c5408380360064041418d8672063210ec21d1d72119c756421d88c611947594213882a1c1a0c7c01104d5020e0088b9a810300640098b8e8093141c0248083010234ba0b4c109036505960038b9e8107012472740818092020c2848081040e083c6e8816b008637ec0b48527064613f410981651c05020e040820f040e012404182971c41053e0c7821c8107020410782070a0a012473380491c4207dc024816902da020c0a1800717c1020e02486f70e6e2f82040c0491cc6087c0248083029e366428280490102103c0248e670f1a1c8c791870702663982040c0810649053e02480431cbd020e10f85050092010c0098007029e020c762414f843e001c00985050472053c0038049010636e211cc5050026012411c81f702663b3211cc0070ef5087e28480491bb9086e1b382c082430acc09041eb983a30fc12c8c4e834f14f40d340878a06021a0cdc507033503de10180f683bb143410d40cb8a0a094202bc54500ad025e30985a50a0a173c145825080eb14042de856e80531dfc00b8029080100b60e0808a805300a404b802d0052087c00284130086145c28d80cb04b201d40ee8c9480eb0cb4083807501160e841e184cb1c4901d601b81c300ea032e71781771c5901d63bf86fb04b207ac61c8e2103de3d5c38b8185022d00b60148007007500a6087821f0eee001c7978017005a06b40e08c85021200a403a402d8826001c4b88efb002e05ac10380cb019a00b40838109063a0e840458c84843f001c10f810f1ae1087e28d8d8484330dbc2308f0e83cf146c28c8e7483930f842c941b7883e02ca013c239004d034e0f380d31c82104c72540d3882a106471f40c181823272015c2ab0055030601b8c96804f009c22084d901a5011e1a5880f0182061c023419988021d4c3b2827d0479037e1c2850d0dba086205bc50d070a11ec06f80b6804b009419240b7861e0c2c1ef813c808f02dc023404d830e0d2c026416f87720ecc09e825f01eb03d41874167895e19dc157412f87a6121411f412d893e156c32f412986fe02ca08fc3b30f41039e1b4886506b1020619d834517c101fe283819880f72c9c03d8b1b15560a4c0968aab010204a403d8b1b004203244b88777006e2c5403f8af90a2e1d1c59b83f30a0e013c10f817714b20d9c59d80050f7e29fc1c38b22810707dc3bd408180f62c6c2098aaa80ff072403dc037162a0cec5558037162a04b409781290532296400980e7064a0c8c20783a10192020c36586c7085e1d9c08f8ae3000e00cc0b6816902ce06dc0d6807f00f61fc40408a9281cf2be4555829914b2004c01b8b15025a04bc094829d085e2b8c003816f00661abc36680e6853b0a6452c8aab102a020a0f1c3c503c5020e1f98013025a04a40414299806e09bc58a40838106032203fc3e300fd0a4e09681290042104c1f2897101910a3610080528513060c0a842878a2e3a1a141ce711cda39bc6cd8e730552397a13fc4ef0ed906ce10981b284fb0c741f4835a804b1304012426f8a0e092e129880f0496167422184990982066c059419191ea2204220848f032109b628d8e7084cf0e1c417404f8696013c407426385a60b7c0e241998f261e7419d819883bb0424209865280ff01fc0ee418983b6062416a81c484c31c5c02280b7085d097e185830d07ba04f207cc54701f1097670381f71dc5095e33685430b19093e2b7889b0ae5083612c820c810f14f432b8086847f10dc17a82c884670d2431542299bbe39c40c78c42844b09fc1558052840b167c21e41f588f6143406b80db043103ce2a2838701e500c6281803083e709645f741e79a3e34a42088d2283c70edc05941df83c6163a0eccc1d031e) (ReplayFast.packedGroup 6 0xdc7278e6b003e34bc20980ad00b100860458655040e00847368e511cee11846cd8333010a07b40838723005a1d8c38440218242022c024801f0042394c0278bdf000e005c0854021803e195410380490042119402c8259082607b439187631e460fbc1f9830f06ce073469940218caa081c0e08e8108c634f420982f100423c740058007020e07cc14881ea8027012400380128243377c04581af003d022e0e086550786151404582810241079628b8e68837f012c6f941b18a2e3ada0d7cdeb1bb6195410381bf1a11065e28b8ee882ff145c77a410d8a1a093a010c021082606c2077c50f022a15ca009c013021502460778253021a024414b4079802201e2096ce131c361c3461b40ff9bba00dc6f140c384b2030a03cc00500f1030628880c0819b102c15e40c188163ca2054c4010efe1d9419d87930f3a103c1d083ed06ae0fcc1b3830880cb0194096409f88c204b204bc1251d09012e03f809680330064054801e803309bc025803700323982025c26f00323ab476580ff1c8a012c0548e0a8097003c0318eeb0476356a00cc26f0031003600686848033079405480190096027c10e80ff114e37cc71a8cbf001e030204fc04b003203fc4538de31d12096400780cd193a027c63340cd88ce003c1188d230183006c066404b803203fc4538ed919923a6c71b8d51007b083c1084019914e065c2d482530b3a3d3c20783a101fe05fc01e8df3191a38546888dd506d2042400c820f00960d5a01ec17f007a003c7248d23035e03020cbc8a7045e03fc0cb422f807a03fc713417f9c6e018c6ff40ef82fe03ba111c24f0b2e15c210bc00f1cc105960b28756842b2f840038ddc84230424042c25908ce02120ffc1ff0d91076e146815482f70e8431940758a1601d202fc38500bd058e0bd8d7a80e7127c03940a183b60282031c13900c503a612c870b0c65031674281791d050196231801e80c7146c062801f018a08bc108806500c603a403f8e6e81d3018c05cce6f012f0004731406380c6025c00381f902c5025e02480970215018e01b804900c6001c0bb85191d8e229c10a40658a3602e4032807f1d49019605c8e9b01723a9407480648173146c10b807f0a3202e210bc2170422031400f80371d2e04d411a8007114e2fc210bc21700fe350210bc0371a7d084602480c5042214640bb8ee88423012406280370a3208440bb8ece842301fc28d8049042d058e03f85070a32088a06bc4010e9e3bf40b18f00812f00540fc821117c5018e2a187b700c6397c73381e5012d018e23180d70d420794399840f06520754031823881af39cc14181f707f61adc281859f1e720d9c06b4239802a2faa117c0c5007a007a111c1771809085e0bb8ee0842b05dc60041698a3639420a2c5430b5219b4188823881d303a411f40b9809205dc755403d8a36031405c822f007a08540038169000e051210ac22f042a0054200821700fe04d466442178092334c0858cc6842b08bc0a2816980fe085c664414599a62e540fc8cc6819b088c2ce403d818a02e4117804900360334003814500fe05a428c803d064e0e8410a81771dad085600d82ee82d3012474d846302ee3a7c12a8d3e828b006c003822f0092397c0858e6e819b006c06280b9045e051403f824702d22ffc69782530212083c20780cd0f6e25c476a871d042905a603f801b0092118c4538177173e05a4600424797e2229c74d4145848e092412b8c030a86051212bc01b0092118c0fc8177180a05a45d042498036012476084631a9a05dc08481b31d8d091e5f98e9703f23a9201ec01b081e00f40ea8d50845f00dc0248e6f0002019403b823e8173091c024822f00fe02e2117c04902ee08ba123c0371dbe000475641c98a8619b40e48256828b141c1378f5b028907e60e981f9101d08e633685a90a8606ac31884950cc108be28c8ece8453145c758421b88c6092210bc8a71725025e0fb809717c1042e08583f3061e0d9c123421186761cfa0fcc3f3043502e60bb80b8807b083c01e41bd8266063e28d8e6e831b151c06d417b806e3432012c0490049031628d80c502f505f66158005178505ee0998dde82e3145c74f415b87e6203a062c51b018903b628c8e68818b04cc06280070016003c0768c4302b6099c5fd415b873a397a076c0c5001e056c2a380ec82b703140058c42829707dc04b4101806e397a062c0c50a8e096c0a58e730a8e04040ad81711cbe07dc1ce809717c505c61338e9682b7151c0ad8101806e03b672f80db870e21a41b1850701b60c2a062c0c50092210a062c54704b6052c062822901da39cc0ad810102e21ca4108820f1ab105c674b8bf3105e08dc407837f08da04f20adc3fb02f903b62a3825b1ce6394465581f700363bf2062cf4f018a167c1e18056818b151c12d814b02e20d9c1c28e5f01da39cc1fd815b018905c62cf8503049e0cc20adc6fb037a099466c414b826639ba0a2c5191dc903163a7814a814716a4732401f9b3a05c46b880c502b6007c67a8da70146366c6cb8d9f082621440c9877f18ea1bec32a82070f1a01846d140a39b4e06346cf8461014608e43f280b318ea00640a2800b000e30745d98393027a0cf20b8c15b034203166d280c500fe056e0ad8d9882c311845b1415b806e367a096c011028904960fb8007031d03fe0c0844504ea)) (q (ReplayFast.packedGroup 6 0x167c018806d01060ac419482410f7604c40324007800e005c01a80030012016c00e815f08021bdc391874f04f600dc03a8181052e1114018806d0106090415883290262003462340759dce065c0c080dc80b7057c37b872304f6016c0ef82fa80b71524139817902ee0242025c3a90e19005e00b80350087395401b8e4e802f002401a8007002e39e400e84010eca078473183691d05005e00e815f08021d9400b823d07e6010c1d4819903c1010e37b8723045607bc13d85171cfa032c73f4017803a057c39186f704f639841d48b6308c2399c00b8e6a800f010c2a2800902be145c37b872304f6001c74240438012151401a815f0dee1c8c13d8517006e399c1828e68806b013c001402f870a0af41f980f4804b0e540d382bc80430d2412f40178b4e007434786f90d2e1c8c20083a90a2e2d8c1ab8457033207f4734866d0356184c0e385fe800f0c1474340038006005c0038bde802f000c6cb8003194e000c00b80091caa086c72940178012000c00b85ad0a2e151472d8279044d005e0018bdf0012005c727801d1cb20cbc72a878910e5005e0018e550012145c72d850702ee024c72e40038006001c01080171721008600180071765005e0018009002e001c5f28be702b22e7200bc0070016003c10a8b87002e03045f5401783ea2fa40c681f317de18f403a846517cd000e0018c75000600240108b91002e1a247908caf195a019c62e40218042000c00480250a2e13ec1828cb4804b145c02d8cb4804300240018caf172232cc01080371951008600b8021041a32da010c1f7002e151c0108cb1029e036c60a40218a1a145c03b8cb4800700940048003003a007c2008765005e010c01080348087007c01785ad003a10043a7803504362f9c19782dd018900d601b8e78805f00742008765006a010c010c021005d010e73c8e81056e34ca01ac01d08021d9401a83a903fa09a4731403583fa3982012c0090006009400f402f84363a22012c15f0e461bdc13d8e7d04363a12001c0251b3e002400180251b322ecc67a832f003a104c183817505d20d9c22b8152804b00240018025005e398c2a2830706ce007404b86890db20d8c02187b71a6a115c11380c302fd00be01782b903de00dc697851702260a7c734402f824a00dc733402597ce000c01b8be080070024001802f004a102c2888f29061e0d9c1c281d90e563072017c02f08161444794830f06ce0e1428885170a8a089c7468127189900be04b82b903ee151428b8e9101463a4c15b8d38804b04946d14003803a00942a2868900061c84789827b177614441138517177900960178be70b5a0074179826b03e22e7400e86890d9a04240128174805f007413581f717d50096089841308b200bc0644021875218ca008c24302d500260088ddf001200446ed4009815a0044099801f00fe37840108bc300123772010c04b026a32143c18bc28023027c728809f1956027c7378011013e00d2008c09f1cde009404f80211cda00440038be280232f8c00884010efe0474230876506b212140a4843116c60eac1d287810fa601ec58f869b048a25d404a84850f021c8c37b8125045604bc20180e704990256230819f0c460a6c2f281668043027c0108095010f151406d4075817a3c4202ac0eb1dc50086010809f1cde00d602781008043027c6218021013e39ba010c09f00420d445f180110802015472f8295016a39c40928e7301ae07bc03a803501c501d62cf816d027601b4395836700e9015628381251ce6151402a83850b3e021c086858d00ea14c4068834905150156738812706ce053201ac3f30022000c35883e50d5a023c01a803305ea033c05d8054804b027c0128e76813f03e465380f9020e04cc00c8bdf1ca63954003809e820f03e40128e5c81f3009407c81330002012c65b8ca9051e32b207cc0010266006403f802500fa2f840038e6b013e398201ac011006903d61f7840908ae0772048c18103ae0a5a01ac08f006900960128e51004a01fc6ed8e4f194e003c0998e5300322f7c008809102f20b2c72b409180322f7c0088ddb1c9e003c72a836d1cb101961b3824e804b01946ef80ff0092092c01281bf190a2f0c6f080111ae234242318109036605dc6f4406580ca024404ace5f006e39ba048ccab0f6e02547394065800201fc7318ca901220064730821500ca2f82048c001009203e4733812501222f82012c0490a8e047c09583b9004a051c07a40eb806e3b12066ccd3006e331a04ac04f012902b60998018812b04945f14013812a004a03ec04b1d35008600580071711004e0108049002601f47528177036101f600980210caa1cd43db820702da01f4703825d050a003c0038ec1009e300a03ec049004205dc1438013804200dc0e0808b00fa02b46f78e971d4636ac6a08013088a2fca056c04902ee00dc08d80cd01d605c428b80ad0026352a075c04902ee022c11440cd8116007a03ec049004205dc3db8655040e022c03e8ddf1cda39cc73a8d9b0f1a1c8c6988f23042501f6010808b038201240bb811101d601f40248177088a145c5f68007002e075418c82ee805b003c0038bfc8043008472a80210116007c32a82071d1239e412c802d03d902161ca80cc805b021439181070ec605ec0164021812a0082085c20b058902b60278bf88043022c01b80211cbe) (ReplayFast.packedGroup 6 0x77a007c043001e01fc0b4400f805a387a001c02d1c4e00140074001806634b401a80030076004c6a780011aa9004e01d80350006005401c8d4d00fa0064009846300be040c5cf4039807600e200ac03b1a5a00540008cf8802b00d40b1803b000635346db80190026017c5cf8d1b002a018c0ca8d528077004c01a822d0026146c01b8d22806b00140168d1a8067002401d40038066000c01a803b821e346a01ac0131a0d000e01981390006346a019c005006600d401cc0371a8a00046ab4035806604cc6a640338a3600cc0168d22806700dc016822c806300ec5e7402d821e004a015c005016e3892013c1771c81000e0458002804b11b41df80fc80430014016401d801237ec0318ec8803700dc71040118a32146c7634009802206f40044011801200dc099851b000a397a004c0050012003e72a851b0171002601b800f001200147318e6b08c2146c72f8011000a393c00486a11a5e077c207888c8023001465480051c9e00247358d2f007a3662007c0051cc10026004851903d2396a004c009000200140f480ec801300240f388210306080c2d3804b0196184c203809b0cda17fc07b842501e100260258509000a150c004801d001e20bc1e182370a0211ac31680570b26168c2d081c3073e014c08b876e801f001428d8009003a0a0a004c5090012210c0f34009809614240028157001e002400880a704fe05dc00d400f801e079a00dc61500da105c0c383df069d0046284811505120712007c5430a1219b400d800f002207242c983cd09823c7c04e401d8096142400e866f022a05440aa8183051900262cf854305da0024068866f079a0f74077401d800e0bb200dc66d0b52150c416814502a90046025850905560164050802b02a1001e0258509038606ec08a81da800b001400880630a0e01fc0bb8006802301fc0f386db0009003e169820100b1002606884c705d90016004800f00fe0012007c00f081601840fd81e6801f00240ab800f00620044110801b0b560f2c33882048037003c01880110a1a14f4110859f0036102c042880f003a131c176826300b601b42de81a50ae100762cf853d014e0344028805b0039006e2cf82210a7a143401285ab0542098c0d282228013006c09c80090041006e03f826d0036009c03f851b03ce3944030804f1ce6310c0fb800b02ba0502013c07f0036009c1a5880f01aa0fcc28d8e711cee39bc7368e511ce607dc0dc402780fe006c28d81e717c63944030814b1ce5001628d8004801f0e341a383d6800b003c026804b004e09dc73b8c431cde39b45f18005002a05841d0853d0b3e029c152400f801e009e06a88210a5e0a8a010c07f04d9005e018850d01a20bb41e5819b0042031a004c009003615240398033006a1524039807f0a36009c739803f0a92011c03f80730a2a18f4698820f046e099c2a2882f0786068c0d4837f002e060c05284bf011200e413e809913cd011e03f8e50806b152403980330a2a146428d8047006a32aa023c07f19b100fe0c3834b04c100ce03f818f00fe009c28d8e731ca239b4698863d08c2083c13e82250c45009e03f8064800f055c28c80071c11006e03f80be8013002403f81e6801301ac004854900e600fc02e807f02d2176c03580470a2a006c2a481570a3639b47398be301e6151431e806918861e8c3dc8005011e0f9435680270316087c395855506ce1654038830f0b1e16341a484090515009e0aa815103de05b403785b7004e00ca034cbe30396310a02ec03f00d6006c28d807f1cde146c2308351008e152403985151ce62f8c31e805d188601d40ce806880eb0554100806980d209f401c865b142101760028218807f00fc02e80658a3639da02ec515006a3a0201fc01b0a3600fc73b404783a6041402e8046807f3a2428a81fb080a1024054833b007e078c002875f00ca313a039c40b01aa20840a682030a5e01cc08c403583f6102408f816f0069019621080fa80bf09440b2405b8006062202cc04b026d013e1338086809706140ff40138026000a01fce7704962fba004c0091bc500c62868030801300246ef807f006e377201dc461011900d60db875e80630e44204830e803b0394036401786fe0e0c008c13d046602ca007c59f00bd0026001803a800f146c09140038006376c0018c850006378c01b80031bba013c0018de30006001c0048011001e3422008c0031bc1001e0438006801f056400f4007800605f40018007001e005c5e38c3100120ea400e80030d1e01e437c81ad0096385400882a6802f00241d4801d0006005c0b08c37179a01e415381ad0021005e34786f906a20584096400f8012001c0018517003a1a3c37c82f3185637a402580e102ed001e00180071bc2000c6f180090006057c00e86891e42003c3e985451bd6145c6f28de9007e379c00b8d70805f0efc094401782e6119416240078012000c003400f81be00ba003c517034237a2001c003000e00d40078ca88007001c0078003006a393a006c41310dd000e0048007000600d410b800f1cc6003c00f81591a5d000e00380030012003401a800f002e0a5c1038e631a5e104c02c8d98802f003c735400d8012151c00685a9039d0036003800f001200d40f24007800e32bc01b8007006a32a2003c003000e005c004801d006a393c200874f0a7a060414b84450a06))) (q (q (ReplayFast.packedGroup 4 0x3c00180010092374c0098e2b03ee036401340138f6e001a006c03f0011001e004807f000a00b400a8013000e374c01f8bd2800f000400184130026006c00a8009000a00b400c8193192a00745e0800d000e005a00ec015001200140168003007e07e46b74019805a001400a80090056003401f8dce801b004c0168005003238ac00d800f000600045d88bd7001a0964232810b0ef1004e00d80030002004c014801c80370004001802d001201fc0028e43082600546ec8049007e2f74014874707e20fcc22b801b03690056002802d1c5e0004001801308260024002802d001e005400c8e2b1c52007431e80290866056c5e7401d8002000c2098009000a00b4024874710a20fc41f98e2508ae006e1878233005e225a00cc01300120014016851700c238b200ac0010006004c2098009000a00b405b8e2510a200a40184013801201fc0028011805a388a004c005000600b400d4005802a00140048003006e004c37d8011003235d409981351bf90046002851b00261c7c1058f230dc6003c000820f000600dc00e80111b6a096443784650186189420780cd0cc6074402a82c51d8608141d083c301d23afa00cc13300c60024001800f006e000400c801f026a008411d8ed0802b001439180138006003c000820f03da002401b80ff00c6) (ReplayFast.packedGroup 2 0x203c20281d309320d2c055804107ce02cc0068007000a00b40018d6f004a07e4712400b80120d2c40780ab008a05b405780b10006000400783f300261d1c3bf86fb0eea1b4c78984130046001c03f80491e221e340fb8433041216e40a18271001606440bb842880270034004880f07e6001c03f8005005a)) (q (ReplayFast.packedGroup 1 0x1fc016800101a6001c024800b00521d1c1f883f308ae0c3c11985171b26019c7128383010203f2005c005005a04fc00387b7005a0014715800b0012) (ReplayFast.packedGroup 0 0x49000e05dc002800900fe004400180050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27517 : (runProg 6 (evenMask 217) (s27517,get4 s27517 0) p27517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h73 h74 h85 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s27517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u74 Z1350 74),Z5723,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2161 u10 10),Z6846,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3049 u115 115),Z7526,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z346,Z4985,Z346,Z346⟩,⟨(R u96 Z1547 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z7081 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7666 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z714 74),Z5138,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6412,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7304 u75 75) u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3510⟩,⟨⟨(R u116 Z1025 116),Z5284,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1954,Z6688,Z1954,Z1954⟩,⟨(R u119 Z2822 119),(R Z7409 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4922,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5812,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2232,(R Z6936 u77 77),Z2232,Z2232⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7568 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z403,Z5014,Z403,Z403⟩,⟨(R u32 Z1579 32),Z6158,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z7104,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R Z7696 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5183,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6460 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 Z2667 116),(R Z7324 u75 75),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3559⟩,⟨⟨Z1140,Z5353,Z1140,Z1140⟩,⟨Z1977,(R Z6770 u75 75),Z1977,Z1977⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4938,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),Z5870,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,Z7603,Z3166,Z3166⟩⟩,⟨⟨Z522,Z5053,Z522,Z522⟩,⟨(R u32 Z1628 32),(R Z6284 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),(R Z7123 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,(R Z7734 u105 105),Z3395,Z3395⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5212,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u116 Z1852 116),(R Z6496 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2713 113),(R (R Z7344 u75 75) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩,⟨⟨(R u119 Z1193 119),Z5414,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6793,Z2018,Z2018⟩,⟨Z2979,(R (R Z7461 u77 77) u105 105),Z2979,Z2979⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4960,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6002 u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2312,(R Z7058 u75 75),Z2312,Z2312⟩,⟨Z3210,(R (R Z7644 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z622,Z5074,Z622,Z622⟩,⟨(R u96 Z1650 96),Z6352,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z7149,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,Z7774,Z3446,Z3446⟩⟩,⟨⟨(R u51 Z956 51),Z5260,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6574 u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2771,(R Z7375 u75 75),Z2771,Z2771⟩,Z3666⟩,⟨⟨(R u96 Z1241 96),Z5645,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R (R Z7504 u21 21) u85 85),Z3006,Z3006⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4900,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1363,Z5741,Z1363,Z1363⟩,⟨(R u74 Z2180 74),(R Z6864 u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3055,Z7537,Z3055,Z3055⟩⟩,⟨⟨(R Z351 u67 67),Z4994,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1557 96),Z6090,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z7086,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3318,Z3318⟩⟩,⟨⟨Z735,Z5142,Z735,Z735⟩,⟨(R (R Z1760 u66 66) u97 97),Z6442,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3527⟩,⟨⟨Z1036,Z5303,Z1036,Z1036⟩,⟨Z1959,Z6722,Z1959,Z1959⟩,⟨(R u119 Z2833 119),(R Z7414 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3719⟩⟩,⟨⟨⟨Z153,Z4926,Z153,Z153⟩,⟨(R u32 Z1414 32),Z5816,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6946,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3133,(R (R Z7573 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5020,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1599 96),(R Z6240 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R Z7702 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5189,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,(R (R (R Z6466 u21 21) u85 85) u105 105),Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R Z7330 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3566⟩,⟨⟨(R Z1145 u85 85),Z5360,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1990,(R Z6776 u75 75),Z1990,Z1990⟩,⟨(R u113 Z2930 113),(R (R Z7434 u77 77) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3827⟩⟩,⟨⟨⟨Z247,Z4942,Z247,Z247⟩,⟨(R u96 Z1456 96),Z5883,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R (R Z6977 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,(R Z7613 u105 105),Z3179,Z3179⟩⟩,⟨⟨(R Z534 u9 9),Z5060,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1635 32),(R Z6296 u77 77),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2436 112),(R Z7130 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z7740,Z3424,Z3424⟩⟩,⟨⟨Z922,Z5225,Z922,Z922⟩,⟨(R u116 Z1858 116),(R (R Z6508 u89 89) u105 105),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2734,(R (R Z7350 u75 75) u89 89),Z2734,Z2734⟩,Z3635⟩,⟨⟨(R u32 Z1210 32),Z5480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2022 119),Z6801,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2989,(R Z7486 u77 77),Z2989,Z2989⟩,Z3864⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4969,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1519,Z6020,Z1519,Z1519⟩,⟨Z2319,(R Z7063 u75 75),Z2319,Z2319⟩,⟨(R Z3235 u55 55),(R (R Z7650 u21 21) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5091,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),(R Z6360 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R Z7156 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,(R Z7801 u105 105),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5264,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1930,Z6596,Z1930,Z1930⟩,⟨Z2777,(R (R Z7382 u75 75) u105 105),Z2777,Z2777⟩,Z3672⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R (R Z6824 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3026,(R (R Z7510 u21 21) u85 85),Z3026,Z3026⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4907,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,Z5745,Z1375,Z1375⟩,⟨Z2203,Z6877,Z2203,Z2203⟩,⟨(R Z3078 u52 52),Z7544,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z359,Z4999,Z359,Z359⟩,⟨(R u96 Z1561 96),Z6118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z7092,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R (R Z7685 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z739,Z5146,Z739,Z739⟩,⟨Z1765,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7313 u75 75) u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3533⟩,⟨⟨(R Z1116 u21 21),Z5309,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1967,(R (R Z6736 u21 21) u85 85),Z1967,Z1967⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7420 u77 77),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3758⟩⟩,⟨⟨⟨Z159,Z4930,Z159,Z159⟩,⟨(R u32 Z1425 32),Z5855,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),(R Z6952 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,(R Z7578 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5031,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,(R Z7710 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5196,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u52 52),(R (R Z6476 u21 21) u85 85),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3578⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5368,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2002 u55 55),(R Z6780 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2959,(R (R Z7442 u77 77) u89 89),Z2959,Z2959⟩,Z3831⟩⟩,⟨⟨⟨Z263,Z4946,Z263,Z263⟩,⟨Z1472,Z5951,Z1472,Z1472⟩,⟨(R u112 Z2285 112),(R Z6982 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R Z586 u10 10),Z5065,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6310 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z7137,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,Z7747,Z3433,Z3433⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5240,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1871,Z6536,Z1871,Z1871⟩,⟨Z2754,(R (R Z7355 u75 75) u105 105),Z2754,Z2754⟩,Z3644⟩,⟨⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6808,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2994,Z7491,Z2994,Z2994⟩,Z3870⟩⟩,⟨⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R u32 Z1523 32),(R Z6043 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7068 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R u119 Z3254 119),(R (R Z7655 u21 21) u85 85),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z679,Z5104,Z679,Z679⟩,⟨(R u96 Z1658 96),(R Z6374 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R (R Z7293 u75 75) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,Z7816,Z3465,Z3465⟩⟩,⟨⟨(R Z1013 u52 52),Z5268,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1936,(R Z6636 u105 105),Z1936,Z1936⟩,⟨Z2782,(R (R (R Z7399 u21 21) u77 77) u85 85),Z2782,Z2782⟩,Z3684⟩,⟨⟨Z1309,Z5697,Z1309,Z1309⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6829 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z7514 u89 89),Z3032,Z3032⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4915,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1380,Z5785,Z1380,Z1380⟩,⟨Z2209,(R Z6932 u77 77),Z2209,Z2209⟩,⟨Z3108,(R Z7550 u105 105),Z3108,Z3108⟩⟩,⟨⟨Z377,Z5004,Z377,Z377⟩,⟨(R u32 Z1575 32),Z6132,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z7098,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7689 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z743,Z5164,Z743,Z743⟩,⟨(R u51 Z1782 51),(R (R Z6456 u21 21) u85 85),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7319 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3546⟩,⟨⟨Z1134,Z5340,Z1134,Z1134⟩,⟨Z1971,(R Z6765 u75 75),Z1971,Z1971⟩,⟨(R Z2864 u55 55),(R (R (R Z7424 u21 21) u77 77) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3762⟩⟩,⟨⟨⟨Z185,Z4934,Z185,Z185⟩,⟨(R u32 Z1432 32),Z5862,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,Z7594,Z3157,Z3157⟩⟩,⟨⟨(R u74 Z504 74),Z5036,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1607 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R Z7118 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R (R Z7717 u89 89) u105 105),Z3385,Z3385⟩⟩,⟨⟨Z883,Z5201,Z883,Z883⟩,⟨Z1846,(R (R Z6488 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3615⟩,⟨⟨(R u119 Z1181 119),Z5394,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2014,(R Z6788 u77 77),Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7450 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3848⟩⟩,⟨⟨⟨Z287,Z4950,Z287,Z287⟩,⟨Z1485,(R (R Z5981 u21 21) u85 85),Z1485,Z1485⟩,⟨Z2302,(R Z7054 u75 75),Z2302,Z2302⟩,⟨Z3205,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z605 74),Z5069,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1646 96),(R Z6338 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),Z7143,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3439,(R Z7753 u105 105),Z3439,Z3439⟩⟩,⟨⟨Z944,Z5253,Z944,Z944⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6560,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7368 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3658⟩,⟨⟨(R u96 Z1229 96),Z5603,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6815,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2998,Z7500,Z2998,Z2998⟩,Z3874⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4978,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1533 32),Z6048,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7073 u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z693 u10 10),Z5127,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6401 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7298 u75 75) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩,⟨⟨Z1017,Z5274,Z1017,Z1017⟩,⟨Z1946,(R Z6650 u105 105),Z1946,Z1946⟩,⟨Z2786,(R Z7403 u77 77),Z2786,Z2786⟩,Z3701⟩,⟨⟨(R Z1328 u10 10),Z5706,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2141,(R Z6837 u89 89),Z2141,Z2141⟩,⟨Z3041,(R Z7520 u89 89),Z3041,Z3041⟩,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4848,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u74 Z1353 74),Z5727,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2162 u10 10),(R Z6849 u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3050 u115 115),Z7529,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4991,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z7082,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7668 u21 21) u85 85) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z715 74),Z5139,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1749,(R Z6424 u105 105),Z1749,Z1749⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7305 u75 75) u77 77),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3512⟩,⟨⟨(R u116 Z1028 116),Z5287,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1955,(R Z6715 u75 75),Z1955,Z1955⟩,⟨(R u119 Z2823 119),(R Z7410 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4923,Z141,Z141⟩,⟨(R Z1408 u89 89),Z5813,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2236 u105 105),(R (R Z6939 u77 77) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7569 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z404,Z5017,Z404,Z404⟩,⟨(R u32 Z1580 32),Z6162,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z7105,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R Z7697 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u77 77),Z5184,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6461 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2668 116),(R (R Z7325 u75 75) u105 105),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3560⟩,⟨⟨Z1141,Z5355,Z1141,Z1141⟩,⟨Z1978,(R Z6771 u75 75),Z1978,Z1978⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4939,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),Z5871,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,Z7604,Z3167,Z3167⟩⟩,⟨⟨Z529,Z5057,Z529,Z529⟩,⟨(R u32 Z1629 32),(R Z6288 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),(R Z7126 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7736,Z3397,Z3397⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5216,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1853,(R Z6498 u89 89),Z1853,Z1853⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7345 u75 75) u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3620⟩,⟨⟨(R u119 Z1194 119),Z5453,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2019 119),(R (R Z6794 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2984,(R Z7465 u77 77),Z2984,Z2984⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4966,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6004 u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2313,(R Z7059 u75 75),Z2313,Z2313⟩,⟨Z3211,(R (R (R Z7645 u21 21) u85 85) u105 105),Z3211,Z3211⟩⟩,⟨⟨Z628,Z5077,Z628,Z628⟩,⟨(R u96 Z1651 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z7150,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R Z7779 u105 105),Z3447,Z3447⟩⟩,⟨⟨(R Z957 u17 17),Z5261,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6576 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2774,(R Z7376 u75 75),Z2774,Z2774⟩,Z3668⟩,⟨⟨(R u96 Z1242 96),Z5649,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R (R (R Z7505 u21 21) u85 85) u105 105),Z3009,Z3009⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4903,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,Z5742,Z1368,Z1368⟩,⟨(R u74 Z2182 74),(R Z6866 u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3056,(R Z7539 u105 105),Z3056,Z3056⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4995,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),Z6092,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z7087,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R (R Z7679 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z736,Z5143,Z736,Z736⟩,⟨(R (R Z1761 u66 66) u97 97),Z6444,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z7309 u75 75) u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨Z1095,Z5304,Z1095,Z1095⟩,⟨Z1960,(R Z6732 u75 75),Z1960,Z1960⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7415 u77 77),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3724⟩⟩,⟨⟨⟨Z154,Z4927,Z154,Z154⟩,⟨(R u32 Z1418 32),Z5834,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2240 u75 75),(R (R Z6947 u21 21) u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3139,(R (R Z7575 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5028,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1600 96),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R Z7703 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5193,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,(R (R (R Z6467 u21 21) u85 85) u105 105),Z1819,Z1819⟩,⟨(R u116 Z2672 116),(R Z7331 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3572⟩,⟨⟨Z1147,Z5362,Z1147,Z1147⟩,⟨Z1992,(R Z6777 u75 75),Z1992,Z1992⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7435 u77 77) u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3828⟩⟩,⟨⟨⟨Z258,Z4943,Z258,Z258⟩,⟨(R u96 Z1457 96),Z5934,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,(R Z7616 u105 105),Z3180,Z3180⟩⟩,⟨⟨(R Z536 u9 9),Z5062,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1636 32),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z7132,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,(R Z7741 u105 105),Z3425,Z3425⟩⟩,⟨⟨Z924,Z5230,Z924,Z924⟩,⟨(R u116 Z1860 116),(R Z6516 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2748,(R (R Z7351 u75 75) u89 89),Z2748,Z2748⟩,Z3637⟩,⟨⟨(R u32 Z1212 32),Z5501,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2023 119),Z6804,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2990,(R Z7487 u77 77),Z2990,Z2990⟩,Z3866⟩⟩,⟨⟨⟨Z300,Z4970,Z300,Z300⟩,⟨(R u32 Z1520 32),Z6022,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,(R Z7065 u75 75),Z2329,Z2329⟩,⟨(R Z3236 u55 55),(R (R Z7651 u21 21) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5097,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),Z6362,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z7164,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,(R Z7802 u105 105),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5265,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1931,(R Z6602 u105 105),Z1931,Z1931⟩,⟨Z2778,(R Z7389 u75 75),Z2778,Z2778⟩,Z3675⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5678,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6826 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3028,(R (R Z7511 u21 21) u85 85),Z3028,Z3028⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4910,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,Z5746,Z1376,Z1376⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,⟨(R u116 Z3080 116),Z7545,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z360,Z5000,Z360,Z360⟩,⟨Z1572,(R (R Z6121 u21 21) u85 85),Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z7093,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R (R Z7686 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨(R u51 Z1771 51),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2557 113),(R Z7315 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3534⟩,⟨⟨(R Z1119 u21 21),Z5312,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1968,Z6738,Z1968,Z1968⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7421 u77 77),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3759⟩⟩,⟨⟨⟨Z162,Z4931,Z162,Z162⟩,⟨(R u32 Z1426 32),Z5856,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z6954,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,(R Z7580 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R u74 Z497 74),Z5033,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1604 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R Z7711 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u52 52),(R (R Z6482 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3589⟩,⟨⟨(R Z1173 u55 55),Z5375,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2004,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2004,Z2004⟩,⟨Z2962,(R (R Z7443 u77 77) u89 89),Z2962,Z2962⟩,Z3832⟩⟩,⟨⟨⟨Z267,Z4947,Z267,Z267⟩,⟨Z1476,Z5954,Z1476,Z1476⟩,⟨(R u112 Z2286 112),(R (R Z6985 u89 89) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z588 u10 10),Z5066,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1643 96),(R Z6312 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),(R Z7138 u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,(R Z7749 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5241,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1873,(R Z6542 u105 105),Z1873,Z1873⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7361 u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3651⟩,⟨⟨(R u32 Z1219 32),Z5540,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z6809,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2995,Z7492,Z2995,Z2995⟩,Z3871⟩⟩,⟨⟨⟨Z310,Z4974,Z310,Z310⟩,⟨(R u32 Z1530 32),(R Z6044 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7069 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3260,(R (R Z7657 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z680,Z5110,Z680,Z680⟩,⟨Z1712,Z6384,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R Z7294 u75 75) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,(R Z7824 u105 105),Z3488,Z3488⟩⟩,⟨⟨(R Z1014 u52 52),Z5270,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1937,(R Z6644 u105 105),Z1937,Z1937⟩,⟨Z2783,(R (R Z7400 u77 77) u89 89),Z2783,Z2783⟩,Z3688⟩,⟨⟨Z1311,Z5700,Z1311,Z1311⟩,⟨Z2136,(R Z6830 u89 89),Z2136,Z2136⟩,⟨Z3035,(R (R Z7515 u89 89) u105 105),Z3035,Z3035⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4916,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,Z5801,Z1383,Z1383⟩,⟨Z2210,(R Z6933 u77 77),Z2210,Z2210⟩,⟨Z3109,Z7560,Z3109,Z3109⟩⟩,⟨⟨Z378,Z5006,Z378,Z378⟩,⟨(R u32 Z1576 32),Z6134,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z7099,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,(R (R Z7690 u89 89) u105 105),Z3327,Z3327⟩⟩,⟨⟨Z749,Z5167,Z749,Z749⟩,⟨(R u51 Z1785 51),(R (R Z6457 u21 21) u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3553⟩,⟨⟨Z1137,Z5342,Z1137,Z1137⟩,⟨Z1972,(R Z6766 u75 75),Z1972,Z1972⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z7425 u21 21) u77 77) u85 85),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3763⟩⟩,⟨⟨⟨Z186,Z4935,Z186,Z186⟩,⟨(R u96 Z1440 96),Z5864,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z6961,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z7595,Z3158,Z3158⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5044,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1608 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R Z7119 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,(R Z7724 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z894,Z5203,Z894,Z894⟩,⟨(R u116 Z1847 116),(R (R Z6489 u21 21) u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2680 116),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3616⟩,⟨⟨(R u119 Z1184 119),Z5397,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2015 119),(R Z6790 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7458 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨Z288,Z4951,Z288,Z288⟩,⟨Z1489,(R (R Z5982 u21 21) u85 85),Z1489,Z1489⟩,⟨Z2305,(R Z7055 u75 75),Z2305,Z2305⟩,⟨Z3206,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z606 74),Z5070,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1647 96),(R Z6340 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z7144,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3441,Z7760,Z3441,Z3441⟩⟩,⟨⟨(R u51 Z945 51),Z5257,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6562,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2768,(R (R Z7370 u75 75) u105 105),Z2768,Z2768⟩,Z3661⟩,⟨⟨(R u96 Z1232 96),Z5606,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6816,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2999,Z2999⟩,Z3875⟩⟩,⟨⟨⟨Z325,Z4979,Z325,Z325⟩,⟨(R u32 Z1534 32),Z6050,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R Z7074 u77 77),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7662 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z694 u10 10),Z5132,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1734 u33 33),(R (R Z6402 u21 21) u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2507 113),(R (R Z7299 u75 75) u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨Z1018,Z5275,Z1018,Z1018⟩,⟨Z1948,Z6680,Z1948,Z1948⟩,⟨(R u119 Z2815 119),(R (R Z7404 u77 77) u105 105),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3703⟩,⟨⟨(R Z1330 u10 10),Z5707,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2144,Z6839,Z2144,Z2144⟩,⟨Z3044,Z7522,Z3044,Z3044⟩,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1355 u89 89),Z5733,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2177 74),Z6854,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3051 u115 115),Z7530,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4992,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),Z6064,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z5140,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1750,Z6432,Z1750,Z1750⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7306 u75 75) u77 77),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3514⟩,⟨⟨(R u116 Z1030 116),Z5293,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1956,(R Z6716 u77 77),Z1956,Z1956⟩,⟨(R u119 Z2827 119),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3715⟩⟩,⟨⟨⟨Z146,Z4924,Z146,Z146⟩,⟨(R (R Z1409 u75 75) u89 89),Z5814,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6943 u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7570 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z5018,Z405,Z405⟩,⟨(R u32 Z1581 32),Z6166,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z7106,Z2401,Z2401⟩,⟨Z3337,(R (R Z7698 u89 89) u105 105),Z3337,Z3337⟩⟩,⟨⟨(R Z775 u75 75),Z5185,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6464 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2669 116),(R Z7327 u75 75),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3561⟩,⟨⟨(R Z1142 u85 85),Z5356,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1981,(R (R Z6772 u75 75) u105 105),Z1981,Z1981⟩,⟨(R u113 Z2921 113),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4940,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),Z5872,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,(R Z7605 u105 105),Z3175,Z3175⟩⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R u32 Z1632 32),(R Z6290 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R Z7127 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7738,Z3399,Z3399⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5217,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u116 Z1854 116),(R Z6500 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3632⟩,⟨⟨(R Z1195 u85 85),Z5459,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2020 119),(R Z6795 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2985,(R Z7480 u77 77),Z2985,Z2985⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4967,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6012,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2314,(R Z7060 u75 75),Z2314,Z2314⟩,⟨(R Z3233 u55 55),(R (R Z7647 u21 21) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z634,Z5078,Z634,Z634⟩,⟨(R u96 Z1652 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R Z7153 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3449,(R Z7780 u105 105),Z3449,Z3449⟩⟩,⟨⟨Z967,Z5262,Z967,Z967⟩,⟨(R (R Z1923 u69 69) u97 97),Z6584,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2775,(R (R Z7378 u75 75) u105 105),Z2775,Z2775⟩,Z3670⟩,⟨⟨(R u96 Z1245 96),Z5658,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3016 51),(R (R Z7507 u21 21) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4904,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1372,Z5743,Z1372,Z1372⟩,⟨(R Z2183 u105 105),Z6875,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3075,Z7541,Z3075,Z3075⟩⟩,⟨⟨Z353,Z4996,Z353,Z353⟩,⟨(R u96 Z1559 96),Z6094,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z7088 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R (R Z7680 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z737,Z5144,Z737,Z737⟩,⟨(R (R Z1762 u66 66) u97 97),Z6446,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),(R Z7310 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3530⟩,⟨⟨Z1108,Z5305,Z1108,Z1108⟩,⟨Z1962,Z6734,Z1962,Z1962⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7416 u77 77) u105 105),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3733⟩⟩,⟨⟨⟨Z156,Z4928,Z156,Z156⟩,⟨(R u32 Z1419 32),Z5845,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6948 u89 89),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3143,(R (R Z7576 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5029,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1601 96),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,(R (R Z7705 u89 89) u105 105),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5194,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1820,Z1820⟩,⟨(R u116 Z2673 116),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3575⟩,⟨⟨Z1148,Z5363,Z1148,Z1148⟩,⟨(R Z1998 u55 55),(R Z6778 u75 75),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2946,(R (R Z7439 u77 77) u89 89),Z2946,Z2946⟩,Z3829⟩⟩,⟨⟨⟨Z261,Z4944,Z261,Z261⟩,⟨(R u96 Z1458 96),Z5942,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R Z7617 u105 105),Z3181,Z3181⟩⟩,⟨⟨(R Z538 u9 9),Z5063,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1638 32),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z7134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,Z7745,Z3427,Z3427⟩⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨(R u116 Z1864 116),(R Z6526 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2749,(R Z7353 u75 75),Z2749,Z2749⟩,Z3639⟩,⟨⟨(R u32 Z1215 32),Z5505,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6805,Z2025,Z2025⟩,⟨Z2991,(R Z7488 u77 77),Z2991,Z2991⟩,Z3868⟩⟩,⟨⟨⟨Z305,Z4971,Z305,Z305⟩,⟨(R u32 Z1521 32),Z6026,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R Z7066 u75 75),Z2335,Z2335⟩,⟨(R u119 Z3248 119),(R (R Z7652 u21 21) u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5100,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z6364,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z7165,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,Z7809,Z3455,Z3455⟩⟩,⟨⟨Z989,Z5266,Z989,Z989⟩,⟨Z1932,(R Z6604 u105 105),Z1932,Z1932⟩,⟨Z2780,(R Z7396 u75 75),Z2780,Z2780⟩,Z3677⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6827 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3029,(R Z7512 u89 89),Z3029,Z3029⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4911,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z5749,Z1377,Z1377⟩,⟨Z2205,(R (R Z6889 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3101,(R Z7547 u105 105),Z3101,Z3101⟩⟩,⟨⟨Z372,Z5001,Z372,Z372⟩,⟨(R u32 Z1573 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R Z7687 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z741,Z5152,Z741,Z741⟩,⟨(R u51 Z1773 51),(R (R Z6453 u21 21) u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2558 113),(R Z7317 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3536⟩,⟨⟨Z1121,Z5327,Z1121,Z1121⟩,⟨Z1969,Z6739,Z1969,Z1969⟩,⟨Z2840,(R Z7422 u77 77),Z2840,Z2840⟩,Z3760⟩⟩,⟨⟨⟨Z164,Z4932,Z164,Z164⟩,⟨(R u32 Z1430 32),Z5859,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6956,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,(R (R Z7581 u89 89) u105 105),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z498 74),Z5034,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1605 96),(R Z6256 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3382,(R (R Z7713 u89 89) u105 105),Z3382,Z3382⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5198,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u52 52),(R (R Z6484 u21 21) u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3613⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5379,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2006 119),(R Z6785 u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2965,(R Z7444 u77 77),Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4948,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1478,Z5956,Z1478,Z1478⟩,⟨(R u112 Z2287 112),(R Z7019 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z590,Z5067,Z590,Z590⟩,⟨(R u96 Z1644 96),(R Z6314 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z7140,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R Z7751 u105 105),Z3436,Z3436⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5242,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6544 u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7362 u75 75),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3653⟩,⟨⟨(R u32 Z1221 32),Z5541,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6811 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2996,(R Z7494 u105 105),Z2996,Z2996⟩,Z3872⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4976,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1531 32),Z6046,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z7070 u21 21) u77 77) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3264,(R (R Z7658 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z681,Z5121,Z681,Z681⟩,⟨Z1723,Z6390,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3493,(R Z7832 u105 105),Z3493,Z3493⟩⟩,⟨⟨(R Z1015 u52 52),Z5271,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1941,(R Z6646 u105 105),Z1941,Z1941⟩,⟨Z2784,(R Z7401 u77 77),Z2784,Z2784⟩,Z3697⟩,⟨⟨Z1314,Z5701,Z1314,Z1314⟩,⟨Z2138,(R Z6831 u89 89),Z2138,Z2138⟩,⟨Z3037,(R Z7517 u89 89),Z3037,Z3037⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4920,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1385,Z5807,Z1385,Z1385⟩,⟨Z2212,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2212,Z2212⟩,⟨Z3115,Z7564,Z3115,Z3115⟩⟩,⟨⟨Z379,Z5007,Z379,Z379⟩,⟨(R u32 Z1577 32),(R Z6142 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z7100 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,(R Z7692 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5173,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R Z1787 u33 33),(R (R Z6458 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2665 116),(R Z7322 u75 75),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3555⟩,⟨⟨Z1138,Z5344,Z1138,Z1138⟩,⟨Z1974,(R (R (R Z6767 u21 21) u75 75) u85 85),Z1974,Z1974⟩,⟨(R Z2866 u52 52),(R (R (R Z7426 u21 21) u77 77) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3764⟩⟩,⟨⟨⟨Z187,Z4936,Z187,Z187⟩,⟨(R u96 Z1444 96),Z5865,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6966,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z7596,Z3163,Z3163⟩⟩,⟨⟨Z518,Z5045,Z518,Z518⟩,⟨Z1624,(R Z6274 u75 75),Z1624,Z1624⟩,⟨(R u112 Z2430 112),(R Z7120 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,(R Z7730 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z904 u17 17),Z5205,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1848,(R (R Z6490 u21 21) u85 85),Z1848,Z1848⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3617⟩,⟨⟨Z1191,Z5403,Z1191,Z1191⟩,⟨Z2016,(R Z6791 u77 77),Z2016,Z2016⟩,⟨Z2973,(R Z7459 u77 77),Z2973,Z2973⟩,Z3858⟩⟩,⟨⟨⟨Z289,Z4952,Z289,Z289⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z5984 u21 21) u85 85),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2307,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2307,Z2307⟩,⟨Z3207,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z616 u75 75),Z5071,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1648 96),(R Z6342 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),(R Z7145 u105 105),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3443,Z7768,Z3443,Z3443⟩⟩,⟨⟨(R u51 Z946 51),Z5258,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1899,Z6564,Z1899,Z1899⟩,⟨Z2769,(R Z7372 u75 75),Z2769,Z2769⟩,Z3663⟩,⟨⟨(R u96 Z1235 96),Z5610,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),Z6817,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3004 51),(R (R Z7502 u21 21) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z3876⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4981,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1535 32),Z6052,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7077 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7664 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z5133,Z695,Z695⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6404 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3503⟩,⟨⟨(R u116 Z1019 116),Z5279,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1950,Z6684,Z1950,Z1950⟩,⟨(R u119 Z2817 119),(R Z7406 u77 77),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3704⟩,⟨⟨(R Z1333 u10 10),Z5712,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2158 u10 10),Z6840,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3046 u115 115),Z7523,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨(R u74 Z2178 74),Z6858,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3052,(R Z7532 u105 105),Z3052,Z3052⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4993,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z6084,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z7085,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3317,Z3317⟩⟩,⟨⟨Z724,Z5141,Z724,Z724⟩,⟨Z1752,Z6440,Z1752,Z1752⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7307 u75 75),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3515⟩,⟨⟨(R u116 Z1031 116),Z5298,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1957,(R (R Z6719 u21 21) u85 85),Z1957,Z1957⟩,⟨(R u119 Z2828 119),(R Z7413 u77 77),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3716⟩⟩,⟨⟨⟨Z152,Z4925,Z152,Z152⟩,⟨Z1413,Z5815,Z1413,Z1413⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6944 u77 77),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3132,(R (R (R Z7571 u21 21) u85 85) u105 105),Z3132,Z3132⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5019,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1582 32),(R Z6238 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R Z7700 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5186,Z777,Z777⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6465 u21 21) u85 85) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2670 116),(R Z7329 u75 75),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3564⟩,⟨⟨(R Z1143 u85 85),Z5358,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1988,(R Z6774 u75 75),Z1988,Z1988⟩,⟨(R u113 Z2924 113),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3826⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4941,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1452 96),Z5879,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,Z7611,Z3176,Z3176⟩⟩,⟨⟨(R Z533 u9 9),Z5059,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1633 32),(R Z6294 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),Z7128,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,Z7739,Z3422,Z3422⟩⟩,⟨⟨Z920,Z5224,Z920,Z920⟩,⟨(R u116 Z1856 116),(R Z6504 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2724 113),(R (R Z7348 u75 75) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3633⟩,⟨⟨(R u32 Z1209 32),Z5476,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z6799 u105 105),Z2021,Z2021⟩,⟨Z2988,(R Z7481 u77 77),Z2988,Z2988⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4968,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6018,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2315,(R (R Z7061 u75 75) u105 105),Z2315,Z2315⟩,⟨Z3234,(R (R Z7649 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5083,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R Z7155 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3451,(R Z7800 u105 105),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5263,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨Z2776,(R (R Z7380 u75 75) u105 105),Z2776,Z2776⟩,Z3671⟩,⟨⟨Z1255,Z5661,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R (R Z7509 u21 21) u85 85),Z3018,Z3018⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4905,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,Z5744,Z1374,Z1374⟩,⟨Z2189,Z6876,Z2189,Z2189⟩,⟨(R Z3077 u52 52),Z7543,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z354,Z4997,Z354,Z354⟩,⟨(R u96 Z1560 96),Z6100,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z7090,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R (R Z7681 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z738,Z5145,Z738,Z738⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2555 113),(R Z7312 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨Z1114,Z5306,Z1114,Z1114⟩,⟨Z1963,Z6735,Z1963,Z1963⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7418 u77 77),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4929,Z158,Z158⟩,⟨(R u32 Z1420 32),Z5849,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,⟨Z3152,(R (R Z7577 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5030,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1602 96),(R (R (R Z6247 u21 21) u75 75) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3355,(R Z7709 u89 89),Z3355,Z3355⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5195,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R (R Z6474 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u116 Z2674 116),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3577⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5365,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1999,(R Z6779 u77 77),Z1999,Z1999⟩,⟨Z2958,(R (R Z7441 u77 77) u89 89),Z2958,Z2958⟩,Z3830⟩⟩,⟨⟨⟨Z262,Z4945,Z262,Z262⟩,⟨Z1466,Z5943,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z565,Z5064,Z565,Z565⟩,⟨(R u32 Z1640 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),Z7136,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,Z7746,Z3432,Z3432⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5237,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1866,(R Z6528 u89 89),Z1866,Z1866⟩,⟨Z2750,(R Z7354 u75 75),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u32 Z1216 32),Z5508,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2993,(R (R Z7489 u21 21) u85 85),Z2993,Z2993⟩,Z3869⟩⟩,⟨⟨⟨Z308,Z4972,Z308,Z308⟩,⟨(R u32 Z1522 32),(R Z6042 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2342 u105 105),(R Z7067 u75 75),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u119 Z3252 119),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6368,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7170,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7811,Z3456,Z3456⟩⟩,⟨⟨Z992,Z5267,Z992,Z992⟩,⟨Z1934,Z6624,Z1934,Z1934⟩,⟨Z2781,(R Z7398 u77 77),Z2781,Z2781⟩,Z3680⟩,⟨⟨Z1307,Z5692,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6828 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R Z7513 u89 89),Z3031,Z3031⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4913,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1379,Z5752,Z1379,Z1379⟩,⟨Z2208,(R Z6929 u75 75),Z2208,Z2208⟩,⟨Z3105,(R Z7549 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z375,Z5002,Z375,Z375⟩,⟨(R u32 Z1574 32),Z6130,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z7097,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R Z7688 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z742,Z5160,Z742,Z742⟩,⟨(R u51 Z1775 51),(R (R Z6454 u21 21) u85 85),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7318 u75 75),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3540⟩,⟨⟨Z1133,Z5337,Z1133,Z1133⟩,⟨Z1970,(R (R Z6764 u75 75) u77 77),Z1970,Z1970⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3761⟩⟩,⟨⟨⟨Z165,Z4933,Z165,Z165⟩,⟨(R u32 Z1431 32),Z5860,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z6958,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,(R Z7590 u105 105),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z501 74),Z5035,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R Z6264 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R (R Z7716 u89 89) u105 105),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5199,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,(R (R Z6485 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3614⟩,⟨⟨Z1180,Z5380,Z1180,Z1180⟩,⟨(R u119 Z2009 119),(R (R Z6786 u77 77) u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7446 u77 77) u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4949,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1482,Z5974,Z1482,Z1482⟩,⟨Z2295,(R (R Z7053 u75 75) u77 77),Z2295,Z2295⟩,⟨Z3201,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3201,Z3201⟩⟩,⟨⟨(R Z591 u10 10),Z5068,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1645 96),(R Z6318 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z7142,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R Z7752 u105 105),Z3437,Z3437⟩⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6552,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7363 u75 75) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3656⟩,⟨⟨Z1224,Z5597,Z1224,Z1224⟩,⟨(R u48 Z2047 48),Z6813,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2997,Z7499,Z2997,Z2997⟩,Z3873⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4977,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1532 32),Z6047,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7071 u77 77) u89 89),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7659 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z5122,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1725,Z6394,Z1725,Z1725⟩,⟨(R u112 Z2485 112),(R (R (R Z7296 u75 75) u77 77) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩,⟨⟨Z1016,Z5272,Z1016,Z1016⟩,⟨Z1943,(R Z6648 u105 105),Z1943,Z1943⟩,⟨Z2785,(R Z7402 u77 77),Z2785,Z2785⟩,Z3699⟩,⟨⟨Z1316,Z5704,Z1316,Z1316⟩,⟨Z2139,(R (R Z6832 u89 89) u105 105),Z2139,Z2139⟩,⟨Z3038,(R Z7519 u89 89),Z3038,Z3038⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4921,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1404,Z5809,Z1404,Z1404⟩,⟨Z2223,(R (R Z6935 u77 77) u89 89),Z2223,Z2223⟩,⟨Z3121,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z380,Z5013,Z380,Z380⟩,⟨(R u32 Z1578 32),Z6150,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z7102,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7695 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5178,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1796,(R (R Z6459 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u116 Z2666 116),(R Z7323 u75 75),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3557⟩,⟨⟨Z1139,Z5346,Z1139,Z1139⟩,⟨Z1976,(R Z6769 u75 75),Z1976,Z1976⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4937,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),Z5866,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3164,(R Z7598 u105 105),Z3164,Z3164⟩⟩,⟨⟨Z519,Z5046,Z519,Z519⟩,⟨(R u32 Z1627 32),(R Z6282 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7733,Z3394,Z3394⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5211,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1851,(R (R Z6492 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u113 Z2712 113),(R (R Z7343 u75 75) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3618⟩,⟨⟨(R u119 Z1192 119),Z5405,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2017 119),(R Z6792 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2978,(R Z7460 u77 77),Z2978,Z2978⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z4958,Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5986 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2311,(R (R Z7057 u75 75) u89 89),Z2311,Z2311⟩,⟨Z3208,(R (R Z7643 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u96 Z1649 96),(R Z6344 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z7147,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,(R Z7769 u105 105),Z3445,Z3445⟩⟩,⟨⟨(R u51 Z954 51),Z5259,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1918 u97 97),Z6566,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2770,(R Z7374 u75 75),Z2770,Z2770⟩,Z3665⟩,⟨⟨(R u96 Z1238 96),Z5624,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R (R Z7503 u21 21) u85 85),Z3005,Z3005⟩,Z3877⟩⟩,⟨⟨⟨Z336,Z4983,Z336,Z336⟩,⟨(R u96 Z1546 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z7079 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7665 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z697 u10 10),Z5137,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6410,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R (R Z7302 u75 75) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨Z1023,Z5280,Z1023,Z1023⟩,⟨Z1951,Z6686,Z1951,Z1951⟩,⟨(R u119 Z2821 119),(R Z7408 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3706⟩,⟨⟨(R u74 Z1347 74),Z5720,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),(R Z6841 u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3047 u115 115),(R Z7524 u105 105),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27517 ok27517)
