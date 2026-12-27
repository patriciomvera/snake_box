import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s36306 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1056881) (lf 93468823470106) (lf 1106053)) (node (lf 160532187643941) (lf 963862690173468712) (lf 160532187643941) (lf 160532187643941)) (node (lf 516153) (lf 8043564129339985739806) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 891802890870751265) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 1155085) (lf 3457321) (lf 7231889380094826070054) (lf 1155085)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 6641611587432091074604) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 7305541231908302716936) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072140) (lf 3473751) (lf 13556596786) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7379508356586416799760) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 9150512901047276126260) (lf 14027448519) (lf 14027448519)) (node (lf 202318730371120) (lf 6124958620587021942796) (lf 202318730371120) (lf 202318730371120))) (node (node (lf 3959660571) (lf 837759150552727568) (lf 3959660571) (lf 3959660571)) (node (lf 67624193450011) (lf 7379508360984463310872) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907527) (lf 725156514947497992) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950812216) (lf 6272586617472006963214) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 9076689881661633511450) (lf 13221798021)) (node (lf 161631833538599) (lf 810743601377476654) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548473) (lf 8855419026968287068190) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 1098971775351734305) (lf 14832853149) (lf 14832853149))) (node (node (lf 112709673787525) (lf 3326259) (lf 9076689888258703278118) (lf 112709673787525)) (node (lf 11879686309) (lf 1117010366271782998) (lf 11879686309) (lf 11879686309)) (node (lf 1486246156383649867) (lf 7600959372857044434988) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2007269) (lf 693629112761401352) (lf 2007269) (lf 2007269))) (node (node (lf 417819) (lf 3260771) (lf 9224281871739832057924) (lf 417819)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 9371900852629469298742) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 9076491715581447454732) (lf 16846332147) (lf 16846332147))) (node (node (lf 837756402579759242) (lf 837759151089598488) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1126004373065261210) (lf 9371864807339775852568) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2023639) (lf 747686058225090572) (lf 2023639) (lf 2023639)) (node (lf 69827243630683) (lf 9224119712466432475150) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 1188972293469110281) (lf 3391763) (lf 9224119724561060380708) (lf 1188972293469110281)) (node (lf 89462576903014139050622984) (lf 963869287243235380) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117111747322053) (lf 7822203205952626606120) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 17248583748) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3260741) (lf 1107978974740758570) (lf 43433863667727)) (node (lf 11879702699) (lf 6862873421732043227152) (lf 11879702699) (lf 11879702699)) (node (lf 51132458639373) (lf 9372080991117006307372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517093) (lf 7305676339897124077576) (lf 16980517093) (lf 16980517093))) (node (node (lf 116560313417860) (lf 3375481) (lf 9224480031222948347974) (lf 116560313417860)) (node (lf 16577405111) (lf 8043492068447412797464) (lf 16577405111) (lf 16577405111)) (node (lf 16174948497) (lf 9371864833728054919240) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205973) (lf 7305676342096147333132) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345229) (lf 918823944650850332) (lf 14832345229) (lf 14832345229)) (node (lf 12685107373) (lf 8043492070646436053020) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 738668406630522894) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 7453367389375915655182) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 7379382255801213173892) (lf 3473695) (lf 107763145932836) (lf 7379382255801213173892)) (node (lf 828759099802157192) (lf 918836589504331834) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127008023060679) (lf 9371846801737359360040) (lf 127008023060679) (lf 127008023060679)) (node (lf 761945) (lf 17248977012) (lf 761945) (lf 761945))) (node (node (lf 113811198697607) (lf 3342667) (lf 134151828045866) (lf 113811198697607)) (node (lf 7583703087) (lf 7379409277394614468624) (lf 7583703087) (lf 7583703087)) (node (lf 13758931085) (lf 9372080992216517935150) (lf 13758931085) (lf 13758931085)) (node (lf 16175128783) (lf 9224254817156718952456) (lf 16175128783) (lf 16175128783))) (node (node (lf 1261038684137005064) (lf 3539325) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12416639157) (lf 6641602569237720039448) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262711230532) (lf 9298122900026426048596) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672231) (lf 7453376395475658784780) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8191210140627843104910) (lf 954852741804097566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955624935450) (lf 891801247240732698) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9445872513900345000124) (lf 6272631660065350516762) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335431) (lf 2105585) (lf 882790193923768346) (lf 1335431)) (node (lf 125905424130181) (lf 1134999476013858856) (lf 125905424130181) (lf 125905424130181)) (node (lf 499745) (lf 7600896314765679738910) (lf 499745) (lf 499745)) (node (lf 6241869901) (lf 882796797234806822) (lf 6241869901) (lf 6241869901))) (node (node (lf 42334217805837) (lf 3244331) (lf 9224137740059081523238) (lf 42334217805837)) (node (lf 33538124898317) (lf 981897979403911246) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 7822203208151649861676) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105553) (lf 6051171642093026263048) (lf 2105553) (lf 2105553))) (node (node (lf 114908697059469) (lf 3539291) (lf 16375513138) (lf 114908697059469)) (node (lf 3959857203) (lf 7600959357463881646096) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 9371900851529957670964) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974481) (lf 7453124193896525578252) (lf 1974481) (lf 1974481))) (node (node (lf 6107160603) (lf 954852740864573456) (lf 6107160603) (lf 6107160603)) (node (lf 67623924883483) (lf 9371756720948718764056) (lf 67623924883483) (lf 67623924883483)) (node (lf 12618104422856315822150) (lf 1157509775756574728) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641107641) (lf 7453178238191565750286) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 134150754304026) (lf 13355786375)) (node (lf 100617059360903) (lf 927837191689322542) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515697) (lf 9372026940224896368670) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 111055640870945) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 3391803) (lf 9076707902657212792870) (lf 112711552835717)) (node (lf 11611185293) (lf 1117012565295038554) (lf 11611185293) (lf 11611185293)) (node (lf 113813212455051) (lf 7822338316140471222316) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547813) (lf 6272631650169745866760) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295474329) (lf 3285391) (lf 9076897070334237114436) (lf 14295474329)) (node (lf 12416622757) (lf 8043483061248158040088) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 9372062982216054931510) (lf 7583965257) (lf 7583965257)) (node (lf 2056435) (lf 738667308058443788) (lf 2056435) (lf 2056435))) (node (node (lf 981886983952621706) (lf 981874339165716504) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548349) (lf 7896161310237346398232) (lf 1548349) (lf 1548349)) (node (lf 16577650887) (lf 1157532865769537548) (lf 16577650887) (lf 16577650887)) (node (lf 114248139091603013227069498) (lf 7453250295785603809294) (lf 114248139091603013227069498) (lf 114248139091603013227069498)))) (node (node (node (lf 84122371432583) (lf 3424537) (lf 7453250307880231714852) (lf 84122371432583)) (node (lf 97318121824421) (lf 837769597188259894) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026932878649892996) (lf 7527082322370501181480) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587355) (lf 909835987185123398) (lf 17114587355) (lf 17114587355))) (node (node (lf 87420906365067) (lf 3211591) (lf 107763548586026) (lf 87420906365067)) (node (lf 11745452199) (lf 7822104113566684741648) (lf 11745452199) (lf 11745452199)) (node (lf 14027432139) (lf 7822230230848925761582) (lf 14027432139) (lf 14027432139)) (node (lf 16980517037) (lf 9076563770976462258184) (lf 16980517037) (lf 16980517037))) (node (node (lf 12282175623) (lf 3473785) (lf 9076897073632771997770) (lf 12282175623)) (node (lf 1107989974287311014) (lf 9371657641756916432920) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16309248213) (lf 9372026963314640552008) (lf 16309248213) (lf 16309248213)) (node (lf 9298276040563618513076) (lf 9076563773175485513740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613844549658) (lf 981874339434151964) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058205) (lf 7527028272577902870556) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 1157533965415399438) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 9224254820455253835790) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7379454317793767399556) (lf 3195173) (lf 9076689887159191650340) (lf 7379454317793767399556)) (node (lf 1342130966160048171) (lf 981886984287633466) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1035945575865442438) (lf 8043699242826365239336) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1056857) (lf 1108019659557224564) (lf 1056857) (lf 1056857))) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 9224471008630530801706) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139655) (lf 7822257255745224917044) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174932143) (lf 9076689871766028861448) (lf 16174932143) (lf 16174932143))) (node (node (lf 1253513) (lf 3441023) (lf 1253513) (lf 1253513)) (node (lf 12416622761) (lf 7600833261072361553944) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 9372026971011221946454) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421687) (lf 9224263826554996965388) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270361) (lf 1116982328389730334) (lf 270361) (lf 270361)) (node (lf 8523341855) (lf 8855419025868775440412) (lf 8523341855) (lf 8523341855)) (node (lf 16846135515) (lf 10335035418) (lf 16846135515) (lf 16846135515)) (node (lf 14093889002893577273406) (lf 9224110711864247484442) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 1122437) (lf 3350935) (lf 1098962979258777626) (lf 1122437)) (node (lf 8412490009117514285188) (lf 837764099630121004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 401441) (lf 7600959365160463040542) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 17248337958) (lf 8389369941) (lf 8389369941))) (node (node (lf 1207006484530167821) (lf 3457325) (lf 11140481062) (lf 1207006484530167821)) (node (lf 97318390292645) (lf 1144027565989544014) (lf 97318390292645) (lf 97318390292645)) (node (lf 972888033719779464) (lf 7600869300864496861228) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 23757471850) (lf 7305550239107557474312) (lf 23757471850) (lf 23757471850))) (node (node (lf 97316510998665) (lf 3440993) (lf 1126034055449444402) (lf 97316510998665)) (node (lf 7717969971) (lf 9372026932528314974224) (lf 7717969971) (lf 7717969971)) (node (lf 14966972615) (lf 9372062981116543303732) (lf 14966972615) (lf 14966972615)) (node (lf 1990771) (lf 9224011624975863758860) (lf 1990771) (lf 1990771))) (node (node (lf 102815008792731) (lf 1116982327450206224) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393259) (lf 7822239225953552613400) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804250415303) (lf 909815644542287880) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 6272631653468280750094) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1368199) (lf 3244303) (lf 9224470999834437779482) (lf 1368199)) (node (lf 8486322021408760414342) (lf 1080959579020197934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2105521) (lf 7527046293573482151976) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 141303619682354) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046280383705464964) (lf 3440961) (lf 137450094542886) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 1144046257687216240) (lf 26941189349415) (lf 26941189349415)) (node (lf 113263389532298) (lf 8043708252224643252268) (lf 113263389532298) (lf 113263389532298)) (node (lf 1892519) (lf 90169080578056) (lf 1892519) (lf 1892519))) (node (node (lf 12147990661) (lf 3482023) (lf 9002920943954426413126) (lf 12147990661)) (node (lf 1098981675520925860) (lf 6346391613663047041048) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448521) (lf 9150566947541339553850) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 9224110704167666089996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 1144003925751349272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 9372026936926361485336) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 10805673996) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 882783596854001678) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 84122371432581) (lf 3375389) (lf 891802890870865956) (lf 84122371432581)) (node (lf 101716168335497) (lf 954863187500105782) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 7527091329569755938856) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 13557309514) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387271) (lf 3342663) (lf 7453376411968333201450) (lf 96216999387271)) (node (lf 12819226791) (lf 6198808649475800924176) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 7600959373956556062766) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369609389) (lf 9127215112) (lf 15369609389) (lf 15369609389))) (node (node (lf 14429708423) (lf 3244411) (lf 137455463252086) (lf 14429708423)) (node (lf 3825655833) (lf 6715371531134182948888) (lf 3825655833) (lf 3825655833)) (node (lf 16242131156) (lf 9372081008709192351820) (lf 16242131156) (lf 16242131156)) (node (lf 9298276040562678857908) (lf 909804095509250060) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095707) (lf 774708756708950046) (lf 12819095707) (lf 12819095707)) (node (lf 16980091037) (lf 7600842270470639566876) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1157559254183215118) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 9076707889463073259534) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13624254603) (lf 3326245) (lf 9076707901557701165092) (lf 13624254603)) (node (lf 96218878664843) (lf 1144016570873266234) (lf 96218878664843) (lf 96218878664843)) (node (lf 40136939708425) (lf 9371873823335123632168) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 1126035157578367094) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3490127) (lf 13153894450) (lf 9346855575561)) (node (lf 11879702697) (lf 7600815242275805528080) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 9150485879449511854132) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114456239) (lf 9224281838754483224584) (lf 17114456239) (lf 17114456239))) (node (node (lf 14564139161) (lf 734170311808974864) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 6641611576436974796824) (lf 16711622825) (lf 16711622825)) (node (lf 1745093) (lf 9372063002007264231514) (lf 1745093) (lf 1745093)) (node (lf 135805189939383) (lf 9224281840953506480140) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1319065) (lf 783718705078321192) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 9372026939125384740892) (lf 17114325179) (lf 17114325179)) (node (lf 16846151899) (lf 1098966830100152346) (lf 16846151899) (lf 16846151899)) (node (lf 17114816703) (lf 7305658335394219212826) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 11074117765) (lf 3514795) (lf 107762474844186) (lf 11074117765)) (node (lf 30239724216359) (lf 963864889196724268) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564857) (lf 8043708244528061857822) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 891806193365336106) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049483) (lf 3522863) (lf 7305793449980110340134) (lf 95118293049483)) (node (lf 95119232770189) (lf 1135023665269669972) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 7527109346167288709164) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990887) (lf 9076437670186895654920) (lf 1990887) (lf 1990887))) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 9002902928456405270596) (lf 7674566190327676371080)) (node (lf 31339638579237) (lf 6198808653873847435288) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 8255365235) (lf 7231817308207136849932) (lf 8255365235) (lf 8255365235))) (node (node (lf 120409073885339) (lf 774708756306296856) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610971) (lf 7822320290746845429784) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577716439) (lf 1157559253780561928) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 90169483231246) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 7231871364596804927524) (lf 22541666230281)) (node (lf 31338833174565) (lf 837768497676632116) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 6715398561528040243240) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 909834887673495620) (lf 6376054863) (lf 6376054863))) (node (node (lf 1171471) (lf 3547567) (lf 891806189405749290) (lf 1171471)) (node (lf 34637770743823) (lf 5829855753602429288464) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388921925) (lf 9298122878036193493036) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266891) (lf 91268592222216) (lf 8255266891) (lf 8255266891))) (node (node (lf 98966516727940) (lf 3277173) (lf 135253218738246) (lf 98966516727940)) (node (lf 34638307680295) (lf 7379409281792660979736) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 9372062984415078187066) (lf 16174948557) (lf 16174948557)) (node (lf 13724936101522781667380) (lf 7305658327697637818380) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14832345243) (lf 783715955829489692) (lf 14832345243) (lf 14832345243)) (node (lf 4094009373) (lf 6420178592157042720796) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 1125988426924900364) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 1098956382189010958) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110511187435657) (lf 3522845) (lf 1107975676205875236) (lf 110511187435657)) (node (lf 828759099802173604) (lf 1116992774085738550) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 179226167328839) (lf 7527172394363048755240) (lf 179226167328839) (lf 179226167328839)) (node (lf 778333) (lf 1098989368410800202) (lf 778333) (lf 778333))) (node (node (lf 113811198713999) (lf 3162443) (lf 111062083518506) (lf 113811198713999)) (node (lf 1450033) (lf 6198817656675055681552) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 7822347324439237607470) (lf 14027432133) (lf 14027432133)) (node (lf 131956697825452) (lf 7305793433487435923464) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 117659959279768) (lf 3416479) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639541) (lf 7822176175558769311768) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 9372026966613175435342) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440148023) (lf 7305793435686459179020) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122608365592731) (lf 837759151492251678) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 7600896313666168111132) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978123) (lf 765696601867165722) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598973) (lf 137448483930126) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11476885643) (lf 3260711) (lf 137449960325156) (lf 11476885643)) (node (lf 837765199746654370) (lf 1135017068199903304) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99135164195684672269221896) (lf 9371909852132142661672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1826977) (lf 6051162634893771505672) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898505) (lf 3539285) (lf 909835981346619442) (lf 44531361898505)) (node (lf 11879686289) (lf 9371702673355143708688) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720590862) (lf 8043699249423435006004) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654084542638) (lf 9224470989938833129480) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1269787) (lf 774708755769425936) (lf 1269787) (lf 1269787)) (node (lf 67624059232307) (lf 7527055291976643887128) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832804037) (lf 9372081032898448162936) (lf 14832804037) (lf 14832804037)) (node (lf 9150697582724241866934) (lf 9224470992137856385036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 900812295390167080) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8043537107742221467678) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 90163309215777) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 765696602404110362) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 1138821) (lf 2105599) (lf 9002776804577094483994) (lf 1138821)) (node (lf 160532187676709) (lf 981877088682983464) (lf 160532187676709) (lf 160532187676709)) (node (lf 516145) (lf 7379508364282998194206) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 891802894830452772) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 24740957921293) (lf 3522857) (lf 7305676356389798494246) (lf 24740957921293)) (node (lf 26941055131685) (lf 1135019267223158860) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 7379481350381815316524) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 76974940848136) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072136) (lf 3359067) (lf 1098989367538040882) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 9150395787665754980368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448463) (lf 9298086853637220974644) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200477232) (lf 6272532573176966791180) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 6107144219) (lf 900809545336029200) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 7527082313574408159256) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104422856315822150) (lf 630578723279699976) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13872528070710259286072) (lf 693632411296284686) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 9224263834251578359834) (lf 9597689991)) (node (lf 100617059377319) (lf 837765199141748782) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 9150566932148176764958) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 1125993373518610465) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293082253) (lf 3391797) (lf 9224263840848648126502) (lf 95118293082253)) (node (lf 11879686285) (lf 1135024764781297750) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188956235) (lf 7822320301741961707564) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1876165) (lf 84671522357256) (lf 1876165) (lf 1876165))) (node (node (lf 18388238362) (lf 3309923) (lf 134153572876356) (lf 18388238362)) (node (lf 64325524299813) (lf 7526974227183351070744) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 9371909859828724056118) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 9224065668171392303116) (lf 2007283) (lf 2007283))) (node (node (lf 981871590655615114) (lf 900809545872900120) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9224227824150619963546) (lf 7822347312344609701912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 76969169657868) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 765690005334343694) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1188989885655154697) (lf 3522835) (lf 765702099962249252) (lf 1188989885655154697)) (node (lf 10920724719606218145828) (lf 1080962877555081268) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377247941) (lf 7895990182247599030312) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 1107993268392067105) (lf 8523603999) (lf 8523603999))) (node (node (lf 1215997190170869775) (lf 3293509) (lf 1125993373518676010) (lf 1215997190170869775)) (node (lf 11879702695) (lf 7379382255796850196496) (lf 11879702695) (lf 11879702695)) (node (lf 12249052440094493458444) (lf 7379508373079091216430) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175112397) (lf 7453250292487068925960) (lf 16175112397) (lf 16175112397))) (node (node (lf 10671562887) (lf 3408249) (lf 134153975529546) (lf 10671562887)) (node (lf 12819292327) (lf 8855148807692109463576) (lf 12819292327) (lf 12819292327)) (node (lf 8855378520966094717072) (lf 9371873840927309676616) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641074869) (lf 7453250294686092181516) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 927831143905607708) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9150296715071022415900) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 738678859104550926) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 107761669537806) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 7379454313395251101828) (lf 3490079) (lf 9224254832549881741348) (lf 7379454313395251101828)) (node (lf 1400875) (lf 927843788759089210) (lf 1400875) (lf 1400875)) (node (lf 963883583378350214) (lf 7600977385056530694184) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 761937) (lf 16509747233) (lf 761937) (lf 761937))) (node (node (lf 113811198828687) (lf 3391821) (lf 135251339690026) (lf 113811198828687)) (node (lf 3288703017) (lf 7526983229984559317008) (lf 3288703017) (lf 3288703017)) (node (lf 14832738445) (lf 9371765743541136310324) (lf 14832738445) (lf 14832738445)) (node (lf 16175128751) (lf 7453376393276635529224) (lf 16175128751) (lf 16175128751))) (node (node (lf 1261056277933719577) (lf 3359103) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416639145) (lf 6862963498122637312024) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9371909876321398472788) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 108861046964236) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1318945) (lf 963859941058854942) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 9371846795140289593372) (lf 8523341879) (lf 8523341879)) (node (lf 12765696389844770185242) (lf 1157533966220705818) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2089087) (lf 738675004639838234) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 891797393312727066) (lf 1335435)) (node (lf 125906229502117) (lf 1144006675268616232) (lf 125906229502117) (lf 125906229502117)) (node (lf 466993) (lf 8043618172535514284062) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 891803996489564198) (lf 8389369947) (lf 8389369947))) (node (node (lf 1206988891270283277) (lf 3309867) (lf 882796790993535014) (lf 1206988891270283277)) (node (lf 11068316686594672508964) (lf 1080977171206242382) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 972891882211819716) (lf 9371729710346070769708) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712289) (lf 6272532570977943535624) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015049) (lf 3318163) (lf 16509747250) (lf 97316511015049)) (node (lf 7717953587) (lf 7822320286348798918672) (lf 7717953587) (lf 7717953587)) (node (lf 14966972619) (lf 9150548929844295155764) (lf 14966972619) (lf 14966972619)) (node (lf 1974449) (lf 78074720927756) (lf 1974449) (lf 1974449))) (node (node (lf 50031738740763) (lf 963859940119330832) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 7379517368183718068248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384967) (lf 765686706262515720) (lf 14564384967) (lf 14564384967)) (node (lf 1153058410315284696) (lf 84671925010446) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1171591) (lf 3293453) (lf 135250265948186) (lf 1171591)) (node (lf 127005875364007) (lf 954858789453594670) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515681) (lf 9372062969021915398174) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 111061479538738) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 3350935) (lf 9224281855247157641254) (lf 112711552966797)) (node (lf 12684992653) (lf 1135026963804553306) (lf 12684992653) (lf 12684992653)) (node (lf 120410282221707) (lf 8043699245025388494892) (lf 120410282221707) (lf 120410282221707)) (node (lf 15369543845) (lf 738665109035188232) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957893) (lf 3375473) (lf 9224471022924181962820) (lf 12147957893)) (node (lf 12685058213) (lf 8855139800492854706200) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 9372080996614564446262) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1080953530968047640) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9371900836136794882072) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 891801246301208588) (lf 1777753) (lf 1777753)) (node (lf 114248065300118170422165562) (lf 93468018163726) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 92918464454791) (lf 3473689) (lf 93469494558756) (lf 92918464454791)) (node (lf 101716168335525) (lf 900819991971561526) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276696404100) (lf 7600869298665473605672) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967070879) (lf 13288874054) (lf 14967070879) (lf 14967070879))) (node (node (lf 96216999387275) (lf 3227975) (lf 9002893906963499352106) (lf 96216999387275)) (node (lf 105015105904783) (lf 7895891089861657165840) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 9371756733043346669614) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174915757) (lf 9224137723566407106568) (lf 16174915757) (lf 16174915757))) (node (node (lf 14429659271) (lf 3506553) (lf 9224471026222716846154) (lf 14429659271)) (node (lf 1515577) (lf 6346436649659320827928) (lf 1515577) (lf 1515577)) (node (lf 16309248215) (lf 9372062992111659581512) (lf 16309248215) (lf 16309248215)) (node (lf 9298276040563618382004) (lf 9224137725765430362124) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 86441664369572614550798350) (lf 1116982328255512604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 7600815248872875294748) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 909815644944941070) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 108861181181966) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 9597722763) (lf 3227941) (lf 9224263839749136498724) (lf 9597722763)) (node (lf 1342130966965354539) (lf 1080966176089964602) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1646665) (lf 9371864816135868874792) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 1157560360539963508) (lf 729121) (lf 729121))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 9224480015829785559082) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 9297870661063897497616) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139599) (lf 7527172400960118521908) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114652879) (lf 111059801817096) (lf 17114652879) (lf 17114652879))) (node (node (lf 1515673) (lf 3473791) (lf 1515673) (lf 1515673)) (node (lf 12416622745) (lf 7822194189957278826520) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 9372062999808240975958) (lf 16443482325) (lf 16443482325)) (node (lf 135805995245751) (lf 111060070252556) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270353) (lf 1134996726899245086) (lf 270353) (lf 270353)) (node (lf 12819325111) (lf 9150566931048665137180) (lf 12819325111) (lf 12819325111)) (node (lf 14832853147) (lf 10805788698) (lf 14832853147) (lf 14832853147)) (node (lf 14093889002893308837950) (lf 6272640667264605274138) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 11074084997) (lf 3416479) (lf 1107970178647736346) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 900814494413422636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1056817) (lf 8043681222930297585694) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 93461844148257) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720907) (lf 3506477) (lf 1098969576328544294) (lf 86321394720907)) (node (lf 97318390292621) (lf 963886879429279828) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819656) (lf 7822230229749414133804) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892581) (lf 7453124191697502322696) (lf 1892581) (lf 1892581))) (node (node (lf 114908697043081) (lf 3473761) (lf 1126035154961088562) (lf 114908697043081)) (node (lf 7718002739) (lf 9372062961325334003728) (lf 7718002739) (lf 7718002739)) (node (lf 13893165199) (lf 9372080995515052818484) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 6125012663782550487052) (lf 7986913395) (lf 7986913395))) (node (node (lf 120407194837147) (lf 734172511369134104) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9371765728147973521432) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384967) (lf 9127075848) (lf 14564384967) (lf 14564384967)) (node (lf 1153058410180837560) (lf 738668407570071566) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1630343) (lf 3293455) (lf 9224480007033692536858) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1116988376039227438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2105505) (lf 7600833269868454576168) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 141304022384690) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980976582794) (lf 3473729) (lf 9224471006431507546150) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 1144050655733727352) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860459298954) (lf 9371873825534146887724) (lf 119860459298954) (lf 119860459298954)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959))) (node (node (lf 14295474309) (lf 3506545) (lf 9076707920249398837318) (lf 14295474309)) (node (lf 1499191) (lf 6420178589958019465240) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 9298140900131284402234) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 6272640659568023879692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 734173611149213724) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 9372062965723380514840) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 17248124940) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229403) (lf 891790796242960398) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 92918464454789) (lf 3391773) (lf 909817289648783396) (lf 92918464454789)) (node (lf 97318121808009) (lf 963870386754863158) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762757857351) (lf 7822239234749645635624) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 13557047370) (lf 17114587343) (lf 17114587343))) (node (node (lf 113809185431687) (lf 3457353) (lf 108863060230186) (lf 113809185431687)) (node (lf 11745419407) (lf 6420169578360718196752) (lf 11745419407) (lf 11745419407)) (node (lf 14832738507) (lf 7822320302841473335342) (lf 14832738507) (lf 14832738507)) (node (lf 16980222125) (lf 1098953083654127624) (lf 16980222125) (lf 16980222125))) (node (node (lf 14429905055) (lf 3277179) (lf 9224480056511715786868) (lf 14429905055)) (node (lf 8120639543) (lf 7379454317788934766616) (lf 8120639543) (lf 8120639543)) (node (lf 16242131158) (lf 9150539936938691559502) (lf 16242131158) (lf 16242131158)) (node (lf 2023543) (lf 9395650572) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 783715955963707422) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 7822203199355556839452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711884953) (lf 1157562552718147598) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 9224281842053018107918) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10403045515) (lf 3162407) (lf 9224281854147646013476) (lf 10403045515)) (node (lf 102815948431499) (lf 963880282359513160) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933166964745) (lf 7896161319033439420456) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827033) (lf 1157562559697469558) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3539279) (lf 1098986069003108402) (lf 26939175854093)) (node (lf 11879702673) (lf 8043537100045640073232) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 9371846808334429126708) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654084739278) (lf 134149546344456) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 12416393353) (lf 734172510832263184) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 6715398552731947221016) (lf 16711622809) (lf 16711622809)) (node (lf 2007253) (lf 9372081016405773746266) (lf 2007253) (lf 2007253)) (node (lf 9372063017957968363734) (lf 134149814779916) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1319057) (lf 810740302842593320) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 9372062967922403770396) (lf 12819292335) (lf 12819292335)) (node (lf 14967070875) (lf 1107974029354909722) (lf 14967070875) (lf 14967070875)) (node (lf 17114783967) (lf 91269800181786) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 13221601413) (lf 3547567) (lf 9002893898167406329882) (lf 13221601413)) (node (lf 1324087980348211239) (lf 1080958479508570156) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 7896161313535881281566) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 11408850977) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093899) (lf 3195187) (lf 107763280150566) (lf 112710479093899)) (node (lf 11611234469) (lf 1144030864524427348) (lf 11611234469) (lf 11611234469)) (node (lf 58829174317131) (lf 7600896322462261133356) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892515) (lf 9224011622776840503304) (lf 1892515) (lf 1892515))) (node (node (lf 7674638256168252850316) (lf 3162467) (lf 9076689904751377694788) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 6346382606463792283672) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465229) (lf 9298077847537477845046) (lf 5436465229) (lf 5436465229)) (node (lf 7986896947) (lf 7305604284502109274124) (lf 7986896947) (lf 7986896947))) (node (node (lf 102815008776331) (lf 783715955561054232) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001260044443) (lf 9371846792941266337816) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1157560353292206088) (lf 1827031) (lf 1827031)) (node (lf 68727732068411) (lf 6272640660667535507470) (lf 68727732068411) (lf 68727732068411)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 22542605918217) (lf 900818892459933748) (lf 22542605918217) (lf 22542605918217)) (node (lf 178125984563269) (lf 7379481348182792060968) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604055) (lf 13153894433) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603766799) (lf 3178821) (lf 909820588183666730) (lf 25840603766799)) (node (lf 11142112670088899641358) (lf 6346364587667236257808) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458688581) (lf 9371909854331165917228) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266859) (lf 9224119709167897591816) (lf 8255266859) (lf 8255266859))) (node (node (lf 116558702772356) (lf 3309941) (lf 137452242026566) (lf 116558702772356)) (node (lf 65425170161715) (lf 7526983234382605828120) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027432081) (lf 9372080998813587701818) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914386186381) (lf 819744752848519196) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 6641539521041959993372) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 725164211931660302) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 1107963581577969678) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 1125990074983792676) (lf 110512261177481)) (node (lf 792726454291169416) (lf 1135007172595253302) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118211393167559) (lf 7600959370658021179432) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1157559258209747018) (lf 778329) (lf 778329))) (node (node (lf 96217938911371) (lf 3195211) (lf 9002920928561263624234) (lf 96217938911371)) (node (lf 3288719405) (lf 6346391609265000529936) (lf 3288719405) (lf 3288719405)) (node (lf 14027432077) (lf 8043735274921919152174) (lf 14027432077) (lf 14027432077)) (node (lf 138554572898476) (lf 7453367386077380771848) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 117659959230598) (lf 3441021) (lf 117659959230598) (lf 117659959230598)) (node (lf 3825541145) (lf 7895963151853741735960) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122756) (lf 9298276019115222040654) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 69826975031351) (lf 7453367388276404027404) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095695) (lf 900809546275553310) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 8043618171436002656284) (lf 4228341791) (lf 4228341791)) (node (lf 51133398212635) (lf 84665751052314) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549853) (lf 9076897040647423164430) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13624369291) (lf 3309863) (lf 9224471005331995918372) (lf 13624369291)) (node (lf 783720904639398026) (lf 1144024267454660680) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12101460473106039095304) (lf 9372026945722454507560) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810649) (lf 6124949611188743929864) (lf 1810649) (lf 1810649))) (node (node (lf 44533509398537) (lf 3359063) (lf 13288128562) (lf 44533509398537)) (node (lf 16174686381) (lf 7379472327789397770256) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 9371864822732938641460) (lf 114912858300615) (lf 114912858300615)) (node (lf 139653413453998) (lf 9224479997138087886856) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 2080612379) (lf 783715955024183312) (lf 2080612379) (lf 2080612379)) (node (lf 67624059232299) (lf 7600842268271616311320) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443482325) (lf 88520082333708) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957162926262) (lf 9224479999337111142412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 918826693899681832) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 16846119115) (lf 882795691481792545) (lf 16846119115) (lf 16846119115)) (node (lf 1056895) (lf 7231889373497756303386) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 1335429) (lf 2105597) (lf 9076563780872066908186) (lf 1335429)) (node (lf 99517413531813) (lf 1080956280485314600) (lf 99517413531813) (lf 99517413531813)) (node (lf 516129) (lf 8043591150937750011934) (lf 516129) (lf 516129)) (node (lf 1810525) (lf 11006148641) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3162411) (lf 7453250308979743342630) (lf 42333143965709)) (node (lf 33538124898341) (lf 1144026466477916236) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502125705) (lf 7527055302971760164908) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 9002641686692668473352) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849055752) (lf 3391835) (lf 1107996566926999602) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 9371765723749927010320) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 9371873829932193398836) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200477232) (lf 639588116256112652) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50031738724379) (lf 918823943845543952) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949035) (lf 7600869289869380583448) (lf 67623924949035) (lf 67623924949035)) (node (lf 1540282755513507910) (lf 1157502079175065608) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 13872528070710125068344) (lf 7231817309306648477710) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 1122439) (lf 3326217) (lf 111061009776666) (lf 1122439)) (node (lf 96218610196615) (lf 900815593925050414) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548449) (lf 9298140884738121613342) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 108856349179937) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479126669) (lf 3424565) (lf 111061815083046) (lf 112710479126669)) (node (lf 103915460010125) (lf 1144031964036055126) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972619) (lf 9371846803936382615596) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876133) (lf 9224065665972369047560) (lf 1876133) (lf 1876133))) (node (node (lf 10537345157) (lf 3342691) (lf 135253084520516) (lf 10537345157)) (node (lf 11363716799950966136882) (lf 7600761203478323494936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965261) (lf 9298140897932261146678) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 6125057699778824273932) (lf 16846348531) (lf 16846348531))) (node (node (lf 981886983952629915) (lf 954852741401444376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126003273486385306) (lf 7896134288639582126104) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14967038151) (lf 76974471397388) (lf 14967038151) (lf 14967038151)) (node (lf 67627683373115) (lf 7231889366900686536718) (lf 67627683373115) (lf 67627683373115)))) (node (node (node (lf 1188989886728896521) (lf 3375385) (lf 7231889378995314442276) (lf 1188989886728896521)) (node (lf 10920724719606218145800) (lf 1116991674574110772) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026937276964864197) (lf 9371729708147047514152) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070935) (lf 1107993271278157892) (lf 14967070935) (lf 14967070935))) (node (node (lf 1216014783430656015) (lf 3342661) (lf 7305793452179133595690) (lf 1216014783430656015)) (node (lf 11879702671) (lf 7526956208386795044880) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493409292) (lf 7527082325669036064814) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175112365) (lf 93467615510536) (lf 16175112365) (lf 16175112365))) (node (node (lf 12282224793) (lf 3424633) (lf 135253487173706) (lf 12282224793)) (node (lf 16577454263) (lf 9150296712871999160344) (lf 16577454263) (lf 16577454263)) (node (lf 14698602709) (lf 9371900862525073948744) (lf 14698602709) (lf 14698602709)) (node (lf 139104664330421) (lf 93467883945996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 954852741669879836) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 9297870667660967264284) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 88520215904270) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 9002893891570336563214) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7379454317793297612932) (lf 3522847) (lf 7453376408669798318116) (lf 7379454317793297612932)) (node (lf 32438747504683) (lf 954865386523361338) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177416278150) (lf 7822338313941447966760) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 761889) (lf 17248993398) (lf 761889) (lf 761889))) (node (node (lf 6420178585566483398790) (lf 3440973) (lf 137450362978346) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 7600770206279531741200) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 7527109350565335220276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 108860778528776) (lf 17114734799) (lf 17114734799))) (node (node (lf 10330573028833030774792) (lf 3383707) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639129) (lf 7379472332187444281368) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 9372026969911710318676) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 9002902897670079692812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 981874339568369694) (lf 270367) (lf 270367)) (node (lf 4228243487) (lf 8043699236229295472668) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357895706) (lf 909811792090505242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889002893577470014) (lf 7231862351899992031258) (lf 14093889002893577470014) (lf 14093889002893577470014))))) (node (node (node (node (lf 89069703970948) (lf 3252619) (lf 909811792090644506) (lf 89069703970948)) (node (lf 6641602578041397330052) (lf 783720904101576748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 466977) (lf 9371783745845017919518) (lf 466977) (lf 466977)) (node (lf 6241869853) (lf 909818394999078950) (lf 6241869853) (lf 6241869853))) (node (node (lf 1207006483456327693) (lf 3326251) (lf 891803990382493734) (lf 1207006483456327693)) (node (lf 11068316686594672508940) (lf 1117005968225271886) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7969930299079227113608) (lf 7379508371979579588652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 639585917232857096) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697059465) (lf 3375457) (lf 16778215474) (lf 114908697059465)) (node (lf 3959873587) (lf 9371846788543219826704) (lf 3959873587) (lf 3959873587)) (node (lf 122609439694991) (lf 9371909858729212428340) (lf 122609439694991) (lf 122609439694991)) (node (lf 16174948529) (lf 9002650696090946486284) (lf 16174948529) (lf 16174948529))) (node (node (lf 6107389979) (lf 981874338628845584) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 7527091320773662916632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577667287) (lf 74770146402312) (lf 16577667287) (lf 16577667287)) (node (lf 1153058410315284664) (lf 9076491716680959082510) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 137449289236506) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 963865988708352046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 2105529) (lf 9372080983420424912926) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 1318962) (lf 16980353181) (lf 16980353181))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 134151559610406) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1144034163059310682) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593524939) (lf 9371864818334892130348) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023655) (lf 7305649318299359805448) (lf 2023655) (lf 2023655))) (node (node (lf 14295441541) (lf 3441009) (lf 9224480030123436720196) (lf 14295441541)) (node (lf 16443220149) (lf 9297861658262689251352) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 8043699252721969889338) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 7453223273088327909388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478020867438799962124) (lf 1116982327987077144) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 9298122867041077215256) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 909815644810723340) (lf 5973401685) (lf 5973401685)) (node (lf 114248139087094465260372026) (lf 9002776797980024717326) (lf 114248139087094465260372026) (lf 114248139087094465260372026)))) (node (node (node (lf 110510650499207) (lf 3490073) (lf 9224137738959569895460) (lf 110510650499207)) (node (lf 92919941079177) (lf 918834390481076278) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839556) (lf 7822230227550390878248) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967038159) (lf 17248600134) (lf 14967038159) (lf 14967038159))) (node (node (lf 113809185431691) (lf 3260743) (lf 9076680883258471776298) (lf 113809185431691)) (node (lf 12819226795) (lf 8043465042451602014224) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849541) (lf 7822257252446690033710) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980418765) (lf 882780298319118344) (lf 16980418765) (lf 16980418765))) (node (node (lf 14429905049) (lf 3187075) (lf 9224480033421971603530) (lf 14429905049)) (node (lf 3825655861) (lf 6420223625954293252120) (lf 3825655861) (lf 3825655861)) (node (lf 14631485652) (lf 9372081006510169096264) (lf 14631485652) (lf 14631485652)) (node (lf 9150688575524852891828) (lf 882782497342373900) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613844549646) (lf 1144003926019784732) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12684992669) (lf 8043537106642709839900) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 10805690382) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10403029131) (lf 3260709) (lf 111061680865316) (lf 10403029131)) (node (lf 1342130966965370923) (lf 1116994973108994106) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535120453701) (lf 7896134297435675148328) (lf 44535120453701) (lf 44535120453701)) (node (lf 663585) (lf 1126034058066739316) (lf 663585) (lf 663585))) (node (node (lf 7600842271574514024582) (lf 3408207) (lf 891820483057057842) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 7379454313390888255504) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 7600959377255090946100) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114652847) (lf 9002920909869565952008) (lf 17114652847) (lf 17114652847))) (node (node (lf 1777817) (lf 3506559) (lf 1777817) (lf 1777817)) (node (lf 16711622837) (lf 7895981166252251250712) (lf 16711622837) (lf 16711622837)) (node (lf 1810645) (lf 9372081014206750490710) (lf 1810645) (lf 1810645)) (node (lf 140204310323415) (lf 9002920912068589207564) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1319071) (lf 1144003926154002462) (lf 1319071) (lf 1319071)) (node (lf 12819325103) (lf 9298140883638609985564) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 10335821850) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114816759) (lf 747682203894595610) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 13221568645) (lf 3449251) (lf 1125984577425653786) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788214909369626001440) (lf 9371846796239801221150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 93467145814058) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743115) (lf 3522861) (lf 1107976775717503014) (lf 95117487743115)) (node (lf 11879686315) (lf 1080980469741125716) (lf 11879686315) (lf 11879686315)) (node (lf 972891882211803272) (lf 9371756731943835041836) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990885) (lf 78074452492296) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559497) (lf 3490145) (lf 7453376426261984362564) (lf 114910844559497)) (node (lf 11289920815357227335731) (lf 9372080975723843518480) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14966972559) (lf 8043618185729653817398) (lf 14966972559) (lf 14966972559)) (node (lf 8255348851) (lf 6272586616372495335436) (lf 8255348851) (lf 8255348851))) (node (node (lf 102814874558603) (lf 734173610880778264) (lf 102814874558603) (lf 102814874558603)) (node (lf 105015911211163) (lf 7527172385566955733016) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577667287) (lf 10805641224) (lf 16577667287) (lf 16577667287)) (node (lf 2056315) (lf 7231862345302922264590) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3375377) (lf 6272640672762163413028) (lf 13356032135)) (node (lf 1384489) (lf 1144009973803499566) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 7822194198753371848744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 891820483057057825) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 9224480013630762303526) (lf 7527046286980775231620)) (node (lf 34637770743847) (lf 1144052854756982908) (lf 34637770743847) (lf 34637770743847)) (node (lf 119860593516682) (lf 8043735273822407524396) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577781927) (lf 747672308289945608) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295670941) (lf 3539313) (lf 9224281872839343685702) (lf 14295670941)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 9371927876426256826426) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681396) (lf 747674507313201164) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537361549) (lf 756694358065217564) (lf 10537361549) (lf 10537361549)) (node (lf 4094074909) (lf 9372080980121890029592) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157559254048997388) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229371) (lf 909805195020877838) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 110510650499205) (lf 3473693) (lf 11006263332) (lf 110510650499205)) (node (lf 101716168319113) (lf 981884785264377910) (lf 101716168319113) (lf 101716168319113)) (node (lf 179225630408775) (lf 9371765736944066543656) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 17248632906) (lf 14966972575) (lf 14966972575))) (node (node (lf 96217938927759) (lf 3490121) (lf 9076689890457726533674) (lf 96217938927759)) (node (lf 12819226767) (lf 7379400270195359711248) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849485) (lf 9371846805035894243374) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573095116) (lf 1107960283043086344) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 100066162573446) (lf 3375485) (lf 100066162573446) (lf 100066162573446)) (node (lf 3825639465) (lf 7527028270378879615000) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1098955282677383180) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 105014032031887) (lf 810737553727979550) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 9150562459341049888920) (lf 738675003700289562) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245757) (lf 134149948997646) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11476787339) (lf 3211559) (lf 134151425392676) (lf 11476787339)) (node (lf 102816082649227) (lf 981894680869027912) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535120437257) (lf 8043735271623384268840) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827025) (lf 5239505895649074839560) (lf 1827025) (lf 1827025))) (node (node (lf 44531361898509) (lf 3391829) (lf 1107993268392067122) (lf 44531361898509)) (node (lf 16174686383) (lf 8855193839290336739344) (lf 16174686383) (lf 16174686383)) (node (lf 52232104501263) (lf 7600977391653600460852) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654084739246) (lf 135249057988616) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14563877001) (lf 734173610343907344) (lf 14563877001) (lf 14563877001)) (node (lf 9150418326558640242840) (lf 6862972505321892069400) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368581) (lf 9372063014101892137072) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957968363702) (lf 135249326424076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 819747502097350696) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 9372080982320913285148) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 747687700647411745) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114783935) (lf 9076545766473557393434) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1351813) (lf 3383707) (lf 9224254827052323602458) (lf 1351813)) (node (lf 161631296618535) (lf 1116987276527599660) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564833) (lf 8043735266125826129950) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 11409825834) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835723) (lf 3277107) (lf 9224254833649393369126) (lf 112711552835723)) (node (lf 12684992683) (lf 981902377450422358) (lf 12684992683) (lf 12684992683)) (node (lf 58829979639883) (lf 7822257251347178405932) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990819) (lf 6125012661583527231496) (lf 1990819) (lf 1990819))) (node (node (lf 7674638256168252850312) (lf 3195235) (lf 9224263857341322543172) (lf 7674638256168252850312)) (node (lf 64325524299827) (lf 6420169582758764707864) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 9371864823832450269238) (lf 5436465225) (lf 5436465225)) (node (lf 8255332403) (lf 84671790792716) (lf 8255332403) (lf 8255332403))) (node (node (lf 120407194820747) (lf 810737553325326360) (lf 120407194820747) (lf 120407194820747)) (node (lf 855787295844155546) (lf 7600977376260437671960) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577650887) (lf 725157614727577612) (lf 16577650887) (lf 16577650887)) (node (lf 68727732002875) (lf 747675606824828942) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 40134926016521) (lf 3490065) (lf 7453232293481722200100) (lf 40134926016521)) (node (lf 26940786663433) (lf 918833290969448500) (lf 26940786663433) (lf 26940786663433)) (node (lf 178126521434181) (lf 7527055300772736909352) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054815) (lf 13154656324) (lf 6376054815) (lf 6376054815))) (node (node (lf 43432789811215) (lf 3195205) (lf 11408916522) (lf 43432789811215)) (node (lf 97318524510375) (lf 6420151563962208682000) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 9372026947921477763116) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 765686706799460360) (lf 7181262891) (lf 7181262891))) (node (node (lf 116560313417880) (lf 3252619) (lf 9076897071433748742214) (lf 116560313417880)) (node (lf 65424633258023) (lf 7600770210677578252312) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 7600977402648716738632) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 765688905822715916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572230797) (lf 837759151358033948) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 6862900449926877265948) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 693632416597884942) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 1125977980355887118) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 7305793448880598712356) (lf 110512261243017)) (node (lf 828755251310133384) (lf 1144014371850010678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127007486189767) (lf 7822320299542938452008) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 1126010965704917025) (lf 778321) (lf 778321))) (node (node (lf 113810124955787) (lf 3244363) (lf 9076707904856236048426) (lf 113810124955787)) (node (lf 3288719401) (lf 6641539514444890226704) (lf 3288719401) (lf 3288719401)) (node (lf 14832738501) (lf 9371900848231422787630) (lf 14832738501) (lf 14832738501)) (node (lf 138553767592108) (lf 107761266884616) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 117659959279750) (lf 3473789) (lf 117659959279750) (lf 117659959279750)) (node (lf 8120639529) (lf 9371702677753190219800) (lf 8120639529) (lf 8120639529)) (node (lf 1531287651155116117) (lf 9372062995410194464846) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13798732086116386258998) (lf 9002893890470824935436) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14966579343) (lf 918823944785068062) (lf 14966579343) (lf 14966579343)) (node (lf 8523341883) (lf 9371783744745506291740) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195851) (lf 84671052791834) (lf 67626341195851) (lf 67626341195851)) (node (lf 16980549821) (lf 9224470993237368012814) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13624500363) (lf 3326247) (lf 9224480012531250675748) (lf 13624500363)) (node (lf 837764100167843978) (lf 954875282128011340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614661) (lf 9372062974519473537064) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 6272523563778688778248) (lf 1810641) (lf 1810641))) (node (node (lf 82208726765350394861289480) (lf 3408215) (lf 1098987168514752562) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 7379481334988652527632) (lf 11879653521) (lf 11879653521)) (node (lf 14027448523) (lf 7822347327737772490804) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 5682236762817187397644) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 810737552788455440) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 7822203197156533583896) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443416773) (lf 2105377) (lf 16443416773) (lf 16443416773)) (node (lf 9372058511608756486326) (lf 6051225688587089690638) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078370853) (lf 927833893154439208) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 8043555122140730982430) (lf 17114325151) (lf 17114325151)) (node (lf 14698504347) (lf 882795697723179044) (lf 14698504347) (lf 14698504347)) (node (lf 1056893) (lf 7305676349792728727578) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 1138823) (lf 2105593) (lf 9224137733462011756570) (lf 1138823)) (node (lf 95119098552453) (lf 1116985077504344104) (lf 95119098552453) (lf 95119098552453)) (node (lf 1056831) (lf 8043600158137004769310) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 17248321572) (lf 6241869909) (lf 6241869909))) (node (node (lf 42334217707533) (lf 3195179) (lf 93469628776486) (lf 42334217707533)) (node (lf 24741897609229) (lf 963883580894396494) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 7600842279266732589100) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 5682236760618164142088) (lf 1777825) (lf 1777825))) (node (node (lf 79724190736521) (lf 3440987) (lf 1126010965704917042) (lf 79724190736521)) (node (lf 3691421747) (lf 7527172381168909221904) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 8043735278220454035508) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200477232) (lf 7305550241306580729868) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 3959676955) (lf 927831143100301328) (lf 3959676955) (lf 3959676955)) (node (lf 67623924949019) (lf 7822230218754297856024) (lf 67623924949019) (lf 67623924949019)) (node (lf 1540295950055702615) (lf 725157614459142152) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 136905775554777) (lf 7305604285601620901902) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 9224281848650087874586) (lf 11208302727)) (node (lf 127004935774343) (lf 918829992434565166) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105533) (lf 9371927861033094037534) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 108860308766770) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3359035) (lf 9002920926362240368678) (lf 112711552868493)) (node (lf 12684992677) (lf 1080983768276009050) (lf 12684992677) (lf 12684992677)) (node (lf 120410416455883) (lf 7600977387255553949740) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845))) (node (node (lf 12147990681) (lf 3359083) (lf 137452107808836) (lf 12147990681)) (node (lf 11363716799950966136868) (lf 7895909108658213191704) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 9372026953419035902006) (lf 5436448785) (lf 5436448785)) (node (lf 2023667) (lf 6272631652368769122316) (lf 2023667) (lf 2023667))) (node (node (lf 981886983818403978) (lf 963859940656201752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1126004372998013082) (lf 9371873814539030609944) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577716439) (lf 882794047046451212) (lf 16577716439) (lf 16577716439)) (node (lf 67627146502203) (lf 7305676343195658960910) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 1188989886728962057) (lf 3408153) (lf 7305676355290286866468) (lf 1188989886728962057)) (node (lf 10920724719606218129416) (lf 1144013272338382900) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 954875284611965060) (lf 7379508369780556333096) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070927) (lf 909835981346619425) (lf 14967070927) (lf 14967070927))) (node (node (lf 1216014783430770703) (lf 3162439) (lf 7453367404769078444074) (lf 1216014783430770703)) (node (lf 96218744414351) (lf 7600743184681767469072) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 7600869301964008489006) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517069) (lf 9002776794681489833992) (lf 16980517069) (lf 16980517069))) (node (node (lf 14429708441) (lf 3449251) (lf 137452510462026) (lf 14429708441)) (node (lf 16577388711) (lf 9297870665461944008728) (lf 16577388711) (lf 16577388711)) (node (lf 16309215445) (lf 9298122893429356281928) (lf 16309215445) (lf 16309215445)) (node (lf 9298276040563618513108) (lf 9002776796880513089548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960966121102983182) (lf 963859940924637212) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12685058221) (lf 9371657643955939688476) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 882794047180668942) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 9076680867865308987406) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 7379454317793767399558) (lf 3178789) (lf 108862657576996) (lf 7379454317793767399558)) (node (lf 1342104577880981547) (lf 963872585778118714) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035945575462789254) (lf 7896125290236420390952) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 729169) (lf 17249026170) (lf 729169) (lf 729169))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 9076897056040585953322) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 7822131135164449013776) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 7600896326860307644468) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 9002902895471056437256) (lf 17114734767) (lf 17114734767))) (node (node (lf 10330573028833030774792) (lf 3408255) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 7527046284777389129752) (lf 16711622839) (lf 16711622839)) (node (lf 1777877) (lf 9372081013107238862932) (lf 1777877) (lf 1777877)) (node (lf 136905775308983) (lf 9076689873965052117004) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 1080953531370700830) (lf 270365) (lf 270365)) (node (lf 8523341871) (lf 9298122869240100470812) (lf 8523341871) (lf 8523341871)) (node (lf 14832853195) (lf 909815645750247450) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711704186634616894) (lf 90170288537626) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 10335174682) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 819749701120606252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1056825) (lf 7527172388865490616350) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 11140382753) (lf 6241820749) (lf 6241820749))) (node (node (lf 1207006484530069517) (lf 3391789) (lf 909818389160411174) (lf 1207006484530069517)) (node (lf 11068316686594672459788) (lf 1135020366734786638) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 936859236700815496) (lf 7527082324569524437036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 942187) (lf 7231763262812585050120) (lf 942187) (lf 942187))) (node (node (lf 114910844559503) (lf 3408225) (lf 1108019656671526962) (lf 114910844559503)) (node (lf 63225878470707) (lf 9298122862643030704144) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893197967) (lf 9372026952319524274228) (lf 13893197967) (lf 13893197967)) (node (lf 16174948529) (lf 9076437672385918910476) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421711769739) (lf 1080953530431176720) (lf 87421711769739) (lf 87421711769739)) (node (lf 103916399583387) (lf 7600878297068635340824) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777879) (lf 74775448141832) (lf 1777879) (lf 1777879)) (node (lf 9445854497302812229816) (lf 9224065669270903930894) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 9076897047244492931098) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 981880387217866798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1450145) (lf 7379472340983537303592) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 2105394) (lf 1826911) (lf 1826911))) (node (node (lf 7526974222789667537028) (lf 3408193) (lf 135251071254566) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1117024659922944112) (lf 1433647) (lf 1433647)) (node (lf 981897982156300426) (lf 7822347323339725979692) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1892551) (lf 7453223270889304653832) (lf 1892551) (lf 1892551))) (node (node (lf 14295670937) (lf 3457393) (lf 111063962566726) (lf 14295670937)) (node (lf 16443154597) (lf 6198817661073102192664) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 9371900854828492554298) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 90169349013516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 1134996726496591896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 9371909843336049639448) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 9395511308) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 9224137726864941989902) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 110511187370119) (lf 3522841) (lf 882795691481907236) (lf 110511187370119)) (node (lf 97318121824393) (lf 927841589735833654) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 7896017203845363302440) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1157559257941311558) (lf 17114587351) (lf 17114587351))) (node (node (lf 87420906365063) (lf 3293511) (lf 9224254835848416624682) (lf 87420906365063)) (node (lf 11745452175) (lf 9297843639466133225488) (lf 11745452175) (lf 11745452175)) (node (lf 13758980293) (lf 7527172397661583638574) (lf 13758980293) (lf 13758980293)) (node (lf 16980418733) (lf 909801896485994504) (lf 16980418733) (lf 16980418733))) (node (node (lf 12282224775) (lf 3219847) (lf 137455329034356) (lf 12282224775)) (node (lf 3825655849) (lf 6641584554839210524696) (lf 3825655849) (lf 3825655849)) (node (lf 16242098388) (lf 9372062994310682837068) (lf 16242098388) (lf 16242098388)) (node (lf 9298262528114529304756) (lf 891789696731332620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579279) (lf 756694358199435294) (lf 10671579279) (lf 10671579279)) (node (lf 16980091053) (lf 7379472334386467536924) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 17248141326) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 111060204470286) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11476770955) (lf 3309861) (lf 9002920925262728740900) (lf 11476770955)) (node (lf 102816082665643) (lf 1135009371618508858) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 9150512894450206359592) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194915959185433296928) (lf 1157562559563251828) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3457359) (lf 909834881834975282) (lf 1187857)) (node (lf 11879702701) (lf 7527028265980833103888) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 7822320306140008218676) (lf 52232104534087) (lf 52232104534087)) (node (lf 15503843503) (lf 9076707886164538376200) (lf 15503843503) (lf 15503843503))) (node (node (lf 14563877001) (lf 3539327) (lf 14563877001) (lf 14563877001)) (node (lf 12416524441) (lf 9371720692151699734552) (lf 12416524441) (lf 12416524441)) (node (lf 16443416773) (lf 9372026973210245202010) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 9076707888363561631756) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 774711505823563816) (lf 1319069) (lf 1319069)) (node (lf 12819325087) (lf 9371927859933582409756) (lf 12819325087) (lf 12819325087)) (node (lf 14967070923) (lf 17248239642) (lf 14967070923) (lf 14967070923)) (node (lf 17114816735) (lf 7231871359099246788634) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 1155205) (lf 3482023) (lf 7305793443383040573466) (lf 1155205)) (node (lf 1368103) (lf 927836092177694764) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 8043699237328807100446) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 882798996258062378) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3457327) (lf 1125991174495420454) (lf 112709673787531)) (node (lf 103915460059301) (lf 1117009266760155220) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 1876131) (lf 9002650693891923230728) (lf 1876131) (lf 1876131))) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 108864805060676) (lf 6493974569610265067656)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 9297996782744185028662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 693631311784656908) (lf 7852679219) (lf 7852679219))) (node (node (lf 120407060603019) (lf 756694357796782104) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001528610987) (lf 7600959361861928157208) (lf 138001528610987) (lf 138001528610987)) (node (lf 14967038151) (lf 17248092168) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 7305649321597894688782) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1122313) (lf 3408145) (lf 747687701452734500) (lf 1122313)) (node (lf 26940786663461) (lf 819754099167117364) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 7895981175048344272936) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 891820489163980868) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046286980976582788) (lf 3522881) (lf 882798990016790570) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 5756068777307456864272) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 7453232278088559411208) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295670917) (lf 3178869) (lf 134153707094086) (lf 14295670917)) (node (lf 65424767508531) (lf 6862900447727854010392) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 9372026955618059157562) (lf 14027432137) (lf 14027432137)) (node (lf 13724918087124272185396) (lf 7231871351402665394188) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12684861595) (lf 774708756574732316) (lf 12684861595) (lf 12684861595)) (node (lf 8389107765) (lf 6346391615862070296604) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 1107962482805096460) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 9529868302) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 92919001391241) (lf 3490077) (lf 1098968476816916516) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 1080963977066709046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 179226167279687) (lf 8043618178033072422952) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587295) (lf 1098989367538040865) (lf 17114587295) (lf 17114587295))) (node (node (lf 113810124972175) (lf 3539273) (lf 9224263843047671382058) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 7600761199080276983824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 7822338317239982850094) (lf 13758980237) (lf 13758980237)) (node (lf 138554573095084) (lf 1125974681821003784) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 117658348617862) (lf 3391869) (lf 117658348617862) (lf 117658348617862)) (node (lf 3825639449) (lf 7600815246673852039192) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 9371900865823608832078) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 1125976880844259340) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122606218076303) (lf 819744752982736926) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 9150395794262824747036) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 747686059164614682) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 135249460641806) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13624270987) (lf 3227943) (lf 135250937036836) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 1080973872671359048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 9371900844932887904296) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105567) (lf 5682227753418909384712) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854089) (lf 3424597) (lf 1126007667169984562) (lf 26939175854089)) (node (lf 11879686313) (lf 9297915697060171284496) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720623630) (lf 7822338320538517733428) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 131956832059566) (lf 137448081276936) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14564139161) (lf 756694357259911184) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 7379481339386699038744) (lf 1531963) (lf 1531963)) (node (lf 16443449557) (lf 9372081028500401651824) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968232630) (lf 137448349712396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368227) (lf 837761900606865448) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 7379454321087469649950) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 765702099425329185) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 9224119719063502241818) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1613957) (lf 3178761) (lf 108861986488346) (lf 1613957)) (node (lf 161631833489447) (lf 1144008874291871788) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105535) (lf 8043744273325080887326) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 17248370730) (lf 16980353243) (lf 16980353243))) (node (node (lf 95117487743109) (lf 3309875) (lf 108862791794726) (lf 95117487743109)) (node (lf 11611234445) (lf 1080981569252753494) (lf 11611234445) (lf 11611234445)) (node (lf 1486237360290627659) (lf 7527172396562072010796) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 133056343867554) (lf 6272586614173472079880) (lf 133056343867554) (lf 133056343867554))) (node (node (lf 7674638256168252833928) (lf 3228003) (lf 111063828348996) (lf 7674638256168252833928)) (node (lf 64324987412517) (lf 6862891440528599253016) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 9150512902146787754038) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 9002704739286475030540) (lf 16577896691) (lf 16577896691))) (node (node (lf 120409073901723) (lf 819744752580083736) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261226) (lf 7896125281440327368728) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1761479) (lf 693631310643806220) (lf 1761479) (lf 1761479)) (node (lf 68727731871803) (lf 91268994875406) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926082057) (lf 3522833) (lf 91270471270436) (lf 40134926082057)) (node (lf 31338833174537) (lf 927840490224205876) (lf 31338833174537) (lf 31338833174537)) (node (lf 178126521466949) (lf 7600842277067709333544) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604047) (lf 13154394180) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863553039) (lf 3227973) (lf 1098971775351799850) (lf 43433863553039)) (node (lf 97318524510351) (lf 6641512492847125954576) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 9372062976718496792620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630370142498668586) (lf 7231889363602151653384) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 116560313385092) (lf 3277175) (lf 9224471024023693590598) (lf 116560313385092)) (node (lf 12416639143) (lf 7895918115857467949080) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 7822338331533634011208) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 7231889365801174908940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 900809546141335580) (lf 12684861581) (lf 12684861581)) (node (lf 12685107381) (lf 7600770212876601507868) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1157509776159227918) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 7305793436785970806798) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 6198790635083801870468) (lf 3440927) (lf 7453367401470543560740) (lf 6198790635083801870468)) (node (lf 828759099802173576) (lf 900822190994817082) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113812943986823) (lf 8855337967672552390696) (lf 113812943986823) (lf 113812943986823)) (node (lf 778273) (lf 16375881844) (lf 778273) (lf 778273))) (node (node (lf 113810124955783) (lf 3293515) (lf 9224281857446180896810) (lf 113810124955783)) (node (lf 3288719377) (lf 6862900443329807499280) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 9372026949020989390894) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734823) (lf 9076680864566774104072) (lf 17114734823) (lf 17114734823))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 6420241640352802766872) (lf 8120639513) (lf 8120639513)) (node (lf 1531287651155091524) (lf 9372081009808703979598) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 136905775538359) (lf 9224254819355742208012) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966841503) (lf 927831144039825438) (lf 14966841503) (lf 14966841503)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 67626072629275) (lf 1157532866709061658) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980353213) (lf 9224480000436622770190) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7453250302387237781643) (lf 3424553) (lf 765703199473877030) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 981896879892283468) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119310502125765) (lf 9372080988917983051816) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 630578717978099720) (lf 2105565) (lf 2105565))) (node (node (lf 82209907356971112272592904) (lf 3424599) (lf 1126008766681628722) (lf 82209907356971112272592904)) (node (lf 16174686377) (lf 7600842263873569800208) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 8043708256622689763380) (lf 114912858300559) (lf 114912858300559)) (node (lf 202318730371152) (lf 6051171644292049518604) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 50029859676187) (lf 819744752043212816) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 9371729699350954491928) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 141303619682337) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 6125012664882062114830) (lf 2039929) (lf 2039929))) (node (node (lf 160531650773029) (lf 954855490918711336) (lf 160531650773029) (lf 160531650773029)) (node (lf 516157) (lf 7379481342685233922078) (lf 516157) (lf 516157)) (node (lf 16846119067) (lf 882795695575695396) (lf 16846119067) (lf 16846119067)) (node (lf 1056889) (lf 7453250302382673575962) (lf 1056889) (lf 1056889)))))))
set_option maxRecDepth 524288 in
private def p36306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7410a52778672475a8b2c69122ca12826a7c809100a4a3c93b8317100a202436d82811006201c6a78d511cc21cb494c92490d46381c93d8e40a533201493b88090db6082c9245277900a200c4038d4f1aa233ec9499276a52f00b40065295887649e40ff52938d424922948c85312b2211a947c6a10da9234e40b892e8ea324c4469474b8ea21a543a5528d80960032945c431085a096412f801322f1499e0f4926712594a2640d8882a50f1a9c942c01f08994a0e019800ca503005c006527f838649f603d800ca4eb041441c9267902a34ae42481649a53026c0064d2788ae348e21e8ce3a306231a230c803100e34a44028d2b085a109c23086a50d42499c730470785da14b43834c55876e1f42582c95912ad25168b4826a88c3200c4038d2924ea31541ae8809100a1b5436b8d2b0ff249fc690927d128a11843c2872f19c6348c6cb8d27160a00e40978b929a4f1a2421984312501348e40188091a4e0bac4038d2906ba1fe401b824710fe220440a8817125a212c383866d0a5214b40b38d19160a01645c944618ff220144018d2b100e34a493a8c5506ba49fc93e8d211012349c17586d514ba1a2434286670b6216ec3838d231a3224b42a38441102a1a7c43f8461048e00dc24649459006202469382eb100e34a41ae88050daa1b5c3fc8689086610c44a28949102a205c49688810e0e091c2968037160a4a06053811ea4ff1cb42db86110f0a15749048942a4fb202440286d5096e1b5c1408803100e34a46958d210ae615c47308e410e5e49ee21f88c510e2080a93ad27522eb1c8c8ba488d911a087a93cc86f1187242c46152759006202440286d7085a49d440188071a52201469592778e5e398293ad1f719c549ce4a3895a909f206c4275271840a0962937c07322f949b621d926b8d2222ec934c94d1235499e397833119c5499630c83bd035e498e42b881912be1f42930c79f0f7e39ba8dfc729237d497e03981a8a4bb1ab4379525b8d5e11a292cc1cf0345495e036800ca32f12f48cb5255843a494e0228873103f253440f51bf900a200c3dd85ff237121f643e91bf08ad4946218841f006a00bc16b524f8b3e11a2926c03308d1492e039800ca493202440286d4a48f200c329868ca48b18840cb81c2a4870fbc0cd81e0a4831834318923ea46314dc918523fa42606ca91ec8030de93cfe79f82b71e6d48ee20f867703c106560ca800ca41719bc9058560a46f19bc91b87e6a47319bc8ee923792c62432917c1ef0c4248ba91ac1ef07860fac21a5159885210648ac5233817e02f4599523188821232917c6470d1948b62988647244e1dec34684a71b5317242264da79b4e36a421a522b8cee19e421a52298882188c27252278c3618742265225894e145a911cb3d01762dea910c8af0829459e348916704d11dee298877b0d1930462a6854f0e52180a5ffcc11017e02f45ff4c11982202ec6685203a406105290fc20504c148760fa81f704ad1dee23f851688bf117c00647778eee1a643bd521b80da02b290cc7250ee5485e40d8918a42b20544a252138cde214c4ac890e987331541f38c38a41f181c907488f92b2223a907c631241d48460f7862b0156070a907c5ad0cde48362ad920b921e48264ac88f4922b206448a866ea40f19cc28b48e9922e23a2902c34d0eb610548ee9203915a258e4b28962a403256445151ff864e10544518959115d47f62e78790a3f70e1c85b4b45968e1cbc5a248a5928e22928fcc7250d3d47de10291f5878e0cc28f9c441092947c635882d10fe21bea8f7c7f10de947b61f5839ca3d707d4194824b042547a62509193a32609aa417c82f129e236a8d4c691235208728f3c6af0d3d476e1de91daa3cb1ab434f51e3818e21dc418c93d10611fae3fd863b0fd547863f686ad0ef9229e4b288a6a3bf1fec31f87eaa3bb1fec3f551db8ffa186420a81b3115e47664ac8852a3af20048eac705082a24bc49888b2a3a715c42a851d1927a25428e7c96511f523ae4b288eaa39b1ab43bc51bb8d1210cc21880a7023545fe393917e919f46ec22a48899216233a406c80d1111472e15b826ca3930874100888da34221ca408c8111119471e35e91c5894a464c13651c3902221f28e0c87d08b246fe40888d0a37b253c41751bb919e242c43d51b99c5e04846f751b7803a00328dac26f0dad466e8cd869091bb24f446e4871902221c28d9c2032363468444251ad901220148d651af804a00328d6c29b0dad46ae34891a990ea253c48e51a7899e1b528d2c01b001945fe403880322fd468e00e81409137457c44d51a1929a219a8cfc94d104d46768c784a2a2cb459446e5175900e20142b98746913b24a444e48df80d603a2407c8df101e45d28cdc923233346442525197894646568c2843aa327222c8c8c90b11bd463e46f8691101f203c491518d805e00328c5c4592313232446d5187894610fc8c2c8d92307253445d5181900e200c2ce8772a2ff16843b9517d805600328bdc06b22f3008c006517780d600328bac7130d2145ce48e88c9929e2322444c88904d545c6348916704d945be49e8888a2db203448fc91f0d2145ae2cf8552a2d31a448b3c88922cb24f448f516384424586443915f929e21d28aec80910060b2437a515b8862107c8acc1f703f20b5a8abc52905d61c128aac45b0915) (ReplayFast.packedGroup 6 0x18f43ac8b110c320ef48ed923f01f6366a615c081002e20244018ab1100a35dc3fc800d0bc22fc40f38619077a23d442b881912be1f4460ac805100620246bb88071aea1cb43978d65025e343a5f1c805100620246bb88071aea04a495c8d650e5a200c40388091aea05240a584610eee35a43ac8e6a8bc32014404809b01321b6a255c80910061a2433f84330862109c27284ab00ee01ec2548d6f0236070c91d8d5916222fc461480bd02fe36fa068c9171099033e3428689185612342f080491012201c401843308624aac53d8d491a9635146be8e610e5e33cc09a812f026e2f8c95b835f197e3184175929d161a047c08e808100d6476c00680cf01a230541f28cd4997f30ac95586850d12123440188071a961784730872f19e620244028431085a098406e8c7d8d4a1b5a62ac077252d30ae351801f0d121a142498bb38ae2112a589c80910061ac416986f491eb0ef40d948278afe153a40bc72f18a9178640388050d421784381c57d104d1786955804910061a14344848d0ae63512024c807100a1554024872d1c9d156e40488050d421b5a06ec431085a487a024c0dd259218442aa8809100e200c6ba855b00922ecc2dc85e1000204ec47a87030102135c05580a5036a32fc58982e718fa201c40187f90d1219dc219923b0a2e30ac6ae8641017a19bc0808dc912251c0e47a8007100e200c3fc86890cfe10cc218842709ca070c0bc8c7d0e06046c25a8d5d1626064c0cc8c2b1a72190405e83db0cde072c405c3b112191c0e4018807101235d43fc84a71ae2202c58982ed0e0624bc40b89130cde18c431b8d6b02a230aa63ec007100e200c5598023005a4a2c63e480b8d1210cc218880a91eb200c40388091aea1a2421984310a3e14b447a8d5d1626135c405c0d302351786964880b00221784401880715661554344867f09ca19fc219842724fe04ea688c66f17e721244a389109017200c4038bb30d121a142198431091a352c2f0811f25622c4a2f0c80710062acc96480171a52155409d40498ab6201c4018ab301ba4b2430886890cfe10cc4058bf3077a396c3998d11025601240068d7f185605a42f084e5013a025c90d806b247535fe40388030d1219fc21984311b1200dc6ef84e500f635fc25480771b7e357408d80bd1625377e4018807101235d4040809d012e06cc65f8b1310aa0b9c29681051b93205c41d4d899006201c4048d750ff21a24342867f0cee12346a585b50a521784272808100d648fc28b86411ab9178640388030d0a1a242468d4b00f635fc6ef8de308e23622024c80710062fcc4048d750ff21a243428143185601242468d4b029616d42948d6b0c7a48fc04085e08093200c403814318562fcc3448677004601246ae851709ae1786344867f09ca125c4038803028630ac6e48d5d094e35c40bf8637035e21642f08909903624226e4c80710061a24342843308620124246811f1a962c4c0a5802b017a35ac2288dc88093200c403804900462c4c906c0bd1b9d396e4038555100a393e73086a1104d35fe0bc8807100610cc25580771ae248ec0bf8c2a9017201c40192b9024e34443998e608ab7201c40181e703d22fcc5d992b9024e35fc3998d1081bb4b242aa880710061a242198431003e1a8c270844b101603740f481eb17662c4c02c811e81bb200c405880701ba16e45d9801f0aaa1a8c22586890d0a05a424943b192ca216a06ec8071006202c55988091aea4b24267801f086e18443fc86890cee393c06e8e5b0cdd03769648437003e133c40583b10aaa1a8c22584e10cfe10cc213865d01ba070c2ad40dd900e200c55986890d0a19dc06e8d71241a30ac3208d5d0a2e01cc0068023092548360ce8193001a050c09d40dd900e200c55986890cee18cc31b8d5d1856145c06f80dd0019156e308880710061fe433f8677241a35c430187950ab61f3c93988f6a41b155440388030ff2483c31b8d6b1856051c09d4e5b8a3e14b447a8d5d1626145c066800c9c9f184490643b1900e200c55986110ff2109c1ff83bd07620eec5f98d39197e48440bc8199032206546b88c2b0c6e23d4337890d103a216c0e448f59006201c4048d750d1219dc28f852d1aba2c4c06985169017155435192c909c2133c21b84b70c22201c40287f90e5a16dc2b088f511ee204c40a890f12b61f443e58409077a0eec40588278e461d1a405c7f91c9e396c6da86b925a2128446c880b104e0242968c4e909de19ba964c555259a4a4c6a792c90e5a3982967c07d00194b269648e40a59b1a8c94252cb82d22ed2964c80710061a2434284370872122c6a552c782ce4a440d952c3886608cc0aa80db25854b16219846902ae0374961c18f24754b06036923aa57f05a40ad52bd80e2003293cd27908794aee0fa86a904254ae640388050252049c3a552b78d121a1424a880325562e6a95ac03d1b2d4ace40288030d121a1424a8d4d256300ec6cb52af8e9204d43a352ab9b2e39042388e4c98fb201c3428689091a200c6a58bb3255631f2956c80910062ec463d8d49255700fc6cb52878afa4a1a954c84d02c50ede39783b7064a1e14451895912854a9e951843aa54b10fc951d27904014a8608f811b22f301d48bc529f903620fa94ec0391b2d4a6e007800ca2e745cc3485201864e480442352998b7e059a947c6a9065e)) (q (ReplayFast.packedGroup 6 0x36640788dd100e609cc5d8803b1a921f44000801f09ca123428484b50326039a3e8c803101210cc07d867f084e037c5f881c300e62ac48be42739006202406f8bf1156209ca113c80310121a24218843301f6047c58884430cfe109c06f8bf103862ac49498d991b6a03c46e8822700e631ec01c8bb104e704945f1800c844f03ec40188092526110c6da88051aee089c6a48273019d110e401880901be2fc44028d77100e35d4396872f185509ce40188090d1210c421980fb023e2c4433f842701be2fc40e18ab11b3200ec0788bb11ba20494039918c844f200c4048689086210cc07d811f162203cc213867f01be2fc494981c3156220146bb88071aea1a1406e8d0f0e5e36646da80f11ba201cc067802f001a007c24a41378b6e079c1af8167252206ba07cc8bb087d03de15686d681e7202440286da81bf201440188091aee0ef430c81e701f62ac44038d750ff210c421380f31026214c4ab80f7044e205c3e887cf1a1e1cb46b28c15026e06bc5d881790b7e0d7c0b188451092207440a88fb1222110c65e82ad01f2003413980df094e15146ac8d690c7219bc2c285210a3a113c5888d49009a033a06fc227100a200c4048d77077a03cc40989570c321fe43e780f7100e35d440b8d0f084e1f443968d6503ce214c0d78273026e2ac40bc8443197a10c407d82ad01f200342198d6f096a05fc61480df247509ce07d86890cfe15c427240f98f2a201440188091aee19fc33b807d04e603e2221c805100620246bb861903ce03cc40988530ff2201c6ba8957102e343c1de87d111ea1cb46b28137044e03ec5588689086610c414080831622046c08f8023001a0c9c22184aa844f353c07b80f31026255c4298805100620246bb83bd0c32079c07d8ab1100e35d43fc8689086610c421386db102e1f441568d0f0e5a359409b88f5010a4a8458840f7900a202435280f70da903e669b8603044d03de4048803100a35dc4038d75077a03cc40989570c321fe43e8872d1aca03dc07c801301f62ac422084ab235d081603a800c81ef03cc4098957100a200c4048d77077a18644038d750ff2081407b8d6491471aac2254327900a202436b420581f2004c0fd80f31026228c4298805100620246bb83bd0c32079c07d8ab1100e35d434484330862109c20f88f5035e05e41938d0f040a2c4408d802319be0934945807501920e746bf8c2899bf04bc03248af80ee0032102c809100603bc041820519790c9e3978359064d08160098205025e01a207cc0f31026214c4028803101235dc30c81e701f6201c6ba8689086610c408f8b1101f23594457872f1a1e23d40418cbd040a337c09792ac99bf03ec40188090d1210c4219811f162220146bb861903ce03cc409885311ea02146a780f91aca1a148f948af9012200c079881312ae20146bb83bd0c321fe43e840f9900620244ab88051aee0ef430c88071aea1fe407bc72d0fa103d61de861903ce06ca079c8031012079c4038d75108e03cc5d885bf06be058a079c0fb100620243448433086203cc5888169023d03ce4018807101235d407b8d690b62243c42e88051aee18640f380fb0ff203cc200835308c205140b48c290c7a19bc0e680f901ea3612079c943100620240798d0f100e35d407b8d690b62352c48788af10ba20146bb83bd0c32079c07d8ab10ff2109c20f8415182a05a409587810eb211840a281491852003431e83e507b619bc66f8d3704ea0e740bc8d89038e03e46c24dbf833a00326a5c80910060ba41728c7b197a05a406e40f7900620240798d0f115e20146bb83bd03ce03ec4038d750ff21a242198431028e0534614846106a60f8420a8169023e2c4417482e518f6037465e40f3915e21744238805100620246bb83bd03ce03ec4038d750ff21a24219843106b203f45d88d4b0cb616c46b48147029a30a423083e1082a073405c811b162203cc07b4d9b82960032079c8091006100c07981cd028e30a207bc8031012201c6ba8d4b0b7635242d88d690cb6211c07e8bb106b222bc42e88051aee0ef40f380fb0ff2051c0a68c2908c20f8420a81cd05d203dc63d805d1b093626487885d100a200c4048d770c32079c07d88071aea1fe4344843308621d642308145185218f433781c7017203d408d8b109a97200c40388091aea0d644028d770e5e1fe44a1878481fb0d640f385bf02c503ee4028803101235dc4038d75010203ec5d881e90b7e0d7c6a588031012005c07e8ab10bc200326bfc17d1a6d35c64258881926222026b5c1e9258d1c0e40388050e0535764a388489a5734ac9404d4b97e2186447a929102c534e645884149a5710cc03592c0844f1e7c6b740fd81fa00ac34484330862009408e40fd804a03f2112c809247903f607e8809086210b412f8225044e48f23bbc8030de503f640188091622001c00080fb176207a40408ab118f600e41748025255a34ac40a8839020a03f429080b91ab2117c3bb4d2b8072200c40388091aea0d7c2df81e91a5534a60f49274997f21244a38838903307a44a58819255130ae6b281351a1d1dde40188090d1210c4219811d16221a1433b85210a56149c6ac8d491a9e145c268848c81f702044028803101235dc4038d750ff21a2421984311856050c0128149029600ac5f18c2908c21ddc6b4811d17e207941a983e10b62) (q (ReplayFast.packedGroup 6 0x138436a4bdd8d1219dc5ee4bef8d1219dc5f7807100d62f765ee86af0a2d2fbe3498809100a1a2433f8bef09ca1b525f7c07717ba1a4c404880509521b525f1cbff16112f7640488030862107c37c86f300d31ac416b406780d200040334bc785f2046a0b9c173027d12462a083010239123e247868309212ed62979224976314dc30e868c8e0b20043824b158a7e046a588c7450c4a1f82558c80506da1cfc3c74957877a1f3a497c6a308912426351844c91f7170c32685310d19131621c85230989235e01580e4901719bc40581cc88f316d421c847890cb07242f1890910c9213636992cc8cc716cc0b141b383d6021430b81b28a13079c1dc8083036512be39185730aa104ae1af85bf01e719bc5f9816281bf01c42574049809203cc01180df00ea20144018ab507fd03ce024802b1006201406f80750fa2201c6bc8ab501e62ed40958d13001a04b46b387311cc103ce40188050d1210c421980f3023e2c5433192b281e7012406f8075100a200c55a80171099037e024802b01be005c024806b0a11037e06f80110cfe1a2433180f309ca012403b80df004614264028803156a0032079c805101210c421380f281bf20144048431084e037c079c0f3055a123635286d481bf1a2433180490cfe1394246850901bd123640188050d12198c246485790fa087a331c663100a200c55a801f109b003401580488ff31a8c2254685858e09fa331ce2f009220144018427083e01cc03a839d1bde387c1c18d3a835b1acc0d645e1855a139436d4167802e495a0b2c01701bb01bc006409d802e04fa024c0490fa239847038805100610b421383311c5e0c7c68940498bc2012406e8857100a200c55a801d001a198c34484310866059c08e8b150d0a10b424a825f0d56084c108812f1b9e1134078809d1b65012642b880510062ad400e800d0cc6012434484310866059c08e8b150a5a07ac0b288071af21fe43428677083e1254426845b1ada16c446b81e1031e066c0ce8bf51a7635cc1d78dcf01e2490246bc6ab01ba215c4028803156a007400686630d1210c42198167023a2c54616815d1b9e03c405d8ce10446084c108812f1b660274226484d82ca1adc06e8803100a1a24218843302ce047458a88571abe11a40a3920d1859037642b880510062ad400e800d0cc61a24218843302ce047458a8165176a00ec01c8d4d18fe213435b92b311ae116c47d82232586037246bd2c501bb04ec09c844101ba03ca426c803100a1a24218843302ce047458a8663007231fc216825e8cc7365c0b3c1fb100a200c4038d79006e1784426866300b6016463f8bb506ba235c0f485bf1ae2059a441c6a52359198e4018805162a07ac2f08663109a00dc0fd88071af201243fc8705125e24d449888b91096220c46b8c7f00ba255c5da48d786ba091a2f0c16510ae178435784668bc3167c0b241ad8e4e46020b2c1ad1006201434484310866059408e8b151b9e365c0788db2891b1a1424692ab1a9906b642b880510062ad40d68d2b185906b642b880510062ad400b92bd100a200c2f08bf50102012434484310866059408e8b150a5a0bb433b85171abe06b40bc91b8907f20fc45c88d68bc3215c4028803156a17849404663806e201440188071af2012421986890862199c331852d0a4a2c546a8811b00b6016405380a5010231fc5da8cc117ea0d741dc8d6a82cb05944268049100a200c3fc84330d121a1433b843109162ac4382852d0a3e149458a8d5f1aa2046c2688516956300dc4028803125e24c4965884b1afa201440188071af2255e1af9298909b0124402880305d60bb463f805b1629059640288032596201440188071af21fe41af8d4d0b7600dc0f48165109a245c024852912661bfa42bc0250066201440186890cee373c72688571caa145c2788d5e90af200c4028689086210cc08e8b1512ae35340008dcf1b2e215c95580f10d5611242688db292af1a2434280250066124a47dc80310121be247ac933107b245c41e485b85da14b4080483b83d205921ffc011001904ae095800c835b07ac05e8641020220d441d89651262216c42a81cb07fe06b242bc80510061a243428431085a09842498c7f256a3532429c1e7077a186493188f49093079c932481d8b3e055a381c6a70e05206e0fa91b6902f257c40ac91710ad204e0fc817f8d421a7a098c13117de2f740c58bc6826304c4606817f1a691f46350917489571c8c8b54443900a200c3df427390362192113c48100c504c60c2817d184d03ee1c4826a81bf202440186af0de5033e7088e65067a38ba024c80910061a2433f84330862109c55880fb01be2fc40e180cf002204c495c9293009200a400680730956046c2408060809303ec401880902624a4c0678011156220146bb8227001a12ac2be80491ac9089e01280ce8263033c012842701f619fc21988031012037c5f880cf0022110c0e18ab1100a35dc0068195248a34dc9308d6e819f110c07d80cf04e636d2067c22701f6200c40480df17e22ac44028d77100e04c43e8874b0afa12ac94180ce8fa3200c40480df17e2109c07d867f086604c40e18ab108620cbc3e88033001a01e4156855a8fa320244018805019e35da098c807100a04c4099874a84e7089c40188090d1210c421980fb023e2c44221867f084e037c5f881c30d0a) (ReplayFast.packedGroup 6 0x46e648f82b722de09a28dbc23b235146c615b8268929b25343f451ad82d201928d2c2350421463619982350461462e126820ca31313c48c584a0a30311ac22b517f80e645b60e788d687270e4c8b651798d5624e28bac53b023945b61cc8434a2bb174c09f5157865608524a1c943160a1f32735c6b10586092411744df89be113272dc0f1011d393e23884569c6737ec45b4def846a08ba6f1c2d3045d35668d881fe92cb46542504959902207fc4abc269046a0abc117494f80da46924a6c91512d9251e355844c927b1aac010844c9273008410a4937894211ac25b8448926301b40da81a6925313c422c4927836a005c0a0492387c64812432c1e510c924660f3923e825707a409543b78ffa0eda09bc613026d245e91992229217012470f48f180f635620b9c01102e511e62918478844f0054113466383d2198a262c60f098922e63fe89568f0b1ffc3c247838ffe1e0a0d8c1e7036106be0f381ae8fcf1fec3f347e98ff61fa23f2c7fb0fc903fe0f580fe8f031ffc3c0410583d60412080c1eb02011c0640087008dff200437f416383d2058a0b0c1e902c11f363fe87cc8f971ff43e547cf8ffa1f3a421c8b91085226645c8898912b22e444a48599172216246ac91711e122ae48b88d490c7245c43148a191562282416c8ab1059209645588249057242c41548239216208a477c93111dd239e49888e6912f24c444b48919262224247fc94711fd23de4a388f682472564091490592b22412471c95911c522a64ac88a88d7f259435f490392ca240a489c929127120a649e88289043253c4104911929a24da35fc9270d7d1a4649186908cdf2464337490f922619ba486c9110cdd22d6487866e916724343374415916a1052420c8b30829048e42081229087210c0914777901210cc3bb41c783ca071a0e4c1e50391072e0f281ca820707ac08141cd83ca07325dac64717692c464028b10900f201c8fe4bc783e62f1a58ac1f31629228e01088a290b707ac42d470790021c1a6efc033249d374e2e492309ba307bc9224dcf83da490a6dac537245136661b491f69b1300748f5411f83e6047a08cc1f30231045e0f98116823b07cc08e411b83e6046a0e1c1ef038509e60fc827884ef07e413b4d858d7a128a6bfc80122ad08be0fb822e8f27201c3c9423183ee08c2119c1f7046508b60fb822c8f23201c3c8478f900e1e3a3c6c8070f191e2e403878a842307d4108421383ea084a106c1f50419083e0fa820e842b07d410a41e183da078213ec1f904f909fe0fc827e84f707e413d47f790061fda3f0c8050fc1357e0378d5e892307cc2484d7d879a48426bcc07d096935de358915c9aeb009495f48b1848a1054458887f928e21fa45bc4150cde485c45b48ad915a10526b9c415117222da6b8c1cf01cd35be3578513005e11a2660c073198135b60fc91789ad7008c1ff4d6988c207fa48dc91b0d21359e00f800c8d0b07e403a86849acb175c8cd4d5f83f20a7c13e4d5180a603926a6d1890949347e018815c97bb07e4163802d046503e6463894d01f11dae6918454883f05543b58156864f073c92f40cf801e495a024c049086645fa024c43322ba38447268689100610cc40486f30cee1bd416785172372012434a8d1f0afe3452024c689100610cc40486f30cee1bd416785172372353403e82af09ce17f4193826f035207140248dd31c6639cc19e8bdc80930c9c34488030866202437986770dea0b3c28b91b90bfa09bc20f915d085a0d2406780489a9b2014401839b1a9a1efa68fc4331006202437a82af0de6139c8ae8d5098ff10cc40388030eea1dcc199857f18f52f768f182209067242c41948bb802246ba219c6b11c221ab47328433083e22ec35786ad0dde0abc5ee8807085a0d247268c7f019e347c2788e551ab246e268fcd1f18f524064778931120135662fe84b49aa3033c63d4d1f8eaa347a45dc6af086602e440488030d1219dc37c84e71176145a68bc805100617ec3dd48bb97ba1a648dc85fd1a2e1544259857f0aaa12dc7268459118e253445d8571087e390249fc929127d254e49489529a9f003409681569a9b18048dc4d4b804e00326a4c235235134968b491ca99bf13c463d487590ea253c4348202985300040ae44338d6210ca433c20308c31a449348866809330a4024880508c230a43cc8d248867337c34c8805100610cc3de839b2371233e46782209a7749ac21f4d378bbe466a69ac6b90bbe1292689c7ad12a345b44a844338d5a10ca687c02b1a2510ce20f8dcf19be2f7434d8427059e09fc1d0841f085a0d245ee869b08661a24218802b039e05540068d0f01c9337e66f88030d3220143dd87bd084e107c2ff839c9a57222422c4d178d3234562fe85529a27073c0ae4cdf99be373a490c9210d21343e00b8051023d337e35886ad085a109c20f839f0692337c8dc4ce1a356087a66fc02b039e2f7434d800d034204940aa4cc18056073c0764cbd85021b5a63fc42d083e0d24067846098f747041104c2da3560882492c9250d21247648e8690985715fc22c4c29900a118468a87971a2d01263d1879f0091305625b919c97eb003c8d74bf38d7a47a25eecbdd00ea1a2403e86931012201440186770d5e145c37c827184e21b5a5f7c0bd017e30025eec8090d26201436a8bef099e2f7403991b897e3)))) (q (q (ReplayFast.packedGroup 6 0x1152699c38522e1345e0398d70997b1c643484c7f8b520d225f6cd3302fa2fb2606c6b90bbe1c548ce4b1380de02c241fc83f08f511862308200921712f48b2488380ea09ea404c8c30879201603681b50169200e00b869725051f4611a82af26111dde11d88568e0701ec2fe84b28d1309b491f80c68cff1e5c606467780fa09f22adc07d04fd134603884d1096112362b9854e888700d42334433853200641084431804e004c1268064885b004c381442783f21a7a138c851044f0ec40e44225806611920d6c911123503de2be844a8093109c0248e5481c30e14136404981c201243bb84e71c3e08940d6855b237e03dc730422580921ddc28980e11c3e35dc7088883086210b412c8e0709ce08941578809100a1a8c92486d7096e46ec22188db22be08746cb8029044d06b670f8db31c8103863bb84e72642012435e82250eee144c8ad84e7055e10cc40288030e221a7c35081ad01c239ba0d6c7151c6103de0d6916481c31eec3de85d706ee4712024c0f7009209c435286a325561234007877701ee11ac21382250d1219dc218842d0a2e036433f80e104b2018a381c24d042119fe21386890cee2c4c28b4271844a0abc40488050eee492436b84e7096e0a04919890a81ef19fc381867f0d46089440488051cc203dc13884271caa19fc3518e1f0d7a1ddc92484e7096e1f4425040f7884e395407b80491a2e387c73288cb08aa393207bc77701ee220c703867f0d46492440488050dae0a0425b84e7088623648d08203063e38ba221c4271caa128424f86b90bae110c73340f78cfe089407b92511acd1f462138e550d7a19fc3518225055e202440288e1102232f4134467f9a2e1f442138e550cfe387c63f8e61035a4c82732c6bd044a0abc404880522de23741349313094106b638981ad1cc931fe33f8e1f084e395411282af0d1219dc7268d1725361a543508e610eee145c1698e1118fe39943899320a53719fc70f84271caa1af411282af1012201436b929b0da94cae38986908cff156c9958e608ab7109c40488050d1219fc350855b0daa0a7c272532b9c8236cc21d9183237e4cac7328713123536ce2138e551012201425b84bd0db60a7c6d951bf884e395435c91bf1ccd4cae0d68048a4671af49195321844a0abc40488050d7a24948b2881126414c16394869ea53712dc1409233a46612822f0c029253512362138809100a1a2433f84e5091a178268bc4331012200c27386f2884f4cb40248d17084e1aec70f51b580f617f48da84b29a2f345c7334427884e1c549968225055e2024402932b0d4a1b5c1409304a657109c38a932d044a0abc404880526561b6c26b890b1b66381c1439304a657109c38a932d2655345e3948d16a65b10cc40488030a0e1bca718c71d1c614cae1408225055e4c12213ce610e46201440486a10daa135c2ad84330862109c991869f03f20ab28dac4b70875110e1128809100a200c3dd84430d2a46d2994c55525314c9e01483fea64b00446b64e73853e01bc13d4e6f9cde1c4c0d68e72a64707d4352869e9ab33564135532184d24c4e1409312a63f073c07243b786b20eda98ecb0511694c6e38388f510b549ae935843ca333466444547c98f9222da98cc079073609fa98bc5a908d14c5635e916497e322340ff40eb82a603aa07bc6a3101220145f880f6a62712dc36d531191a625aa07bc809100a10c421381f501ed4c3e12693089073040c1af85bf10724c366ae883a8bc3202440286890cfe10c421385e0a61701c426b84b0a613009c117530791de25aa982c91f22de09a44854d69850e35a290fd21f04394c0e67184549b2f365c11d8e10844b10cc112530186ce1e42205c1eb121e24346e48d5d0206102c41d52ff800e000c08d811905fa019297ec1c3079204fa97dc6270786070a97cc61b0c054bde0108448a5eb00d411952f387f20782940c72925014bc61f992ef86ca0d22976c0ed01ce4bae179811ea5d3004c10a52e7960a48826a4c2b71a914b960c28090a5c702fc08152e1867a087a96fc3ef07394b762bf92db8aaa153a96cc5ff249d469614091a4a5af04847f752d58bae12ba969c3bf07394b460909018a5973e2c964c1211f6d4b1e1e382ef08694b1600e8210a51f1abc23251ef85a247ba8b3c1f5251d35266a482110502459a961c91f0d222374444886aa5833ec42388e8ca57f05a409f52b989e2128295bc28104214ad60b48060a56711c47515203a4061fa2958c36904bd4ab61948212a5530d240aa5233a466238205bc69308c902ce05b800301654a860078064a53b0d9c3c752998b3e153a49bc46b046a4a52435c4f1126d2036406886a926f24dc22a5297855e0882949c91f0d22237446184a32523175c2a8928b8aaa10fa432c63710c94a062ff8550a4ff15b42a852758e521542939c5e90be21a32934c5c30a9d499600d8448a4c7468491452618ade153a927c7290aa549168c1843aa4871a442788d2aa483222422b521388ee484a0dec1a303de06f4346523f9066222a91ec031045d48ee21d808f105a2312919c81104d148c600f8446a45308ec0ff522590c61052911c5d70949487e8b08268a42f0cf41105211856e0882907c01f08914836477890ea40b45cc22b51fd8b8a1e3a8fbc377034147ae18f8202a3d305a48f1c01100c9476e1a4836502ad) (ReplayFast.packedGroup 6 0x2154082460b8c161e7c2f24c278c6e09c233fc67f0f3e1e64613467f8cfe302a720c415102a06ba4a1c6431c811e164a18784a82316e40b1540381a216f4a01540f8d0e07b41ad835717f230143a192aaa80b1a1c21581ed12de25843f387530f1e1cac39e9404a81b1a1c21587630f21502e0f681ef07ae0f74603940702615026343842b0f21501e343842b0eca1e42a02c7cd1849500e01d883a9783061c5e05401921a308e47f858697d72fac0be8c22a7ff05f430c8c24a7fb07b40f781f1168205f459453fb9b9221029fcc1ed03de1e8c3cc8beca72f0a1c0ff4e0fa7ce4e5a6c9cd930476383a9fbc2c7045d4fd60c993f38c42070a950c11b254204729f8c2f9023d4fbe26784b2a7db0b3c13f53eba4b64d6494753e9868e4dea9f3c4670a6211a2406c68f10194f965e385350a821be29f1c71f02fd4f861e782ef05594f7e39287c29a47348c22953dd896614bc25a53db89921c0a9ecc7210fa61f0299ec2a90d4a4ecc27086d9267a1b729ebc6ab27ab15c494253d38aaa050292cc00324b14bde32b87f685971874451853725ed0afe16582bf074d137e00d84dea7a30ddc13e53878d4a4e1a999c52f0e5246ec394924f266615429e7c43b093611529e6c5670b1e15328bdc00f22f54f2e5e7864709654f260f981ef003202ba63fc42b03da10740f8803302aa31fc0ab525d8fda49729e3c6b105921bda9e2c02b01cd4f0e2fe8dbaa52b11c411d9294903b07b40f8881ca78300249dfc6ad0e4e1a7a8c9cd850d7a464a138c271035d36c600b8db0a77b190c1f481ca9b0307cc0f882350072019c6c053bb862e04f29dcc36504614ede1b4836104614ed634a83c707961b729d9c019055208529d8c05f00ca14fc5e3523b897a48ea9d7c3610d4a084a9d6c06500be170c29f8434997f20ec65f8102a75712e425d890ca7530d8c178822304bd4e9e1f781e10b36192c2a953a58b92170423353a38b2e11a29d0c2a705420e9a588c3cb1621378e01686b11bc521363e987bc8e9721343a551f98d6a47e29cfc50f09614e762e2878aa73700c41a1823288631ac40138013049a10b49878e6b04260b442188048a73314fc08e536d8032135c15480b08863009c009843106d60d949b682128863017c58a8430a72f1254233539587fa195c0f053938a6a047a9b7c02723160d849b7443384f6000c003822f0d26084214cc29908654e46374829b04f5471614d86a50db110ce13d827d238a10ca3dcc6490f721fda9c7c3f307d6156a9c6c3f70fed4bde32284350b861704451494780421aac4a384b325ee1724323861b0a6210d29acc64526b14e2e25e843aa70b1944979443380320a64219937f270a08529c4c2af04f54e1e003800104fa09ec108821527060efc9c35385877e4e129c3c3ed270b0bc41d35383842a0da4108538180260954109537f85320064219836904294df6009824d26e94dee01686b105a608ca9bcd0fb08e243c29bbc62308694dd610883c7042516a62d4815aa6e700d4234537180fa12c29b7c42d049a4db63498230a317004c8c5536b88e210ea9b4c36f02a94bd635b92f4a6cf191c3268552a6a701d4163802d0d624d4c34253658bf6493a9b1c27f078209ea9b0c2bd05fe0bec117800704f54d7e164827aa6bb1ac437d535b8bce10d29acc5c317614d5635b803526a91d7e1b393010f261d7c0bf53578c3a13929aac22f269e09fa9a9c22f269f09ec1f5836326954cde16486b126a24cdc1f78dcf04f600c4119822f067e4d2a99bc2c90d624d4499b827f07ea4d3a9a8c6550cae1bea9a7c07903c14d3627380ef01d14d2e17b83c1074d4d160169344a69307cc0f880270026093402f534783e607b49a2c2c701c949463599250a68712dc21f5341873e0682931d26310e54cfe00f813aa67b00841e586c71622251a99dc6d70db20f2c99cc6290fc14cde16486b104fe001c1195335804a495a999c5c12663193421a532f8d5a1fb43b9532d80022324410915f08ae011c10f857f02be0ccc0ad53218bf612ca441c11f02320bcc44153178de6036437a529d8ece4a72989c5c50f214b1e2d087270a9d4aae1b8879284874a246b9833904854a8e1eb834d24412c1630c8b0523b2223c3e781b107120a3294dc2e70e094a0e32783f70ede1fda0b2c1f902c92f3e26784b095ab2b54042808915f52b565e7808715a949d6180811ea4e7170c2e8815aa4cb005c09c525180664c5a924c6511b9d48fe2e98792a46f17ec93a52358e4a4792917c2c91ce548b62709264a38b01bc13d83ed04f946fe1fd86f2a37718743118550a2b702d405782f90239012602492c6837b01240de4e6f809249ca1c9c04907252ec60248bb091f7012447d4e67809248b2732c049245d1dee02492348d1b01243bd443580921a321d3c04908690e961d28417074d3986024827b045e08cc14a836308691cd625b84e7096106b60d6873497db2fb4612480d901a080a4a8c9510f553956951843c9c9b190c1f492369c830fa43f44d2d8c860fa445b4bfd8e52109a5fdc9630fd12f965f28c1702fa34b25dbc5ff034506165db8bfd030a2fea718c69d0f76067c3de4e2f873609f270fc1b110b621566e488549c230d7c2df87831c0f1c1446989489a371e5c68d4db38042084206ec1f901b9365e273919a9aef0e241364d7188d6)) (q (ReplayFast.packedGroup 6 0x1beaa1dc7ed0f7550e61288230a86f1a542a854358d2a1a4c37986c10f7550ce34a854e819f009c067541f802e15b40e08140a83707c40f78138a81f0bcc08e540d918a10fa116c3330459502e2d08778a8130aac15183a6a80f11c474a54058fda1dd2a01c2c9045d4fae28384b527d612c294cc69525314ffe2cf93a8a7fb15fc6b28552a68b11c421e48278c36188c259480390061a5441393290aaa005c0a081b51f0e04847d94803a68a209c4018fcaa7bf1a543498dcd1fb2377c019859f22d614042a793a51cdd200e2cf8802a70f172c3c5480390061a4c003806f08ce11ac21e88c30d224e1c7e753738d7a12929adc43d230a12929a2c8270d263f2c2838dde9d27163c6cdc5670a9d209e7cc937327be4d142aa8695104e15549ad93fd1b3601bc04e81691d261af474553fd88e208ec22b88c7103e011c0af809ca6b7155434a86911112464422b8471087215442eb8d9b0006128c95f8e92a68b15549a293f90d2a153c2a886450b1e4d6a9fcc07109fa132c25853f78b1e153a6cdc6970d2a005c2a78d9b027d4f7e2aa8017028206d47bf81211f394dce9ef8fcf26e61ae435e8fd91f56357c1cd92caa7bf01c498584e70ed611c49e8cbf51d294e262388d2697eb1a5c5fa5333847648a410e828127114c862fd9321266612d23afc75f2797172c2a753b38c3610d29d7d3d106294ea60198466a70f1af47d553738d2e1a44461843d08e23a547db8121247e3e2a9b6c1211f154d761998314a6ab1ae435e8faea6a71aec9a3c38504d54d160f881ef02791006038829308014cd6238823b1ca9100626b8d5f1ce6506414f933508020fb40cc83a0a66f0abc37d44d589aa10d299ac42307820f0c200c0710d2e50b4258840101654cbe2fd9418a5ef0bd416b429385260b0413d4243869e090a955c6bd1a9134b63fd8d2c92471fec4914bdb97b609e2610c1eb184139360f28e4c837b01b40de45b387ae16ca146c2e5051910c69a48430a5470eac951529da6aa4bd24a3c947096104ae3ff812aa4c31c8c930527586c64eba924c4cf279548fe007933491074fc444148498ffa2122558c73f15610e062df838084bb00b49fb40f78d4e007c07b425b84ba10a412d522d85364e1a402c017100947ce038936ca3df4d4c9bd51e180ea4d1a717c1ed266d35ee03a93449a631c948f04d118e4a4cba612c2c926b9307e35891ee983b1af425048b98c3222e25dec031177919fe352867e903b00cc40e4c198d6e4dca60bc6a52765304e1fe92f688871adc2214c0b8b9e4aaa603c373247d30162e2929c9803150493a4bf98d4648b25f7c0791c5d1ee61f887b897db175c2bf855297d714d408d4be980fa12ca5f2c2c91f592f6e13d80751783001c0b48d75249205525dec6b5068e08ca582c5bb0f052ac61e5836d0fc219ec3c949618c3e1f82474c2ef05ad1ed61e287b50fc119fe00c82a9042116ce1d5834d108113ce17883f304460b5a200c535023a046c007800d016a00a45da438186be1e0a146c08705190dfe359848a8263507c098818d0262507c0c1941f026207b40f7818917790616688883a826307bc0988bdb283e07b45e04131a83e07b460593fd02fa19fc4b085b308020e04a058beb0b7e04c45f693ff1172256c6ae883b283e302c0be81ed03e62ba49fe867f12c216cc1ec8c0107ae2ac46034131a83e302c9fe817d0cfe25842d9940b17d616fc0f681ef07ba04c41ec8c0107ae301c1bf81f315d20ebc0f186e717d214b458281850da6305c042861717ca24cc41e88e9122a040426184f30de230625f2c1f303da1c1c5744b058a5a020c1468893107a0414558c03700724ea45fc496183e607b4a0f8c0b02fa2ba40f788010ffa2fa461286c70d92305c05980851af519fe0f981ed283e302c0be8ae905be0bb46008be90dce07cc0f6941f181605f457482ed17d207bc17281850d96305c36493ff17da0ebc33f88b912be20540d945b383da507c605817d075e4ff40f181ef084a1a044b0865b0cc216cc2dc85bf183e30745f5940d281e04c46b994050f2a4fe439e87e092c307b4a0f8c0b02fa4ff40f7896106a20d7c1ab8c0717d63014a03813115622fb49ff93f9117225544b18b050c76307c3b39408960b1f9c3a9940895631a1c212868115621cfc9ef87e092c307cc0f6941f181605f457483af27fa1a1c0f181ef0d1621046b99221082a234c4b091d901a2500c6098b051a622fbc45b86170c262f9441d8c1d006e47ca5f7d41f181605f40f681f315d20ebc32c870517d2506c5f687cf0cfe1b943738bef1831506e0f981ed283e302c0be8ae903de1b2428481849a63078c60583af24422c1442088d31b9207cc0f6941f02fa2ba40f78101010602140c28be50d96506c5f44b0583e607b4a0f8c0b02fa2ba41d781ef0a4e14b45f28be90d8e1b2c5f6818501062c12605d41f03da05ec6054c2185da14b48ea4be983da07bc5f4817d18412faea0f8beb1a612fb6a0f81ed03de2fb2a18c29b04f12fae0f681ef17d550be0f681f10002055aa16c071096550ae3f693dea7db01d49f65429a2be0c3411054278e4e16842a954258d5a4f8aa11c7270b3a154aa10c50f0969507e0f681ef034a37aaa0ec75718f501a6217841d00d1506e17687048363205c0d8541980e2135c25954178ade50563918550a827) (q (ReplayFast.packedGroup 6 0x2f165e1816900220d84940813b1c460f24008813b250207a40f292c7004a2f140fb94ef13292f160da81b903d207940068195031e374459b8b41095e1e7c3f08b469787384c0908dd8977701c445d4b4583ce07945a2812917762f143978bc2968b07a40f28b45166915ae2b594149b1722ec6c5552387ca072a26ac36109a95486385933a85a30b449cd551f9046230c023843d02be155409f551d804a00440b493b08c4f04e409f86270385472611d91c8a98b0b34a62551b8d624d8437a551980620552a7ec59b0aa5209e41394fcaa2f18742538602aa2b000c13d551380fa09eaa88c6ad0ded543e0078d4aaa1b0dac0aa4433849210ca456c3ab1159542e31681c2aa1318b473981c2aa0f18ac0e148ad86aa22b213bc07904ed226644c896eaa0b0c0408d443385220af4219550387e60bd41d3515b8e421d3c3a385cf06da1e42069c0af0a6a034c8ad55018db21b541e786250fc153fe34c84b30aa2154c31194fd8b824cc2a7dc61b0b82191421a54f98a7a1b62a7bc12120fd53d629a8464a9c7538c22554f38b8a1e263c38788a9e312f425147898f12174c0ad815729df0fd41a454ed874a53ae1cf83ef034553a6077808ca9cf4d6426688fb0969539632787c2a9c711349ac8550a9c304847f554df8d3a153aa6ec6490aa5536e3238434a9b328ec51f845114814dde22584490b824ddaa6bc4fd096153560fb9086a9a7068432581a69a9707dc6a552bb865e4aeaa68c1b522e952be03d807d1fc11dde2388776924718ec49140eb8d5e03aa610c801184139363fd8e4ca3f307dc8fc544b83f24792216c027085924f6014944a85970b2c49e48538ffa214aa1cc025287103ee35d80faa91f0074a4744cb8d62132a12ac01d04a9033e0fb80ce9aef1aec6bb429380de0a4a9bdc07b26f547be03c94aea3c347bc01691e0a99f01ec03e8feaa99b20f408054cb836a0682a64c36b066117de2fb84b4a59f07e496754c785921ac411754c585820e9aa61c3c1073953063e987ba9d5b00740088eaca97f0a6c8b3425d805a478412e429980de0a6212ec07504b931560fb8c54a97b1f4c36e54bb867a4842a5cc7c5114f0a0436e438d914e0e32900d201107552de2e08778a96b1fec3fe87a8a96752cc89a86bd21ad52ce35d86b921a152c63e986d4a95f0a74a56c38f04f952ae17e811ca9530d8c1a454a78e42109aa52c06500c20bf412c54a3853e135c36c54a18fa61d3aa4fc235043d527614d935ea93712f47975499897a0a1c8c954978f8a1b72a4ad1cf0b11524e26985ed17d1524643d821ea91f0a5c8ab442da69210b294ec2c9253952368ee937d839a09ce139896ea43f0cbc8b38213050208d490f530f8bbe128a216d37d261e0934216823104260bbc1f993b7074d522e38c910ca9130e147fb5487a1821c6486154859f7a1c547dc4049a76e0122a41c74f0e8e52061b69312a8ff0e0c1c3904ca8fb416438c905aa8f73eec38c8fbca8f3425c38c9094a8ef404ca3ac719202950e619f94388d9b1b343dd44e389b6138a870c6a1217d23e635090e090b3216447c54738d4244da40bc81711714dee30084b297bb1b3c3e040eb9ade144c169937b1bc651cc5ee80eaa8e735bc28982d326f6378c075805b08c951c616b86f6a8df0fcc16b546d870e435aa35c3670f2535362788d4d125151a62bf8928a8cf1a848565465859e39caa31c6a520d9518647b855ca8bf1a848a1545d8d424422a2dc4e7185551663509028a7bf017c58a8064848b0914944d28912694dae1648bbca69f097c106530388e24c0a994d0cf203a0e0c87b4bdd85fa08ca342c24d1bc5095612a832904190b1e2ca8d1084bb1a4c1638bdd04ba4d3c3425303a6064daa119c22f04660d8c13052998e361c7483e51ad88e211526e1c4710ed5200e17983a689970b2411944019006100426580170b3e00d4a248317086e1a5434984431832153c2a993e71c1e11ac2aa856d025e191c21a81f31b86017c11a8e5489c7138c21a45e18c8e4be2265c4010d2a4ca4401840109960c5c7cc8f9f253217840378fcf1f561af48d65299a8ae08047e791a112361ae49ef44cb9b9a4c2ca0c85e7253214142b384caa8af08ec74a5445836a04ea265c071099610d427d84b08bc31a5c2f05175815a45d405a4401a88a10029aac331079204ea7d4d3551fa61aec7d4544d87920f1ca26842307920f1c08e80aca8ab0efc19853d1878e0efc33b440190064f44200855528aa4a0496554558d2a153c34b801728aa06d40b3814b0275515600b86950a9e154432286030cfa1a048dd861f0c42145c09d836b28aa1b6c05981690921515634986c5281246fe8df86f6a8a70dac09d4d2d83ca34b2a28c1c1027510067e586950aaa153c2bf85510bf64c2c2738459119224747ec86bb08023eaa9e8cfcb10060c5c34b93d11f323e7c99a8fcf1d2a46b435e8fab00de22ea8d6c00f123646848c18201087a08d42358bf5000e46b29e8c803062e01c47cc8f9f266a4f42a27c01709c6070405a544d816a14ec05644d587d60e9a265c4cb09a9512e2418060a8931a543499448a88f1edca2354498b164e942a75447878a1f82401c803288b1a5c00b803124ae4b2aa21c03102d205ac0a6823104660bc413054418bbe4672998c4b527ba4cc2a1fc031067e4da4118543d87ee) (ReplayFast.packedGroup 6 0x373c33a864b0caa046c5948b2508c6025c038845116461264723410b83ce07a40f58ab70cda19ac01b800f00a601546fb8b1916422cac0858b1b048e0a1c6d7410b9bee2cac17c8beb164a35fc2288933115611ea026c1e703d2012c4c981eb156e079458b80c91175012e02583f5009a08341e481e306c20e9c1ff810b0ce2063c40182f904aa098c6c5811103d2009456f467183c219c40e143ff8022044402583c903d207ac12a82631b160fd40f18361074e0ffc178840d804a017a1ffcab915750836088804b04aa07a40f5840d004a2b3c0fb820d07862b0456e8abb01b60ffa56ecac1041a0f0c5714ac1841a0f0c211840d159e07dc0128111009a012c1fa825504c607a40f58add09e62aec08d80530cea2b04573c18f03c12b76088804d27be000c1ff4acf822201340258add159e2b742068111009609540f481eb07862b8c4b88abb01b622ea571c025081a0444025825503d203540648adf80222b0256ec40d0222013412a826303d207ac106842307860f44a378abb1bee046c29d86da841b012c56e8025081a044402683f504aa07a40f19505158e0e9c0c780110196083417982f100bd2b760128111009a012c214842106c62b3c00893de959f073c563c0110c4d2b06065820d841a003255dcabd15760994560440d8222013402583f504aa098c0f183cd081a004455cc0251689229634986d4881b10a4156801324e904460a2804a809b012c0a28025001e07a40f5804d020e01ac4b8800c809b012c1fa81e3009a028c0498111014a10341d383d117ea1b72206c25504c6012c0268d8b0126028c012800f03d2032c0069159041b2664132899a81972684006404d804a003c02583f504aa098c0f481e303d6549402f8abb06c613cc55e8265158206443bd939503c20bfc32a86f88097095413181e903c607ac0f280cb02d22ae4026800f0376028c083811116621034013946f1666099459b84d5009607940f48b3516622cbc1068ace881b07a40b481e5009a032c036800f132a0032026c1e903ca05a4026801324ea07ac55c840d16620be40f183cd074e0fdc4018995019649bc9f2440d809a004c0f581e503d205a455c899501960954131840d0096065459b88a5158d1036140804d0026095493a81eb03ca07a40b48ab9132a032c0f1820d0792200c5998265081a2cda026c0cb036e0132452c04b15be13ca026c255019605a40f281e904c6229456d8b31002207ac55c899503c62b8c3bd84d5032a0d8c59a804d165e07f456e8b3895c70954065816903ca07a413188a515b62cc400881eb157226540f18b3704ca2ccc401836106c62cd459781fd15ba2ce40268b1515bf033492f4add83ca07a459781eb157200dc235824700ca2d0c0118df695b70f3415648a583d607940f481691572095417c82f316622ccc1328b370022032c0f281e902d22654206c0250329091e208840d1afe4a24123480387e6200a192c2f9055903360cb800c819705a406588a503ca07a44ca8d6a8197229412a81e903c607ac0f2806b019a05a455c810b01962ccc1328b370786135491540cd914a01ac12a81e903d607940668ab915b60f346be832515c50336452807700d6000c12a826303d2078c0f2810b019a2b741e68d7d055a37440e192750d4a18b43bd83a707ee1efc56f8b3d16762d045a38b370f3e549a56fc057024e084a56ec1e503d205a45984acd8d560842452c1691599182e4ec800c864b098c0f581e527e6070c093812915d218b456e8ae715d60c948f68ade864b1ccc3358665081a102432f81eb0f3e1f344aa895b1206229447b83250ac20e0c21c8d9f2476182a566c1e903d6079455c8b49079a028c566867d03852d260f581e503d22ae412a82630cda104420684050cbe078c01b8b31178a2cdc1328b3309e60fcc17982d7165e085c6e083a707922cd40fe824110fe462c6ea8969125a0e243f4929b16921b9c5a14dc183ca07a4598825506c24dbc59a81fd1baa0e0c6fc4bc584aa098c5e24db587860e72567c1fd1b820adc6fa4acd81462f1a563c26516652b16052950684ab09540b48e2300f201bc03a9529158a07940f481eb157237dc0038003158e4bfc33e853b03860f341e886da958f07940f481eb157237dc02d8b152762108c0e1862b0c5a1b6a562d52904aa388c03a806f00f201f4003800302d207a40f583f5272a078433886750c96195497e81c325f6108c1e8811b159e1efc0308acd158e2b043cf8db51cba1264562552984aa388c03a806f00f205a40f481e703d6079458b8ab707ea4e540f08df70cea195408d82f30df1549e24c8e5caa4b017c1b18b44aa0b0644915d2fb002204fa711c2551c4307e445d4e1385e609ea6fbc5412a09094e1488253042137661fa94a8968b0f341d382f71689362e0c88bc5878647b25a2c2f900bd2cb635b842c84ab00945e28b2d1c2600440b4813f027215b42b98e21063e37dc0fa881b1b162d141fa8dd9038645ec049809903c2017c12a82532455376600883cd0d4a08525a2c139027e07a40f581e51572055c0498c050c4e0f445a24d8b83d207940ca818f06122cda5e2cb2d1c2607a40f28011024237640b4899d02722cd40c788ba9787168496c4b2d83d2079c0f28037178605a45e2813513262c5c6c581530336067496c8b1f1652388c588879f1659))))) (q (q (q (ReplayFast.packedGroup 6 0x139456981831b0d2cc620e8425026202a41d08729073a493c2d08b25103a19e434585171632245c2a885550afe115c46388d12306470c0de82af087a391490b8e08964b10ac0f981ed083a07c40158d7b255106f648b868b0d0e122c570843d1b8d02a621581ed03de10740f881a3000e055c0aa85a106921ac40f681ef0346000c0f9800703e2207458c8157166201842bf8079164a155403d80a90d1619e434381bd00e62cd4340868b09ca19e428b8917166e371c6c38dcb1b3a12f45694b378d021a2c272842b03e607bc212842f083a060c56a8da71b5a13c46914b3583da07bc0d1800303e6001c0f8881d163210ac0ab8b3100c201e45928547085e4c8c1304b318d0e1a2c2454b25884a107409885510e520e7a58cc1ef03e215c499f4b178ae24b1a57fc4cf125d2bae21581ed083a07c4000942f02aa16841a44ae580f209ea571c5bf15af0d7c40c8780874708d4235885685731c5c38d82b91cd215cc38d871d1ce24a040908df285731c5c38e85a1258e15cc73692d9024237c20c1c1f303da2c1c60780bd1a7902a603480a9074601cc15c40a98e52060c55e80a895a707cc0f88c59172a00e45834abd8d624c8a034c0a9030601a43b8c031103501a60c180a900d219e4345881d0a2e1a1c9a4868b103a124c00187710d0e1a2c249891715d51dc63558bb280d301a400381ed03e2055c00180a903ea07bc0f8941b0276082c2a3869e84d31af4134441f919237344948e508307060c00380a9085607b420e81f102aa055c1a4841f0ee24c8a48bcae31c79128e35e91b1081b4584908418383e607b40c188d716321bbc13382b9964a0e8a133c729162d060e63f80a9050210744748e1d030639247068dcb056e10346f382b9110e099c1c18e2a85730adc0f981ed03e20ae2206c1831b96387470682b7050207b40f7840d23ee099a206c1831b96387470682b718fe392420e88e9015207cc0f681f1110e0ae6464915f242208741998235057236440ac857f08ae00fc01e8abc857307cc0f880130819060e70e8c7f0cf21a2c28b841d11d202a40fa868703060ae425b93c91b3a1a9425e8b351b8d0ae60548c7f083a23a433c868b0a2e38740c182810572175c8c98377094636ec1c18dc4894707b40f781a0857307b40f781a30262109420e839c83071af414081f303de0ae42788e0b23620adc445919109462b4c48b81831b09245e0fa86870d1612dc9e48dab0d4a12f459a8e3689471af48d8888b23220adc27881ed03de02f45dc8183094612dc04293c91b55060e2eb81ed03de060c0d18de085731af414081ed03de0ae456b891717e648cc1bb82b703022cda48bcad703e207b448b8281096e4f240428da11b5646c415b88871192457c5984ad783da07bc5e880bb177d0ae635e828103e607b40f78aff15ca2b5c15b82b91c162ce425b86172792368435284bd1c120084224846b08aa232c8b788dd04d612940bd83af184d2ce60f681ef17e60ddc0be8b378342375a59ac021089246bc2494b33804a0182598c21d1ae236021d1c679084a1a0420e83a2964b07b40f78425083a2edc9a043a38746180c0984b17a64602a6212842f055a02a456e86a3003615c42264add962e02a42178425055a1a1c21581f303de1a2c0f88b25166202bc003800b00da01ac56e869f1666018402f848b0d6e0962599c0690d0e19e434584950d5e2b8c28b8aea95bb1ca456e4b31885e109400b82ac964f46641344b25815210bc21282ad03e607bc59286a1000610ac212833128352c5e054842f084a0ab41408dfd1c72385c35e8b270006001c595813106ee09ac44291a1162d2cae0f681ef03e2055c594c54502752c9e0f981ef164b005c0574add8cf21a043018adc815310bc21282ad01522c8e21581ef084a07c4a0d813b0ae60cc2590c07d163f00446a54b1983e607b49e24b1784060c5ca0d4b158e4a50ea564c03f15912bae6e68ae183e607b45704ae9856e087256ec1310d0e19e40f684250d16107456e4ae39b2a11c47254ae197fe2b8c57e80c115c12b8e0f981ed17c52b7e0f981ed005a0b4c0724add837a0e8a2bac5750af210d22d4c0330b5105de00e8177027d2b3e1b88ac185ee097a457c023115d2aee2e5915c957312f48c34ab78b9a0562482c07701d922ae3c89313279520fe31287ba8ce3171c2e6854e8cdb122c2498015121119ae2e191548cbf0e241c28fe28bcb1704312843489f301b4038860288f70fd40ad441183c200ac0ad4405a39a1fda1ffc7b10fed09563d88c12848f00940aa420d8b7600f441f810283c714bc27286290dad066e48285e48223114427c410b8cda1044202865f0e0a025e98887e8809705a4025404d8d4a0842025c255009601340f381e903ca2c5c0a98b2702160fd44c981eb156e0094006809716360be404a811b17d62c5433a853b164a118c59081e11646114403d819d1c8e12645944097804a07a40f3804b1326079458b8255009a054c593810b001a07ac55b8263022214fc04b811b08460bcc58e8265163e066c8f6409783ce07a40f5804b156e00944c981e5162e09540268153164e042c00683f5247e025c03881e11646192c32a8b29164a12646f281211c51044601281e903ce012c4c981e5162e09540268153164e042c00681eb156e098c590806505fa13cc58e8265163e) (ReplayFast.packedGroup 6 0x37063d786d49b7f17249344dbb8382002434d8467251e19346dcc501086936ce35e8db183f2438a6d7c00903ee1a6c0ab815d1b5a0d94a1e83489b5b00240fb815725e205726d5c69d0a9e19142a84da78d3a002434d859708d2191c2a94da186ce0d226cfd279040511ee23d81e09b3b0f141cf4d958b42304a32fc1f50cbe07d40fc905b28fe3fa26c8c5df071229a2302cd3d0db9070634b81f503f21814315862d0daa1b7417d81c115b5362e0fa81f907820ab26c3c005027136161ab883a9b03146c24c84f69af70c7c51c4d7184d622148d091ea8c0b1814002856d0281309e00581f9077e53b2555ca991eae0e0c7914a9987120e1478b46058d3a46ec30249c982fa3902302c6970c0a272436e4a83817626e24e4cc27000a07d41e5862d0fb62716a29833091cb020c0428a148c0b23943ed860491cb0f1c613800503ea07e48fa842906d651441564605984e181434e85d70aa1214e34d86f68c0b214c302862b0c3a2722302c3c7184e1a5c3958d710c0a0014005844d1a7a0704057813b138a27046bd88e5137d214e1e38c270d2e1cac6b88605000a002c0d5813b10a62aac54c861d244e2a0c69e80af1af629e4472c5b5087213142b088f711c935ee33e867b00b2125269ec69703ea07e469e485390a635c61e381f9010207d415682fb08520cc43ed86970daa1a748dd4d6ba8c2243269ec6d505f60ab263fc0371075309e30d869d24fd205e40b81ae984b0fbc9694c0f800a04fa5ffceb91dea0cf4768478386ba1e0a5fac5cb02792fce176810297d7007c2b8806897c70b248f08e2f0d6209fc13d822f273650fc48b4bdf806207dc39383470b424b1c0ad815d0aa604b46df4bd18d6e30649f38bc58c8e10d204ac007000605a4a8e809500bd2b1e0018169027202641e68ac6977300ac0e78156976711c4278935a97630a1c8f54b49897a1ae42789164968f0a1c1014b4583460f0c1cf4b4382d2055a44dc33d0442226c18a424f849e09441d34b419de63ac418f8ed08bc3153c2f0855296771c8c2b78068927b10841b486268af7195406b853503c2105c20c841b07ea047408d8d750af601c42cf85168af714d408e8025023624f440d857a927b14d408d811d02d2004428b8b3b164604ec2c78e648af705a4008893d038204e409d857b06612cee41384b3014a04ea59cca4f001924f60b48011004a164c99384350d36120ca7a893c80d301a42a74b37a382087259ac0050d3d01a603494e2809301a4024480380d2200a599c06929892cc603493768aeb01a42ba45e580d21792595c0692a05209e0348826965301a49984b2580d253fa591c06929f5135603484d4963301a4a7344e380d2138a575c06925390a66034829895c301a49904adf80d24faa56ec06928112b5603493a095a701a49164acd80d24eb215fc069057d251e0349358859701a4165491780d24d2a47dc069128d23360348e6090fb01a4737439380d20e4a40ec06917611d0603488fa8ddf01a473346cd80d2491a346c0690d1910d60348434874f01a41d346c5806601a434984690c8e4f9c2a79449276511f63498031068e08c43bc83710e82172c3c940b7898e02dc00184b0816f11f426384b10892001c05b468b80ee5082053c0a727e11a1e15082ff1599120603981d725d9118e08d8bc71c2510be03480150902167c23184670d261a64217844b22d646ec297856329b51a062cd85f30aa519e61d98d7288bb1acc3b9442f8d261174224442b8d5636ca212c6a3099e2f3c0018448883f001c030441d8d4252f2206c077273d0ae6008813a84cf12f46c242238dd21b62105c46b1ca908260bd808a840f238460e404d853601320f8c23b24a6087a0f7c23b040107b603e8e20837b21f41104183850e2032098c40d239501a60348e2c815345a407d4069903a392c0f681ef03e202a403481310d161a1c58c881d091601a40de89170306081c018802b085610741a492c70aaa38f47288dcd03e713c43b541bd83e607c4599418380d2107421280a90bf617f41d08183041219da0c1c069015207b40f781f1026210bc20e8069037a081c01882d701521a2c3438b19103a122c2fd8917000e17f433c81f303de082c5709517015e060a105c1212785060e2158207006210741a492c70aaa0ccc0038069103a2c6448b80a90bf61a2c343848b0572109425884e708aa4f0446388cd1192244444e891d0ae6506c72f831706621ce418a820b0f3a060c6dc420780d22cac05441bd83e607b401580770a1e039a034c00315d62b7c05480690bfa04846f54069903a2c640348011122d01a657586b1103a19e43458517015250bc2a581ed03e200040aa80050d0e2c6424586811b6202042728183037a081c03482c9247906f60de8add250630920dec6b10d3e099c36293c6830707cc0f78ad517be2c1c0418c9e82632ca40ac40a99632207434381f30d1607c424580a9004a004403040a9884a04c420e80a9073a0e84394842f030601f46bc8be9037a2bac104827b0dde1bc4366842684130a6c59141bd8e5200c435882c9259e109c11782090465060e40e8b19122e1a2c343848b084a04c420e80a9073a0e8492785a1164a1ca42a885550afe19e40f681f10a2e2cc40189519030606f420f88bc830707e40f981ef0d161a04111826f04ea00346d8808115aa)) (q (ReplayFast.packedGroup 6 0x7f413d82af0436519a68dc5530a9e175c2aa843f230e22f446286b922be21c485993331df12d265a48902992f01e496c85ff07362f960a881a896934d2c8338b491f31240e34a8693264641e2368c0790d9e12f41858697001a1b4442886b9265a206c83c48518d2a4a4a368c0790d2e0034367830b060e1b143508121063e0c6c5f2914f097a1a5436885511093175c8ce46d1a65a01e425e86950aaa15b4099843f230e22fc2eb882911ba154c0d381a3012212842d0838f02a6304c30686330fc206bc42889030bc6346c3688849192d346e68d8d1ca65b01e4996514f8d7201e48a7932da50217fc1cd8133034d2f9603c828103fa2f9413d51378d72453a5f2c697001a2f940088ef297cb1a5c0068263097a44dc238843b117a2084996804528ce03c412e8be4a7330a1c4a2532180f209f413d8395071e4c82105c20b00c14dde21184290661063e0088169027604fc0db818f06620d8412352a788e208ec953536f87364fb29adc29322e9271600b8927036a00aca2689c4a6b3164c24293a88e6b222446184550e6a10ea466d1ef1199034e00080d2a6971a543499322a67f234c42546cfa5a61b3c351911ea5a71a542fe92d30aa51b3e351933f0d721b3c2ff91268d9f4cfc35c86bd0d9e449c5f790c88d9f1a5436791270f820e6c86453498d22222434a919b17da116299bc697266d4cfe350933f26921a5c352891b0d224684444912320c20c7c1008235269615fc49484591f86139c0398cc11bc622ec157909b23923b729a5c91b23421a9483082030502244434a85530a9e175c2f985eb0aaa159c8ce8739086a12dc3e287090db54d2635186c5222d4d060188166a67f1c6c38b9331178644a299bc02b00e6073c6a7447d8d2a168423e92c6a6631c7438b912aa64f01cc45d46c58b3e1b12990c2bd074d2f765f7839b0bfe2f72988c57125014bde38e871b225944ce2d0859f22654bc62b99280a5db4bf409d52d38d2a17f403d92a9904e154294ec5c702754a2610e80bf0089034e0da80d2a4f3043407346c58d2a1b142a94bb58c8e00045da8447089a14c434a85170a9e179c3a0526985e64e628b0c63b22c106561e2862d038600440ca525f85fe0d8c1d35253877e0fac1d045098a12020ca095247a6460ab2916c7ed0de9044628e8110848b35fc01e8244a45754241d252278c860304a464899a3ba226415d521787c219040e6520b80760d442de883aa3ff0bcc08d51f787420e941f6827aa3d70fec3fb4a999e2a2a6479151cd9f4213c485551bb8ad246ec94251c18daa4f8436c51bb8ad250da65fd43708892fce2e1843491eb0f141d344138e0e23d45f9440f8d1e4622205c40b081e104c65f51b1874a0e841f68e72891b1c8c24651af83ce186498e88b8a33316d421c920aa3271cf43c9518b85da475a331cd5d0cc545de015801722ed45a62cf854ca2c31d543f3478f8e7a1e3a8aec64b03c10d662db8358a2ab079429080bd101545063189400901719044055021a4b249ba7f4c6230a6e10d2053c53b014d39c62e983730f1d39be2928704822318e40884e6d83d216fc48a4e698ec647f21ffc3f107fd2fce2968bf28f9b1f34a30895a9ccf07f48ff4c0b98161e4438f86a10e9d39962978e649cc30efc1f683a6919b0b2413f86b109960fac466404987e60122575c07915d5397e5e786a327de1bbc57f4e5d8002158c2e886710d2a112a728c07503b6073c071827f26c60e823d6c7ad04da1f8c99b4e4b8d5e377a70ec36706e6382c70e4e398b9e38de29884349c3b38740e0836706e638dc21a8e39001216840ad4e2983ea2d044ce4e219c4238a44b84e498d361fcc3794e4785d60b8c50d4df39be6267a722c96d10c64ef271eca57263625fa705ce0b1c1138e6341878a9c6f0dcc00483670b8a056a717c03b13f138b634b86d89c57415411d90909c5300f44d148a7896e1a5c4534bff83ee2ffa711c9fd13f211445004e21807200fc4c14e1d800a0db41b98573027d385e32787ba9c274de47684e0d93e207f45064e0b801219440aa4e098012056a6fec00902a90ebe4df89c708a2270a138c3af02fa09c26fcc0d922b137ce4cb8219133537c6639860f18cd37460fb83631ba1379e17f81f703ea0dbc12c4db183ee52a2139c1c904e61f9a6d7c63d0c862a921acc73106b21e020efc1df0a2a077c3238675038219cc36686550c9a379c6d8869d001207dc005815d02ae37c41b282b706920fac0d487c31b5d37c634e800903ee002c0ab8dad06ca0d241f58a2303521f0c1c183852065379e00481f71bce05740ab8deb87d64bba0efc1df03ba00242cd81df001636b40764de78d3a002c3e181a91bd536ce00581f9074a0fb45a241df9b621a740fb800b03f21a6c6d981df0c8a19443278de70de60bd416b83ed0f8606a46f88d910b4a40826f8c5a5228137ae6d891131b22404a6f3c69b03be378632786fa83bf1a7434d81df29ba1bea6d9cde103be07e40fb8db30d3a002c34d857f0c8a194432786f305ea0b5c1f687c3035236bc2788d4d13be2a4453187a3031640ca6d7cdb11fbe36447c641df83f207dc34d8daf0cae077c6f2d2f70de5378634e869b0df6375e32794dc9b7f1a746df4dd582da10d26e8c3f70691373e2c784349b9b07046e5c4351b371a746cd4dc785e20b5a6e2c5750895) (q (ReplayFast.packedGroup 6 0x3fcc80f831f0eee154c2a7861b0aaa159c99a8ea3004a00440b48b430d9e192c23d8235086a043410547778d8a0484021901f0d4240a418f87c7086e15fc2c785a120560cf43bb8ea3004a00440b486cf046a22323e3c0430d421a5434981210f8e1aac8148fe7063e007c2b8854f258e09748158ea3022a3fcc045c23b011504560189443027e04ec9db81148f8f010c968473780fa2b82367c06500be14fc245425d82d2004401285510a9e04fc09d859b079218841988369159907ce9aa813e822b0f24198408b867a2232021c25d25a6518c3508697008622ec0fd818f0ace155403c8073002205a491f802504ba07cc36292d30d9e10dc08a823504023954952886910de21b423588c91056244c03080ef0a461cdc3ca92d90afe44bc2378d1d08b23f3c86c945f1ca613d414387170e7246bc045473783e61b3c21b86c50086009434b923f02d2004445d80730d4207ec0c78567022a08d410091a100f2097496988510e6d1e7614393468e6f4b4c48d812ba28e1aec86c411580ca017c9ef81150915010e12e92d31dd6097496994630d9e04ac23880430afe09740f992d308ae2d24463886f2306080c100843d050208d411d855525021a4ca2f87170d2242948a3803104621aec19f932121b104ae12e8d1a8087097436292d3225e1a84969825d25b2214436788f91dd64b4c12e92d90d2a153c2aa81f30d9e11c421e8b490ed622f444f893b1192115c021812b0f8e451c35092d304ba4b6442886950a9e15540f9945f0e6e1ce43bf879d26ba344a3e3d0a9266a1a94838412b8d424b4c12e92d910a21a542a7855503e604aa021c6390d2a153c2aa86cf08e210f445e88210d424b4c12e92d910a2154c2f985eb0ace10d428c933703e61a5c018847d02ce010c095d14728be1cdc39c87590f3a0c52021d149229a3f447b787370e721f1c078812b008523e6348830d1691214638e871722950c362388eea84bb07cc36786a10d2a0c34428825d0b424b1c23e92d90aa615542eb93371df623e4481871d0d224d245a484f1280d240e36786a1120611c45d98b491fba1c5c34849038d423be474d871709e24d2247cd2d30d7a1ae4481876b08e223e464b8eca92071ae4278849b239a3a6c95389029df71a5c01288bb033a2d0a428c71b061a07cc36786a10d2e21440b38efb00563cbc9a484f10d4a1002797c69702ce00ac91f86bd0d72439464bc1b5002e01b414f935a90a321449a486b911f21dac22a8555118e4a048c1843b097a3dda47cc6b90d7a1a5c23584710d4a325c01288bb02d2004403c818f00ca155411a88f9097a3d1247cd2a511f1325e34b8ec51dee01e464b48518d2a13c44288b490d221ae424d843b117a232422b857f25b2153c99b8fd890a313c434b84711e5e12f442886bd0d723dcc45d807300f23eaa7b9c6971dee3a54762932d24dd3cbe34b8f0b264e3a0a12ec30d0d9e1a8412e84b7097a3cbc4e28f730d224d245a484f108e23dd434b923f02ce00ac74c4f738d7a1ae48758f7b053e2012797c6cf04ba12f47ba8efba5b21a5c0368167036a3bce0a88bb684bb0c3412e86cf0d423bcc4e291510d722142779d2d9250215fc2aa843f117a23244948fd684bb0c340f986cf0d421a5c0158073039e49bc45d881b1de62edc4e288510d7a1ae4875907d1df6097495390ae9de71b3c3508695026615449408199138a214435e86b927da43aa4e2c71d0e2e454a186c6c50d9e1a844e2830d1ec61b1434b84bd10a21af435c90d300f244ec64bd32d192e0032572c2c915c9233603c88cc861b1a5434993230619271638e871b0e2e44fc5e1913c861b1b14a3987170d8a51cc779830d0d2e1b147b983330d2e48fc03681f30d8a1a8419e821b040221b44898f2f0aaa27140b34f2f8e6e1dfc89c8d138d2a1a4ca05430d9de60c3419986970d8a1a543498167006240ec19e90690b421df496c85530fc641ac2eb86b91a253bce34b923f00da1b1436786a11de63cbc0b38017036a4ddc015803122ea3e5c81d8281053e128c8234ef38d2e07cc3628ef31ee74d0484f4ef38d2e48fc10d888d911a080210dc23b1dc907ce36286cf0d420c5c10d90a703e64d2c7798f2f063e51ca797c697247e01b436286950d26507c0b38017036a249c09c85550ace052c0b592d90aa641ac2eb85f30d72461c21a84b701a6201438491bf15b93bce795831f1ec907ce34a8693264607ca5eec5d7230d07ce853821b06160c5c36786a117ba0c7c77981f31ee53bce7b984710d2e48fc7794bdda14e086c18583170d9e1a5c5ee84711e5e48fc7584bdd83e61a545a486910d7a1ae47938bdd1e6107ce34b8167124e00ac2aa81f30801429e10d830725a61b3c3508d1b2696429c18f9462a14f4b4c34b8f6d20de48fc0b38eed006211c48538b490476524268ec69708e23dac91f8eea9a371b14969912e96931a5444488c31692115a414c0790062233210dc21b10524b4ca314b498afe4b6c21e4829a5a6086c18f945e84370c2c36784bd043620a447c86bd10a123e634a86932646412a414c21b0d9e0c2418f88f9050e12f434a86bd293209ac2eb888b0aa2230c94546d18d7243a210dc6cf097a0c2c18383170d8a1a8434a80790da2000401580250062325c5a4831f1a36052c09f81390aaa06ac21f88bd117e457c41480910502) (ReplayFast.packedGroup 6 0x223c7029220965f146c16e835503d602fc04394cd237d2c2e1aa8039161a2bf457d87fb07ce0ecc733492386aa2e845b38b7907ce46fa455c47b02ad1f6e1ad883a8f171fec1f38d388ccb0d6c1d981fd24010c863fd920285b71ab41b98c61188e317461d873f0d321a4c37086c70d921b7c37186af088a083c33285c50f160c8463b8c41189a30d463982db0766248c629836711550c861b98c610f1631d439f8321189230f45aa8c3118d6319c1ab82db07661fec1f386631a710c86291860f06421f6c63c8c371886313c63687fb07ce18fc58547db8c1e148c3ed8451186631c461f8c4b07660b6c1ab8c448fb710e488b43218c1e10e42918b4f16ae2d2c5ae8b4d16b618fc16d83b30ff60f9c228890d116e417447b83210ac11e2e0f48b5716b22d545ad843908a238d2332c37318c231d439f87910f164c041a5872b0fb610d4628852318ca30e40f281e90cca2cbc5a88b5916ba194421c8e4316b531963fd8c77087238fa61cc5230c5e31d4690862f187231dc6208c4d186a0ecc16d8c65116d31d62da85bd16b131963078c7518a619144918df098a318bc61c8c65189230f45aa8c631862314463585b503d2147416d83b312461fec45b8c670c8a31d262ec6ad18c2173c36386af0cd9311e356873f0d260bfc36486b1188d30ee61d86c718b130ee356837316a6318462e85b903d21cfc30786e10d921b7c3718c3a98c31cf49c3473f86da1cfc3c643738ba60dcc3c84c4786e2097c9748258987730bc62d8c611876311c5a9863f0a361fec1f38b0b85b60d5c5854c458ff60f9c31d88b6987330e41f183df188938ce2918d218c1e46625fac3b303fa38ca473c60f0b6a243c47384c496170ecc45b4ac997ea2b245854bf5807a00e45cc4ab198ee0864690473b87ce489a38fcf9504763a3a360c00702b506b638b831f035918b6316873b0d8248d2316c73b1562508438f8c070c5a10841e88bf50f2518b66038ab10fc21894316813c8fd70f8c3f554218d821a7a39dc6c128421e3439d869ea8431b04210869f0e761e2c33d87290fc12fee3fd83dd17f622b263ad4210c12183c63a542198d2181c6324e438c761fec1f1875b1c8648e2a0dc7fb0c761d6c91c541386da1cfc198540b87d21f9aa04c53908694fae394854ea7c3131c21a4d318e421a84a50475f9a2250948f2875f1a614f3e323864b01d94f2608e8e5305fa48f29e2c721298130169698beb003e2c6434e927c816f13ec05b4acf865e459c6998acf0e991d7e34b86950d2630143af5265836a49929e1c07715c14f062cb8569086914261728508a77b1a9c3918beaa7671064210839ea76314c429f80e6a75f1c9434f86b3092510be014842ea75b1ca45f553a18afe4e82229c471279e114c252857f0bae10f49d0c5550a994e7e2c7816f02b5091e0b48246a737209c2a9535da866112a6dcc5111b714d6e31184349ca714d47295355a4ba1bec17a946e80931a6434a8231042608bc02482108133459c19785730132468a9a5c6450c054d061f583f503414cde01a881aa66b14ec36c53218d4a4c2c26b82a923e6143c24886d8a5773304a2d8d0ea40f1a0c90352a78c964bca952c6b30b3a4a8e2a991e98a9e11a49f386470c364e9421a51cd87560c1495188a9071546fe17183b3082946be1e181992a15454e2e885cd0d0619ec3fc84e4a29f184c04183b9123142ce02c926889ab0efc26a45859166473c2c250a98c8e14bc21a491787d608541098363122d429e2e594b6a05f105c21182d69f2f1ab49164f7b89e211527b9ce7329461ba49854f2f8e4e15442a785e70b1a10d258cc001000e15c48e9869509662c642254efb8caa23c258cc44116321532729c0d9281d390629a84349b3f0bc412b841905ad35f617882d70832097a134c28704d108ae1b08349082e0cc2114c6b928810126114822b009134ce00e92ba9a3b01e414d804d04fa09ec10a938305e2398268dc3850d762512689d38319e32ccc13d4c9786220c2c44648f9923a246c8af91a111f2087a601ce1d06821de24b2c4bd12c92f5635793a8976719540ab4939827e0d840f9409b9afa18ac40d893901360f240e149138e3a34ca436c03327522d0c0ab816d0929010e9a580428f8f0ccca4f420b8e361c5c81740dba7360d0c1fc95188087010c0908fe701b6010c090831f28b1036e021812128b2010c0908fe70e2e1b1410580310f8e010c35086970d2a048406d846b1182004445d816904ba019403085550ace15b411a92a5040212dc43689130e721f145d9859b086a150436d8d99158d2ece0b4855316860324325847a91834acc80f40db8d8a082c01887c7086e010c35086950242230424780db203d230621b801102d209742aa85671caa08d436740db8e2e082c23e80310f8e010c35086970d2a1a4c0908bb301b6510c738854f0aaa04a40978e55087a367c6788bd5046a231446082e30ffe0d740f383b9046222844898333028a1ce418a8c030c320f6c7204bb38e2e000c00b80310f8e010c34981211e3a2d24437889f0402080c11a8281050e08c48008333275d036e018800d01b6155449dc1150a9d036e0188e55087a08d445e822f1192115c2bf855302ae192c06d847a920700948f448f9860e08023bbc025002205a4367420b8d8a1f1c21b80430d421a5409090291fce)))) (q (q (ReplayFast.packedGroup 6 0x1c843a387cd0c3a10d43eec5c50a9d1f6e35087d30dbe1b5a3e6cd31065a1a843e986d70e421d1c1b693c527b20fc43c5c70b074d1d463a887ef27891d4633986a10fa61c843a38d3106da1cac3ca86450ea250943c8475195262a8c50c83bb0c221f321c0c3810b7e206239fd24119791cee2f984348cff00cc9f346798bd615b42a646698bf612b2332c4cf0d4636a457f45618d46133c5e792490ac118b639385528ac34a1490785310ae90066038801903ea19fc94691f28a471a9414c44c3872e0e9a23cc32f2345029e167807504f6029c074441f805e4a3a20ac0350d6e08ba205c1b524350a3e0b4828e875b000c3538b3a86b7467c8c18091087e06ac9e9432392d223fc2c442db8eb61faa147c003083d090606a9384832b07ac48a403f807e07d40ca820f8796504a0cac03f000a2aec0e084351c3a464c6d541859c1a07f44e88a1f0e76285a079c1fd0515012e17f8258807f18b434986ad0e7e31846238c5d05b61c2c37086c70d921b7c37186af0d62111410780f3009607a41ad85bd007e06541478241191e325464981851921090639f8c61048200fc1ad85bd03d2318439f8373027a20ec422884710963574427896311c648243a88323195a32cc65b84390c1e11e42b084510e564e7465d432387ce1e2c1d58323075a326464d85230c1e22421d6c7fb075a329c291860f098a24340408635235e32c21d6c3d10a3a18fc44887e90c1e181c3ca866519550c8e1e88ca9195e3274291863f11221fa430487950cca32d2147c1950e7e3184120803f0b7a0d6c0f4828f03fa0ecc81f8eb106460eb4986878a875b31845588d5706ce4c4c3c68d630fba11441d383eb04f234bc1329046851f00fc2de835b18c21cfc1b9828f19ee342467e852307ce18fc3fd81e9027a20ec1e8884501a235744b18415121a1fa41d686090f2a33a43328d06851f00fc2de835b03d2318439f8373051e2114423884b1aba213c4b188e324121d4409e83d108160f9c3c583ad098633d4672851d112218fc30387e919f21e54332c1992455130e3fd85230c1e1314448890d0102339c31a91af19fd102e67d8d050872183c23c856108a21cac9ce8d0c851f00fc2de87da832b1cfc6308241007e16f41ad81e9032a0a3c6658cc9198a331c0c2c7fb0a460612147c03f0b7a0d6c0f48c6103fa3ac41918cd719ba3364291863f10761fec1d981fd108e03446ae888f237e243414783dd0c12185c0408ccd19b646bc5e9432386e6019c1d981fd0cd2211c4478679051d06562de81e90329090601f85bd03d20b8c16e8195991232146438c81191619a4291860f109e2242025c37300960b8c16e8b5e8097318439f837300962df45b88b7f16f22d7c5bd85b506aa1fec29184390c1e18fc5fa8e3b11ce0f8c1ee808916e62dd458e83670ef5012e630873f06e6012c1458d93048207f45b3819516d509065c3824117050a2e8308eb108e2419a120c5230872418471d819503fa2e245c287fb0c7e239c0408087023e2afa0cac60f0a4616d45b08b6f16d20d543fd83e70c7e38cc19188b68097318439f837300ce012c5b08b6716d62dbc5b483550a4616d421c860f0ff60f9c31f8e3b11ce22dc04083b50756046c58d8b6300460652025cc610e7e0dcc0258b8717122e0c5c284390ff6148c31f82411c76239a120c67900cd012e1b98355076607f481f8219081609045d58b9117461fec1f38367009635cc910931311e6223c1458ba8881708640fe83b306aa0dcc5d08b9d171a1fec1f383670096248c910931311aa223c5cf828b82220adc14542418b6a0dcc29184390c1e37ec82e8dff04822e4c5d3836708a24c4c5d7424187ce34b462288b70c7e2e945c78153167903ce62386930d5a1cfc38586c9041e317463086c7088a1ac437186df0dc20b6c1b987c501e600dc20583550cca130c5bb8b6517322e6c5cb8b95076607f4307863f0a3609046fa804b108109061f387fb06e61e2c45b887f0b560904980884184322e2a332c2e305ba320a261c1e906e61cfc630803708160d542618d3f193e35046678669076635743c544c383d20dcc39f8c61006e102c1aa88410cd235742618cd11a8632841d9878a898719a4427860f0b7207a428d84c311223352261c669109622042dc81e906aa130c4488ca503fa1994120872b04321e341b38d1891231fec31f866e9083019c65188410cf3020408d802323c5130e0f4884f098619a46a28ca307ce19e2334c5b91b09130e3348d84881733bc5c08cf319da33ac2dc81e906b61fec28d81858c7e183c0c240f381e633bc5c08cc319e632346768ceb0b7207a41ad82dd07ce1fec28d863f0c1e48e445a866f116e243c48a88e3253e0eb4477896d0fd21c642058b011802124404080b90986360424d895088170b7401c92e281e72b0c079840b05c62242205cca315f632946418ca1193e16e401c80bf0a3618fc307840a91230ecc0fe90611d6207a41aa8ac900722c2c2dc8b0d15fa2c2458385590ff60f9c28d863f116d03ce600808101e60b8c42040f383d20d546518ca51942327c2dc87fb0a3618fc30780f290830d541d981fd051e224c44880d1108250446a2484183d21fec42083e719a6333c66885b90c1e146c31f891495870d545bb8b6517362e5c5ca82dd07ce0ecc0fe87fb165e2b0c6008081051e) (ReplayFast.packedGroup 6 0x7245528ab310be16c4611432382160c8a1b5c87d249d0d661f6902f07390d5e0e080090d364f9c5e28468836706cc4f089ed13c618ec085869d00121e546d6815d02ae274c1b285cd07ce0d143de878f13d21d542d89161184625a20d9c10b0d3a00241ab81b306021f0a1abc10b0d3a0c8c3de434583ee1d42191c009060307dc0f38deb02b9079e00481568367278c4f68009000a002c3ca87b70c160f740d989e90eaa45844b4921506b227540ab83cb03ea0dac3e98330836700240858157032b1f4c738410b8d3a0024002800b0d361e543a9877d2432079c085830113c627b431d87fb036627842d683230f6e182c1ee87e712da0ebc32381c1215210d44ee85190a6a183c0ca8974864716b44f6863b0d3a07e43ca87c313ca0f141f5839d0c0e05e42f18c23120d06ce18089ed13c618ec08581e70d36486434e877d0ea6002400581f903661f0c1e283eb073a068c09481568367172c3fd81f5041e27540e08009000a002c3ca87b70c8e42a4305843513ba0f741d585330a6a1f9c4f3897512ce25bc17681eb23b235cc0d98357136604a44ca43018216079c34d92190ea60704004879502ae174c32c83010c8e10d427e8323153630440bc827286470024191815686031d4c34d869d0efa079c1a2800907e6055c32c800b03f21e543e183c5073a05e40d182730601196634e92da868b042c0f3869b068a48621d7c5d302ad0d1634d922d0a6600fa180c12915350616002869708922a1453d8a9b01eb10e407a410b8d3648640f38e1d0d3a1df408587c3078a1bec595925c82171a6c34e877d068a079c3db81f50d3648641078e1d0d3a1df43a981f703f21e541d7810b1b5e0c0444887530012002c0fa81f914e22a4452389cd14160f4492e86c91656287c51a80ed030a03041328f90860300240fb81f51686096a085c1f50d3648640f3820f1c3a1a743be87530012001400587950c16278c4f689b313aa0f7431d83d10fce0e9c4b1810b139e497c92e410b85b21fec1ee88ad03d6042c4ba830113cd0ebe004869b2432055c0f381f5041e00140d581410647174c70e919283cf1a6c90c869d0efa1d4c0e080090f2a1ef43dd83eb02ae174c40a90a908d2220432e888f0cb20ebc0f38a79154627ac54785af08a20c8ca0543af9366271c32c83af137e502c2d783228cbb07e40cc8db48cb3196432e41e791021a6c00481c10d3a1eec90c877d0f7a0fac0ab85d3102a42a423487530f2a186444781e70cbb197431d863f109e29ca0f3c69b24321a743de87bb0efa0fac00481570ba620540e090a908d2223c30c81e711021fec3a981f703f21e5443f889187d2502c4b68863039a02e49aa487f93c6277c43f89da911f387434e869703f214dc40e85f9073a0efc3c9837f08821d3a440c69b0012070434e87bb24321df43de83eb02ae174c40a90a90ea607e455289ed156a2a4431e81e50ffa22041ce83c3139a186443f8a7b0a6e21f243fc5af08a2147443f48818ffa07048548a910bf2066440e8435139a29ec28c86190b5e114443fd495116509ce6d783e904e5211e4238a2681e707d45028a77143603cc521484f950e277c54885af1c99211e4538a0c908307d4a2a48158d2e1a6c90c8e1d0d3a1ef43be83eb102a1b7240cc503086920561e08add1a790c8617183208fb700f44bc46e1801205722fac8010ffe2aba07ac1f503ee0a2c76e823b213502ae39087d31a621a843a3836d01ea0f1c05582fb074e17d41f893c50fb6191c29986e10d3e07dc00481c129e610d23edc0ab1a6203d417d87210d421f4c3a3836d078e0e9c2fa84d507de1f6a403cc5b15e200ec5ab47db8e421f4c69880f5078e1a843a3836d01560bec1d387eb0fb517d63e987210be91fae1fd83ed0f791f6e07a80ab0d4234c41e387210fa61d1c1b682fb074e1fc437d86ad06e652040ac47cd8c960fbc0cf81e08f970bac382478b8f8219243de47898a3e1c123b0c1e503d62b623a8c3eb069102ae3e986a10daa34c4390874706da4b1c3c883732902456c9b280aa8ccf07dc358869e815703d407b8661002e02ac09d46618cf61a0c272465b8c864df43f245f58fe21ef22afc61d0c8a10d21bfc5cf09150cb6322815c81eb1a843e986d70e421d1c698836d01ea4f149ec83f1077e1e2a07ac6a10e420cb434f81c1001207dc07a857f294e2cd420e87d30dae14e43a38d3106fe1ef41df855f073a47b41f7815c8abf17e40cc84350ba604ea284c3ed0df50dfe2bf87210d4210743e986d70a721d1c324878908690cb63e98721065a1f6c3de432d8e421a843e987470d360cb491a8372865b03d419683ef07d615fc0ac432d9a620efc39086a10fa61d1c36b836d0f1503d620e86a10fa61b5c29c87210e8e34c41b687510b5603d49e287ef0f2210d43b081c10d3d03d63a886610cb616ac698832d083a1a843e986d70a721c843a3836d0e561e5430e84350c92192c32280f51ac2306c6b187cb12aa258c3c88753281503d629c85ab0c3a10d42fa86450c9617e485486670cc20db4390872b0f2a16d42dc85090f96256c4ae895f11ee372440a855f086e139404080f506fe049c5628b6d167e2e9456580bd05ca04021bfc9c717c21a7c1bf88068a130db46a38cb915462eb440393af024e016401b8be70a122c3a3a8c751083a1a843e986d70a72)) (q (ReplayFast.packedGroup 6 0x2a7c42d8081010e0ab450c48a783ea07e42d885bf0b6e2a7c4d38a9310b60204042808702520ab44db4893909a042a12ac20d05ce065408583fd111e1084214869d0d2e07e434d84091126285454092470daa020412a87af263602e44989394912724cc41e892b11d6146434d852f0a6e1bdc8ac80b9114e22444498a009123002400281f703ea2242453c421085207d40fc82e90202040c040803d055a284a204c933107a0b9c085819508421a6c28c81c103ee07d417284090a5e14dc37b9159017204040818081010600dc12d81cf038626d401e89be912727f408889f88dff06443e0420d85ce08343838a9e841b0b9c08583fd0cea223c0ca842108521a0c34e81f90d361bfc1068893248e138c3838a8091271c1c50d420d85ca1c1c28c8009000a07dc0fa869b150214bc29b86f7151629dc8ac845101720834502889186de018412d46ff85ce1bfc25b870710ff1a5c6e08aa688131a5c20446ff8d3a175c2a9440985021b62173c19502160ff433a888f084210a434185190d3a1a5c0fc869b1316263c1738979248e138c36a89850f5e26343188609081224cc37f44099c3a26442d885f50a322454736840912e20d941b7887f12ed0b9e4c785190d2e1a6c14082e70db21c14297853712561bdc4c3898311d6456405c8110911f150434d85350f9e035437b485d87ae47320cac10b032a213696c93948f9f07dc0fc869b0a6a09cc37b479191d21b620cac6830f2207dc08583fd06921a6c00493e70a3207d405c8503021e09641d383a9102a1b9c06a87cf14a62a845008a9f13160d4c0ca885c8f9f17d428c81f703ea21343e78a59155e26441a782eb10bb07ac42e91d708260cec715488186724fea3e7c51910fe1f3c5278881151521fe1ae81f712fe263c3ac82eb1cc642bc93b910a8f9f14643e7853710fe292c53b88818eb2217243fc2e908a2083242ec1f703ea21723e7c1f703ea1f3c526887f15011f3e0f586390b6214643ca884f11021ebc447875914ae1f3c52d488f8b62161c8e789410f0522060fb81f514aa2a9c43fc75910bb42bc83b823b082521362fa85190f2a27d450389fd140a25dc2d887590c7207ac426853713f61f3c504884f0f5e280a427cd810c124832426c9f908a244e240ac5030012002c34d80e90a821bda087c5030012002c162810f01d1202600481f7001607d40fc82f104ae49e416b47cf8c2a200498e87ce817f20244e980bf12e9202606080bd12f5012e70e81f703ea012a3f3c009000a150429e80628f6f114405f8e908e8b002400580e50a6a03b21eec60d0c1227021d7c6110c2a29f21c6c6970a5e14cc36a427385e60b5a138c47113f1089e004800503ee07d4a52410b821600240ae81f707ee055c1b287ed069106ce0fb81f51f3208ec7cf419585ba0bac51686e7153d042e13881b3044e2a941f481951b5e042c004879502ba055c1b2834507ba299a138c1b3044e2a941f48273032a36bc085869d001207e4a6a833d14a6055c1b283450f7a299c1388309148109c60fb8365068a299c0fa822b024e1d144e38a930c2609c2158ca710eaa29b2113c48d021607dc3708dad04e61edc3aa8a350012055c1b2834514e21ffc34e854f0f7a19c43c7834908360f5411381b303ca07d43ca822b075e0ac412b81290756282c1c689cc8f6f042c34e854f0dc200240fb815706ca0d143de86710f1e0d2420d83d51b5a09cc11381b303ca07d43ca8a6d156628cc3fd848d04560ebc158825702520eac50389cb071b0b74456817d0719089e085869d001205740ab8365068a1ef43e9822687bb0e0c0e4886312da1fa2113c1f7021600240ae815706ca0d2420d83d5068a36b40ca8273036636bc0f281f51ce208ac15883af04ae0f743fd875514da28cc5038383044d0f760f28a71146a2acc50583830ffe089e16e822711590ebe0048b428563291c3aa8a44832b1f9c004810b036609cc1ee83af02ba07dc0fa87b70456055c1b283490d3a0d140f28daf1b5a106c0ca86970f2a4b649b2854f0aaa2d0c5f5812904ae202481b8fe3056229c40be89cc901307dc40a908f21263ad484586bd265611c4404481583ca0ac453889cd141605f411d8ea085631d545368a33140e29141588bfa8fcf07dc085800904e60f740ae815706ca0d241a2841b032a07d40fc94d520862d0c12b8ebd0476282c3aa8a068f6f042c004815702ba0d941a2869d1099065634e81950f791d463aa875914b91966559875b14b10ebe1ee827302161a740048dad02ba055c1b283450f7a1f0c1d78659146a1d540ca8a328cb307dc84681f92172070434d82b71f661bec28a85031ba90d5e004869b08ce173c1ab43dd80120f742f1c16d02ad0f760858dad036628b455283e91b5e07043ca83dd018202ec543898b0a6a10d44a1864712da2a74431818903910f7655283e91b5e1e549be894287170da44204273801209cc0ae43238a821bca139c10b03f20c8c86081f7212a06cc00487951b5a055c1b2834506920f54139818707b909ce0fb800902ae0d941a483d5068a36bc005901304e607240d08a7110ba049c4548a4707560e2a1d7c0090d360eba191c69d0646153a1d7c4670ba20d5a191c00902ba1a7419187bd0366042c00481f70f2a055c1b285cd06921e3c1ea8121075d0f765388a23056e196a1d7cdaf04e6) (q (ReplayFast.packedGroup 6 0x9544af89ee84ab25e4509852b0b7a0d4412a810b0382001417492ed1a5220ec2e08089109610d446985391afe286a172c10b03821a5c3e980ab083a1b5c2e09408848b00ec00282e5027108e601d800902c20014030895502e21a740fb81f503f21a6c3ca899f134625c44c9823913320b944ce834d076a09149238d8b08421f644d08257135e0f5c4cb87fd11720ba4973424585b20bdc17782fb132e37cc12289aa85cb07e40fa810b0ca20704004800b078e22b4156841b26ee0bbc17d81e101564f6445480e90aee42a211cc9a312e214ac4c98009000a01844aa808312be265c710834f047100ee002803b032a04e211ccd8305c900ee0bc800902c2001403081710f2a08e4173895f007506c619e838080770024002806112aa281c4fa89f9132e25dc4da87ff06be00ec29582e5036227ba172c1f707720b9404181051cf6220473f41b18d921b2c50489fb0c2a0ef445c808503610b9e0048161000a01847108e83047205c40fa81f91d8a3ac414382e712fe26ec50780850d962932173c00902c20014030869b1c4205c434e940517fd08e60048161000a01840b881f703ea07e417587431c423b447418eb91d8a3ac411c82870f120b9c6bf8749125a26b44cf9215067a2c12173c17114960b9c509478982e2295c50d82e797fe1fb417347498b7a499c6bf474383ee0024002806103ea096c4fa89f9132e25dc50287071266034490542eb800a07d434b869b0d3a07e436a88a90db21f6492393770271058608581610ca207042e184350a7a1d0429b869703ea07e434d91c10ded05860b0810b028e002c0e086510b8610d429b869d000a02bc05883cd05d6224c456809d0b7315143e142eb800a002c08586510382170c21a8537016214f434b86d501020bac2fa814712aa14643a083fd0f5e16e40f080b90e861e2498d8aaf13562a2c3a48a808f1325544c88971130e26143a4c5bf0c66213a3a1c98d26362a9a2dcc3fd03ee07e434d81cf11d21bda175c10b03821d0432885c3086a14f434d86f305d6387408581c10e8219442e184350a7a1a6c73486f7021e4bc497942eb9c3a0584085869d0d2e0bac1fe8e69074e1f542b9874e85d7042c32881c10b8610d429e8741033f1a6c379419583ea083c70e810b1c62065473441618216051c32881c10b8610d429b853d0a321d040b88009000a1a5c00581f503f2067c36a88a90db20f2c9bb91f51b320ab420c834b159a020405781e1026a02e492e85b905d605844258dc901fe2ffc4bf42eb85d61d222dcc9ab263625c2175c5b902c6212c46982eb12ee1c1c50242eb8072263c4c382eb0f11067e08586510382170c21a853d0e821a6c0e781f903a207dc0fa819f26ee51c20cfc10b038219442e184350a6e14f44544195800a07d43a1820f081204ea0b8c1530217070400281f703ea042c0ca8171033e10d448785d30b9638241fa87870691243e0ca81c1033e10d40b8810b1a22243a4b3c5cd02b523f600281f9073a0f0c1df81388b0f2aa454b8607154218c42c3855d241223f24afc1f703ea096a208c3fd0ba61d94208495d8b961e1e3c381f292a31a6c4a886f492b7001409d495583d607a44b849518d3a1b2417d83930f7924ae30391409247172c09d490f91e623de004816d02b523ce0fb94ee833f042c34e81f90c96195c47987bb07de0f140e9839c82e323dc0cf8195021607040b8890d83a610d2483ce2112ee38bc4cb419f833e23de0858421115a23cc0ca8dcc91cf07dc0fa93791c5627e246ac50f26151ede00287b6833f002446a819f032a042c0e0800503a610d43dbc5c9027d1d264d289ff007226220cfc42108521a7400481f90d36056c1b0819f24ca491a0cfce1d0012056c1b08749032a042c0e9842911ce073c95081f9083207dc16b869b000a019423388f7033e241c4cb8a0113f227f44f8897700761eda483c7491c42002434d846703ea3b945a094d8833f065408585170dca4dec363819e91ef070421a85ab001210a495081f9083207dc16b869b000a01941a588f71c42391c714883b1096234c37b851715fe1c0407948f7800a002403281f5132e27cc4fc897700762d023a4c69d0d2e1f4c3a448f38d3a192c32b87c291cf00241b1815a833f108420c869d03f21ef43dd819f073923960fa94c8832b1c240ca48d586c2056a173c69d03f21b4c3de87bb07de067ca61408985ce022450a48ad83f24b7a454c6972961229e107813891271a740c981910f8521fe34d887e832b065434d810b10ff07dc0fc86f50de6140c1fc852f11d238b23a8c1f707ea4bba32cc7510cb22a823a8c751154a1d5c529484d87ea36c20cac7ed03290e061af8380907314bc71646ff807220e2044c2e7011226da173c6ff01060b9a37fc973010e27022d9ca0513ea27dc4f988010b6503d60028697089a26144c180f51311102634e81930dfd0b9e4c2808991ca02244bc425592f200ec4cc405783ee07d417e805704ad083634e869b18050656384810b032a02e44264195832a38741068aaf05ce1084214869d03f21a6c12a8a1d248e020498d4255832a38741068aaf05ce1024383420d832a0b9c1068933107a095444980b91152205428184b703d638742fa84210852146445388ad0102216c545887f0c72213a456c4b70d2e07d40fc91c09153108421481f503f2) (ReplayFast.packedGroup 6 0x124408e85350ded02fe1b18154813b00ec004800b013a0abc072810b0202170c00285c700c207e44af8907017e03d676282b71d2902fe08581010b8e170c004800500c2257c48381f71d710276004810b0202170c00285c700c207dc04e895f120e3ae204ec0bf021604042e385c300120014030895f120e1a5c2e281610ce61a0c59885c10b5602140408281007615fc0058edd05f60bbc05c80e70a1e144c3748eeb1dca48cc59b84b70972027407a42ef85de002408581010b8e00ec0fb81f928de055217dc90712f62894519899b13e20ba4295835d1a5102fe08581010b86002400285c700c2257c01d800b09ce039c12089f1017e0652120c69d03ee07e434d88e90fd61fc436486f282c300242e180050b8e01840fc895f120e3b12082c6bd164d040601d800903ee07d408082f704b20d8c9b44101820205843648085050200ec08581c10d3a002400281f7001607e434d8105030a23a437b86f5245a1d043d786cd00c62ca429780af0aa204a40ca89071dd62ffc76284a31d71061607385151031041608081610d920214040803b0216070434e8009000a1a6c3ca83d508321fc437a86f30fa61b4c1f683f30e8219343c987c300c636ec21a85190a8a03d40c282e9048225ac6e488d3020a1f2c01e8a768483250c3f289e90eae275a080c1610d920214040803b03ee07d40fc876112ee2814176810105de1f4c36989fb1cde4c6c46980b911d24564a3783ed23ea16ca080ca050a5a0bb401d89cf0f2a27c405d8101106a258c1d882410f621ebc4fb8a030c6e062ca9142419286282a0b0c1c104aa10d4384825502c202120e1c69d0f7619743de41618d2e138c36a40858076070434e800903ee002c0fc869b010a1b2c36982550386058421a838d01ce1bdc3f588e882c307e40fa810b0b82171c055816112b64ddc56d4161800a058408541c383ea07e417c832504822b6c1e381c284e7164421a425582161a743228e168483021436981c10d3a0be429d8d8b0f1610d20e1c10b000a17040a0408583f207d404286c905f634f46c58adb078e1a743e0810b000a0902042c1f903ea042c34b869b2382021432686f682e302fc4ef8987017628a2042c1f90d3a1a6c0fa86970daa0f3c92384291152042c0e08005010a02c621a85e50b8e07ca042c1f503f222a434e869b0d2e1b541e7924726ee0bdc16c841b007600248e0800b02e203940e085190162530c0e1825504e602141f783d907fa25d44c7897d03ca0f6c40083aa87fb07ac1fe83db017626e45108a31076a0d5461043fd8076042c3ca89e713aa20046c3885d029a275a1ecc40903d60ff44f389d313aa20041ec83ab86aa0eac8ea440992ea05f44b943fd82fa2a0a1f7c9d9130202ec511408583f207d434b86d5079e07040e1841b298605c41ba83ef1dfe3e4c7c88383137a26040428a6087df07d49bb81b3070307e47468e8b1d2e0e0c6bd437583ee07d47bf8e8704763df2139c9cf12ee27c44fd8a0513e627dc4da80bb075605f430b80851c3d0956004810b0382001434d80630e821bda120c545028102c60fa81f90d3a1a6c34b86d5079e491c21491c1016225420cac1b31d2902c601d800b0f621ebc0d4403b84aa00ec08580b1048217fc0ca42418d3609049ca86fa84ab00ec2bd81c10216194401d80b10a6a10d40ca860104a9065601d810b0ca2070400281950a6a10d42e085c70276001400481c10216194401d80b1032a14d41228435014a50b412ac593240d091621a85c7048906560ca803b021619440e082551c620ff4139888f086909ce0ca8255021610240a385c112b50956058825500761ec40ca8273126237da139c255016200ec1fe81b110a5095634e87c3007602c41f781b101fd091608d811905fa2b320d8c1f703f209ca0cac0b10216194434e81e1272a0fbc3e140b18216163c058417183ea07e41e7832482c3171c2e0813e81ff1a6c37d40b18076035408586510382205421a403b8216051c01d409d81fe4c6c41b8a77152a2a0447184c48077042c32881c10d3a07d401d809d079204d40588e1d0b8a0654107843504aa1ef41fe9395021e0e9a058c1f5013a00ec1e480b1083202ac19840b182c2027401d83c902e2042c32881c10d3a1a6c12288930eea09540e181e10f7a020405c80b1036109160b0809d00760f240b8810b0ca207042c79281086a070c0f08081258e02e440a86e7036108e60fb8f011e0a0cf478740b1800a002c36486c7016106c6004800500c21d0c7108bff1c790276002813f0076027444983fd04720f440b08171021619442f283750362387473441b18012001403081f5048a1d0c7108b4103622912122c1f703ea1c3c12283a683630024002806103ee07d43a18e211da238a45a08eb9036228da1bac7d304710b9e41c8542813b00ec11c83d102161a74173950b013a0dd41fe85b886eb042c328823900760f44a85809d0bca17040b081e109c61c24281854285d7265c5718a06847300ec11c8c0e85cf0fbc47e42398216102434e85450f761f041fe88fc8077002c002803b015e042c32881c112b6170426d84348077042c32881c1000a00ec0fa92ed0b8210d40b0800900c208e40b881f90e121d0c7108ec51d060a1c758425583f23092122c25b06e908e61228239007605840b8810b0ca2283c004800500c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac4168410b8d52487a02dc53f00b652aa080c1f515a6003205fc5c5086902c635e90aa813b098412d836325e902161fc83f302a900ee01d809d010a19cc172409d8076021420e80b10076042c0e0809c8163042c0e0869b0162043c21a40b18cea00ec04282e4813b14e421a855f0c9e4f12044c64d1bc100ee08580b100761714163403b817e0274044803b02c2040205fc0b10b4e042a058c0bf013a070c044803b021607dc0fa81f90d361e54177822702020584317864d0c8a095408786fb05fe0fb416b86c704b202c41ce41c3882e070a113c10b0b86171c04e8089001200140fb81f50d36096c12086f3044e01846fc86f48483022408585c700760bfc1218dfc813b022401d80090fda37449b4810b0fda02246e8864f0076002404e81c103ee07d434d8435048203ca177ce1d23f905860e0800900161a6c21a828b0a8607dc0fc81608517140c191818482c30fb46e340bf811202fc1c58005027202240fb81f502d2096a05fc10b000a02fc0b08100848707dc0fa810786c60962080c1070382131421a40bf8076041c044810b038200243f887ed1b6202fc0e081f703ea1a6c080842904831c3417886f704b61d040cdc169044d04066d8800926d203ce0fb81f504b10226042803b0216070434e800903ea1e5404482fb01e6066c198884107520f241e587bd0fda39a40aa85c7025e10d408089e1139e27a44eb89eb0b6e1844396834f0f09040634b82410dae1b943738539020109060f28a0f14b227d452489bb14a20b8c3ff835d07b6184c4e4419b81120bec01d80092a1903ce0fa93770076042c0fb81f90d361e54317864d0c8a193c12a810707b2043c37d820f1cc223941f682d70d8e23f4058c0b902f2066c4ee8a851c8a250a044c0850076042c0e081f703f21a6c3ca80890e8202c433a862f0c8a193c12a810707b2043c37d83ed05ea1b1c1d3839d05ae00fc1a581790172066c0798a3c8337066c12081cb10c2218c477896d0fd22a446c08aac8337277c4f286091b0212640cd88ec8483079420383e907c22a445598aad14ba146c42783650b7e26c2079c9dd142a2a144fd81e507660fa419040b1821602242e181c1010a1a5c21a853729f10226044870b01e602c401d810b03821a6c120810f8c9a193c37940f3811210a420d80b1010a00ec085857f0d3a1a5c28c8683021a1c340878dbb0f261f3c2048303055e2fac0798243051628dc51d897d007a2ffa145c1f507662d043ed8a12848727cc1d989ee81e703cc12189f513e6273c4bb8761069a0f848c540898162021401d810b0afe070434e86970d360bbc2e38dbb07fa105c1d483d9086a14646038409021a2fac19c808906ea14d437986f7055e0a2c3d7824313ea27cc4fc8a07141227dc18285bb076d090e2fa8242851714ec34b869d17d61544094828a86eb042c2e3808500760704004869703ee002c0fc869b030a0b5c25186f681130ce417783fd0216171c20b81c107b210d408680b1180e021401d800903ee002c0fa81f90d36150429c8533030a0b5c37d8171011215142ff87af108e0ebc1ba81b307023a221d7c9f513f2273c50389fd141225dc1ef85bb0ffe0ebc8aa40898d3a002c2a881a90252022219cc69d02160bbc2e383fd07b2070421a8421010a00ec00283c507260f0c0a085450f760ce437284da86731a5c36b428b8bea043428c869b0a6a1f3c37b80b9055e0a2c121c243069e0d7452c428b93ea27e44e78a07140627f42dd81e507c20f74405424381e607dc0fa8e470e0a24d428491d704860a2c5ff88e706720cec857428b941e07f451b4243a0aa090c145450983ee07d46c98e04821b002400280630fce04343e743fd82160bbc2e381c10d3614241d387f10b2210d432683fc8b231fc426245438dea14ae29986fa8a1305ac17744db8a8214e43738088898b021434b869b0e121bcc251c52f0db1102634e869b28090ff6284810685df02c417743d984aa0f1408341c387a2070a058c10b03821a7400281f50d360f6420c87f107e60fac3de86f50df6041c29980b087b3042c002814d027e042c2e0869b010a00ec0e08009000a07dc005814d02720f542a283d90692166c21a82e70e121bdc1fe91590a76039a1fec0851c590a2e1459067037a40fa173c5350a5e14cc17343d980162b84042810b03821a5c0fc869b0ede166458a942b086a0f441ce8709036a1bcc0f186d887ab1a7434b8bea8757190c0e642fb82161a740fb81f526ee0d8411584d506621dbc1e587bc85df002401d8154848310d411cc5c71bf904762a093348227170c29f8434820f042c34e864529c90226002800b016a0024076817101123c140908efc8203002c00480ed000a02d46fb8171011208e205fc435013b171c0aa40858076042c0e0869d0012002c0fc8085013a0be405180bf0e82170c29f84350c8a193c12a87c303460f3c1ce91ed07da03b408e80591bf902fe004803b020e00140808065017e089a083c085013a040408981070216070434d85c7086a193412a82410d921bda080c101013a394c12080850212028c08581c10d3a001417786c90dce09543dd843516464a72177c085013a0424051810b0382001434d93170c9e0bba080c09d0202021404e80a30076042c0e08009000a002c3a280ed0c9a0bbe21a81618b824a72080c2f90d36) (ReplayFast.packedGroup 6 0x1a5c2f0857f0c9a1d0430185510aaa170421a852f0a6a112419090ef1a4611c495a8ece8643077c0e0869d007617843a08697000a193430185510b8210d429784490a6614d42aa857f09ce25ac19081f9074a160c22c88cb22de237469a8ff920124dcc60e83d5097a260453591cb2635160e4b5803b03f20e940fb8fed1b22535225cc69d22d643e20efc1df12d600ec0fc83a5201e12e46c89100897307e485e43d592d60c843d286911a76222422c8499031a4032190c1f90d761ae485d41df87aa25ac01d81f9074a07042eb86030c92192c32286750ce6369c6d581df201a42ec87c838914c625cc53341df807607e41d281df14ce25ac0fc90bd0712403a0efc96b0d721554317867512ea0f5401d81f9074a1a74004800500161a6c0ef87530ee63874190837f06ce12ec3fe84b90c16297c0f284510b5e160c47f93ab230d12ee01d81f9074a29bc53c84510b2d12e64b5803b03f2165c3cd897686cf298c5488799151d077e2aa896b007607e41d281df0972298c54887990eb61d545478a4f151a0d9c19144b992d61c6435c897512ee3894713919d24d612e425d858492ef114493541df83ee077c84a497587aa25ac01d81f9074a0704420900921de42dc5318d910c06191433a86731b4e299c876897388a2122c52f496b807644324b1c61f104f1a7400486710b1e22aa316c7270aa2209c316495987ea06748ae48938d6207dc4494951805601d440d49438ee651ac3be492d8a22496a353c3d12a15150e37486da8a1b1c9c79785ef0aa112b6256844589fa150a212c5330a7a10921e7c6a70ade49843a0844485cb1a8c17293ef079e1b62282c6a32a0113fe27f850c879f0f3c4b0444d8b3e007c2b89433089911fe23f85049137006c0388e5e8e77179c8dd461f896212cc27e84c488ff158c23f8445088e0004a244505816e187c26285051135110608f8537088211fc39d854c9257007c2b8935c8c3b23b42b8861d0c8e3042489c02b1a2d047e30e86230a99028621a85c50b963042029c2fd0a760284029811e921f1f346bc83a491fb14eca0748f58ac613122cbc597217251b47fe459791ea165c1c490fe91eb402c1c2902291db15c42a648e7802a352a472c5370915165e1c3838321ad0196012806488b7162c2cb88ad0c3e165c2c588ad09f6116c9e084c5197d187e05b84c50959168e35387232906187ca0b44df8ad2137a139c5a304e5238e2438434917322b42b486691c6e1122456c4cd27c1157e26984c90abe2ca2454c6450c9a12b244dd1bb0869226626c8487002a24ba449c72302fd223e2c9843491030a6c8bc487d8d464eb243bc729086a21f4a7e4865a58e16842aa8bdd0c5916763938bea876f1ad4a11859d076e153a42ec07b0bfa2c9241dcedd1076426a3b4c7692719214e3fb82d70df5141e2838e4a898b17bc262484b89a6132421a4847a65221064208389070a4022420d1fb1ff520ee11d9060907342dc7d882b7211520de75e8e8d056e3ad241ad0b7103304847fd48178006000456f480b8492092c1d347eb850e21c44ac435f86be20ea398c5c1156d1cbe3978cfd1a021cb4681472f8e621cbc6a947318e621ccc6ad472f8e5e355230cc619102d004e00982108fcb1a549b346538ca61fda1dbc035076d1f6e2358902857305a415c47d58e321ae449247bd8442139c3de47d1846a1c823e7c7150d76246a3e5c169004a0a3c03282fd0192096420c836915ce04e23dec2af19811ee62aa8d268f5f15fc24647938d761ae47a1475f84c61d7c7bb878b1ea51e3e35d8d248f171aec19e8785870a04c23afcf451ea652ec3c2875f1ed51e1627887951e8a0adc43d8785106646440638c1d26e6061c1ed87898c1221923c2cf45056e21dc8b7826d0d7a3dac3af8f528edf15fc8c0475f867a1d7a3b0c07b15c11d7e0908f1d00f617f45708f770d760e14098868b1e151d3e00f92c28e934984a0b87438afe175c6a647219d261dda387c71b12351c1601d92348dab010c7a946878ebe1fb492e858d286a1c2443e45578aae11bc21e46858d2621bc44593970fa209a2335c86f10f64cca007c00f2579082614380f124520adc434886f237a20ac10480c28cbb005ca68465b8086517230dc5c70abd18561f688f48c27171429d855e8c2316bca0d4601805603b22dcc5bd02c5161631c84510b5e16122dbc07301d916cea8887b88b4f1a843a786dd0aaa4d0a127c24f2611034e06981668b3346ac908459180da532a286c50d0869150e28584348a830dbc9dc453f8e2e1c6c89e45098d761af489044dba3ee09f2262c5e70869128e01d86af09031c840bf44318caa11ea216c23b1119107e5558a991e7a0e1c7a54097812e1c1a1a3c3471a3d0ede30d93a5076d10761f3889881371aac04d440b8e36226a204c5ad12550b9e29882e6880f0fa432d43fd86aa46fa069c06d01a50f7635d891287b319d42404205805e08121e5c2f724e10ede01a8bd082ef0ca40bb40eb805a03aa1d7c68508610eae1f483aa873b00949cf438b8bfa30121c0c01708150dd63528d1c86731c6c4e243238b961e3a190c5cb23250c0e0098b2c85f72b4c96742ef804a2d0a172c6a3234d0b460108686857b0af4a8d42c78a6219aa12ac6472a2d094e00982528487004c21642418a26107a113c5c91fd1070e30f944682c3)) (q (ReplayFast.packedGroup 6 0x232411a80631182247453a89db14ee260c53d87a7012f18dc04b41df93ae297452a88cf03ca0f6c31b87fb0f461824237894c821b029429881f9055e139c19983f309e6233c08692b28393144428080fe831701a401d869d03ea07e41c287a30f3e3f8455a855116220c14523417d81024702097c03b03f20e94052800b000a0024305812f14c214bc05e80fe825f00ec0fc83a5014a1bc453883e903ca1ba453584b914d21824292817d025e26020bec6f114e207e40fb9159205e14d4859880301fe297c524864d0c22299a097c03b03f20e9405286e914d61bc453883e9033e0bb401d81f9074a029425c8a690c6e072443088d31cdd03fe0e080090d3610d428b85c70ba2119a060c64701fd02f634e9366814b12ec05280bd0316077c09780c1094e36ac4ef817d0252270a097c1df031604bc01d81f9200e07d47f08069074a1a746d58305147e2c446eb8366860b0c7c2b99002825f077c052803b031612ec03483850cbe36ac0978573147e0c7c81841df83f2029401d81df0b2e02f403483050b0a0e147c784f1204d16167c084f11ffd0c1601d81f907060e1c86f84f11f5d077e0c580090d364e8a0c5c0690242062c01d80bd014a01a40fc869b060a0e147c781df204d0c1605e80a5007607e434d8f811ffe077e2788ddf0b2d062e0e0803b017a180c0608a89014a01a434e85510aa6062c81641b38b4247aa0c5c03b0012001400587a30f3e2a44547928316222ce41828a3e81832a2405284bb031616144ef40bd801612d425884bb0d3602f430d80ff0c92192c1ab86e0817b002c26484b0814b12ec00580a5096202f426480fe817b029400584b5017a030207fc1c10d3a19c421a40bd8016029425a84b109761a6c07f86f3017a14e430d40ff8d3a1924338884a817b002c00480a5096a4a9c0d940a580760704004858b017a180c052864901fe06ce0ef815c81ff02f40e0803b0c06030632480fe817b002c01d81f9074a0014004858b0c16298c25d81c10c26171c05e864f086a06cc51180c10382171c21a869b0dee379c4fb87e7032906ce00580050012182c53191590dce0fec53581b1101206cc4c040bd897600ec0fc83a514c6002c00280090b16182c320869b14e203fc1f4915903be1bcc524832312da218c05e4323807607e41d28a690d3a1fa48ee87970ea61d5c5378a6d0646154205ed15903f200ec1d283ab017a2604859849100ae240a309c69d0aa506ce4fb80bd0366104a2c5c4a70976161634e81470aa512ee34d83d508cb119437d44a780760704325860288cb00240fb81f90d3602146f243d5807600249ca837f82ae4a0c0aa43578df6077e0fb81f90d3640bc8ac8b2b0de5067e0908068814b00ec0e0934a80d30704005869b03be161403482af014a067c25886f70df614e43248245904e10d20cfc0a50b0a077c01d800b0c8e09544b140a5814a07040ef819f1b3613fa0cfc0a50b0a070403482af033e077c004800b096203a429d8dca833f002400593ce814b077c2c2819f094e01a401d8645014a1514157869d0d2e07d434d86f70df614e430d850d0fee105c20c8c0f06621b1c3a3419f83be16140e08645033e373a113c009000a07dc0fa806104b6241c768419f8016535a052c00b0b8a187c0e086450b8a10d4157869b094e14e437b4069833e002c0ef80690962157c2c7819e80d300ec0fc83a5014a16140cf81c10c8a1514532869d0d2e0014034857f1446077c0fb84e704aa1bc43a084fd14c229c452f84350a1a10e42c585c5211643b487a941d14d9067e2c281df03821a740cf82270c8e13f49e58434844f16140cf835703be002c25882270a6e133c1bf4227814a00ec0fc83a514c6002c0ef84b114ce16140cf835712d61a7452f8451201642e46bb888b1186153c25b85550b9610fc87684c70989067e01d81f9074a02945338a230b0a077c34e800900161a6c0cf86490de212c42348a630a9e089c52f845121f5067e01d81f9074a0294533869d0d361dcc158910a814b029412283d50016077c25887550ce619d4004869b08d225ac0cf84bb0d8e002434d8469007607e41d2846506cd12ee267848a88cb07e401d859708ca1e6425d8aa288cb2a942288a7a87ab09142c281df0c8e070427e8dca848b16140ef81c10c8a091427e8dce848b077c052800b0962091426b81c10b0a186c002837b8a8a4bb2122c69b001612c409bc5390de502962c281df12d600ec34e80050d2e002c0fc864907aa151403488410f3612c405291eb0b1a212a052c00b03be16141ea81f912d61a740e0803b0c921a5c002854500d221043cd84b11b2a002448289d3026e3fe47d1817d02e226e429d80a5048904de0fc896b0d3a16140e0803b0c921a5c00283d50a8a01a4420869b00121e6c00581df0962251c2328597144a11c46ca890514560e241bd8f8302e214ec1228613014a186c51989b9026e266a3cdc1c10076151412a86f10e82289c515843914490f562c2864903be1a74005875509620f540f386710c3d1d560ef8d9b1095161619081de8b0707f467043d58a1e4e52190c69d00164aa42a941df92d600ec0fc83a50d3a077c19083d5097217842c1900b1b2242e22c1c69d0aa217040e08db8897300ec0e086470c050f56190803b038243e46d3860309710c860ef84e70076070434e8009000a) (q (ReplayFast.packedGroup 6 0x29b407e928302a629c430586432919039601c803b03f20e943b280e514e103f60528039007607e41d2869d0d361dfc3b980fd0de21b9451182e114d503f601d81f9074a298c01c869b0d3a1dfc3b987f314ce16c40528753012e02e40e0800900160d0406b8a5f025e03f40ab93b10ba210d2097c2d903ee07d451182dd04b227da07ec097007607e41d286e701aa29ac1768980814b00e43a9803b03f20e940048005001603f453892830eca299c536812f028a032c09b85b100721fcc3a98097017200ec0fc83a50382205421a80a514c6035c6df8a5e81af18e4228811112021622052c1e90ffe00e43a98097007607e41d2850f0dca035c25c8a6b130229a429680a50812297c2e48a64825f00ec0fc83a5007203f4538876514da4a0c53385b1012e1fcc0e08009025e055c0a688151ba9053601c8753012e00ec0fc83a50012002c37886e714c6039c53580570a3e27dc7038782825f002c01d81f9074a0014004860b007203f4538876514da4a0c5338753012e02e41a58365019604bc1f28a23026f1bc43738a6314d6147c708412f8c7a0734331885e81fb00e43a98097017200ec0fc83a50d3a0024002800b0d361f8c072877302a6182c32180fc81cb025c01d81f9074a00e43a980b900120014005876714ce18ec07281dd0c1603f61f4948c81cb1f8c04b803b03821a74005869b0aa6153c30185cb09fe12c409b84c481431f8c01c8097038200140fa869b055e205437d8515086a028470e85d312b9028604b81c10a2a10d401c869d0d3616343b94039812e00ec0fc83a50d3a1a6c01c8c1301ca1bec28780a11492054c2f040a1807607e41d28039182629c434d80e50df6025c28784b914d218d451180d713020b7c0f581c126a2205421a85ab07ce1bd43fd806903ee07d4050833d066a08648ee89f712d225bc02582ff242a35cc5368781063a09641b48a38814300ec0fc83a50072304c538869b01ca1bec04b850f097229a431a8a2301ae260416f881526a202e40e0841d0eae028453640e5807607e41d28039012e038c53180d51302148405c8009000a002c072875111e621340658e1d13ee29b417486fe81cb00ec0fc83a50072025c0718a63182629c405c81c10012292407280fd086a49cc52f858f14ce0b6c983811081fb00ec0fc83a50072304c53883e3012e038c53180d5130214840f5863f0d361bcc3fd80b9001614f429c8a5f096229842538a690c12213c30885bd14ce051c4d040e58072077404b4039807607e41d2803914e203948f5864f1b59039601d81f9074a00e4538800b000a002430580970382288c07680e50e8a143c28a86e50d9a12e49c687f714d616ac534841908360b8431b803b03f20e945248a2307ca025c05c80690012001400581f5039a217c4308d5d112e0aec19a821913ee015c1308c7f019500e6005803b03f20e94004809703821f8c097803901da1d1428a843501fa299c0ab85d3056103f60e080970a2a373a01cc00b007607e41d280050012182c04b80b903ee04bc0c58a490756217c6ae886307d21fec0f281f507e636b416283491b6205342108e1d06c227dc0658a6d147216fc1af83fd01fa00e450889bd1302028c156418b801600ec0fc83a5000a002430583e90c861f8c04b80b903821a6c3ad87570756299c53688630b8a38744b6828b086a1914191412f801600ec0fc83a5000a002430583e90c86025c05c948c821b00240fb91da81ff10e453240bd8e3a1e3a052c5291c21025e04b80a50012043405e80a50382193407f84fb111d03fe04b80a50c9a00140e08009025e2b343a0857f09ce07dc0fc80ff0a6a241c2d08eb91dca03d45ff8c7a825f02943268009012e04bc0aa81e1083610640e08741000a07d4130857b00c104be05281c10e8215fc05e809709ce002400280ff0a6a13ec03085a1025e0d8c90e841b1b6104be004800500c20ccc0fb81f9120e3ae477280f518f503fe052864d03820912060c595069102f604b80a5017a030400481f703f2021447482e6818302940e080ff014a025c0048bb3014a02f437880970012030423d8dac817b025c05281c1001202f407f810d8862055a07fc64d111e145a060c1c10d3a002434d851704e6117471c8466817b025c1ea80a50a661a6c37a4097814a1a6c04b8655272a4bcc05e80ff0a661bd204bc097017b029427e80c10641025e0cf80a5007607e41d281c10d3a0024002800b0972025c086860b14d2288c0f2863707ca04bc7c48f8f039636f42ec83b1017a17840e480ff0e823e1c28c85350a66297c459898114d611cc209412f812e00ec0fc83a5021a02941f780bd0a6a03fa086c0a50972067c273803b0d3a07e42f0857f021a3ffc80386b922d616842cb90051a5632f2086c0a50076067c04b812f01fe14bc0ef84b900d20e141be810d145e274c3c48a26825f02f4052410d870a0adc7c74097833e0294273803b0d3a002400281f703f21a6c157902f22b21bc409781c90b2e077c04b80ff0c9a1b8419984f31006233c6d6846b0ee6018c60388c101ee211a04bc1df014a1ba437884b90a6a14bc086898514fe27745428a8103160f6c04b41df80d200ec0fb81f929125352086c1f9007612dc34b8005014a14c422488470a6a14642cb86e90de20abc2738069001204340ef830f07ae05742bf8459166e) (ReplayFast.packedGroup 6 0x74c2b28434826f1a740fb869b0692054c3b941138076070434e869708420d843a687e0818303f40888097007200ec0e0869d0d2e07dc00581a107a21f8409b8435022617943a6814d06c203020a6c23902271a74004869b022504de07e80ff012e1a74004869b0c8a044e3b9810d02b9044601d81f91b3903fe01c803b001607e40d181a907a20e7a07ec0390382002c07e80ff022210d40f3864503520fac705411181fe03f400481110b82055a088c0ff01fa106c20c805b0072002400281f703ea511408881130236018412b8907026e0fec0b88e94826f016c34d8dfd025f0fcc37d4113807203fc02d800905aa16da088c0090b86055a07fc1d1007103f601c81d1038200ec20b87e1012e07046ea841b00721a740048697001603d43a681290342068c32283eb02b903d601c80090016049c0d081a309aa0cb2079c03903a600ec00481f7001607e41cf8349065a06a204bc09701e600fc0e085d3086a016c72440f386e6025e04b873d03ea083c60740e380b600e4004800b03ae039a050c64503cd025e0fa820f007200ec0e0800500161f841e883c50342069c3258abb0869016e0508005012e016c0fa88a7071a025c07980a100b6070400280d9924610d204bc1c1012e193402d85c5086a038c05080050382025c326805b0b8a10d40fa813f041e0e3204bc0a100b6387401c81c10012001400581f502ae056c0e9819311e6025c9ee895d0869025e02d8e1d012e028401c800902ae056c479876503a62ee434d84670a2e14cc43f409780b607043a080971c71028602d85d3007200ec0e080050d2e002c0fc80f50c9a051c21a85330a5e14d405080af03420e3436c83c501b1028602d81c10ba603d432684350a5e14cc34b81f503f21a6c05091c106e61d8c37a40a1836a00e204bc0a1012e0f0c07940f581ea537a079c039001603ca07ac05b0ba600e40e0800b0252038c21a80f383a6191c0d140e38a5e14cc02d803b0d2e0e3439e9500812f00e401d800903f2074c050815d07d60e7a02dc0970b1e025c02d80390d3a002434d846701c62ee468a920681c705b404b40bd968a06a204bc05b09ce00e401d81c10d3a002400286970d36025c0e281d1039e074c21a852f0a6a112405e8147028a119c20287790cb203cc1b786970d36016c0e08039012e074c21a84e7038a073c29a80bd000a14bc2248009028e119c34e81450ef2074401d84050cb2038c079c009000a07dc0fa806320ee42bc89291391dea08ec13840bd8076002400281f703f20184113895f120e3ae477b8ec51d2a03d435d83850d11025e02d80390382002c04b8069014206840d484351cca14d405e816b01f9025e02d80390382002c04b80a1034206a421a8e650a6a038c07e81b701e503f6004800500c61a5c2248039001606a401d81f902ae089c4838ef71d8a3b741c28a5f14c2151407f40f38382025c0508435001600e40d0869700761a7409381290e9a1f841c640e380b6066c4af40978382025c32684350a6614bc29a80e281cb106c211839e81c71a6c01c803b03f2038c1e18199073e36cc1f886f481c700ec002800b03f202bc71683c101b3362c20d839e812f00ec0e0869d001207e434d815d07d60d141cf8773078a0e34366405b8072070434e80090d361d04298805b0d9a10d43b981d30602028202dc1c10e8200e434e80090d3616ac2e885c924e62ee40ab81d1012e0d8c6d8805b0ea61dcc37280cb8bea255401c800503ea04ec0f981930e56036456b89a7135626a44d280cb12e103662fa8aa1152e2abc5548991019714b42044097807207043a080090ba2055c0e892730b9216ac34e800503ee07d434d80cb06c20d243a987730dca025c1d3833105b204ec395819305d6161c1ae878115ae25244d588d30e01035601d81f9077e0e7a065c5d10f6d02f629a8890814b0e1405e40a18072002c3238655035101a601d81f9276500e601c8069007602841c183852059028601c8069007607e4800838721c9025e1e4895a807b056c3c388f28073025c01d81f9074a070434e8009001600e405280a10fe61fd401e8815086a032c53586e501da16542088404819700e434d869d014a070405087f3012e00f440a8435214e1bf437b850f0972154201ec1f900760e940528097058a00e405087f50fe61a7406584051c3a1b9c53580d901aa260405c80f313ee070420884350d2e07d43838413126600f441e8a5f10b614dc0be40d9807607e41d280a10de2298c0658a670c7200e43f9869d014a1fd42028a49012e02e40e08009000a002c30583e1039a2184477811114be173c9d88434819700ec0fc83a501421bc453186e714d6147c40080390fe602945248753012e02e40e08009000a002c3b18a6d06a6032c30580e703ca19041f0811314be2c142dd8941129623ac1d8891509ee072c24b85db0c0629a2065c03b1b2a028601d81f9074a029452480390ea6025c34e8009000a002c34d8a710efa1dd43fd80a107c6387451182c505aa0e9c1d480d901aa051c07189810196298c37991df009627dc4aa835112de0ba46b940d9807607e41d28a710142288c052869d00721a6c3ba877d0b8a29241f18753012e02e40e08009000a002c30581850c8603648ee8a6312da218c90b40a580721d4c04b80b9007607e41d28009000a002c052840301ca)))) (q (q (ReplayFast.packedGroup 6 0x16043ac855909d21f240d641bba52e39ca0d9c06f0335062e0c5810d1fce40940dd81b303831ae481641bb8e22204c0be41b3923a24948af88711142403c19e8221055e39cc0cf8f1d063e12f48ce92d5205106c66ef859f006614042338d7524e612520d3c4bd1a75067e18a820306ee0a0413c419b800a22ea0c5c10d204a062c7f94195862e547a0c5cfe72002054c0a38171923a24948af88111142403c19e902d070a05c20c2c6912322377c2cf84e727524dcc23585d724d615548b4417d8e261c648184171862a087c0fe826a82a71ae435e9006829b160c18a41478e3651d2050c59f014104de44681198fa23a8a089c4bd2525044638d8fec821b0014394869f0213010c8074107800a120207fc0050e521b1434f40fd8e361c4c80840f584763382079c00300de05a45638139027e4bec13c40ed82aa4e140ad40eb865e459c2be874a81c70a3c48182fd020d036600286b50e4e11f434f40d7853a09e2049c1691aea15c4065405f800a009400882ef02d222ec6ba83f500be08ac1a480c9027210a404993de81ab192c17740cb803e24e2060c24d004e1ac411840bf8ae2097205ac0050d3d028e34c8bea81431c8c01991e90955025e2b68acc80d303ac0b0892d03c221b2030c59f00664a8a02dc727076d01662cf8d6e80af15542eb916880970ca49c0403d805210d46dc8483251d003e002800e807712244714039800a4f8a006c52f26b5002e33b87cd1af100260068005807a1c2402d80390d2e07dc0fc869b0de61bdc1fd804b000a073c3c8400580b600ec01e869b0dee002c01c8009000a07dc0fa81f90a6e14ec48980611b3e241c02c815b0666089c02b8eb91dee3b1435d87848097002c01d800906fd002e025800b00b300f433a805b00761a6c37981b30ded002e005804b8e1200f2005c04b0012057402d869b00721a740fb800b03f21bdc02c946f017e0684094854e80b31a6c02d86f7007a00e434b81f503f2244c29d81092381015e02d80090d3611a40ca8e231f95012e01e8145028e012c38680590d3a1a6c3bc848d180d012e02d869b007207440e7803d03ee07e416b87090ded00f602d80090d36015c02580390382002c034803d086a03540ae81a90c920d5a01ec16d007901a601e81c11baa02fc04b805700d2083401e8009000a03540ae80f50ef6050204bc05700b6002434d804b007a00e40e081f7001607e42e684350252035406581a302ba02fc324946f0df501a601e81c100d2106c211842901e63752034c0570096016c004869b00d236b40ae86fb07ee0432034c05b007200ec0fb81f90d36074c0e8885280b3016c01d869b0dee1bcc6098dac80af00f402d803900760704005869b0b8e10d432886450c9e06a46d986fa809700f402d803900760704004800b0096171c21a86510c8a16dc6d981a8809700f402d803903820024002800b0d3611a402585d1086a075c07185b700b20bcc1ec8d0f1b5a083440180f50b2206d40a083c11ba602d2025c03d012e016c01c81c10012002c02580691c3a174c21a862f0196075c07181a90b6e015c3248dad0012016c01c85b7014602e434e869b0ea61df440183a9079203643fe81110226035c4ed8a7b14be1e642034069809600f402d803903821a74005869b00d21de43b98365064e073c66089130c9206844018435037605bc07e406980b600e4004800b00d202840ea80ec814301a41f980c080d300f4060836511e60432025c04b00b61a6c01e80390076070434e81cf198236b46d987730c923752025c0bf00d202e401e809700b600e40bc803b038200240fc85d3086a18bc05081d7009616dc1f686e71cc20e7c1d483c101820d143a980d90ffa044408980d71476276c53d89f901fe284a089c05b007205e454889df147e27f407f8a16822300e40bc89e3154a290450c8a0101ff07940e383e906aa0b8c91240d980b62a3c53c8aa301af16bc06b40c19a1e00e205fc03b03f2039201ec0c10079028602d803900760024005869b03ae039c2db8db30c924c5a01ec039001602fc0d481c1121a02fc05085c50012172c01c800b0352387400281f5007902fe05080390382001405f81930c96036205fc1c10142079c32280be81ab074c01c40a383ea07e41e680a30649028604b80390d3a0024002869703ea028406a819301fe1d1c09f81f306c2055207fc039014203540c98b2303cd03f602d80390012046497585b681ab016c01c80c1001606a401d80d51826195c0e084350b2a1a740fa809701421a5c9578005041a07cc0da81b7096a15d4272860481ab00e4060832700b61a6c23240c1807202840db803b001207e40c8839f07d60552050c039007607040028139018210d406580d5184e076405040cb8072002ca6940c1800a159c09d4097807200ec0e080050016025c07e8111018203fc21a87f7019606840898139162204ea089c69d0d36171c0a287788197070407e80c101fe10d40b681c101fa030407f843500760f443f08577012e070407e80c101fe10d401d87f707a21f842d5869d0d2e1d342ca875300b600e434e80090d361de41b083a71772055c38586f70362032a07fc6570c9203fa060c05b0072070434d80c10226194421a85c7039e1192089c113018200e40e081d311ee10d2089c0c101fa025c01c803b038204dc21081130fc2) (ReplayFast.packedGroup 6 0x21642ae418d9f6e063418e8047026e17fc96c837b0689038e99680e2868b4b642bf85ff0e52168485e86bd056e442c1db91090e2646dc1a28ed103f23d4a1dbc4a30fa605fc9e290fb0dbe462425b88a4874b2224995437ba65a01e41cd80e397ca002205dc57f25b64d12023d2c901c61ca40bc821702420e941d5823b076e096c1dd83a3089e0ba4394848f26f23dec46388d1103e470c0228047043a087c05d815f055e0ccc5fb9395274e1f0c13f800300de0dec36043bb89e2061c09090bc876f0c741d8c12122010eae0908ed0874b0e941d4c6af01fd0e9609090fa87471a8c5f5438782423b3a1bec7ed0d5a14ac7cb418980220622071c12106fa0e1c0bc82e900221ca401281691d26038c0b292ed10ee4e549d386750f86151423d438d8afe23642a79183251505ee0bd8bbf030230221c3c37d031a13c40c390bc831b0c7488040e3842e0bbc071818d0b3600ea071c011089e085c177819b048e1c842bf80e306660e8a1c1c4bd2819096612c93de86ff108c9bb862686fb43ec014872902f245ac2cf816906f217c423d43798b3e0bba174c72905d1063600f818981c6066a0c3c2b7031a46f406381870312471a0c6c6bd110e236c0c691ca82f7061c0bd8bd8831b06349b943458d7a0a1c8dc431da7861d8418e837906fa1ca42fd80430aa6154457085c100060d1480c437d8e5217ec2a985510b8240242b484cf09590de63b083790bf61ca42a9855106e62b842c784a900860c840e64379863a0df41bc85fb0e52154c2a8833b06e62b842bf855509ce000c00384590ed6232c468846b1062470c7c582b715d2031411a80ef00c63a821bec31d0e6e40021bcc7610a0e0c7480f4373a6ca19a42c7859b10950d9e11d8bf0814f00ac0534361850e08ec9318ae8814f143c053840c835b00540d6435f88e21cd21aec6c30de50d66444866a86af066c74c435583363b421a9c3231da10d463af8f74851f0a3c0cd43458b3622e21a0c4710e6a19aa19dd365246e15fc2aa9388866f08ec8d6847125110cd60908fa2865b05bc45542ad802e0ab2192c5b30df10c8e011801100110c760e09365246e170418e83218bf61a6433484ad0dd620fa18ed3c30e6e4d9491b85c102f2085c34c85fb109622a428587ef0f861eec36383590df10c3e2b484ac838317ec39481cd26ca48dc2e0927f095a043e42586c3021d06ee03a82cf04f505c680e871d2011051ea3b81470e3a40ca09bc0690d321a4c0e09025026e40b435c8fe700d21a6435686b120563fcc38c8171037640020b8d02d20561c647f986b902e10c16037950e83af167c246413780d21a6434981c103ae1ab43578fe70d3240ac807833d086e02ac814831f011604da0ddd00f067a2474089915f03763c72179c6b10d5e3fc20ebc6b11fe507065f59018835b009400441538e360cf42cc411182223fd2055c573015501a60be815326d605f40349025035a075c07e81c105e50af601882c902c208cc9b082bd0ca64f1a16fc01f04e5067e9a4886a82a7067c16f9013035a40cc38e902502a601a40be82f3035a075c03442df85be06b40be902502a601a40a382f3803e0bcc2b88695250a045425b884911d90c0601883ad05150bce00f8571127503f607e820b202506b60e5806980d2067e06c817c821b154446e92228213010c138406980d240aa070c02d05b901a680c902502fa04347f3806901c207048128147205a407c8078ded1bd224944388921113a085c08484270e4640a418f81ad0592067a070d02502fa051c0a9892510e220440a9900f205a40041c280e104d60abc143923d00623c7411a8201062e0c7c00b941f20520024257848d0b3613e2034c17d006a167c9f3806885db1ca4175c04301690ba62f4927e85cf12f436a42e390de227c100918d06290b8627891ac85bb01ac16e42df912605f216ec01700110b6e27092cc85b301d413942d59f1e0b5475242bb85b20aec81842d98e2a1c5c80a42d583fa3c8a162c71d0e2e40c215dc71d202105f60be810904e10ac63938060800b00148f342ad800a4af2069c00501a50a2e0028d6684e700148be4271800a4efa130c005264d05fe002817e84bb00148bb4257800a2eea122c0052041081600282048473001445740cd800a0332113c00524f9083e0029424841b00148f241fd800a45ea0fcc005247d07de002924a83eb00144a741e9800a49ba0f3c0051a9d077e002925682cf00140b341dd800a117a0ecc0050e4a1a1a0e6c005260905f60be8ff28317166c2a6417d82fa40aa071c0e303bd05f67f381cd0316077481281e503b2007c2b8817d0d72054c0e48ea50d4624240ea84dd02d24bb20bec01f03b205f40f38ea3205a1a448c8892511422474464901f201e40a4021831f10d60c547c583851ada40020ecc1d903cf0cf480741d982fa076435c80f483cb11342cf861d1bbd077e1238d750ca21f2a0eec1cd03ae062a0ecc23b202a40c419e831f1119075e2b79261282e168c9a541d589c2137c14f8d5f0f6a1b720e6c18b03971ca40e4c0050d461a7a0c5c18b2031071e0028165117605a497f828e831740ac0c58ff2835b0c7c35c870f2342080c10082e30e3224844a983370676071c45883bb06f206b43ab87a8838f0cec19b831f0d721c3c8d0820304020b8c65e88c30aae22247279345235a)) (q (ReplayFast.packedGroup 6 0x15a1d4c21315820852158d1290e2a44b2051c6c50146101201ec6af056200f202bc6a5094e128c45586e90ba20ea402e8494807b1abc02b803d092e101410b859f0d5e00740d8842f095749d4a7744a780f24e44251c29b0a46078c8e243a98536545402640578752015a242c6bd0d72433a241c6b921c9110e35e86b920990ce635c90ea83af15cc493417d8e361c747ef405783ae1abc1588057092e101407f84832219015e01e8497080a03fc02b9061088641e202bc59f01fe125c19c831f00ae1ae410b9151011604840be8ef680af167c10b849700ae04841ed883b02fb00a40be433981fe44dc02b91228587443438a9108848742fc38a90c283cb415c38a905a828b1c7438b8fdc81ff0ce404a405b874e0b0c127403d807a1adc07f803d0d6e125c0a28ddf00b6090c2cf81e5085d090e32a816103c1016e35b824300b6028404a80350b3e24b46ef84e70cfe19e421a8d652799120e35c805721e1101e87a871921ed090e5758448828b00f424b84070d6e4ffc2cf8121008600d424b8145026e090c70786730903174445541458d6e4ffc2cf8043006a0514239c24308e5051624b86b71bbe02842cf867f00c200d421781670cf206c40a284e51b720cfc9d293cd032604f4198d3b5066111ce70785d124e64e940ab916912b24cda233c385273100f61d4803c813b1acc07f403d88ca00f484b94790d5e1ae49ff8ddf09ce015c8cd908b0bbe02747f64029805219e42348467090a36e201ec6af007a11cc02180210b3e4ffc6ef86ef11d911ce090803d08e61ae422f8ff708fb00741ba44739bbe139c2cf843100ae466c7f785d70cf24f346dc44658d660ac222fc6bd0d72422222ec1131e09114638d87171fb51136391881288931af435c90c288871ae402b443d8d7a3b2a04ac0950e2a1c4c8894095a21e1c6488840578d22230c9ff8ddf08d6139c21e80572335004e04a8012888312f4922443989ce34d2218c71b0e3a42d2208c4bd0821024e2468092885f19fc4364321864248da0eac69503a91076267850485cb133c172441580da19721b7c36f12790fd63ca83f4877b0ef430c44138e4e4a921e5c4cd0e750da61b483ca88231ae4987401980324c82023c1fb008d102635d87ac86e30dc4605410b803a042a1fec6a9159d00f624b83fd007a101e35b84058b3e4ea404e81e4807b0ff401e84972122421c0908033026e100e03c828a87fb00f424b86af0b3e00cc030924d27521c9c273846b08060ff485e90e52192048435c813712ca059c7a24403892e4244858909b02421ae409b896502ce3cea1fec033125a1abc9d48aeb28060af402e88aa87f7048484b43f58e3a521a0c2d165097a059c79340559ab20a1c36a403d892e01540c281d90b3e110c60c809d09ce11ac01986bd007a449c4b281671eed02762cf8441089900f61c2859f0d6e016c0198161125a1fdc04e93590cf200f204ec59f1832139c35b80331c1e4e948b485d7238e0abc20a809d05fe1bd20c2c055092e0764019859f00aa1af481f90b10e3a0e140c2909b03ea498479d83f52159061635786bd03090fde1c283f5850e35c2120c1671ef102ce2f5856a80ab125c02a80b3026d081635e8d3681671af435780611bbe1c442738d372219015635e86af27fe377c23584e7212201540fc842f1ea625948784055a7fe167c01993e71bbe125c9e4892d02c20154220868d0bd646ea02ac59f1bbe139c9ff846b00661af470790f124e64e942e8896500aa0cfc8b481571ea612dc0c98add016502ee3f5892480ab465460e402f8d5e0814289824100ea0b3c01786f701d209ec29e8055013e4fc2023c0bb008e0d5618e835487cf04841f3435582420d521f7c0e303b3048409b418983b209c205dc3f5008e02ec85e818904ba3d4a1aac3e3026d0626143831d2202011c3948189074643c20c4c081089e085c21b84bd252a3b441f78937031102ee1fa8047005601d405d828b21e102ee39480bb06a90fd61d490fa87df05a40088777120619ec2e185c917724bb21f4cf5303fa3b42002cf630daa00121f3d36f026d0f96039828a87c717fc940813383d204cc12243e1850e12f493d43db992e23e21ecc57f0666343a1eac91d285245c21e8c28107010b7e8af91a12665063603a82de817719ac0c688c301750f26995888923590ede18b951f10f50d6627391ac86a31af408943458afe11ac1a2418d86b2393a023c047031a010c9d6404786a23f0c1db831d031a0d447e78047063a04dc1bd83c90e360f445e18f0e87a30a1c189830b10190f26785831b8d7a2494348882d10e2230c8c8831a876f0d4418e8047026e038c7d54351863a011c09b835106f701b400b81b525b23bcc0ef4351831a0c74023813706f60edc1e492d90b3e16841a88f6287930adc1348887111622148af882b118646448d094bb06362f0c89243b79ed60a1c96c92f10b42450c1db91448777168488d43b7863e21d4a5d437b863a011c09b837b01c63d121bdc18d063a011c09b837b076e038e1cd80790bfe038c96c43b7863a011c09b90c9097a0eec27893031d8a4a042aa83b687774b642cf90d2876f10fca06876b117a470c23588c918560d121bdc04321b20e6c98c87290bfe2ff437687c2868b240c3e38d7486370a1c25e82670406024421f843b0c0e0c7c18d81af0b6a) (q (ReplayFast.packedGroup 6 0xa1c10191a107ea1f3c80e45a38086133c9ea45978242400401885968b3f44ac8d68ef88b330484034459782420bf40344115800615c41d693ad27d61a4c08a459589e234d20abc1570b1b00a4833458b903a454c09d4541802e1502049c0110d6215c49de81150125055e014815721f5162635880d9017e0af22a0d4452992249a0abc89302ad0bce018816682af055c01482f30a8252cc09081372276434c01881670b120c7c2c38f628b13059c38e84671ec9161e3ce8287236516160188be285e7150401882170242233417945838e464e6ca0a45418a8215ee01882ac8aeb17f42ba88f087ef1aec1fb45418052055c2a0913b024215bc78d85778bfa01ec25a8575a79a142c27d456f8d761c7423345418052434c289c03105fb01f45f142dd8ba2124a169c0bb1e09081e7b986a109bd072601881de82af0bb4083c02921f503a60718737026d00f635e86b50e4e09443f5855511c200f42a840e18a26154202ad3e9005b4784014815721f6055c17e8541040e00b40fe85410d1e055c17e872901c2125c3588de307ea08d40748137020e072402a86d5050e1a14415919105a612f497294f085a743d4389889321e5041e82c8713020e415a016c54102ae0bf40168207a1821c4c87083f4805b1504347815705fa0384014802d05a61ac46f183f5046a15d42bb823305fe1bdc27382dd272e21a446482070ade3b322bbc2fd03971ac40e54575a0b21c4c44990568adf4de422a454182ae42f42a081fd02ae0bf407086bd1bc60fd411a90551ad21b522a0c1570a8242f22b5c6b10391150607082fd02ae150407082fd07ea378c11a86bd005a35a416ec2dd0da9150639490431d561af435885250392413a204c69902250bf68f0815705fa224c04a42fd81c2125c0ab81dd08121ac46f180e9046a04dc17e81fd217a15041c48921124a1a444a98811232208ba2a0cd691ead0bf60ab8409217a378c16986b1005a08cc17e80e1092e03a409b823502ae077488685df071235641438f531b2e237a204d05502af038424b8156845f177c117415783b203a66f182d3005a01cc0d680e9039e3542070c0532202014c0ec83e300a6055c204905323c2378c0ee90bb046a35a40708f5088c33d4414389571ad110260298157005a47846f18893046a41b4095840888731aec8a3440988c2249418f881121b60b748a5879d1ed90fd635881cc85db1ac4176415782ae44140ab871d22990e0e1fa871b21d5019611a8064840f1fac25e820684a31fac1c1422f88721022034c6b100d1014e0298c5483bb11240ee90ba82e700442a093b704a2478c0b985c90d9d03a66f186b105a601cc016823305fa4c7a029c6b100ee143c169840d005a03a4029822e8abb1a9456a86d8801f009c007447f88fe33021d0c1db074107960f287170e3a41ea298d0530e3a41ca297c0790a5514b629a88828a5717f431640dd80360372241c471090514a603c88e689c3006c2708bf9053e39cc9348b1288a7234447088c508a5016601585a100b24b1a292c4710a432474464845725ba49aa0dcc1b904e5147e391856527ed14660fc8136826704cc2a8447b82d200942d0942705de17bc23d43478b422ef4a1392a7068d144e2bf87b88a2315542eb9414837301dc2fe813324b24f342a681b91651143603d8b1e81a7135c06941f7a2e646b20d6c02d03ed02fe0d683ad002a15c40b480bf05724bb434a862b250914162b892cc8a03001c57043cf899e0eb41e583ce86d7158c1b544df89be357a27fc19b1d6113ee425861e89f3009411344f780f6066a26fd30b09ae39cca0c829f0386150a139c07704e5134603e8571003e0a2c58c83cb176a17bc268937125da397445644bb898a159c28643cf879e2f3a241c7350d2111fe975891281bf139c06f41c580ee13fc42584b08187071406144739cfa059c74f4469905e0312179c2f300d104c618983110261119625e8f1488b707a47e3426b850e09aa217d0db0d76452a209c2b71aed0dfe599839728610d8e3528c17042a0a6c03f42598022093e1bf825906de4f7a06bc2c902c2093c1c880d680b3073c03981e680530164014406786c6019a198c719225502c635d80b086071e4c7a541dd8d7a1aec88341b18d7a1aec8a64193a3d61bca051c48321b10276221904880af1b4486d403d8bae53c201ac4bd045100a6283803d1f9e028c01a8193089e00f4899803300521abc02b403588ca02740c98035007a43748a682b707ba441204ec03d0326113c89992d9204a0274090910483271d4c3578029003a167c0198303085e06c440d8e0f12b24f320abc7190e36441a05bc0e3014304848124035807a00d485240579c962f5433f8056806b00a401a86af0b3e1b142398bd480c301848124029805202840518028814311fc22d80b701421a648b588f50a9d02860198469102e4ffc25481dc80c304848474029807a141c88084bb0052167c01984130d5e02845ea8e4b0cf236e493993a50ba24f34217822b032604f2014c4bb0b3e1abc050806117aa00d428380291c1e49cc9d2833f0ba245a40ab819302ce04f4330833080531abc01444bb8a0e076225ccfeb02ce3cca255c6bb08cd129e2fe84ae81771aec05d44a3824240721bcc07903b10c0e36283030b3e0de42558d74880b1c8c2b983fc82fb05f4a3d4057925a) (ReplayFast.packedGroup 6 0x24242b485490959009e221809d0d7641ca007c8990559003606c800f001a00f47d1805b1f7a02a40fa8fb100723ed435c80271f7605f465e87d5123e464440891d1017601a40678f0508121faa05dc3890d6208ba01ec0d900b6003c0068fbd015207d47d880391f6a1ae40138fbb197a464422986b90bbe53c401e403996423e8c06b80390e4e082c7c140398d6a3ef405d8039290902ee35d891f22de02ea06bcfbd0d76009c0be891f22de02ec7c180cf10ba0b4a05dc6bb071209ac22040958e4605fa02dc00f05da3eda01ec3051e09003e0fa80a9004e055c006800f019e143402d80bb0d62224c46681dd01ae025419d8243007a0b8a06bc30f09e2242c7a940bb801a07d4878405b819e009c071889325b24a042bf855500b61ac40e686d5217a440435e825080b71ca48798f4d216e43bc35e822d12521c4c44490f50d0a47e2007c00d0152055c449800f00d202ec02d81dd22120d1c2bd40bb8152003c06b872902ae003444990bd2202442435e834701e611ca007c00d0d6202a4449800f0382009c17e90bd221a44247a98715017503ce389910a80b71ac40b0943900b6009c1648be3053a03cc1df8278801b12ac0ab812100d2010c1fa82710d6202d444981f50152009c466844f00222c7c0b9816102d2063c02d85670a8e06dc3bb8d7505de04e427981d318264ed400686fa895702a401382fd0242010c007889307ea143480090291e3a0fdc8164473845a4402233c4f11215118603c819a88a723340344451919a1662220c00f1e090cee7aa87151ead0c3e48f916f08c242ea0cfc4f1123e247446e88c9033d035e35880d680af125c35e8056855b2bfc33284cf0cda131418741f5812602a20b2c07b1cbd02a60b28fb702ca02a40ab81f5055a13c4878833b1da2043423886b9089246b491788c708823d5a19dc44f25b24a042bf85551c26348a086c471235a1dac0fb88cb0aaa1c4408642ad83ea055c0b280a91da20ab40919100855b224c35890ef21e601ec3b085fd0a561c0c87b9419096e0cec7a690b701e20a1c15687ce81a7034c98544039eae1aec79e4359a21a1aec85e42e3a2061c5488341f5a77a0594054815703ea13c417186a30a0a2fac2ce84b70d321c4419d844922c90cee03c935f05921b2c13f86f5278e0e54329431b82c21a8c278919b22ca4b0c92185d7096e000c2bf854d017a15a42b1950103a61c2421a42e3a62202a20fac0a902ca4c441719103220e1c5441490bb03ba1ac448f916f006207d42304303850e3d42171c07b04650ab68cf808e845b13c49fe924282cb0ab40b2420ba5a6199a0b2c20b02ca02a47e782e30606010c1fa86bd0e2e0c7c48d8921234222741018201050e08d4358831b070a0f7418a82af04590c6e1798f1086071c5c18f804307ea0c0c48d91a104063eac1408ae4860720a47d442e390523eb435e817900622f7c0b384511e1a0c6c2338fc526223f72105c15706760c0c105831f0e2e010c35e84f1123645948cd92432342244425b85d70afe080c2a682810aaa525c39c420b81520bb4229815701520cec18182ed09e20d6435e891d22ca232425b859f070a25141408805041646b4171435980861af43a781568607055c19d84f1015205940bc84030e2e010c1fa835900622f7c255830302ce11cc25d90cd12163d2225dc4f107924322239cebf121611ca181c6b9090a3b2c2388167235a165c18144ab82ae059419d840300861c5c1fa835901461d3a201c157067613c4054816500860fd422984031052015c76390cb08e200c44b281671e8d100e00f80310806015c961445397be03fa19dc0a902ca010c19d831f08a60fd40188167228e03747b5445382ca43641acc82901510cee021803117be059c8a48f6d0e36233486d83f5229610bc23341658aee02a2091c123117a23240b242e39d0a15bc77c420ba2564cc42558f5c82cb0d64478412388e246d206ec6bb0b0d02a64498157015201a41058f831bb6377475080dd20220594804833b202a0aec35d812320261c9c292412388e21cfc1e4926b0b5a160409184ed0ab222d2102d3f9097618b20b2c0a905ca01a208ac48d0e8612ba054c89304163edc05480dd0416055c0b2858922021af427885a3022a114c17183c901b213c41029112822b444406c8595022a443a2d1c4f10b4616bc06c910a8b5f1af41e490f08b47196c1fa45899d9e3b4c35e84f101b23b5438993492336177c1fa8ed682cb02a406e826302c915ee2bd880f221515ee8868595220102a62bd8157041603741728ed10b123d4c14382e3221a1aec0544589889e4d9491b857f0aaa4de48788d2309ce0dca172c4cf0a09037606e820b1f6d0376172820b01ba42f20b2c031051615c416d807e81bb055c10580dd02ca036415ec6b10579114e87b85950d7203648c8932b21e905968808ed121e213c4229882508e20fd416486b1006248f40b28235008a03c436a4115a32232f206ec01f0062002406e81150b11165e671938a85cb144c10590bc84671ac472f8bcf05ca000438586e904650b8e1a380948417166410582ad8e46010c333420b8b2e04840ab85a30086082c18f871707ea1ac481686bb070a161c1568f1d006201c41af82e2855b15ec73b420b80620d1c156820b1e3e1ac41fa80bb2061168e02185a320360c7c01882ad1e32))))) (q (q (q (ReplayFast.packedGroup 6 0xdec78342dd8052046489741a7a22a1af46a481211f7e07a480b411981f2046488080f902321ca40d3801d0d7a4aac3488525118646440de826787d23eda0dec4bd2522099a0d3c0f90232047601190f082331ca4382801d02324b642bf82dd023a1af40de833d05d607a4940855506f6069c78541bd8d7a007495585251fae098477a411d8e0a4a0496c82dd0afe155408e8261061a349a08ec70525024b6416e9145067a15fc2b382e906f63f3c15b94bb10ee06f443c846b061a24fc147804b004a05a43ae811d15aa1f8c04293e485bb15fc00e802305ba0b8c19e82eb003a008c0f48fc285d70adc66f42e3a556116a16ec023223d0466394870505b6028435e82dd067a048401480230a4a046467042dd824240aa16dc02325a103e601480f921a50b4e0908ffc81f30b4c85e801d048643640f492d90afe4a042aa837b1f5603e47a242d380464322165c0231069026e090809a81f324a425e80f8857b42f4121c1212001083603a8100838f00746a441a1803a0bea0c5c32f003a4afc1fe417786de097a0b9c91d22be1a444449243068a3dea0b3d48f04a6012c1d3413b839e00ac0aa412f8fda1c941be86fb240e145c3268942819f048480b402390fa008a05fc047063a414a04dc1e91ff9022635e80a080bb05cc85d404faa3a084201dc7f10f7d008e044933d011215c445193d70a6e00a400f803b0046124c0e3867b0315008e044803b0ae24f5c130802301360ae201dc0890d56007c2b88029114600ec9eb8537092605dc10b859d038e04fc2e188ed0cf64bb409d819906564fd40cb81a10692013c3398beb0ed2481c34c812e809f15c400f83cb0716071c976403b811215c4451801f017e059c01d804f009a0dd402e92ec817f022435593d7041a166c06740898112097405f80890ae200a400f81670a0a13643fc82dd031707a497640cb84861c7438b90e8817f02240fe8261017d02269de85710052007c28282db09b21fe404481c7092607cc065813b279a170c21093f502b1022600f85710ff2141426782db02ce022401d804f809e17cc0c5404f8ae2007c03f92ed009e0a2a0e3c5710052007c16e892b0896111c34a861b23a5033e00f8571019e24ac47684890989033e24384c7088d022600f82d9277a15c4014801f01120e8c0e381670a0a13643fc80cf092619cc9e6816d0b8630440658159027647bc9fa42ad90a20b8a067c1b3003e0b64067425183f24092127cfd9070a3eda119c2af257505ce6a48fb481ef028487c40eb8afa459c07b8d33250e0cbc07586d302e508be35d8d48834306840d48135024e0b2c0ac422b896e03eca5c87aa841b007c26684c700763712105c507217507d659980791a2609fc0eac291072a0e9a0e5c00306c5072601483ba80af015c21741c78e4607520e0c02d045506c62189478828b0514a42418580f614aa0bfc017288905f602a800c805b00b400641738b9e0dc200dc01b1f31059e35184dd0af24a120abc46926e503ce35e9042819f0094006819b02d201e412740bb804a071a049c4f12335006e00d858c81130e2c26840698a1635e200dc06905ca006a034c01b0d464eb4836801b0d4609c482a800d00d2024c35c907d067a13c4351801f0ae22fac28287f90d3212dc26c84dd08d63dec46788cb055e237424f85d711da02245f9406980361a8c138905525321d3a00dc58d00d2003400d80bb063a1cdc81a40bba0aa006c1f78069209502762b392ec8127410435c903c8037024c034801b013a413c83190450d7202ea04ed05500d2006c04e80cf20da04847f3807d11e21c0c27384b7260613fa06bc12108c204da067c6b920f10276821809d02423f84a5785748177417c0908fe5007b17f447893db2926142c9e684348037418403480bb2096016c00d803d20ed02a62fe93cc807b415419e869119c208d4836807d09061cd43ed8eb08037016c00d872320f213c424b803d233645942ef85190151006e067905505d64154836885d0035033e02d822c8177003481f4069801a01a4049c727041a010c82a4069805201a481d9069012641ac18e90650d7a054c8284093805240ec3c5905080d301a481f831d01261af48364093a07e0c74049905502a641c2049c729045a04c482a406980d21aec83c4069a0aa40fc15b815307ba41f202dd29928f900e635e8f70802b06c419c90dc801f003c35c843c801f3bc435d8ec2801b003482a800d1f3200c400682ed002a00e4013800f02ae0484034907920c2016c067800d05da005401c802702ae024c278906c8127024c054d49b20d9024e38e916520d9016e38e805b17be1ac404984f11d5e41c40b384711e5a03c465e83dd10460abc6f7804481271c74049816703ee3abc25e8e78812707dc8b28eae80b741242788184807315dc01c403d9d6241dc1e490748073003400dc1211fcd0056289805a801f003c0e58157001a005401380390126006a00ac00f0396055c00680150d1e00e60f287490a610056007801b0a521662007c1cb02ae003418081e500360054227800e803700f400d80390392166201ec03905da055c006803d0d4609c415e8027112600c40548893063502a6351801f0ae214143fc846b0152115c2bf88ed0be603342c540a9a0de09c41d2907080b700c4228403d8b3200e61768301099e15ac11980030cca) (ReplayFast.packedGroup 6 0x19400e8119057901960668065016e09c407f4065809e02dc03281dd009a0984014801d00fe3ecc6a490b880ff01341308065009e02dc0ee807f068e05cc7db4065809a007427c404f80ca148c027409b853604040e5933b010a1c2404cc48b0175013e021804d009e0192042c1750139013ea478167003a35b410b8169004a0c3402780850c4e0da413c808987d62f6a032c043016e0264169804d03fa0194098801d033607e406a801301fe08d4044809a8133019409880b701321aec35e9146813304c402680b701aa01fc07f809881ab066ca1385a101aa06741774099809a0194098801d02d20264130809d016e03540148023024224948e18777046a4b84815409d8cf6027204cc01d009e08d400e8d4919c20ccc19e8d750b423f5a032c043026202dc051804d00ca07f405b819b0132032c0098235041901fe066815880cb010c098804d016e01fc1308159019603dc05b826101aa05a400e89250d22470c4618121204a3c54802938b25c211ac03240d5a84e4b1c2d080d525f101fe026819b026202dc00e807f009e033411a80cb014608366708333067a35d42d090e28263010c02682570261075612b804c82630754098801d009a08e405b8025009e089c11a847b01fe0dc404d41d5895e17f40ac4131803a013401282270485026e0908ce11a920cf47c6404d809a007410681310136071e05b83588263026c01190f1009a0074139825d03d2026c05b8159026203fc19d82e9055904c6026801d04ba09cc04d802900461a4446191011da24de49c58f528137013400e82d90262026a0bbc4850a12431a098c04d016e007413981e901ef0dc4051409b803a013416c80430046026c026801d03d24b4204dc04d003a07a412e8273042e101401480b701360dcc07b86910242230c460938b1e35026e026801d03d2085c20280b7054a007405b8029009a085c202827304ba07a404d86910242230c46090250a424e2c393841f06363c8204dc0cb0d22026c461813082b3459c25782db054e4fca098c13108e2048421d846520490136352804c823f0a5c0ea408d82b205b430f811f0869013604681c7009a4dfc109404d838e085c202808d016e00741d48299003a0a6c026933b05fe05da0e3c47d0119042e2cd81d302b1023604680b7003a008c10b81c7216e43dc7d888390d76042c1b790f2838f023405b80232192071c35d82711f920dd489641c7804602347e18023016e023410b8405038e43221bac78b224d071e99881c686370cf467091a512890bb606682ec811b0c6c0468fb7042e101405b801d05860d646a4431b811a42f2176d167095e123416d83cd0c8a4fcc31080190c050236176808d016e0c6c1b8c6bb065f0484816431b816e085c20282a5003a0462176c08d04850a9609082ba8263048474f408d842e101409880b7011a0a9417585fd03ba00a41a3831b05da051487d84f1021a3b4218dc217080a02dc04682a505d617f4098834703ba175c01480cb063642e2098c0b7042e023415282eb0bfa10140148131065e0dc417683738e2e1c7489f4371811a02dc10b82a505d617f4098832f0d7a10141b881450e2e1c74278810d1df10dc610b808d054a0bb635e80b705d90cbe04680b7042e0a9417585fd0262101406580a305db0aa4176431b81263eaa098c217080a02dc42890d9087200746a48fce811b085c2028179005202dc00e831b026207741a3808d065e0dc219cd0fd0e2a43fa197cfb7042e101405b801d09e2352416e833a826302dc18d817900520dcc19786bd067204c47e543398d7a02dc09881450d22230ca03938b1e150cbe051808d819600a4046832f06710dce05b90d9087204c47e74371a1fa43fc7d9836f8e2a35221b1ced30e2a3b5a1a3c0b703ba0ab485d81c71f69023670d80cb1f4e3d0470c90d71d8212f4078919d22ca249434885d90bba13ac41688c31cb602349c583b9242606ba1a2c4bd260504c600e81311a910ce60658e8b08ce39f2197c471021a1a4427888c327163c0a194c7170e3a3be2066c01d0ae60cbc257848d05b604fc0a580cc8637007403d82270bfa4f3425a861f088a0c3e33c862b02a2068a186c04b061a059a0eac07903a9084e00e832906de084a14bc079052e52b20eacb3303a90c3603c81d507f20fcc123430580ea180429688d683ab09fc0ea827a8417082c85c4301a2223ee42099010854b0074211842106560a949a742fd88e23b12176c2eb100a175c60a42eb836a01b4a7589308317007419582a5042902de35280b681fb008c87740b781fa085c05b871103160bb207ec0b705d6038c10b871103161c1409080fc85d702dc10b871103160bac176c70522161c4c88442eb816e1c5c38d868f0e0a439c09881211fb60f8c07e418b8ae6062a174c4bd10c90b4e1549166816f02dc0d3c5fb15c248dc2b382e9095a12a41b941199a924b2a07cc2d3217102de3528029016e43ec05b80f90052038c090901e816f03e405b81a72202254408c84f11f6d046614c81191ea60b7625e93031da1069e08e80b781f2038c14c81a7016e254408c936d01c600a409088c11ef6231c8c1938b1e390b6e2b98478834f03e407182da8233523c025837f02cd02de05b80f98052046487d811901f21ca4014801d0046069c16e86bd25561a4409088c3232206f480f81e90052)) (q (ReplayFast.packedGroup 6 0x5320cad1ef00f21ae425b819504f61b6436e86e3089a1f84a278f76832b0a7c7bb4187859e061a0abc04d092e048409b8079097a055c0c3c6b91fb213c40cd93031ded053602684970d72048409b8079029a118413d8281252a3bda0abc4bd0102125c35c8121029a06ec167807505024a54191818b1d490536026801b029a04dc167807501020c8c0c5414d80365194798412b8052125c070411d80521ae408e80232239047635c811d008609c4011912c823b1ae424b804d067a048407d813700d601e435c802303363b8411d842d0cd62fc418f8889050244ac0dd848d28d2008c7e440fb804605da070d13b0d7244ba06fc50b00f617da063c6b9212d030e026905d008e4472047c6bb011e249419e8385102222840a693468147028c35e812a81730134823804721ad02b631092fc811f1aec044c02900b901ae011906280bb43ec08e80c30112247c8b7806b008e085c04780b900ba01c424180c70e461a4444485fd282a154c2aa857f1a7602b422c405d923e45bc02384a700ba0a1c13591b9049d02e608e808f011201dc241807706a5023e0358723023a030c044891f22de011c04785251da202e47db822d220e104c12840b9817246e41168302817311747da408f80d61c8c08e80c3011202e4292808f0102099a047c7230a4a02e402680df026e023c1438266811f247c8b78047128a03ec555808f220d037e39182610a4a02e473f808f1d9d02b625b80de8113030c03580470ae64b1c0e3406b823a030c023821700d60654348891f123645bc8d0808900e2005c04888d501c202b406340e184ae3a32063c25704c620dc76b8d771d4102260638157123e45bc02382630112017414391b91f7a03847c141579236468403d84831ea60a1c8dc82031d1a0c5c0088703096e0d6a063c07701721a4402384370646120c76b8ed31cfe0a1c07081570e6901ae08e80c3008e0654348891b2342031c00b8187220e06bc7da806b0646024476741af923e45bc209902500da02b20c3c11d01860654063891f23a245bc0238263009a07e409b8187035e02247de8401181a177c1c4822a83f3047406181951236468434880c7002e024403680ad035e07e474641af823a030c0ca825d018f246c8d0891f22de011c06391071ea20a1c8dc922901f63ed476782612049031e48f91d122de011c13180c7011e3d5c78286d5035e3c5c20f85df045608a20d7c261045e39fa063c91d22be247c8b78691232220cc44482b7237213c40498f7b2572472c9088ae904d20a1414180c70c1218dc237846d07ae0d3c6d28da3116d065606180470585061e278818682070134077c25d0035030e0269054815b06d400b891f22de1a4441982b72372472c1408377015a164407780c2812308ec238819503dd023e48d91a1123e45bc348919110560a1c6b4890b097a023c04894f104d648a4101823709d2040c0c0860d076a21540d7422f8476247407a91a9119208361998232819f0ac4067833083fb008c827418989ce06220fac023009a413a0eaced50e323b5a0e3d48b2215059e2aa81668137232404d83d91c9d067669d85112339062e0e78304830b1ae47de40698bde01a20bac5fd11d9059e2788dc282b303fc0c282ba82af3a840dc92c082631ca49914119874e1c2c2ae410598fa1ec437c41018d4a0a6c440842b26760b4495840cf8e56033a07bc2a12a41038635d83890e2a2512067c7130561013e287804e8193133c47d40bb80062b8205bcebd0e3a3b2a052c71101c2154a01cc6bb0071013e03d804f0961026e464915f0f7a46b2027c4c908fd013605b82ed0046013c0268065a66243dc38a90f2809b013c026802900460194876809b004600a40cd8079019d026e0118029218a02dc0118029223a0484052901704c23efa032c6a5016e008c027806521ee013400e809b21de1ae405d8d6d1f62040403c9009231e165205dc023009e019485b802300ca013c04d90ef016e43dc35c804d009600746a480bb1f61026e02681ed0046013c032801d009a08e47d880b721ee08bc85b4065809e0134032809b0046148c0fe80c9024207e47c2409b83aa0196026806501ee02dca5f948f003a35b40258029004607d404d40f7804602dc027806502ee013402580c901ee02ee05d832281ef007401180b702ee3e947e48fc102420e1406a8f8506360b8a064c023016e05dc00e8d4902e6431a032c04d03da01340278065004602dc00e84f901921aec25140c9803a008c27c881880cb00740268239009e008c0328d49024213e47c24065803a01340278025044e0b2a027c6a5009d01767ab8f0508263c5a027c04f009a00a405b806503fa0b4c291818b019201740a282ad0672032c15b84f101ee061c15d40f785d6175c0ab810501de0f4202ec04f016e01340328523019207740fe801d00ba3edc95590bc819307540324089860242fa032c065009a059c14d82cd011250c203fcf570d723d42032c04f005202dc00e806502b201fc87f8f4f217243f480586bb0e2a35247d98273006a43e203fc06502b2013405b801d00fe08e406480d501fd032603f804f016e0074026823903ba0c8c02580bb81aa085c48e88c901760ccc1a48ce103b608d4177876f120502ee6ba82470afe032422b846b051d01fe0328159009a02dc03f80ff08f6035203fc04f038e) (q (ReplayFast.packedGroup 6 0xd847de413984161aec87f404f801e00dc46a804e826b41fc35d909681a3002c00480c983ba02fc064804700aa08aa064d0430d7a414a05fc1dd001a006c023822a8017002403c8bef019210a400580a984f60b3c00d80bf001e00dc12d8e2b01a210dc09a80a9040e141c2479379185e04e43358f9d01e23cd209cc00f11860d7c21d80871e9d04d621b80a9001e00dc1038507022e123c9bc8aec81a3003c13d81350cd6222406881510a0e04e48764151804604f687b86b921dd034613d82cf055e003c01b80d124aa04f40a884e102c605be0c28fb482c7003c0788f7b1ea105467d88f7b21dd04f613d82cf001e081c09c8fb101e23d3209ac12f0272422a068c44f001e4de409c80a9a21a1ae4880400b80f209ec00480bf015204e409a909b001202fc0548507026a427c00480bf00f209ec13e80c9059e02a41038507027204d4214834b02d604f40078037091e096c08b80df0036098c1af847110de2bb45a98c2f04020ecc18b800b18be1c1c499893501a222540b1828d0b56212c62c413d801e002401b883b0246427a09cc6a3099e088c5e7413580f209ec157800f00122fbc13e80c9059e006c8e483170152524c8f7816b094e1f8400580430dad002e16780790e121ba46bc800b033204e409e80011646079a054c009019210a41a5807904f604d435c82cf001e00dc0a88415022e0024167801b017e01e4007803704b60abc00791c9063e0b3c7e791431ed602a4371809482a3032400480bf08520d2c09a86b9214904d603c827b059e006c09a8151017e2fbc8584151801e01e45f78263006e0474335823b0d7e3f4c4118845082a3dc407880410b72011209acbef23de129c478870325a6047e99c81f8819301e413d91ef166502a6007866b001e08ec10e8873234248a4419882323920c640788307018a07c40208af50a3a16e499f929a809309249624009801200c405486a502c239ac56a83a7003a455a004c049009a003c00480c9023e141c09a90810246420a09ac0490012003c3b08507009a032435d909d0246428a08fcad310350026054811f003a0134058804901521a94007803700120ea496c928102a204d45db4049809a01ec03c8049016204c402486a5009a01ec03c80b1275a012403c804d00f602c435792d9250215fc2aa80bb02dd01260248003015205840d7c6a5035d06de3ec82a7065606dc1e94049800e000c0248abc8457423c35e907e81530134054824b045611f411786bd210d08be02690a484571d84054824b0453013400e82fb0329072e84086bb2139065684381758d7642c2054c6a5015102c622f80b1210905be00780372106420417e8d268153007495640a399824e4c8b6406182ea163c456404b84fa09fc14e8b32801f01840cd80a91dd6028c025800f04c60652030c04b001e098c0b780a300c2065635c811d1dad01860b780a9001e01e40308387026d05be007802900c201e40b783ad0ae602620b7c16f0182003a04cc16900f201bc03a800325da19ec33e8098818f00a47b44061801e013403c816f0096018435c80c702423fda030c0a9009a003c03c816f00c1028e0b780a90096028c75b416f8152012c00780bf15a64784164949d09962334a1892530395019e0ca816f073a163c29785fd271e15341a485c900cd07e6a8986e90dad02a6007807d033602a20e3c4cf0ac648c2054c00f00fa01a427d80a907563a8a0cac0250b1e0cb2097d0970d72423a051c6b91d75012e00787370146012c0e3800e8147012c00780a3053650c459987d918fa1b8c09840a3801e012c0ca839101e60a440fc8275072e028c114825300521a4c354812f06922f02114c04b032a003c1cd804d1d6a048474e41f999e2003a0cac1950b0a003a0e3c29b0a461a945f78212832b003c0258007032a092ca634195801e012c21980f328620b2400740f38722130a051c00f12a2012e00782630146011c0258047264a006a051c00f017e028c07180ab018300446b6802502d206cc12c40a3801e02fc0518eb4817f478400640a3801e0484074404b9d5e0474755400f809601340078047014603cc051804b009a02fc00740a38096003c023804d06aa006a031c047009a0c740a69048801f028c0078ec5001e13dc800812106b1003e35d8063001e3b5c09085771d49018e051801109f21aec197910c8097018c0be80630d4a012c00c83af1d8a012c00c80c100c61a941d786bb1ded03060c380628097018c0258195018205f20d7c80b15aa455a025c04b032b003c358813102f9012e0be80110d4a0934108804b06862b520c3c6b10261018e84380630175043e394836b0a9d02ee35e90a480c7421c35d806321621d847f94063a10e1aec03182e5034e4272031d08700c61aec1fd4063886e140491b80bb0e524cbc9e18ae126ca17ec2e081870d26043c33484ad09fa0b1c3eb87bb0f821b9436d8bc70782491c17b8062830f073419084a90a0e10dc0e6832111ca17ec39480bb0a02132442587ef0f861eec36386f907da47fc16b82f100c7018c75c4157a9ee3faa04dc04d0046411408e814d209a1c7448e801b092e048409b826101363aa20a6c047009a412c095c04d008e006c24b83e6823b0474023804d0036125c1f3811d008e0134825411d8d72439408e8497009a04ac0218121026e01e40ab8195030e) (ReplayFast.packedGroup 6 0x84c022c01d0061005628284dd09b2005443b858f021d00560118014808300040048136802b005400080b1008a0102025c0010012409435c8ff6808b003c01b80eb020101060008015001204dc010c121025d00560be8021007100060078037034e00040018015099e2424332892f0a0e124c21283cf08390056283800100ee000c00a800d0073002c21080318d4a058400cc00b035e4dd200ac015000201c400c8031007200240d38077003620d400786bb1f920d847af4031800201dc00d81a700e2000c0048031009e1aec007823b08e2010415b8ae9076e4722020cf8f02423ef2018c039001203e4000807100ee00e4004804100620cd47c040419e2a048479e4031801e11c401c8e1b047603c40f89255008a0acc1ef8821103e21a445e88c7245208049a2843b235a393c1d9834d060e12fc26084f50b5a385445b4019807200240ab81a702e900560d382288003003c01b8507000200ac345840d0a1e014c46a85ef0bce133c264801500820712000c0090002134c26484d7003217bc01384c48033000426b84d3001212d42858027088900060d3803900320024025861f0b1e12c4285808b115600c40e5804d0002141c0078037091e159c246813f0baa0db40f9408b82da187a025c4cf2492397c30f80010b1e12040e340198096187c2c784b109fa142c20680090116006410280170ace05b4246813f03e6070420c81e10119022e02584b30bce187c20684b10a160024013c58f0ace05b401392ec8097003c21b8507006e132426b804b00561a2c2878053098a0054020c48f03b6163c2b3816d0082056a025c04b09ae141c01c81a7092e0024045804d013a1aec3b890a2813b01343b890828117013c7fe81210271013e00d800d001e1aec7e680c720460824851404b801e12dc98184e7096a11c421d88bd1192115c2bf835f10f61324262804b009e1a64749404f809e12d42f780090072132400780370df61bcc95382f50d96022c3b88d7d28de30a4108408b801a51bc046404f8d260d72025c4b50992131400481a700724e5402586930d2a1a9436180430a9e003437b8731055e0ccc1108134809717bc138938d011901062c792c71b42175201cc039271e003c01b80a70012010403e806909f607842c785e2808301f4020806909f5010601c81490002081c004809c8073081c03e80090072000403484fb02da027201cc00f006e029c03e80090072156c025816b01d900e601c800f006e029c01e84fd00822fa43e6815502ba171c26240418a16069c0048255279a212a01ec26f26e235e436583248073003c01b80a700fa069c004827b04fa0b04076816b02da185401c84d30abe1114487815c807301f413d854326e1009e00088aa801700c47358161074e0cfc005401580ee039c975890480171ac40b0880b0461002600a8761002a00f4013800f00120544005823b0329002e00a8507001e009c03d800902a2002c14081ff10d221bc8af80390d76010457490a306be158484e404180160a04007802703fe21a48af886f002a141c020807b001205447e68fa106be087c7e48333009d00e60058281001e009c0ff886f002a141c020807b001205440458f9b1f4e00e41af8333009e3e92045c00b0502003c01381ff10de0054283807b00120544045908306be048a045c00f002a00dc06980150082002c140802700720ccc027800f03fe21a48af821d10de20ac41088c90a0e00240a8808b096e396c7a083371e7d022e3818014809f01ec5e784cf27de059427e85ed0002111493992311646259a020c04f002900e61b3800e804f0054004804f003500560048015003601041f18026802b010401c804703ba00e4007823b00160a045f88041008e0cf4084801480ab01cc05182f922d90106007803900160a0401b826300f247bc14f829500aa011c11d92290cd62fc4434888910460ccc8af821d055e09fc0518395074e010403f811d067a3c247b7802302d616a47ad83371ec10106005829500f200e4007805504760a04914886922be0874157829f006e028c5f882630116008c020408b808e003c078816f023a0cf40848fd08083002c14a829f001e00dc03c803900aa08ec140922910d2457c10e82af0146045c13f8bf1066619ac411804704c600240a88179008201140af825b011600cc35785a902aa1f34609819115e61bd457c8ad10d921e841de8af68117003c9bc811d223e015e007847101c101560048055003500e600481510072015c35c90b080af00240a890a480ab002c14f800f006e0b3c0c540398012054405d80e3210d002e004857702a2015435e90a50012002c02383e30035002e00780550aee03440058009004e08ec0218271002a0cf40458bf1062e0c7c143805703ae00e202ac00901a205442bb800b01f601540b180b102ee003c11d8029296611c40c28555258e005419e808b02ce215a0c2c00f005252cc238823b1caa4e240b3c31f0afe123402b4163801e002400580d10aee03ec0a88063210242141f18f9b0052420c0b3928082a32f7c01640558036009c0318055206903ee98884370aee002c004817d01f602c2091c5612101034600480d1009e006c283800b0ec201ec24b800f02fa04d411d813902461aec0a88fbd08062ba444d887b06be43da091c4970a0e04e40078023024642da0a8c00f0d76)))) (q (q (ReplayFast.packedGroup 6 0x39e25e80e6804f19ec013408f8e32023a07bc6a501ed049e026871e82274bdc20340858022021207ac32906c503ce079800081c7013409b400b801605f202fc04f00bd036e0148720817b03d400040bb897a11c407c85d7014a00c205ac01f0ae2044c388854f0176154202dc04d0e36016c0a6907081370a04064405d809a412404d904280a700a481d4049809a0174821403b80921d84029803b2121014e2ff87290266003a024c0530272012409a80b5001604e205ac1b7027101261508048807742941f18f9f00764b64978857f215a1c5c08440ab897a10fc8c2808c807700a4055803b0ec244ba006c01d001900ee01d80430272125c00c801d07321fc48f88c1f0d921c243df85f9035a145a040c4bd006100ee07180bd097a00ec352802d2502155421f88bf11ba0624046403b82721ac424b80e30102006400e887d073200ec10a80b50f66074406d8127034902f643e911680771a9405e803a81c7005c7b140ab815640ec43e90990e521d8494080e30bfe4b6409890a50aaa420c00b8f39097a04f485693c50eda428438d80b8827b1c5c1a840ab90fa42643b0928101c642942aa908301560f8400b8f3881570c7c05590ac827347e4016400d83d2003209acd89072502f636e86d70a724d5a05dc57f0bae02ea057c23b01d901b621f905d22322ec4876401784ba01b40cd82f3026a00a400b81df06f615cc2b3856d0ae215540da806d017a0a0414f82a90556006c17587e10be615242a284e3015e1244452813903a24d042c883f10efa03fc053803710e2230c101813d03fe2d0411d9345213d04f600d883b03fd04e6154801b05460aac14f8281073e0e9c2c8816b029e499418b836d0ef203fc03b40bd86f601b41c08805082a23f4271841b1ce617cc0e980bc826b05fc00b81df036a01b409a8381100a050c29d81a30be617ac6ea4135924e0f1c0bf801703be052c24682a90a8104be38b871d215a4bc4844408983d20222091c7c5010d0476278810c8113044c7cf40018002022202ec00100b90466000819c812700040494117800205ca08ac0010229044e000819e821b0004086410f8002120a084c00124850416000822c8203000413540fb80022ae207cc001232d03d600083d481e700040a940f1800249aa077c001022503b600083da81d7000407a40e780022192070c0012571034e00094f081a3000448540c980022512063c00122e102fe00094b4817700046a640b9800234ea058c001233502a60009164814f000449240a380022482050c00112350276000891e811b0004250408b80021292043c0010f55020e000826c80ff00040fb40778002219a02bc0010a49013e6ba8dd905dd012e000920480830004670403f800246a201cc001185900de0008690803300743528d89003100360068033803a00e2018c00124d900be000891c80430cac0054015828a00540c3800c802b3e7c007c04d008e006a004c471223d001e05c9082800300040048007001e013400a8136801f00040188007001208ac027800e802b048406440078002002400383b12049003e00080090141001e010804d04c601dc00a811d000e006c0158075005e06ec16782810036003c828904f1e5211c425e923b269a4c0a003c021008e003c0038281245221bc01488c30042098c08e8077002a000403f80410279001e010804704c6047403b800709ce00a435c80150002003c01b807f027a0b7487f40078042011c00a800f006e001c24780330d5e494492d85930b4a125429e81930ded001e007803700420134018825b037608ec02386b900ee005400080070d261b54112803f0d861bdc157821d10f6230c893804180ae4e2a01fc693044a003c11d80470d720054000803f0936316402b80c309e23f2201fc23b008e318c1739126800f003c01b8021009a00c412d823b00ee002402086dd0db21a9c6008709007e001c317804b18c630cc5788bcb18de316c04385270772185c3ff85bb1231012e007823b008e1ae424d8aef18622f240418f76800f010436c8709001e00dc03b8c0100420134018825b0476011c0008009000e10d4301816d100e126c24e8c68800f010403b80090dba1a9c010800f0fbe189400382af166647240b593ba808300840238263023a013403b80150002003c02084e50c56188c31486d70e16001c15791c9062e050400180a8800f06ec010800f0476011c131811d0d720054000827b0006001c0a0928f062e080443488c91042457c7de813d066e43fa020c021008e0004004867d0cea1c2430186d7008209e437b86f90d5a0ffa020c07700121a9c007803700420134018825b0376011c020823b05824bcc025861502f612745e6818118ad012e21084af26710086045800100620084025408b8002002404581d900ee005400080090d4a084c14d948f166650c41cb80f302321c2c0f18104811700c4848407781160a7c03b808d013a011c0dd801a813b003c0458d5f053e01bc00b8009006e0a4c0dd9175037e46c2046c07700620004004813702424242045c03101161af4843808b00ee03bc35e811d008e1122045c0090002409403b825d024202fa03bc03100020024026852304560284000804d0062148c1158009009f1af4a70403180a6013c00b80771b1200c203bc25d0019013e004804f00a71a940be404f82fa) (q (ReplayFast.packedGroup 6 0x168416c812d177101a60048497004e1c5c18f806900b6006401180a123420134090813700f2066c0f78ede80d302848d080a3113a0064026833d040600e4090831505020abc09b837704ed016e38b8027023e0a0400c80a123420c7c0f780550012125c03380371186155c026827b04fa048402182af06ee04dc205838f04e2006402a802f22be0abc1108333002e002402d8357057e05ac09d405b806e464401791bd119213c404989291ef6038406280d10c6211b430481eb1b6e500202ac019004600a40838019004e011c02a83730142468402d831f0402002424b80670336086a033c11b0031016e01481070032009c023805506e6002424b804d223244fc02d8ee70366066c7b28079006a04da02dc107003202bc0134055820e006401380af0ae6015402d8029258e066c774405b820e006400484970235015602a85730e46041c00480290e3603bc02d802903363b9202dc06f01323a0202ac4af091a15cc0838019004e011c014911d03921c7419e80eb1db2019c0d9816900220ae403c80ac804f002400c805b0256013400d93ed00ea0b3c9b1802709ce00c666083a10c01009e01880372322006402d804d00360024095802703760b3c03a849700460c8c8318d3504ba0154071405b804e07d400c4031804e006402681fd004e002400c804d02561c7403540278032013400d807506463ac413180190012125c026806900fa04ac02d802708e2526c018405b809a016c10781e480fb0064026801b00ea0c8c013806900123aac05d8f2880d30064026801b04ba00a400c804d1e5641441318009029a41ac24b802320ba01f48c88069082204da03ec02900320134828826300120534835871d006d01a600484bd0032013400d882b2322034c04685d709ce091448981ab29d1012e011905c804f040c00c40098032013400481310032008c0258009040e01f403484fb0182009c0748ed121e202e404240c1801201f400c831d004e030429780db004601941a080f5064611ea06dc20f0183012c004807d00320c7401380c1068207b40ea40c18032002418e80c10046033a060c00900320c749de811280970064004831d0096030406d80ff277a4bda06dc0c10096002400c831d01b6008c03240db801214bc060804b00320c749de812102e1030600c80230096002403e80c101d23b72060c1ed0011012e02580270032002403e8341009a085c06d80b90242030475140b9805e232447887030bfa139c25b8459274202e206dc04b0032002418e812102b1012e004807d0b0617f40138019068201f4090819b1d45002688080190266011c004871d228d002606d8009004e1ebc025400981b64ef400c8027009a002406b8eea81b700640998047004e013415680fd086e4404078846b08e2450c18f811f024203b41408137046a01e413d827d055e0ddc20581350e4e036a09ac9031ddd03c601381330032011c15680fd220200bc4648037169203c4018804b08aa15542d6860f096e15fc31c851b0a9a04d472c8e571ad504d600c8047009a047c0908281026e1b748f7896081fb006407e80190266011c156802300320134090813700f203a40cd8eda82670064026906c81b7036c77541238046006208dc04d06f1009e013802921f200640268379004e00a408d819b1dc5046e014802721f2006402680af20c903a6074801880cf00a40cd8ed8807b02bc00c4027804e217447892d3084e13f43888019009a00f400d807d005e457c0538871266601a410384fb08c6006410b802900ce3b92013c03d00d201f4103802709f5022e27888d111c2029c494808b0e222fb207ccf5303663b42074c0a105be00ba06fc4d5122d015e2cd815a8033015c06f80e9082e0062074c00b00ad037e0be8056814b005c73d4077802e3cda02bc029213e01dc02b909a80ef01dc852818d010f02d47cf405780ee429408d8f9f27da06ec1bb8281026611c4052809d014e01fc02b803101e2474443884990e521c8c25e8123040642c48568733010d0296099847102363e7c0dd8077214a02942eb80f9024607ec06f80e902420a7c79a413382363e7c03a83231d71048e14f829b1e4902a60548104823701dc8528115215a02a40828717212102a627887110e5202a404990b1097a177c79d80171fe5037e38890b103621c5432d944a817f1c44070838d081d02c62eb80b0812b3fc41af8e9c80ef046c28982e500ee037c25392d680ef144c03e8ae121621c7401b88c300ee0a0405f827d0e46129c26d83c527a2169a03bc1330a2601f457090b10e3a028c4a98077023e0c5c8568583012a1a842eb85ef026a212c26293710a660c2409188a4826b1c8c2b287dd0e9904ce0d08131803600f60dd850f007a4fb208fc31f00ed046e2899090817f144c0d0807d15c242c485680df023e40fc05f831f212102fe1408131084e1c9c38a80a312a601f413e8377017e09ec01b88c309be2b840dd806909f60b0433d86830b56046c3da81f90dba35e447884b70bae15242a584db087602e4043842127a20f0c396878d0e5e2c0c5eb8d0b0c7214748a7413180fa09f413d8b2503861b8c36b411f8d2a04c4749811e826317bc3f28d78823f01f427d40df8a2642b417281a1207201f457090b10e2a029c438908b063e04841018fef0502010c38188f123de047a030c0df00c1) (ReplayFast.packedGroup 6 0x51c00390b120660cf405380f301d600e416a4007800a04840a3817d026e00a400382e51fde00dc2b78f1304ae01c404a4007800a0484047902a800b003c002805900350016021800f0b3a1c9c00b8007001200a496394270aaa15cc2eb85fd0bfe00147ac911907ee4472002c029000a03ec89883f72269003e0168017000e0024014800f0022009c01180c30ade3d62008c0290096014a007c437005a005c00380090052003c00d80531c02380c7959069037207a41f1833d0e36027401b80a120ca3ab400c906b008245bc46e88c3234206f425e80d3271611d423b823d056a08fc9a98723262a01b43198607051222da007c02d002e001c0048029001e3ce47b38047011e3da2007c02d000e0024014803911c223140089281004e003c0148723095e12340de85fd2266023c89a4011805215cc007c53f014d001e0048043000600a482380171e82003c86281512106001c38e801521aa0cf407680eb046a3b04012803502d20044018819a802b000c01492c7284e15542eb85fd01f64342007c0030052008c2ce802d210500260be800f002a002400d4015801e000c00a806301da08ec00f8003004600bc75f8261004a00447d28227022e431a00fc00f00060054031801f0bfa509c1c180b8803f005400f80ed043208ec11a800f0006018c157817d005e00ac7618025033600d40b4801101aa00c602f818f0b36025a017c003019600d405b402b81da08ec11a809d014600dc46e889d118600ac25e80d127160384273846b120600bc08c8cc11fa900be06985d7097a038418f831506ee0c9ca2b402b802e000c73e8261022e3c0a00ac00f02fa000c843400f808605f400f82af001e0054015885d0bfa0734a1390b1086215bc3818061017201da015c01f02fa003c157801500563e7c852802f0062022c01cc87110222d1c184810080633e7c052811d010e01da017c00f02fa429400f82af002a00ac7cf802f006a066c856818f0e2e15c40548076805f05f4007801f055e005401d856f216100ae660802b0062139c85683e30e2e0c7c85880dd07ca01dc03f82610149005600d802f00e606e4660802b002e0a2c85284e71e4a0d1481c400f803e0abc0be800f002a01cc1f181b9198245fc0f484e70a6a00e40f28515006e222495d84590afe2ee41b281250cf24d0421a83490e4e19c201cc2af1982139c0f4802b22fe03b411d8219007200f438e83130616060c120403d839e01cc01b888908b215fc5dc8051024a3bb405881a280731c5c18f8039014d005615b801b002a3f5407680a7063e086401cc8711142080c1328314801f007c157800f006302cc391851f198245fc3408e40801f007c15b801b001e03b411d80351d36005c2b78e74803f00c401f803d0062007c0018063016e005c0118e7d1d7e00e419e8ec90e4e509c07785fd1d8500fe05e83130622458c041403d80620984008800f007a00d427c80d501fe02f201ec035006209840078003019600e401f8333046a00440128169033635d402b8097031d00c600f817d0242000c0188eb3004a066c13084b9299e3e7c85284f1006a063c2aa85710156420201ac19b0ae612bc0cb82b8806300ec1ee90b0805f006c1308ea6803f00bc0be8121000600c400b812f1e6600d4840838b003e0224852403588e2020485294cf021d00c601d8018805f02bc0be801b005e00260dc8008805f006c1f1801987ba0062013c029213d006601380190106221c8af817d2162088418880c6804f0064013800d809a0034858402782420bb416280c6803304841c2902d070a0064858800d02f9006618980bc8013000c014903500ba411a001c055001200bc08a81230006448c00c804d0012009c0238055000600bc2788031006a125c0868121065204dc06880171d0900d601880190012125c02680d6806300640118031001200bc0018055022a43ca018c00900aa00bc278810d0062041405f84bd01f100c60018723221100be0178fb7004e00bc01e8009092e3a54033819a805f01d400c8027008e06ec16793ed26c60b640188e510a06235c04f819b27e1000e00c804d0012125c034813700b6009c02a8047005e000c037807500ca00dc05091912342008c03e809100d6045c7de80351e0900be03c8065004e00dc8c8802f119200640268009092e01a409b805b00aa011c011819b00fa02147de82e11dad021601b91910b2a03a4746407d80320134004849700d204dc02d8055004e011c87b85951f6101960048019092e009c3958055008e03fc00a80d509e2008c07a810d00c901e602d80270e560064023800900f203fc9639427162e09742aa85d700ca03ec19d407980120064026849700d204dc02d8027008e008c0cd825d01d201ae7668ed7006a39fa034c017004e01a402d872b0032011c004806b01fe039c19d406b80f2066c00b802700d205e402d80550032011c0048037118646442ab80e91b1a3b5c6c78e7f01a2034c42184ef09d21764337406980f2016c013872b0032011c0118069019e066c0748ecc80d30064011805b00aa0024393807d00d200bc08288c922be3ec4035803f041a087a034c72b0032009c023806480b7009c02a8009092e00640268717063e02848d0805b00d21c9c0828121026e01f4013806b040101f600c8027008e002424b80d480d700640118127258e))) (q (ReplayFast.packedGroup 3 0xc8408f3305fa0202007c005003a010c00683a9009a001c01d90b1019a42b438b838501ee097c95b80c8801b010c0028d890089002e0218005001e001c00e80cd00522f7c29f83f5001a002c19582150502346c001802921a5003e002804d004d00260038005008601ec40d801d0ec217f400193cd0e064f740048b29086a153477d81a90346039406f8129021500262fe807b061d001e0038005009a04847f9400780860fd4002801d01b2010c0908003028e4004816838501920a040108214800b04840028fe7008609c40908005000640040be8121000a04dc0038047265e04447898039014d001e0be80050242) (q (ReplayFast.packedGroup 2 0x42f2003c1fb02fa4244002c007000a00740f4804d001a3e7c004822f001602d40038005019a013400690ad0e2e00740f48f9f001208bc00580430022003c0cd80d50026013c2bf810880231ca4082400f800a0134003801700160034004822f019a42b438b8011003a010c01d90b1070a003c04d93828023) (ReplayFast.packedGroup 0 0xa0004014800300924244019817c8003001c00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36306 : (runProg 6 (evenMask 217) (s36306,get4 s36306 0) p36306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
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
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h105 h116 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36306 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R u48 (R u32 Z3284 32) 48),(R (R Z7428 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4290,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5230,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6365,Z2341,Z2341⟩⟩,⟨⟨Z247,Z3512,Z7568,Z247⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1848,Z5418,Z1848,Z1848⟩,⟨(R u112 Z2480 112),Z6722,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z377,Z3721,(R (R (R Z7706 u52 52) u89 89) u116 116),Z377⟩,⟨(R u96 Z1247 96),Z4828,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2009 119),Z5629,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R (R Z2862 u52 52) u54 54) u55 55),Z6888,(R (R (R Z2862 u52 52) u54 54) u55 55),(R (R (R Z2862 u52 52) u54 54) u55 55)⟩⟩,⟨⟨(R u9 Z624 9),Z4006,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1482,Z4981,Z1482,Z1482⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨Z3075,Z7070,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7459,(R u65 Z71 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4370,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5303,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6481,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z286,Z3561,Z7603,Z286⟩,⟨(R u118 Z1134 118),Z4682,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5465,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6782 u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3771,Z7747,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨(R u48 Z2039 48),Z5692,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6944,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z665 u73 73),Z4078,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1515 u89 89),Z5028,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6050,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3119,Z7106,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3403,Z7500,(R (R Z162 u2 2) u3 3)⟩,⟨Z1010,Z4446,Z1010,Z1010⟩,⟨Z1749,Z5333,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R (R Z6548 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z320,Z3637,(R Z7641 u89 89),Z320⟩,⟨(R u119 Z1178 119),Z4740,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1942,Z5508,Z1942,Z1942⟩,⟨(R u118 Z2771 118),Z6820,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3858,Z7796,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1396 75),Z4932,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2076 112),Z5760,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2986,Z6973,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z715 74),Z4154,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1547 96),Z5068,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6113,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),Z7129,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z189,Z3464,(R (R Z7525 u52 52) u116 116),Z189⟩,⟨(R Z1041 u116 116),Z4518,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1799,Z5381,Z1799,Z1799⟩,⟨(R u48 Z2461 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z345,Z3670,(R (R Z7675 u52 52) u116 116),Z345⟩,⟨(R u32 Z1210 32),Z4774,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1969 118),Z5586,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2819 119),Z6847,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3879,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1440 96),Z4953,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u10 10),Z5841,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3030,Z7001,Z3030,Z3030⟩⟩,⟨⟨Z774,Z4226,Z774,Z774⟩,⟨(R u32 Z1578 32),Z5151,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2317 u41 41),Z6314,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3207,Z7399,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 (R u96 Z3310 96) 112),(R Z7434 u89 89),(R u65 Z26 65)⟩,⟨Z925,Z4306,Z925,Z925⟩,⟨(R u32 Z1634 32),Z5260,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2350 48),Z6410,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z267,Z3521,Z7577,Z267⟩,⟨Z1103,Z4630,Z1103,Z1103⟩,⟨Z1859,Z5424,Z1859,Z1859⟩,⟨(R u112 Z2484 112),Z6734,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z383,Z3741,(R (R (R Z7720 u52 52) u89 89) u116 116),Z383⟩,⟨(R u9 Z1260 9),Z4860,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2016,Z5637,Z2016,Z2016⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6893,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u9 Z631 9),Z4022,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1486,Z4990,Z1486,Z1486⟩,⟨(R Z2214 u11 11),Z5972,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3094,Z7074,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R (R Z7476 u52 52) u116 116),(R u65 Z118 65)⟩,⟨Z979,Z4390,Z979,Z979⟩,⟨(R u96 Z1652 96),Z5309,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z6501 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z292,Z3591,Z7610,Z292⟩,⟨(R u118 Z1140 118),Z4698,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1901,Z5474,Z1901,Z1901⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3823,Z7766,(R u74 Z498 74)⟩,⟨(R u74 Z1347 74),Z4916,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2047 48),Z5706,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z6948 u89 89),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4102,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1519,Z5036,Z1519,Z1519⟩,⟨(R u75 Z2235 75),Z6064,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3127,Z7110,Z3127,Z3127⟩⟩⟩,⟨⟨⟨Z172,Z3434,Z7504,Z172⟩,⟨Z1016,Z4470,Z1016,Z1016⟩,⟨(R Z1761 u97 97),Z5343,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2430 112),Z6570,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z328,Z3644,(R (R Z7646 u52 52) u116 116),Z328⟩,⟨(R u119 Z1187 119),Z4744,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u118 Z1953 118),Z5514,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2775 118),Z6827,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u75 Z546 75),Z3862,Z7815,(R u75 Z546 75)⟩,⟨(R Z1408 u89 89),Z4936,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2115 105),Z5785,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z2994,Z6980,Z2994,Z2994⟩⟩,⟨⟨(R Z747 u11 11),Z4170,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1557 96),Z5079,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6136,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7136,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z193,Z3489,Z7537,Z193⟩,⟨(R (R Z1065 u5 5) u17 17),Z4534,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1817 u97 97),Z5385,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2466 48),Z6702,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z349,Z3677,Z7686,Z349⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1978,Z5601,Z1978,Z1978⟩,⟨(R u119 Z2823 119),Z6854,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3883,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1450 96),Z4958,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2167 105),Z5859,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3038,Z7008,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4242,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z5183,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2327 105),(R (R Z6325 u52 52) u116 116),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R Z3235 u55 55),Z7410,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3328,(R Z7441 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨Z932,Z4326,Z932,Z932⟩,⟨(R u32 Z1639 32),Z5269,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3531,(R (R (R Z7582 u52 52) u89 89) u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨Z1122,Z4646,Z1122,Z1122⟩,⟨(R Z1868 u116 116),Z5435,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6739,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z391,Z3760,(R Z7731 u89 89),Z391⟩,⟨(R u9 Z1270 9),Z4900,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u119 Z2020 119),Z5651,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2893,Z6900,Z2893,Z2893⟩⟩,⟨⟨Z647,Z4038,Z647,Z647⟩,⟨Z1501,Z4995,Z1501,Z1501⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨(R Z3103 u116 116),Z7083,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3385,Z7487,(R u75 (R u65 Z128 65) 75)⟩,⟨Z986,Z4406,Z986,Z986⟩,⟨(R u96 Z1656 96),Z5318,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z6524 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z296,Z3616,(R (R Z7622 u52 52) u116 116),Z296⟩,⟨Z1149,Z4718,Z1149,Z1149⟩,⟨(R (R Z1920 u97 97) u117 117),Z5483,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6800 u52 52) u116 116),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u74 Z502 74),Z3830,Z7773,(R u74 Z502 74)⟩,⟨(R Z1355 u89 89),Z4922,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2061 112),Z5744,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z6958,Z2962,Z2962⟩⟩,⟨⟨Z695,Z4118,Z695,Z695⟩,⟨(R u32 Z1523 32),Z5053,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,(R Z7118 u89 89),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z178,Z3451,(R Z7513 u89 89),Z178⟩,⟨Z1023,Z4486,Z1023,Z1023⟩,⟨Z1770,Z5354,Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z332,Z3651,Z7652,Z332⟩,⟨(R u119 Z1192 119),Z4752,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1957,Z5543,Z1957,Z1957⟩,⟨(R u118 Z2779 118),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u75 Z556 75),Z3869,(R (R Z7842 u52 52) u116 116),(R u75 Z556 75)⟩,⟨(R u32 Z1419 32),Z4940,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z5816,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨Z2998,(R Z6984 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z762 75),Z4194,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1561 96),Z5107,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6160,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),Z7150,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3496,Z7544,(R u65 Z227 65)⟩,⟨Z1071,Z4550,Z1071,Z1071⟩,⟨Z1822,Z5396,Z1822,Z1822⟩,⟨(R u112 Z2472 112),Z6710,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3686,(R (R (R Z7691 u52 52) u89 89) u116 116),Z354⟩,⟨(R u96 Z1232 96),Z4791,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,Z5614,Z1990,Z1990⟩,⟨(R u119 Z2833 119),Z6862,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 Z601 75),Z3974,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1457 96),Z4966,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z5867,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3045,Z7015,Z3045,Z3045⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4258,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1602 96),Z5189,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2333 105),Z6338,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u119 Z3252 119),Z7414,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3337,(R (R Z7447 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z941,Z4346,Z941,Z941⟩,⟨(R u96 Z1644 96),Z5287,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6459,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z281,Z3543,Z7588,Z281⟩,⟨Z1127,Z4666,Z1127,Z1127⟩,⟨Z1873,Z5455,Z1873,Z1873⟩,⟨(R u113 Z2512 113),Z6746,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z401,Z3764,Z7738,Z401⟩,⟨Z1309,Z4905,Z1309,Z1309⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R u49 Z2904 49),Z6936,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z654,Z4062,Z654,Z654⟩,⟨Z1508,Z5014,Z1508,Z1508⟩,⟨(R u105 Z2227 105),Z6020,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3109,(R (R Z7089 u52 52) u116 116),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z158,Z3394,Z7491,Z158⟩,⟨Z991,Z4426,Z991,Z991⟩,⟨Z1723,Z5328,Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6538,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z300,Z3620,(R Z7634 u89 89),Z300⟩,⟨Z1162,Z4734,Z1162,Z1162⟩,⟨Z1925,Z5497,Z1925,Z1925⟩,⟨(R u49 Z2698 49),(R (R Z6812 u52 52) u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3847,(R (R Z7785 u52 52) u116 116),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1371,Z4927,Z1371,Z1371⟩,⟨(R u112 Z2070 112),Z5751,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2971 u50 50),Z6962,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u74 Z704 74),Z4134,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z5059,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6098,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R Z7125 u89 89),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z185,Z3458,(R Z7520 u89 89),Z185⟩,⟨(R Z1037 u116 116),Z4502,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5373,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6619,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z336,Z3661,(R (R Z7661 u52 52) u116 116),Z336⟩,⟨Z1201,Z4768,Z1201,Z1201⟩,⟨(R u118 Z1962 118),Z5559,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6839,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3875,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z4945,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z5834,Z2153,Z2153⟩,⟨Z3009,Z6992,Z3009,Z3009⟩⟩,⟨⟨Z766,Z4210,Z766,Z766⟩,⟨(R u32 Z1574 32),Z5140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2303,Z6301,Z2303,Z2303⟩,⟨(R u118 Z3193 118),(R (R Z7162 u52 52) u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3503,(R (R Z7556 u52 52) u116 116),(R u65 Z237 65)⟩,⟨(R Z1090 u117 117),Z4582,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨Z1840,Z5407,Z1840,Z1840⟩,⟨(R u112 Z2476 112),Z6717,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z360,Z3715,(R Z7697 u89 89),Z360⟩,⟨(R u96 Z1241 96),Z4798,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2002 u55 55),Z5620,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6882,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,⟨Z1473,Z4970,Z1473,Z1473⟩,⟨(R u74 Z2180 74),Z5872,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3049,Z7035,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4274,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1606 96),Z5203,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,(R Z6357 u89 89),Z2337,Z2337⟩,⟨Z3264,(R Z7423 u89 89),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u112 (R u96 Z3300 96) 112),Z7431,(R u65 Z20 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4294,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5237,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,Z6367,Z2345,Z2345⟩⟩,⟨⟨Z261,Z3515,Z7569,Z261⟩,⟨Z1096,Z4614,Z1096,Z1096⟩,⟨Z1851,Z5421,Z1851,Z1851⟩,⟨(R u112 Z2481 112),(R (R Z6725 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z378,Z3733,(R Z7709 u89 89),Z378⟩,⟨Z1250,Z4835,Z1250,Z1250⟩,⟨(R u119 Z2013 119),Z5630,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6889,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u9 Z625 9),Z4010,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1483,Z4982,Z1483,Z1483⟩,⟨(R Z2210 u41 41),Z5955,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3077 u52 52),(R Z7071 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z7460,(R u65 Z115 65)⟩,⟨Z967,Z4378,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6489,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z287,Z3564,Z7604,Z287⟩,⟨(R u118 Z1137 118),Z4686,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5466,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6787 u52 52) u116 116),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z3773,(R (R Z7756 u52 52) u116 116),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨Z1325,Z4912,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z5697,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 (R u105 Z2927 105) 113),Z6945,(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4082,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1516,Z5029,Z1516,Z1516⟩,⟨Z2232,(R Z6057 u89 89),Z2232,Z2232⟩,⟨Z3121,(R Z7107 u89 89),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3410,(R Z7501 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1011 u52 52),Z4454,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1755,Z5334,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z6561,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3639,(R Z7642 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u119 Z1181 119),Z4741,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1948 u54 54),Z5511,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2772 118),Z6821,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3859,(R (R Z7805 u52 52) u116 116),(R u75 Z543 75)⟩,⟨(R u75 Z1403 75),Z4933,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2079,Z5767,Z2079,Z2079⟩,⟨Z2988,Z6974,Z2988,Z2988⟩⟩,⟨⟨Z721,Z4158,Z721,Z721⟩,⟨(R u96 Z1548 96),Z5070,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6114,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R (R Z7131 u52 52) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z190,Z3465,Z7530,Z190⟩,⟨Z1042,Z4522,Z1042,Z1042⟩,⟨(R Z1813 u97 97),Z5382,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2462 48),(R (R Z6665 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z346,Z3672,(R (R Z7676 u52 52) u116 116),Z346⟩,⟨(R u32 Z1212 32),Z4775,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1970 118),Z5597,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2820 119),Z6848,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3880,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1444 96),Z4955,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2164 105),Z5842,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3031,(R (R Z7003 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z777,Z4230,Z777,Z777⟩,⟨(R u32 Z1579 32),Z5156,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2318 u41 41),Z6316,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3211,(R Z7400 u89 89),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,(R Z7435 u89 89),(R u65 Z29 65)⟩,⟨Z927,Z4310,Z927,Z927⟩,⟨(R u32 Z1636 32),Z5263,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6414,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3524,(R Z7578 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1117 u54 54),Z4634,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1865 u116 116),Z5430,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2485 112),Z6736,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z385,Z3756,(R (R (R Z7721 u52 52) u89 89) u116 116),Z385⟩,⟨(R u9 Z1264 9),Z4861,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u119 Z2017 119),Z5640,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R Z6895 u52 52) u116 116),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z634,Z4026,Z634,Z634⟩,⟨Z1489,Z4992,Z1489,Z1489⟩,⟨(R u105 Z2217 105),Z5981,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3099 u116 116),(R (R Z7076 u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3378,(R (R Z7477 u52 52) u116 116),(R u75 (R u65 Z125 65) 75)⟩,⟨Z980,Z4394,Z980,Z980⟩,⟨(R u96 Z1653 96),Z5311,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R Z6502 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z293,Z3613,Z7611,Z293⟩,⟨(R u118 Z1141 118),Z4702,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1906,Z5476,Z1906,Z1906⟩,⟨(R u113 Z2558 113),(R Z6795 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3826,Z7767,(R u74 Z499 74)⟩,⟨(R u74 Z1350 74),Z4917,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2048 48),Z5707,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4106,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5041,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨Z3130,(R (R Z7112 u52 52) u116 116),Z3130,Z3130⟩⟩⟩,⟨⟨⟨Z173,Z3436,(R (R Z7506 u52 52) u116 116),Z173⟩,⟨Z1017,Z4474,Z1017,Z1017⟩,⟨(R Z1762 u97 97),Z5344,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2431 112),(R (R Z6578 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z329,Z3645,Z7649,Z329⟩,⟨Z1188,Z4745,Z1188,Z1188⟩,⟨Z1954,Z5520,Z1954,Z1954⟩,⟨(R u118 Z2776 118),Z6828,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 Z547 75),Z3863,Z7816,(R u75 Z547 75)⟩,⟨Z1413,Z4937,Z1413,Z1413⟩,⟨(R u105 Z2121 105),Z5787,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z2995,Z6981,Z2995,Z2995⟩⟩,⟨⟨Z748,Z4178,Z748,Z748⟩,⟨(R u96 Z1558 96),Z5080,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6138,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3179 u54 54),(R (R Z7139 u52 52) u116 116),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3491,Z7538,(R u65 Z221 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4538,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z6704,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z351,Z3680,Z7687,Z351⟩,⟨(R u32 Z1219 32),Z4782,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1981,Z5608,Z1981,Z1981⟩,⟨(R u119 Z2830 119),(R (R Z6857 u52 52) u116 116),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3884,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1451 96),Z4959,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2168 105),Z5861,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3041,(R (R Z7010 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4246,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1599 96),Z5184,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2328 105),(R (R Z6326 u52 52) u116 116),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R Z3236 u55 55),Z7411,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3331,(R Z7442 u89 89),(R u65 Z64 65)⟩,⟨Z933,Z4330,Z933,Z933⟩,⟨(R u32 Z1640 32),Z5272,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),(R Z6449 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z275,Z3533,(R Z7585 u89 89),Z275⟩,⟨Z1124,Z4650,Z1124,Z1124⟩,⟨(R Z1869 u116 116),Z5436,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2506 113),Z6740,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z392,Z3761,(R Z7732 u89 89),Z392⟩,⟨(R u9 Z1273 9),Z4902,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u119 Z2022 119),Z5652,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u49 Z2895 49),Z6933,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,⟨Z1502,Z5001,Z1502,Z1502⟩,⟨(R u75 Z2224 75),(R (R Z6005 u52 52) u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3104 u116 116),(R Z7084 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3388,Z7488,(R u75 (R u65 Z129 65) 75)⟩,⟨Z988,Z4410,Z988,Z988⟩,⟨(R u96 Z1657 96),Z5319,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R Z6532 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z297,Z3617,Z7631,Z297⟩,⟨Z1154,Z4726,Z1154,Z1154⟩,⟨(R (R Z1922 u97 97) u117 117),Z5487,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u113 Z2615 113),Z6806,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3831,Z7774,(R u74 Z503 74)⟩,⟨Z1360,Z4923,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5745,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z6959,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z4122,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z5055,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R (R Z6080 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3137,(R Z7119 u89 89),Z3137,Z3137⟩⟩⟩,⟨⟨⟨Z179,Z3452,(R Z7514 u89 89),Z179⟩,⟨Z1027,Z4490,Z1027,Z1027⟩,⟨(R (R Z1787 u3 3) u33 33),Z5356,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),(R (R Z6607 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z333,Z3656,(R (R Z7654 u52 52) u116 116),Z333⟩,⟨(R u119 Z1193 119),Z4754,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u118 Z1958 118),Z5544,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2780 118),(R Z6836 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3870,Z7852,(R u75 Z557 75)⟩,⟨(R u32 Z1420 32),Z4942,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z5820,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨Z2999,(R (R (R Z6986 u52 52) u89 89) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z763 75),Z4198,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1570,Z5108,Z1570,Z1570⟩,⟨(R u112 Z2287 112),Z6168,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),Z7151,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3498,Z7545,(R u65 Z231 65)⟩,⟨Z1076,Z4566,Z1076,Z1076⟩,⟨Z1827,Z5397,Z1827,Z1827⟩,⟨(R u112 Z2473 112),Z6712,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3688,(R Z7694 u89 89),Z356⟩,⟨(R u96 Z1235 96),Z4794,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,Z5616,Z1992,Z1992⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z6871 u52 52) u116 116),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z3978,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z4967,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z5868,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3046,(R (R Z7024 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z5191,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2334 105),Z6342,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u119 Z3254 119),(R (R Z7417 u52 52) u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3339,Z7450,(R u65 Z68 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4354,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1645 96),Z5292,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R Z6469 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z282,Z3555,(R (R Z7591 u52 52) u116 116),Z282⟩,⟨(R u118 Z1128 118),Z4670,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1874,Z5456,Z1874,Z1874⟩,⟨(R u113 Z2514 113),Z6747,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z403,Z3765,Z7739,Z403⟩,⟨Z1312,Z4906,Z1312,Z1312⟩,⟨(R u48 Z2032 48),Z5678,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2908 49),Z6937,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z658,Z4066,Z658,Z658⟩,⟨Z1512,Z5020,Z1512,Z1512⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6024,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3112,Z7095,Z3112,Z3112⟩⟩⟩,⟨⟨⟨Z159,Z3395,Z7492,Z159⟩,⟨Z992,Z4430,Z992,Z992⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5330,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6545 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z308,Z3632,(R Z7635 u89 89),Z308⟩,⟨(R Z1173 u55 55),Z4736,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1929,Z5498,Z1929,Z1929⟩,⟨(R u49 Z2699 49),Z6817,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3848,(R (R Z7786 u52 52) u116 116),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1373,Z4928,Z1373,Z1373⟩,⟨(R u112 Z2071 112),Z5752,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2973,(R (R Z6965 u52 52) u116 116),Z2973,Z2973⟩⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,⟨(R u32 Z1534 32),Z5060,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6110,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),(R Z7126 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z186,Z3460,(R Z7521 u89 89),Z186⟩,⟨(R Z1038 u116 116),Z4506,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1796,Z5374,Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z6620,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z340,Z3663,Z7664,Z340⟩,⟨(R u32 Z1203 32),Z4769,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1966 118),Z5567,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6840,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3876,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z4946,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5835,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3018,Z6993,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z767 75),Z4214,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1575 32),Z5143,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2304,(R Z6305 u89 89),Z2304,Z2304⟩,⟨(R u118 Z3201 118),Z7170,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3505,Z7565,(R u65 Z238 65)⟩,⟨(R Z1091 u117 117),Z4586,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R Z1843 u52 52),Z5414,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2477 112),Z6718,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z372,Z3716,(R (R (R Z7699 u52 52) u89 89) u116 116),Z372⟩,⟨(R u96 Z1242 96),Z4803,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z5624,Z2004,Z2004⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6883,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u9 Z619 9),Z3994,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1475,Z4971,Z1475,Z1475⟩,⟨(R u74 Z2181 74),Z5879,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3050,Z7036,Z3050,Z3050⟩⟩,⟨⟨Z883,Z4278,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2338 105),Z6361,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7424,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u112 (R u96 Z3306 96) 112),Z7432,(R u65 Z22 65)⟩,⟨Z920,Z4298,Z920,Z920⟩,⟨(R u32 Z1630 32),Z5242,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2348,(R (R Z6377 u52 52) u116 116),Z2348,Z2348⟩⟩,⟨⟨Z262,Z3517,Z7570,Z262⟩,⟨Z1100,Z4618,Z1100,Z1100⟩,⟨Z1853,Z5422,Z1853,Z1853⟩,⟨(R u112 Z2482 112),Z6728,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z379,Z3735,(R Z7710 u89 89),Z379⟩,⟨Z1255,Z4848,Z1255,Z1255⟩,⟨Z2014,Z5631,Z2014,Z2014⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6890 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z628,Z4014,Z628,Z628⟩,⟨Z1484,Z4983,Z1484,Z1484⟩,⟨(R (R Z2211 u11 11) u41 41),Z5956,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R Z3078 u52 52),Z7072,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3359,(R (R Z7462 u52 52) u116 116),(R u75 (R u65 Z116 65) 75)⟩,⟨Z968,Z4382,Z968,Z968⟩,⟨(R u96 Z1650 96),Z5305,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z6497 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z288,Z3566,(R (R Z7606 u52 52) u116 116),Z288⟩,⟨Z1138,Z4690,Z1138,Z1138⟩,⟨(R (R Z1897 u5 5) u33 33),Z5472,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6792,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3774,(R (R Z7757 u52 52) u116 116),(R u74 Z496 74)⟩,⟨(R Z1330 u10 10),Z4913,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2044 48),Z5700,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z6946,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4094,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1517 u89 89),Z5030,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u75 Z2233 75),(R Z6059 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3124,Z7108,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3432,Z7502,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1014 u52 52),Z4458,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1759 u97 97),Z5339,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2428 112),Z6562,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3641,Z7643,(R (R Z323 u3 3) u5 5)⟩,⟨(R u119 Z1184 119),Z4742,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1950 u54 54),Z5512,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2773 118),(R (R Z6823 u52 52) u116 116),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3860,(R (R Z7806 u52 52) u116 116),(R u75 Z544 75)⟩,⟨(R u75 Z1405 75),Z4934,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 Z2110 105),Z5773,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2991,(R (R Z6976 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,⟨(R u96 Z1549 96),Z5071,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R Z6126 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7134,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z191,Z3467,Z7531,Z191⟩,⟨Z1044,Z4526,Z1044,Z1044⟩,⟨(R Z1814 u97 97),Z5383,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2464 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z347,Z3674,(R (R Z7677 u52 52) u116 116),Z347⟩,⟨(R u32 Z1215 32),Z4776,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨(R u119 Z2821 119),(R (R Z6850 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z590 u11 11),Z3881,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1445 96),Z4956,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2165 105),Z5849,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3032,Z7006,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4234,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1580 32),Z5160,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2319,Z6317,Z2319,Z2319⟩,⟨(R Z3233 u55 55),Z7401,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z3322,(R Z7436 u89 89),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨Z930,Z4314,Z930,Z930⟩,⟨(R u32 Z1637 32),Z5267,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2352 48),Z6418,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3525,(R Z7579 u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1119 u54 54),Z4638,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1866,Z5433,Z1866,Z1866⟩,⟨(R u112 Z2487 112),(R Z6737 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z386,Z3758,(R (R (R Z7722 u52 52) u89 89) u116 116),Z386⟩,⟨(R u9 Z1266 9),Z4867,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2018,Z5642,Z2018,Z2018⟩,⟨(R u119 Z2876 119),Z6898,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u9 Z637 9),Z4030,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1490,Z4993,Z1490,Z1490⟩,⟨(R u105 Z2218 105),(R Z5985 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3100 u116 116),Z7080,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,(R (R Z7478 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z984,Z4398,Z984,Z984⟩,⟨(R u96 Z1654 96),Z5312,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z294,Z3614,(R (R Z7620 u52 52) u116 116),Z294⟩,⟨Z1142,Z4706,Z1142,Z1142⟩,⟨(R (R Z1918 u97 97) u117 117),Z5480,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6797,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u74 Z500 74),Z3828,Z7768,(R u74 Z500 74)⟩,⟨(R u74 Z1352 74),Z4919,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2050 48),Z5720,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z6951,Z2958,Z2958⟩⟩,⟨⟨(R Z692 u10 10),Z4110,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1521 32),Z5045,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6070,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3131,Z7115,Z3131,Z3131⟩⟩⟩,⟨⟨⟨Z174,Z3437,Z7511,Z174⟩,⟨Z1018,Z4478,Z1018,Z1018⟩,⟨(R Z1763 u97 97),Z5345,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2432 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z330,Z3647,Z7650,Z330⟩,⟨(R u119 Z1189 119),Z4746,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1955,Z5535,Z1955,Z1955⟩,⟨(R u118 Z2777 118),(R Z6829 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3866,Z7817,(R u75 Z548 75)⟩,⟨(R u32 Z1414 32),Z4938,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5788,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z2996,(R Z6982 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R Z749 u11 11),Z4186,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1559 96),Z5083,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R (R Z6146 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3493,(R (R Z7540 u52 52) u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4542,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1819,Z5391,Z1819,Z1819⟩,⟨(R u48 Z2469 48),Z6706,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z352,Z3682,(R Z7688 u89 89),Z352⟩,⟨(R u32 Z1221 32),Z4789,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1984,Z5609,Z1984,Z1984⟩,⟨(R u119 Z2831 119),Z6860,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3885,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1452 96),Z4960,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z5862,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z3042,Z7013,Z3042,Z3042⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4250,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1600 96),Z5185,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,(R (R Z6327 u52 52) u116 116),Z2330,Z2330⟩,⟨(R u119 Z3248 119),(R Z7412 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3333,(R Z7443 u89 89),(R u65 Z65 65)⟩,⟨Z934,Z4334,Z934,Z934⟩,⟨(R u32 Z1642 32),Z5276,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6451 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z276,Z3534,(R Z7586 u89 89),Z276⟩,⟨(R u118 Z1125 118),Z4658,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1870 u116 116),Z5442,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2508 113),(R (R Z6742 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z398,Z3762,Z7733,Z398⟩,⟨(R Z1276 u17 17),Z4903,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u119 Z2023 119),Z5658,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u49 Z2898 49),Z6934,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z652,Z4054,Z652,Z652⟩,⟨Z1506,Z5012,Z1506,Z1506⟩,⟨(R u75 Z2225 75),(R (R Z6006 u52 52) u116 116),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3105,Z7085,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,Z7489,(R u65 Z130 65)⟩,⟨Z989,Z4418,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5320,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6533,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z298,Z3618,Z7632,Z298⟩,⟨Z1159,Z4730,Z1159,Z1159⟩,⟨(R (R Z1923 u97 97) u117 117),Z5489,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u113 Z2616 113),(R Z6807 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3832,Z7775,(R u74 Z504 74)⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z5746,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2968 u50 50),(R Z6960 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z702 74),Z4126,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1531 32),Z5056,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3138,(R Z7120 u89 89),Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z180,Z3455,(R (R (R Z7516 u52 52) u89 89) u116 116),Z180⟩,⟨Z1029,Z4494,Z1029,Z1029⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5362,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z334,Z3658,Z7658,Z334⟩,⟨(R u119 Z1194 119),Z4758,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1959,Z5550,Z1959,Z1959⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6837 u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3873,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1424 32),Z4943,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨Z3005,(R Z6989 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z764,Z4202,Z764,Z764⟩,⟨Z1572,Z5117,Z1572,Z1572⟩,⟨Z2292,Z6293,Z2292,Z2292⟩,⟨Z3191,(R (R Z7160 u52 52) u116 116),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3500,(R (R Z7554 u52 52) u116 116),(R u65 Z232 65)⟩,⟨Z1082,Z4570,Z1082,Z1082⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨(R u112 Z2474 112),Z6713,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z357,Z3708,(R Z7695 u89 89),Z357⟩,⟨(R u96 Z1236 96),Z4795,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1995,Z5617,Z1995,Z1995⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z6872 u52 52) u116 116),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z606 74),Z3982,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1463,Z4968,Z1463,Z1463⟩,⟨(R u74 Z2177 74),Z5870,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3047,(R (R Z7025 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1604 96),Z5192,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,Z6349,Z2335,Z2335⟩,⟨(R u119 Z3255 119),Z7421,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3341,Z7452,(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4358,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5293,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R (R Z6470 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z283,Z3559,Z7596,Z283⟩,⟨(R u118 Z1130 118),Z4674,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1885,Z5457,Z1885,Z1885⟩,⟨(R u113 Z2519 113),Z6780,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z404,Z3767,Z7740,Z404⟩,⟨Z1314,Z4907,Z1314,Z1314⟩,⟨(R u48 Z2035 48),Z5679,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2911 49),(R (R Z6940 u52 52) u116 116),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z659,Z4070,Z659,Z659⟩,⟨(R Z1513 u89 89),Z5021,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u105 Z2229 105),Z6030,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3114,(R Z7096 u89 89),Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z160,Z3397,Z7493,Z160⟩,⟨Z995,Z4434,Z995,Z995⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5331,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6546 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z309,Z3633,(R (R (R Z7637 u52 52) u89 89) u116 116),Z309⟩,⟨Z1175,Z4737,Z1175,Z1175⟩,⟨Z1931,Z5505,Z1931,Z1931⟩,⟨(R u49 Z2700 49),(R Z6818 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3854,Z7794,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1375,Z4929,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z5753,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z6971 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z706,Z4146,Z706,Z706⟩,⟨(R u32 Z1535 32),Z5062,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6111,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),(R Z7127 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z187,Z3462,Z7522,Z187⟩,⟨(R Z1039 u116 116),Z4510,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1797,Z5375,Z1797,Z1797⟩,⟨(R u48 Z2458 48),Z6625,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z341,Z3665,Z7665,Z341⟩,⟨(R u32 Z1206 32),Z4771,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1967 118),Z5571,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6842 u52 52) u116 116),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3877,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z4951,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5836,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z3025 u51 51),Z6998,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 Z768 75),Z4218,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1576 32),Z5147,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2309,(R Z6307 u89 89),Z2309,Z2309⟩,⟨(R u118 Z3202 118),Z7171,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3506,Z7566,(R u65 Z239 65)⟩,⟨(R Z1093 u117 117),Z4594,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1845,Z5416,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z6719,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z374,Z3718,(R Z7702 u89 89),Z374⟩,⟨(R u96 Z1244 96),Z4816,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2006 119),Z5625,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,Z6886,Z2840,Z2840⟩⟩,⟨⟨Z621,Z3998,Z621,Z621⟩,⟨Z1477,Z4972,Z1477,Z1477⟩,⟨(R u74 Z2182 74),(R (R Z5930 u52 52) u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3051,Z7068,Z3051,Z3051⟩⟩,⟨⟨Z894,Z4282,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5217,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2339 105),Z6362,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7425,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R u112 (R u96 Z3309 96) 112),Z7433,(R u65 Z24 65)⟩,⟨Z921,Z4302,Z921,Z921⟩,⟨(R u32 Z1631 32),Z5253,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),(R (R Z6380 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z263,Z3519,(R (R Z7572 u52 52) u116 116),Z263⟩,⟨Z1101,Z4626,Z1101,Z1101⟩,⟨Z1857,Z5423,Z1857,Z1857⟩,⟨(R u112 Z2483 112),Z6733,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z380,Z3737,(R Z7711 u89 89),Z380⟩,⟨(R u9 Z1257 9),Z4859,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u119 Z2015 119),Z5633,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6892,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u9 Z630 9),Z4018,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1485,Z4984,Z1485,Z1485⟩,⟨(R (R Z2212 u11 11) u41 41),Z5958,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3081,Z7073,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,Z7467,(R u65 Z117 65)⟩,⟨Z972,Z4386,Z972,Z972⟩,⟨(R u96 Z1651 96),Z5306,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z6499 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z289,Z3589,Z7609,Z289⟩,⟨(R u118 Z1139 118),Z4694,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1899,Z5473,Z1899,Z1899⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3801,(R (R Z7758 u52 52) u116 116),(R u74 Z497 74)⟩,⟨(R Z1333 u10 10),Z4915,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),Z5704,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u105 Z2933 105) 113),Z6947,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4098,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1518 u89 89),Z5035,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u75 Z2234 75),Z6062,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3125,Z7109,Z3125,Z3125⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3433,Z7503,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1015 u52 52),Z4466,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1760 u97 97),Z5342,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2429 112),Z6569,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3642,Z7644,(R (R Z326 u3 3) u5 5)⟩,⟨Z1186,Z4743,Z1186,Z1186⟩,⟨Z1951,Z5513,Z1951,Z1951⟩,⟨(R u118 Z2774 118),Z6826,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3861,(R (R Z7807 u52 52) u116 116),(R u75 Z545 75)⟩,⟨(R u75 Z1406 75),Z4935,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2112 105),Z5777,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z2993,Z6979,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u11 11),Z4166,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1556 96),Z5072,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6130,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,Z7135,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z192,Z3488,(R (R Z7533 u52 52) u116 116),Z192⟩,⟨(R (R Z1063 u5 5) u17 17),Z4530,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1815 u97 97),Z5384,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2465 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z348,Z3675,Z7685,Z348⟩,⟨(R u32 Z1216 32),Z4777,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5600,Z1977,Z1977⟩,⟨(R u119 Z2822 119),Z6853,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3882,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1446 96),Z4957,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z5852,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z3035,Z7007,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4238,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1581 32),Z5181,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2326 105),Z6318,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3234,(R (R Z7405 u52 52) u116 116),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3326,(R (R (R Z7438 u52 52) u89 89) u116 116),(R u65 Z62 65)⟩,⟨Z931,Z4322,Z931,Z931⟩,⟨(R u32 Z1638 32),Z5268,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),(R (R Z6425 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3528,(R Z7580 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1121 u54 54),Z4642,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1867 u116 116),Z5434,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2499 49),Z6738,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z389,Z3759,(R Z7730 u89 89),Z389⟩,⟨Z1267,Z4892,Z1267,Z1267⟩,⟨(R u119 Z2019 119),Z5649,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 Z2882 118),Z6899,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z646,Z4034,Z646,Z646⟩,⟨Z1500,Z4994,Z1500,Z1500⟩,⟨(R u105 (R u75 Z2219 75) 105),(R Z5987 u89 89),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3101,Z7081,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,Z7486,(R u65 Z127 65)⟩,⟨Z985,Z4402,Z985,Z985⟩,⟨(R u96 Z1655 96),Z5317,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z295,Z3615,(R (R Z7621 u52 52) u116 116),Z295⟩,⟨Z1148,Z4710,Z1148,Z1148⟩,⟨(R Z1919 u97 97),Z5481,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6798,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u74 Z501 74),Z3829,(R (R Z7770 u52 52) u116 116),(R u74 Z501 74)⟩,⟨(R u74 Z1353 74),Z4921,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2058 112),Z5737,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R (R Z6953 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z4114,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1522 32),Z5046,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),(R (R Z6077 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,Z7117,Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z176,Z3439,(R Z7512 u89 89),Z176⟩,⟨Z1021,Z4482,Z1021,Z1021⟩,⟨Z1765,Z5346,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6592,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z331,Z3649,Z7651,Z331⟩,⟨(R u119 Z1190 119),Z4749,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u118 Z1956 118),Z5542,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2778 118),(R Z6831 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u75 Z555 75),Z3868,(R (R Z7841 u52 52) u116 116),(R u75 Z555 75)⟩,⟨(R u32 Z1418 32),Z4939,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z5815,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨Z2997,(R Z6983 u89 89),Z2997,Z2997⟩⟩,⟨⟨(R u75 Z761 75),Z4190,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1560 96),Z5092,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R (R Z6148 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u54 54),(R (R Z7146 u52 52) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3495,Z7543,(R u65 Z226 65)⟩,⟨Z1070,Z4546,Z1070,Z1070⟩,⟨Z1820,Z5394,Z1820,Z1820⟩,⟨(R u48 Z2471 48),Z6708,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3684,(R Z7689 u89 89),Z353⟩,⟨(R u96 Z1229 96),Z4790,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1988,Z5610,Z1988,Z1988⟩,⟨(R u119 Z2832 119),Z6861,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u75 Z600 75),Z3886,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1456 96),Z4965,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2170 105),Z5865,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3044,Z7014,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4254,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),Z5186,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2332 105),(R (R Z6328 u52 52) u116 116),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u119 Z3251 119),Z7413,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3335,Z7444,(R u74 (R u65 Z66 65) 74)⟩,⟨Z936,Z4338,Z936,Z936⟩,⟨(R u96 Z1643 96),Z5280,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z6454,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z277,Z3540,(R Z7587 u89 89),Z277⟩,⟨Z1126,Z4662,Z1126,Z1126⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u113 Z2510 113),Z6745,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z400,Z3763,(R (R Z7735 u52 52) u116 116),Z400⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨Z2025,Z5661,Z2025,Z2025⟩,⟨(R u49 Z2902 49),(R Z6935 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z653,Z4058,Z653,Z653⟩,⟨Z1507,Z5013,Z1507,Z1507⟩,⟨(R u105 Z2226 105),(R (R Z6008 u52 52) u116 116),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3108,Z7086,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z141,Z3393,(R Z7490 u89 89),Z141⟩,⟨Z990,Z4422,Z990,Z990⟩,⟨Z1712,Z5321,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6534,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z299,Z3619,(R Z7633 u89 89),Z299⟩,⟨Z1160,Z4733,Z1160,Z1160⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3842,(R (R Z7784 u52 52) u116 116),(R u74 Z505 74)⟩,⟨Z1364,Z4926,Z1364,Z1364⟩,⟨(R u112 Z2067 112),Z5749,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2970 u50 50),Z6961,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z703 74),Z4130,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z5058,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6095,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z184,Z3456,(R Z7519 u89 89),Z184⟩,⟨Z1036,Z4498,Z1036,Z1036⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5368,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6617,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z335,Z3660,Z7659,Z335⟩,⟨Z1195,Z4760,Z1195,Z1195⟩,⟨(R u118 Z1960 118),Z5552,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6838 u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3874,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z4944,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,Z5822,Z2150,Z2150⟩,⟨Z3006,(R Z6991 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z765,Z4206,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5124,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u118 Z3192 118),(R (R Z7161 u52 52) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3501,(R (R Z7555 u52 52) u116 116),(R u65 Z233 65)⟩,⟨Z1089,Z4574,Z1089,Z1089⟩,⟨Z1833,Z5402,Z1833,Z1833⟩,⟨(R u112 Z2475 112),Z6716,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z359,Z3710,(R Z7696 u89 89),Z359⟩,⟨(R u96 Z1238 96),Z4797,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2001 u55 55),Z5618,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z6873 u52 52) u116 116),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z607 74),Z3986,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1466,Z4969,Z1466,Z1466⟩,⟨(R u74 Z2178 74),Z5871,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3048,(R (R Z7026 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4270,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1605 96),Z5198,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,Z6353,Z2336,Z2336⟩,⟨Z3260,Z7422,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3351,(R (R Z7455 u52 52) u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4366,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5298,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z285,Z3560,(R (R Z7599 u52 52) u116 116),Z285⟩,⟨(R u118 Z1131 118),Z4678,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5464,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),Z6781,(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩⟩,⟨⟨Z405,Z3769,(R (R Z7742 u52 52) u116 116),Z405⟩,⟨Z1316,Z4910,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z5684,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z6943,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z660,Z4074,Z660,Z660⟩,⟨(R Z1514 u89 89),Z5023,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6041,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3115,(R (R Z7101 u52 52) u116 116),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z161,Z3399,(R (R Z7495 u52 52) u116 116),Z161⟩,⟨Z997,Z4438,Z997,Z997⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5332,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6547 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z310,Z3635,(R Z7640 u89 89),Z310⟩,⟨Z1177,Z4738,Z1177,Z1177⟩,⟨Z1937,Z5507,Z1937,Z1937⟩,⟨(R (R Z2705 u54 54) u55 55),Z6819,(R (R Z2705 u54 54) u55 55),(R (R Z2705 u54 54) u55 55)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3855,Z7795,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1394 75),Z4931,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2074 112),Z5754,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z6972,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z714 74),Z4150,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1546 96),Z5065,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6112,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7128,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z188,Z3463,Z7523,Z188⟩,⟨(R Z1040 u116 116),Z4514,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1798,Z5378,Z1798,Z1798⟩,⟨(R u48 Z2460 48),(R (R Z6662 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z344,Z3668,Z7666,Z344⟩,⟨(R u32 Z1209 32),Z4773,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1968,Z5583,Z1968,Z1968⟩,⟨(R u119 Z2818 119),Z6846,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,⟨(R u32 Z1432 32),Z4952,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2161 u10 10) u41 41),Z5837,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨Z3029,Z7000,Z3029,Z3029⟩⟩,⟨⟨(R u75 Z769 75),Z4222,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1577 32),Z5148,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2315,Z6312,Z2315,Z2315⟩,⟨(R u118 Z3204 118),Z7172,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨Z244,Z3510,(R Z7567 u89 89),Z244⟩,⟨(R Z1094 u117 117),Z4602,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1846,Z5417,Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R Z6720 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z375,Z3719,(R Z7704 u89 89),Z375⟩,⟨(R u96 Z1245 96),Z4818,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z5627,Z2007,Z2007⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),Z6887,(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,⟨Z1480,Z4978,Z1480,Z1480⟩,⟨Z2189,Z5942,Z2189,Z2189⟩,⟨Z3052,Z7069,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4286,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5225,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2340 105),Z6363,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7426,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36306 ok36306)
