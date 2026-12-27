import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38756 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3457353) (lf 1044917583901540366) (lf 106505)) (node (lf 133053122248883) (lf 8043744272225569259548) (lf 115456103563290) (lf 133053122248883)) (node (lf 14027448521) (lf 9150548944137946316878) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 134151224066122) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704458261) (lf 3539321) (lf 135247849668622) (lf 5704458261)) (node (lf 8120639513) (lf 9298140884738121613342) (lf 9224254833649393369126) (lf 8120639513)) (node (lf 135804116164807) (lf 1125988426656464904) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 801715503818244104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664234464075638292494) (lf 7600959357463881646096) (lf 891820483057057812) (lf 86441664234464075638292494)) (node (lf 17114325151) (lf 9297969756748374245422) (lf 1062958370958950470) (lf 17114325151)) (node (lf 16980353237) (lf 115459526115348) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 108856348885004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034123428) (lf 6420178592157042720796) (lf 9224263832052555104278) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 9150512902146787754038) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 1125990077601628196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326231) (lf 945853783786012684) (lf 3326231) (lf 3326231)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 134148203429902) (lf 22541666230281)) (node (lf 134702859460787) (lf 7822176178857304195102) (lf 1126035154961088538) (lf 134702859460787)) (node (lf 120410953392339) (lf 9298140915524447191126) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 1157562558757945448) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 3383707) (lf 738672804676943892) (lf 118209782161559)) (node (lf 11585104751533025091634) (lf 8043618178033072422952) (lf 1044926380397887526) (lf 11585104751533025091634)) (node (lf 5973385241) (lf 141299189956620) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943288) (lf 882780298318921736) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 9372026932528314974224) (lf 1126008766681628692) (lf 1319057)) (node (lf 2105535) (lf 7600977388355065577518) (lf 1126015363751493706) (lf 2105535)) (node (lf 14967070927) (lf 1157540563022135318) (lf 14967070927) (lf 14967070927)) (node (lf 69826975227999) (lf 127550328307724) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11068532865974057410572) (lf 6862945485923151052828) (lf 882795691481792538) (lf 11068532865974057410572)) (node (lf 8560262142083443769480) (lf 9372080996614564446262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 1157532868319674418) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408159) (lf 108859033698316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 24740957921293) (lf 3260771) (lf 945847186716147726) (lf 24740957921293)) (node (lf 65424633258007) (lf 8043591150937750011934) (lf 882795691884707876) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 10805583884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407239156768852) (lf 675614712372756488) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 828750302635278472) (lf 7600761199080276983824) (lf 127550328356884) (lf 828750302635278472)) (node (lf 8389107765) (lf 8855392010868080934952) (lf 1125997771565383730) (lf 8389107765)) (node (lf 67626206978075) (lf 137449758998540) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979483) (lf 747672312316477448) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100617059377319) (lf 6862900447727854010392) (lf 1099008059235991572) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 8855419035764380090414) (lf 1126015363751723090) (lf 1459212463857270853)) (node (lf 1056857) (lf 97867339808794) (lf 1056857) (lf 1056857)) (node (lf 1056889) (lf 108856348983308) (lf 1056889) (lf 1056889))) (node (node (lf 104465417232550) (lf 9371729701549977747484) (lf 91266847391770) (lf 104465417232550)) (node (lf 130306155323589) (lf 9150566947541339553850) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056427) (lf 945863684692525124) (lf 2056427) (lf 2056427)) (node (lf 3440941) (lf 1099005860212703244) (lf 3440941) (lf 3440941)))) (node (node (node (lf 44531361898509) (lf 3506545) (lf 107759522054158) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 8043681222930297585694) (lf 8707809048879858073636) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 882794046778015752) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 675614712372772872) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 9371702673355143708688) (lf 882796790993436692) (lf 51129237069837)) (node (lf 8523341883) (lf 9371765739143089799212) (lf 1126007667170033732) (lf 8523341883)) (node (lf 1810525) (lf 141303753916430) (lf 1810525) (lf 1810525)) (node (lf 139105067229371) (lf 1125974681821200392) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 89464347826477860678565896) (lf 9297942723055982067736) (lf 6567779563046216957974) (lf 89464347826477860678565896)) (node (lf 1035945575865450695) (lf 9371873829932193398836) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1777825) (lf 141303619682330) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 1107975676205760524) (lf 3547567) (lf 3547567))) (node (node (lf 16174686381) (lf 7896044218846057807900) (lf 1044942872669356058) (lf 16174686381)) (node (lf 122059751022790) (lf 9372081006510169096264) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104396091597) (lf 1062958374515998790) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408193) (lf 4966219790) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 172045) (lf 3244363) (lf 1107967979624251406) (lf 172045)) (node (lf 64325255864371) (lf 9371927859933582409756) (lf 1062977062656868378) (lf 64325255864371)) (node (lf 16174948557) (lf 9150566958536455831630) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538449985582) (lf 141304022384714) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10182981059645553180693) (lf 3244411) (lf 115456103563278) (lf 10182981059645553180693)) (node (lf 16711622839) (lf 9372080983420424912926) (lf 9002902911963730853926) (lf 16711622839)) (node (lf 122609976533143) (lf 10804690956) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 945830694041583624) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122056529404054) (lf 9298059812248247402512) (lf 1062957271447273492) (lf 122056529404054)) (node (lf 499769) (lf 7822239238048180518958) (lf 8707809067571555745862) (lf 499769)) (node (lf 16980353181) (lf 10805428244) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 7382089740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8560118009301034107016) (lf 7379409283991684235292) (lf 1098960780235718678) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 9150539923744552026166) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 882796797234806822) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473689) (lf 891820483057057804) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3473749) (lf 801730896981164046) (lf 92919001391241)) (node (lf 846777897163571364) (lf 9297915704756752678942) (lf 7748380198661611896868) (lf 846777897163571364)) (node (lf 119861130461395) (lf 9298276023513268551766) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 1126029660020228204) (lf 16846348531) (lf 16846348531))) (node (node (lf 963870386419859607) (lf 3539327) (lf 82468338319380) (lf 963870386419859607)) (node (lf 16845873339) (lf 7600959370658021179432) (lf 1125991174495911974) (lf 16845873339)) (node (lf 14564384981) (lf 141300532297740) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554793) (lf 1062924286098096136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 6420169582758764707864) (lf 7382581268) (lf 1315079681447624741)) (node (lf 2105533) (lf 9371864819434403758126) (lf 1108015258624950346) (lf 2105533)) (node (lf 17114587351) (lf 88520753266710) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711701987074490430) (lf 135247849226252) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12684992677) (lf 9297915703657241051164) (lf 1044925280483049498) (lf 12684992677)) (node (lf 1486246156383649867) (lf 9298077849736501100602) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1080992019110232232) (lf 1044932980890206258) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162407) (lf 115454224449548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217805837) (lf 3211625) (lf 1125991174495322126) (lf 42334217805837)) (node (lf 101717107957911) (lf 9150404802561591132190) (lf 9224254832549881741348) (lf 101717107957911)) (node (lf 134704738771155) (lf 137449759055994) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641320629) (lf 801715503818178568) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972878685320454280) (lf 9371648630159615164432) (lf 135247849275412) (lf 972878685320454280)) (node (lf 12685107381) (lf 9298122875837170237480) (lf 9224416969833048768562) (lf 12685107381)) (node (lf 67626072694859) (lf 10804740110) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 801715505429102600) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100067236446375) (lf 7822131139562495524888) (lf 1126034055449444372) (lf 100067236446375)) (node (lf 14228717765) (lf 9150666020136072118318) (lf 1126035154961088622) (lf 14228717765)) (node (lf 106390194915959185433296928) (lf 108862456250394) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105593) (lf 129749620047884) (lf 2105593) (lf 2105593))) (node (node (lf 7583703087) (lf 8855247889082935050268) (lf 882803388063301658) (lf 7583703087)) (node (lf 129756332400836) (lf 9372026955618059157562) (lf 129756332400836) (lf 129756332400836)) (node (lf 68727060930605) (lf 1157554859760517188) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 134148204118028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 945864778902454286) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 8043699237328807100446) (lf 1062939679395774500) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 88519813447688) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 891787497707782152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120958896832669) (lf 8043564121643404345360) (lf 91266847391764) (lf 120958896832669)) (node (lf 4228243487) (lf 9371864818334892130348) (lf 9002956971651933814852) (lf 4228243487)) (node (lf 6241869853) (lf 10804740116) (lf 6241869853) (lf 6241869853)) (node (lf 140204578791611) (lf 9224416946743304585224) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 128104447402149) (lf 7600896311467144855576) (lf 738672809643114518) (lf 128104447402149)) (node (lf 126458200178887) (lf 9298140896832749518900) (lf 126458200178887) (lf 126458200178887)) (node (lf 2900074) (lf 141304022384666) (lf 2900074) (lf 2900074)) (node (lf 3293455) (lf 891803990382395404) (lf 3293455) (lf 3293455))) (node (node (lf 1466419) (lf 9297996768450533867548) (lf 1107993268392067098) (lf 1466419)) (node (lf 14899863750) (lf 9371900864724097204300) (lf 14899863750) (lf 14899863750)) (node (lf 1135039063399416012) (lf 1098987171535028294) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522881) (lf 7382138894) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 565269) (lf 3391821) (lf 97859890528270) (lf 565269)) (node (lf 33538661720085) (lf 9372080982320913285148) (lf 1126027458379579418) (lf 33538661720085)) (node (lf 16174948497) (lf 9298239990318203011150) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 1157559258746617938) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447000599) (lf 3375485) (lf 127550731649038) (lf 47832447000599)) (node (lf 12416524441) (lf 9297942731852075089960) (lf 1044926379994988582) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 141297310679052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372063017957968363702) (lf 1098953083653881864) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1126007667169984532) (lf 1318945)) (node (lf 1056825) (lf 9297978763947629002798) (lf 1062958371093446726) (lf 1056825)) (node (lf 6376087583) (lf 141303753916436) (lf 6376087583) (lf 6376087583)) (node (lf 139104664527037) (lf 1744994316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15772115117) (lf 7895918118056491204636) (lf 1044917584304865302) (lf 15772115117)) (node (lf 114912455598217) (lf 9371909859828724056118) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 1157540564095877158) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244315) (lf 1062957271447273484) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92369178460297) (lf 3440993) (lf 945846087204503566) (lf 92369178460297)) (node (lf 1098981675319574692) (lf 6862972508620426952734) (lf 801730898591891492) (lf 1098981675319574692)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 137449758998638) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 6715299469142098378768) (lf 1107967979624251412) (lf 1253401)) (node (lf 16845856947) (lf 9371846801737359360040) (lf 8707746006181656166450) (lf 16845856947)) (node (lf 14564368585) (lf 141301337702412) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 1125974681820807176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12080971941) (lf 7822122132363240767512) (lf 1044950569250865172) (lf 12080971941)) (node (lf 1450145) (lf 9298086850338686091310) (lf 137447141654602) (lf 1450145)) (node (lf 17114587295) (lf 1157560354231730198) (lf 17114587295) (lf 17114587295)) (node (lf 1153061709118619870) (lf 882787994900283404) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1062952877965025444) (lf 9297933718055750565916) (lf 1107975676205760538) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 8855364999165921312826) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1157559256599134258) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 134148203823116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 43433863667727) (lf 3244399) (lf 945853783786012686) (lf 43433863667727)) (node (lf 105015642841239) (lf 7822257243650597011486) (lf 9224263839749136498724) (lf 105015642841239)) (node (lf 134704738771141) (lf 88519813005320) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 945830694041518088) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 7379409277394614468624) (lf 882795691481792532) (lf 50031738740763)) (node (lf 12685058205) (lf 9298239969427482083368) (lf 891820485741428804) (lf 12685058205)) (node (lf 138003542139091) (lf 141299189956622) (lf 138003542139091) (lf 138003542139091)) (node (lf 67627146502203) (lf 9076689871766028861448) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 126456052433063) (lf 9150296712871999160344) (lf 891795194289274902) (lf 126456052433063)) (node (lf 1468220762757857351) (lf 9372062977818008420398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 115459526115354) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 747687700647411724) (lf 3252619) (lf 3252619))) (node (node (lf 7583703081) (lf 8043600157037493141532) (lf 1062947375842476058) (lf 7583703081)) (node (lf 1695823) (lf 8855365006862502707272) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 1157560357318737988) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 1126034055449444364) (lf 3326259) (lf 3326259)))) (node (node (node (lf 114359947894920) (lf 3309943) (lf 1098987168514752526) (lf 114359947894920)) (node (lf 3825655849) (lf 9150512888952648220702) (lf 9224480012531250675748) (lf 3825655849)) (node (lf 65426780905495) (lf 1044923633363648520) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537855774774) (lf 1062924286097997832) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 17044242358287) (lf 7600869285471334072336) (lf 891810587452260372) (lf 17044242358287)) (node (lf 12819325103) (lf 9371873825534146887724) (lf 1062957271581818948) (lf 12819325103)) (node (lf 8389369933) (lf 141298384551956) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034555501134010) (lf 9224479997138087886856) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128105521160359) (lf 9371864807339775852568) (lf 747680006481952790) (lf 128105521160359)) (node (lf 40136939708425) (lf 9372080995515052818484) (lf 40136939708425) (lf 40136939708425)) (node (lf 16242262246) (lf 1157533966891794468) (lf 16242262246) (lf 16242262246)) (node (lf 3457297) (lf 1062940778772611084) (lf 3457297) (lf 3457297))) (node (node (lf 168229171789875) (lf 7600977378459460927516) (lf 1044943972181000218) (lf 168229171789875)) (node (lf 7583965263) (lf 9298140910026889052236) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399170220) (lf 1157562556476244038) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211591) (lf 82465117093902) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 2751602697) (lf 3195219) (lf 115454224056334) (lf 2751602697)) (node (lf 93091568025198314593337364) (lf 6715371534432717832222) (lf 134148204118042) (lf 93091568025198314593337364)) (node (lf 1522266157846528083) (lf 9298239993616737894484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153054011597586608) (lf 141302814326888) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1252047979033067543) (lf 3473789) (lf 135247849963534) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 8855256902879259574312) (lf 1107976775717699622) (lf 33539064487963)) (node (lf 8120901719) (lf 141298250317836) (lf 8120901719) (lf 8120901719)) (node (lf 9372058511608756486326) (lf 675614715862499336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 9298113855443775946768) (lf 1062958370958917652) (lf 270353)) (node (lf 1564861) (lf 7600959373956556062766) (lf 1062964968028782666) (lf 1564861)) (node (lf 8523604047) (lf 1157516373765963798) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513899808129212) (lf 107756703088652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1925307) (lf 9297870667660967264284) (lf 1107967979624972310) (lf 1925307)) (node (lf 8560262142083443769540) (lf 9150666024534118629430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 1157559255793827878) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440925) (lf 1126007667169984524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652559497) (lf 3539297) (lf 801731996492808206) (lf 900812294652559497)) (node (lf 34638307680295) (lf 8855220868584682405918) (lf 9002812838871671652388) (lf 34638307680295)) (node (lf 64327672045637) (lf 9372063014101892137072) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1126035157578367094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 7895891089861657165840) (lf 107756703137812) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 8855364989270316662824) (lf 1062947375842672690) (lf 4094124077)) (node (lf 14564270233) (lf 17247879180) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302006923448) (lf 7748371176069194350600) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1324087980348211239) (lf 6346391613663047041048) (lf 1126015363751493652) (lf 1324087980348211239)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1062964968163213394) (lf 1613893)) (node (lf 761945) (lf 90170758299674) (lf 761945) (lf 761945)) (node (lf 1153061708849987774) (lf 90162369609740) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 61027123585039) (lf 7600842270470639566876) (lf 91264431472666) (lf 61027123585039)) (node (lf 100344827939109294114947140) (lf 8043744288718243676218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 1157533969039278148) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 115456103563276) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1216014783430770703) (lf 3408241) (lf 107757106135054) (lf 1216014783430770703)) (node (lf 135801968418967) (lf 9150422816960100646942) (lf 90167336058916) (lf 135801968418967)) (node (lf 1098999269854716114) (lf 141296371187720) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 1098953083653816328) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944730714125) (lf 6641584550441164013584) (lf 90167335747604) (lf 15944730714125)) (node (lf 16980091037) (lf 7600842279266732589100) (lf 1062957271447322692) (lf 16980091037)) (node (lf 1126021967399051474) (lf 17247584270) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 13946297033705294348346) (lf 1062924286098489352) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112241189) (lf 9297915701458217795608) (lf 82470754271254) (lf 57727112241189)) (node (lf 179226167328839) (lf 8043618184630142189620) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 141303082745882) (lf 2105565) (lf 2105565)) (node (lf 3416479) (lf 90164919828492) (lf 3416479) (lf 3416479))) (node (node (lf 11879702673) (lf 7379535384781250838556) (lf 1125997771565187098) (lf 11879702673)) (node (lf 61028197523471) (lf 8855401035659521736776) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 945864784204152902) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 91262015406094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1946361877) (lf 3424633) (lf 127550328750094) (lf 1946361877)) (node (lf 3825639449) (lf 8855392005370522796062) (lf 882796791396335654) (lf 3825639449)) (node (lf 119311441649815) (lf 141296371875848) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672231) (lf 675614712372822024) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915343) (lf 7600896307069098344464) (lf 1062947375842476052) (lf 52228882915343)) (node (lf 12819292319) (lf 9372080991117006307372) (lf 1107993268392411204) (lf 12819292319)) (node (lf 14832853197) (lf 141300398063636) (lf 14832853197) (lf 14832853197)) (node (lf 9372076526007534436538) (lf 90162369511436) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168319113) (lf 9372026936926361485336) (lf 882787997719232534) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 9371864823832450269238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 1157554857613033508) (lf 16577781959) (lf 16577781959)) (node (lf 3211543) (lf 1125991174495322124) (lf 3211543) (lf 3211543))) (node (node (lf 133603213615283) (lf 8043708243428550230044) (lf 1107994367903711258) (lf 133603213615283)) (node (lf 7583965257) (lf 9372081008709192351820) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 141302814277706) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342663) (lf 882787994900283406) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 172041) (lf 3490121) (lf 1062931982679457806) (lf 172041)) (node (lf 133053390684339) (lf 8855419025868775440412) (lf 1098993765584617498) (lf 133053390684339)) (node (lf 16174948559) (lf 9298122896727891165262) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541573198) (lf 141303619682378) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 46732801155093) (lf 3187075) (lf 137447141359630) (lf 46732801155093)) (node (lf 12416639157) (lf 9371927861033094037534) (lf 891803990651093030) (lf 12416639157)) (node (lf 118211661586583) (lf 1157562552315494408) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 882780298318872584) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86441664369572614550798358) (lf 7896107262643771342864) (lf 107757106135060) (lf 86441664369572614550798358)) (node (lf 516153) (lf 9371756733043346669614) (lf 108859033731142) (lf 516153)) (node (lf 14832803997) (lf 141301337702420) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658419804) (lf 4966170636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8560081976655523119240) (lf 6641539521041959993372) (lf 1044917583901966358) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 9298086854736732602422) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1125990075454144548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 1044932977064558604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 135247849275406) (lf 40133852274697)) (node (lf 134702322573477) (lf 7895963155152276619294) (lf 6567788577942053109796) (lf 134702322573477)) (node (lf 133605092925651) (lf 9371927891819419615318) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 141303082762348) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782210711) (lf 3408255) (lf 801723200399654932) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 8855274917277769089064) (lf 1062940778907402278) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 107762944606220) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 891787497707880456) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 9372062961325334003728) (lf 115454224449556) (lf 1351717)) (node (lf 1548473) (lf 8043699246124900122670) (lf 127550731649098) (lf 1548473)) (node (lf 17114587355) (lf 1044923634303172630) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634747966) (lf 129749619998732) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 90673421238059478307602444) (lf 7600815248872875294748) (lf 891802890870751258) (lf 90673421238059478307602444)) (node (lf 8560262142083443753096) (lf 8043681238323460374586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 1157533967831318578) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 1098987168514752524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143965709) (lf 3309923) (lf 91266847391758) (lf 42333143965709)) (node (lf 34638307581975) (lf 6863008537417445982238) (lf 7748515306650433257508) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 10805583892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1675407239156768820) (lf 74768535617544) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 972865490711134344) (lf 8043483056850111528976) (lf 129749620047892) (lf 972865490711134344)) (node (lf 4094009373) (lf 9298113868637915480104) (lf 945853785665323058) (lf 4094009373)) (node (lf 52232909905947) (lf 141304022384652) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979451) (lf 9076545756577952743432) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127005338443943) (lf 7379409281792660979736) (lf 1126029657402867732) (lf 127005338443943)) (node (lf 117111747322053) (lf 9150566940944269787182) (lf 1108015258624966764) (lf 117111747322053)) (node (lf 729121) (lf 141299189956634) (lf 729121) (lf 729121)) (node (lf 1056881) (lf 4966268940) (lf 1056881) (lf 1056881))) (node (node (lf 1450033) (lf 6862999529118679597084) (lf 1098969576328445978) (lf 1450033)) (node (lf 130306960629957) (lf 9298140900131284402234) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1157540566109143108) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 129749754937356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 26939175854089) (lf 3539313) (lf 1107993268392067086) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 8855337962174994251806) (lf 945846089083928612) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 1157532865501102088) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 74768535633928) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280084) (lf 7379481334988652527632) (lf 891803990382395412) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 8560235113882099269700) (lf 4228309039)) (node (lf 6241869909) (lf 141304022384654) (lf 6241869909) (lf 6241869909)) (node (lf 139105067163867) (lf 8707809033486695284744) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 97318121824421) (lf 7822230218754297856024) (lf 7231862349700968775702) (lf 97318121824421)) (node (lf 117661570236615) (lf 9150539922645040398388) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 135250735710234) (lf 2105553) (lf 2105553)) (node (lf 3383707) (lf 1125990074983677964) (lf 3383707) (lf 3383707))) (node (node (lf 11879653521) (lf 8043618171436002656284) (lf 1062957271447273498) (lf 11879653521)) (node (lf 13960339654) (lf 8043708269816829296716) (lf 13960339654) (lf 13960339654)) (node (lf 139104396091565) (lf 1157554859894734918) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 115454224007182) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 303117) (lf 3260747) (lf 1125982378402168846) (lf 303117)) (node (lf 29140480991253) (lf 9298239962830412316700) (lf 127550731649050) (lf 29140480991253)) (node (lf 14027432081) (lf 9298140911126400680014) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1157552661676752978) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3277179) (lf 1108000964973576206) (lf 1237015)) (node (lf 12416622761) (lf 6715398561528040243240) (lf 9076689888258703278118) (lf 12416622761)) (node (lf 135804653068439) (lf 8657207308) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1044909887320129544) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 7600977371862391160848) (lf 107759522054164) (lf 999903581619609750)) (node (lf 499761) (lf 7896026214343152943150) (lf 9002956972751445442630) (lf 499761)) (node (lf 6376087639) (lf 17247879188) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792886373586534460) (lf 134148203331596) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550791341) (lf 7526983236581629083676) (lf 1107967979624677398) (lf 12550791341)) (node (lf 119310502125705) (lf 9298113876334496874550) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 1157532867514368038) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490073) (lf 107757106135052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 882795691481792526) (lf 110511187435657)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 747687705479266340) (lf 9002857885867424759972)) (node (lf 133055269994707) (lf 9372062999808240975958) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 1157562559026380908) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959230615) (lf 5756068777307456864272) (lf 945838390622994452) (lf 117659959230615)) (node (lf 12819325107) (lf 7896107275837910876200) (lf 882803388466102322) (lf 12819325107)) (node (lf 14564384969) (lf 10805133324) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554777) (lf 74774172876808) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413531813) (lf 6715317487938654404632) (lf 134148203823124) (lf 99517413531813)) (node (lf 1515697) (lf 7896134300734210031662) (lf 1126029657402867786) (lf 1515697)) (node (lf 14967038111) (lf 141297311399958) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889919) (lf 137447140917260) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15906218149) (lf 9371702679952213475356) (lf 1062939679260966938) (lf 15906218149)) (node (lf 1486246157188956235) (lf 9371864826031473524794) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117020816129196200) (lf 1157552659529269298) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211559) (lf 127550328750092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 25840603766799) (lf 3178861) (lf 882803388063301646) (lf 25840603766799)) (node (lf 101717107859607) (lf 7379535385880762466334) (lf 891802891139465252) (lf 101717107859607)) (node (lf 121510330785989) (lf 88519812939784) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 882780298318807048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437673631771) (lf 6198817656675055681552) (lf 137447140966420) (lf 32437673631771)) (node (lf 12685107373) (lf 9371909852132142661672) (lf 1062947375977168946) (lf 12685107373)) (node (lf 50033349713947) (lf 17247191054) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630683) (lf 882780298721918984) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1035927981531660455) (lf 7895918115857467949080) (lf 1126035154961088532) (lf 1035927981531660455)) (node (lf 14228750533) (lf 9298239972726016966702) (lf 14228750533) (lf 14228750533)) (node (lf 1827037) (lf 141300532297754) (lf 1827037) (lf 1827037)) (node (lf 2105585) (lf 7382188044) (lf 2105585) (lf 2105585))) (node (node (lf 3288702993) (lf 9371756723147742019612) (lf 891810587452260378) (lf 3288702993)) (node (lf 129757137731789) (lf 9372062984415078187066) (lf 129757137731789) (lf 129757137731789)) (node (lf 62129722466349) (lf 141300398407748) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195187) (lf 135247849963532) (lf 3195187) (lf 3195187)))) (node (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 1044943972181000206) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 7896134291938117009438) (lf 1107975676206366756) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 141296371580936) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537923154006) (lf 74771756859400) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120958896832669) (lf 8855220860888101011472) (lf 1098969576328445972) (lf 120958896832669)) (node (lf 8523341871) (lf 7896134299634698403884) (lf 9076743947946906239044) (lf 8523341871)) (node (lf 6241820749) (lf 90170758299668) (lf 6241820749) (lf 6241820749)) (node (lf 140204578660539) (lf 1062924286232985608) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318121824393) (lf 8043618169236979400728) (lf 9002749780780306956310) (lf 97318121824393)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1157516374705487908) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 91264431472652) (lf 3375377) (lf 3375377))) (node (node (lf 32439284441139) (lf 9371783744745506291740) (lf 1126007667169984538) (lf 32439284441139)) (node (lf 1712209) (lf 9371909871923351961676) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 1157559257941311558) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3547567) (lf 134148203380750) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565285) (lf 3457357) (lf 107756703137806) (lf 565285)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 129749754937370) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 9372026966613175435342) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279994892218925104) (lf 1157560358258262098) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447049751) (lf 3391869) (lf 1126027458379579406) (lf 47832447049751)) (node (lf 16711622825) (lf 9371729708147047514152) (lf 1062940778772906022) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 10804740108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957968232630) (lf 1107960283042840584) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 9298086833846011674640) (lf 108856617779220) (lf 270367)) (node (lf 401441) (lf 9371765740242601426990) (lf 9224434995226674561094) (lf 401441)) (node (lf 6376054863) (lf 137449758998548) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345131228) (lf 90162369560588) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1925293) (lf 8043492070646436053020) (lf 1062931982814380054) (lf 1925293)) (node (lf 128107668906181) (lf 9150566945342316298294) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1157552658723962918) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277083) (lf 107759522054156) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109961364504713) (lf 3473761) (lf 1062939679260966926) (lf 109961364504713)) (node (lf 1098981675520925860) (lf 7379481342685233922078) (lf 7748434241857140441124) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9372063002007264231514) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 141304022384750) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 90162369609748) (lf 13745439023113)) (node (lf 1126004373065261234) (lf 9371864816135868874792) (lf 882803390882021426) (lf 1126004373065261234)) (node (lf 16711885013) (lf 141302814277644) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 6567779555349635563528) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12081004709) (lf 7895909108658213191704) (lf 1062964968028782612) (lf 12081004709)) (node (lf 2105521) (lf 9371873826633658515502) (lf 1126034055449444426) (lf 2105521)) (node (lf 778333) (lf 1125988427595989014) (lf 778333) (lf 778333)) (node (lf 1153061709118619838) (lf 891795194289242124) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1433647) (lf 9371720694350722990108) (lf 1125990074983677978) (lf 1433647)) (node (lf 42336231399437) (lf 9298086856935755857978) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255283307) (lf 1157560356110778418) (lf 8255283307) (lf 8255283307)) (node (lf 3326247) (lf 135247849668620) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1215997190170869775) (lf 3285391) (lf 97863917256718) (lf 1215997190170869775)) (node (lf 135802505322675) (lf 7896044219945569435678) (lf 945846087204814884) (lf 135802505322675)) (node (lf 134705007206597) (lf 141296371138568) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 1044909887320064008) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270046982769180699) (lf 7526983229984559317008) (lf 891802890870751252) (lf 1270046982769180699)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 9224263857341322543172) (lf 16980091061)) (node (lf 138003676356819) (lf 107762944606222) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946306041455445885018) (lf 9224263824355973709832) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1384489) (lf 9297870665461944008728) (lf 945838390623027222) (lf 1384489)) (node (lf 1468220762757857351) (lf 9372080992216517935150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 141301337702426) (lf 1826977) (lf 1826977)) (node (lf 3285391) (lf 801730896981164044) (lf 3285391) (lf 3285391))) (node (node (lf 7583703057) (lf 8855256896282189807644) (lf 97863917256730) (lf 7583703057)) (node (lf 61028197556295) (lf 9298086864632337252424) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749316948012) (lf 1157562556342026308) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391797) (lf 82464848642062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 114361021759633) (lf 3342711) (lf 1107994367903711246) (lf 114361021759633)) (node (lf 3825655833) (lf 9298086841542593069086) (lf 7231925408891845099558) (lf 3825655833)) (node (lf 119311441748167) (lf 1157552656710696968) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 74774172778504) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 34636696870935) (lf 7379517363785671557136) (lf 97861501337620) (lf 34636696870935)) (node (lf 12819325087) (lf 8855419034664868462636) (lf 9003074065242245660740) (lf 12819325087)) (node (lf 6241755165) (lf 97867339808788) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501002938) (lf 1342291980) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 128104447402121) (lf 8043708241229526974488) (lf 747680008897871894) (lf 128104447402121)) (node (lf 57729796874311) (lf 8043618185729653817398) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 141298250629156) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 91266847391756) (lf 3490065) (lf 3490065))) (node (node (lf 168229171806259) (lf 8043699236229295472668) (lf 1062958370958917658) (lf 168229171806259)) (node (lf 5436465169) (lf 9298239989218691383372) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574827) (lf 115459526115402) (lf 69826572574827) (lf 69826572574827)) (node (lf 3227975) (lf 738672804676943886) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 4899086345) (lf 3227987) (lf 127550328356878) (lf 4899086345)) (node (lf 93091568025198314593222676) (lf 6862945487022662680606) (lf 135247849963546) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 9372026969911710318676) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153054011597390000) (lf 1157559260223012968) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1252047979033116695) (lf 3506557) (lf 137447141654542) (lf 1252047979033116695)) (node (lf 67624059232283) (lf 9297978760649094119464) (lf 1125991174495617062) (lf 67624059232283)) (node (lf 5973401625) (lf 91270269943820) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 738665108095582216) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 9298122862643030704144) (lf 108859033698324) (lf 1319071)) (node (lf 1564857) (lf 8855337970971087274030) (lf 115456103563338) (lf 1564857)) (node (lf 6375989279) (lf 1157522970835828758) (lf 6375989279) (lf 6375989279)) (node (lf 9445872510601273245884) (lf 108856348934156) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128655344124076) (lf 9371657643955939688476) (lf 1125982378402889750) (lf 128655344124076)) (node (lf 7969930299079227113608) (lf 9298239977124063477814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 1157560355305472038) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473693) (lf 108856617779212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1946296333) (lf 3162467) (lf 882796790993436686) (lf 1946296333)) (node (lf 65425170161715) (lf 9371729702649489375262) (lf 9076599815166644076580) (lf 65425170161715)) (node (lf 64327672045589) (lf 9372081028500401651824) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 1157562559697469558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107194376) (lf 9297843639466133225488) (lf 108856348983316) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 9298086847040151207976) (lf 97863917453362) (lf 4094124061)) (node (lf 16711884953) (lf 134151224066060) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 7231871349203642138632) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 161631296618535) (lf 6420178589958019465240) (lf 127550731649044) (lf 161631296618535)) (node (lf 46734412161093) (lf 9150548926545760272430) (lf 9003074072938827055186) (lf 46734412161093)) (node (lf 761937) (lf 90168610816026) (lf 761937) (lf 761937)) (node (lf 2105473) (lf 91262015455244) (lf 2105473) (lf 2105473))) (node (node (lf 11142328850567662002190) (lf 7822203199355556839452) (lf 945847186716147738) (lf 11142328850567662002190)) (node (lf 100344237589254090412032012) (lf 9298122885732774887482) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266891) (lf 107757106135073) (lf 8255266891) (lf 8255266891)) (node (lf 3506473) (lf 1108000964973576204) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1187857) (lf 3441009) (lf 945863679390810126) (lf 1187857)) (node (lf 105015642742935) (lf 9297996769550045495326) (lf 1098968476817113124) (lf 105015642742935)) (node (lf 1098999269854716100) (lf 738678858701897736) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1117027414004367540) (lf 1107960283042775048) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 33537051025429) (lf 7379454313390888255504) (lf 1098968476816801812) (lf 33537051025429)) (node (lf 1564735) (lf 8855220876281263800364) (lf 107759522103364) (lf 1564735)) (node (lf 137453853442267) (lf 141302814277646) (lf 137453853442267) (lf 137453853442267)) (node (lf 13946306040904549089338) (lf 74774173270024) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 57727112241161) (lf 6862972505321892069400) (lf 1107967979624284182) (lf 57727112241161)) (node (lf 118211393167559) (lf 9371864822732938641460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 10805428250) (lf 1810593) (lf 1810593)) (node (lf 3449251) (lf 945846087204503564) (lf 3449251) (lf 3449251))) (node (node (lf 16174686383) (lf 7527109337371195686940) (lf 891820483057057818) (lf 16174686383)) (node (lf 61029271330831) (lf 9298239987019668127816) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127639757) (lf 1157540566243360838) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522875) (lf 97859890479118) (lf 3522875) (lf 3522875)))) (node (node (node (lf 29139004497941) (lf 3449251) (lf 129749620441102) (lf 29139004497941)) (node (lf 8120639541) (lf 8043744273325080887326) (lf 7748515307749944885286) (lf 8120639541)) (node (lf 122609976631495) (lf 1098966828892192776) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672215) (lf 74768535683080) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 8043618164838932889616) (lf 97863917256724) (lf 52231030431771)) (node (lf 17114325175) (lf 7600869301964008489006) (lf 1126007667170328644) (lf 17114325175)) (node (lf 16980353243) (lf 108862456250388) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 91262015356940) (lf 2072701) (lf 2072701))) (node (node (lf 128105521160357) (lf 9372080980121890029592) (lf 9002893895968383074326) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 7896134305132256542774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 141298250924068) (lf 16577781927) (lf 16577781927)) (node (lf 3227927) (lf 882803388063301644) (lf 3227927) (lf 3227927))) (node (node (lf 133603213631667) (lf 8855364982673246896156) (lf 1126008766681628698) (lf 133603213631667)) (node (lf 5436416017) (lf 8855392031758801862734) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 141303082745930) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375433) (lf 891795194289242126) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 303113) (lf 3539273) (lf 82470754238478) (lf 303113)) (node (lf 133053390700723) (lf 9150566931048665137180) (lf 1108000964973576218) (lf 133053390700723)) (node (lf 14027448465) (lf 9371909873022863589454) (lf 14027448465) (lf 14027448465)) (node (lf 13503584177088541573166) (lf 141303753916490) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46732801187861) (lf 3195259) (lf 1044950569250865166) (lf 46732801187861)) (node (lf 12416639145) (lf 9298239963929923944478) (lf 8707755006783841157158) (lf 12416639145)) (node (lf 135804116164759) (lf 10804641804) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 891787497707831304) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550765582) (lf 8043681215233716191248) (lf 945863679390810132) (lf 86441664369572614550765582)) (node (lf 516145) (lf 7379517380278345973806) (lf 1098987168514785350) (lf 516145)) (node (lf 16980353229) (lf 141302814277652) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658419772) (lf 115454223958028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8560118005452542083208) (lf 6715326497336932417564) (lf 1062931982679883798) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 9371873831031705026614) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1157562554194542628) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408153) (lf 97863917256716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 137447140966414) (lf 40134926016521)) (node (lf 134702591025317) (lf 8043537107742221467678) (lf 7231871364596804927524) (lf 134702591025317)) (node (lf 133605361377491) (lf 9298239994716249522262) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1157559260491448428) (lf 16443662547) (lf 16443662547))) (node (node (lf 100066162573463) (lf 3473791) (lf 882787994900283412) (lf 100066162573463)) (node (lf 12685107379) (lf 9150422822457658785832) (lf 1098969576329035814) (lf 12685107379)) (node (lf 5973286937) (lf 141300398063628) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 945830694041632776) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29140078370853) (lf 9372080975723843518480) (lf 127550328750100) (lf 29140078370853)) (node (lf 1548465) (lf 8855355985369596788782) (lf 1108013059601662026) (lf 1548465)) (node (lf 14967070879) (lf 1157552657650221078) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186634616894) (lf 7382138892) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879686309) (lf 7822176177757792567324) (lf 90164919828506) (lf 11879686309)) (node (lf 50033081294923) (lf 8855337977568157040698) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 141299190153266) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522847) (lf 1107994367903711244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217707533) (lf 3342691) (lf 1098969576328445966) (lf 42334217707533)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 882795694300626980) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 141302814277665) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675405039931916340) (lf 738665108095467528) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454294) (lf 8855139796094808195088) (lf 7382188052) (lf 972878685320454294)) (node (lf 8389107757) (lf 9371900844932887904296) (lf 1044932977467654194) (lf 8389107757)) (node (lf 52232909840411) (lf 10804690958) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732002907) (lf 9224119709167897591816) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 127005875314855) (lf 7526983234382605828120) (lf 135247849963540) (lf 127005875314855)) (node (lf 116561924391109) (lf 9298140893534214635566) (lf 1126029657402884204) (lf 116561924391109)) (node (lf 1056849) (lf 107762944606234) (lf 1056849) (lf 1056849)) (node (lf 2105599) (lf 115454224056332) (lf 2105599) (lf 2105599))) (node (node (lf 3288719401) (lf 7822230220953321111580) (lf 1107976775717404698) (lf 3288719401)) (node (lf 1062970472298815684) (lf 9371927876426256826426) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930667) (lf 1044942876494856260) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506477) (lf 1099008059235991564) (lf 3506477) (lf 3506477)))) (node (node (node (lf 44531361898505) (lf 3178869) (lf 1126007667169984526) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 9298059819944828796958) (lf 9076743930354720194596) (lf 9076653869361651925142)) (node (lf 65427317907539) (lf 891801246032773128) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 738665108095483912) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 7527055287578597376016) (lf 91264431472660) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 7600977387255553949740) (lf 8707809066472044118084) (lf 4228309023)) (node (lf 6241869901) (lf 88520752545812) (lf 6241869901) (lf 6241869901)) (node (lf 139105067032763) (lf 945830695921139720) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 9297978751853001097240) (lf 738672807227195414) (lf 101716168335525)) (node (lf 126457663258823) (lf 9150548929844295155764) (lf 126457663258823) (lf 126457663258823)) (node (lf 1712289) (lf 141303753916442) (lf 1712289) (lf 1712289)) (node (lf 3211535) (lf 801731996492808204) (lf 3211535) (lf 3211535))) (node (node (lf 16174686377) (lf 8855274910680699322396) (lf 107759522054170) (lf 16174686377)) (node (lf 14899871951) (lf 8855365009061525962828) (lf 14899871951) (lf 14899871951)) (node (lf 132507057627309) (lf 108862456578118) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473729) (lf 127550328307726) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 565261) (lf 3293515) (lf 90162369609742) (lf 565261)) (node (lf 64324987412517) (lf 9372026939125384740892) (lf 1099005860212703258) (lf 64324987412517)) (node (lf 16174948553) (lf 9371927887421373104206) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1157554860700041298) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 3309947) (lf 1126015363751493646) (lf 30238650343447)) (node (lf 12416622745) (lf 7379481348182792060968) (lf 9224263840848648126502) (lf 12416622745)) (node (lf 135804116066455) (lf 17247141900) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1062924286098046984) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122058542678175) (lf 9371864802941729341456) (lf 1098986069003108372) (lf 122058542678175)) (node (lf 1056829) (lf 8855256906177794457646) (lf 9224317901636362715206) (lf 1056829)) (node (lf 6376087631) (lf 134151224066068) (lf 6376087631) (lf 6376087631)) (node (lf 139105067245805) (lf 137447140868108) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1433773) (lf 7600770212876601507868) (lf 1125982378402594838) (lf 1433773)) (node (lf 128106595147913) (lf 9371900852629469298742) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 1157533967026012198) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522841) (lf 945863679390810124) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 891802890870751246) (lf 110512261177481)) (node (lf 1098981675520925874) (lf 6862963501421172195358) (lf 9224119724561060380708) (lf 1098981675520925874)) (node (lf 133055538430163) (lf 9372081014206750490710) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880243) (lf 141303619682414) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419859607) (lf 5829855753602429288464) (lf 82470754238484) (lf 963870386419859607)) (node (lf 138001528610995) (lf 8855337967672552390696) (lf 7748515314347014651954) (lf 138001528610995)) (node (lf 16711885015) (lf 17247584268) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 1098953083653931016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 98967590600869) (lf 6862891440528599253016) (lf 135247849668628) (lf 98967590600869)) (node (lf 1515681) (lf 8043708253324154880046) (lf 134148204118090) (lf 1515681)) (node (lf 17114587343) (lf 1098966829831716886) (lf 17114587343) (lf 17114587343)) (node (lf 140204578693311) (lf 738672804676943884) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 130304007577765) (lf 6862963500321660567580) (lf 90167335747610) (lf 130304007577765)) (node (lf 1486246157188972619) (lf 7896134307331279798330) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621220008) (lf 1157554858552557618) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227943) (lf 129749620441100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43432789811215) (lf 3244397) (lf 891810587452260366) (lf 43432789811215)) (node (lf 135802102669479) (lf 7527109338470707314718) (lf 891802893555384356) (lf 135802102669479)) (node (lf 134705007206611) (lf 141296371073032) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576181) (lf 891787497707765768) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029859676187) (lf 6715326490739862650896) (lf 747687700647411732) (lf 50029859676187)) (node (lf 16980091067) (lf 8855419032465845207080) (lf 1098976173398802482) (lf 16980091067)) (node (lf 67626072694811) (lf 141298250317838) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243630651) (lf 9076680864566774104072) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 126455515512999) (lf 8043492068447412797464) (lf 738672804676976662) (lf 126455515512999)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 10805133338) (lf 1827033) (lf 1827033)) (node (lf 3187075) (lf 134148203429900) (lf 3187075) (lf 3187075))) (node (node (lf 7583703085) (lf 6863008536317934354460) (lf 945853783786012698) (lf 7583703085)) (node (lf 129757137707204) (lf 9372080998813587701818) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792233005) (lf 1098986072023400516) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 137447141654540) (lf 3277107) (lf 3277107)))) (node (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 1062958370958917646) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1125990074984284196) (lf 1515577)) (node (lf 65426781003799) (lf 945844441561317384) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537923153974) (lf 945830694041534472) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120958896832669) (lf 9297942718657935556624) (lf 1125991174495322132) (lf 120958896832669)) (node (lf 8523341855) (lf 8043708252224643252268) (lf 9224317900536851087428) (lf 8523341855)) (node (lf 8389369941) (lf 141298250317844) (lf 8389369941) (lf 8389369941)) (node (lf 138004481663163) (lf 1107960283043577864) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104984289447) (lf 8855337958876459368472) (lf 9076536757075279380502) (lf 128104984289447)) (node (lf 48933166964805) (lf 9372026952319524274228) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 1157532867380150308) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 945847186716147724) (lf 3408145) (lf 3408145))) (node (node (lf 1378133375436881971) (lf 8043681221830785957916) (lf 108856617779226) (lf 1378133375436881971)) (node (lf 5436465229) (lf 8855419052257054507084) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 1157560357452955718) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3178821) (lf 135247849226254) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1122313) (lf 3490125) (lf 108856348983310) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 6420223629252828135454) (lf 1099008059235991578) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 9372062995410194464846) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1157562557281550418) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1252030385236410391) (lf 3416479) (lf 129749754937358) (lf 1252030385236410391)) (node (lf 16711622809) (lf 7379517376979811090472) (lf 91266847686694) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 17247191052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 1125974681820758024) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 9371873810140984098832) (lf 945864778902454292) (lf 270365)) (node (lf 1056817) (lf 8043618181331607306286) (lf 1107994367904038982) (lf 1056817)) (node (lf 8523604055) (lf 141304022384660) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 91262015406092) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1532079) (lf 8855148809891132719132) (lf 9224434968838395494422) (lf 1532079)) (node (lf 119310502109321) (lf 9298140897932261146678) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404841) (lf 1157554857747251238) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293467) (lf 1098986069003108364) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109962438246537) (lf 3490145) (lf 90167335747598) (lf 109962438246537)) (node (lf 1499191) (lf 7600842271570151194654) (lf 8560090981101837107236) (lf 1499191)) (node (lf 46734814781461) (lf 9372081016405773746266) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1157560360539963508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84626873552489231146975240) (lf 7600743184681767469072) (lf 91262015455252) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 7822347321140702724136) (lf 945853783786209330) (lf 1548349)) (node (lf 14564368537) (lf 141303082745868) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360888) (lf 7231862342004387381256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 115456103563284) (lf 1368103)) (node (lf 2105505) (lf 9150539919346505515054) (lf 1126035154961088586) (lf 2105505)) (node (lf 778329) (lf 1157562553255018518) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 82468338319372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 61026184060967) (lf 6641611578635998052380) (lf 882796790993436698) (lf 61026184060967)) (node (lf 59928551710733) (lf 9371873833230728282170) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 1157562555134066738) (lf 7315742795) (lf 7315742795)) (node (lf 3408169) (lf 137447141359628) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1216014782356914191) (lf 3309935) (lf 1125997771565187086) (lf 1216014782356914191)) (node (lf 100617327796375) (lf 8043618172535514284062) (lf 1044925280483360804) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 725162012505718792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 1062924286097981448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1270064574955225115) (lf 7895918111459421437968) (lf 90164919828500) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9372062974519473537064) (lf 945863679390859332) (lf 12684992669)) (node (lf 1126021967399051474) (lf 108862456250382) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 13946306041455445884986) (lf 945830694042025992) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 26940786663461) (lf 9371657641756916432920) (lf 1044917583901573142) (lf 26940786663461)) (node (lf 179225630408775) (lf 9371765743541136310324) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 127554154201114) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 882795691481792524) (lf 3318163) (lf 3318163))) (node (node (lf 11879702701) (lf 9297978754052024352796) (lf 1098976173398310938) (lf 11879702701)) (node (lf 43435743043599) (lf 9371873840927309676616) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845393964) (lf 108862456283206) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424565) (lf 1744994318) (lf 3424565) (lf 3424565)))) (node (node (node (lf 936845490254913672) (lf 3375481) (lf 1126008766681628686) (lf 936845490254913672)) (node (lf 8120639543) (lf 9371873817837565493278) (lf 801731998103519270) (lf 8120639543)) (node (lf 119311441748119) (lf 1157554855733985288) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 1107960283042791432) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52228882915351) (lf 9297978747454954586128) (lf 945853783786012692) (lf 52228882915351)) (node (lf 17114325179) (lf 9298140892434703007788) (lf 9224434994127162933316) (lf 17114325179)) (node (lf 8389369885) (lf 141299189956628) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034554964132026) (lf 82464848592908) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 97318121808009) (lf 9298122867041077215256) (lf 882787995303313430) (lf 97318121808009)) (node (lf 57729259986953) (lf 9297996782744185028662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1157540563961659428) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 1098969576328445964) (lf 3522833) (lf 3522833))) (node (node (lf 102816619602099) (lf 9371864809538799108124) (lf 108859033698330) (lf 102816619602099)) (node (lf 7583965261) (lf 9372026965513663807564) (lf 7583965261) (lf 7583965261)) (node (lf 62129856929839) (lf 141301337702474) (lf 62129856929839) (lf 62129856929839)) (node (lf 3260743) (lf 747680004065902606) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 2751668233) (lf 3277139) (lf 129749620047886) (lf 2751668233)) (node (lf 101716973740197) (lf 7379454321087469649950) (lf 137447141654554) (lf 101716973740197)) (node (lf 185823505580115) (lf 9372081013107238862932) (lf 185823505580115) (lf 185823505580115)) (node (lf 1153054011328954544) (lf 1157560359734657128) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 100615985504407) (lf 3539325) (lf 1126035154961088526) (lf 100615985504407)) (node (lf 34638576115739) (lf 9371765736944066543656) (lf 945847188595556390) (lf 34638576115739)) (node (lf 5973385289) (lf 141298384551948) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393833) (lf 747672307484540936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 9371927853336512643088) (lf 1098987168514752532) (lf 1319069)) (node (lf 1564849) (lf 9298059828740921819182) (lf 1098993765584617546) (lf 1564849)) (node (lf 8523603999) (lf 1157533965952270358) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 4966219788) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 6641584557038233780252) (lf 747687700647411738) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9372026953419035902006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 1125991177113255974) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 945864778902454284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 3020038157) (lf 3195235) (lf 891803990382395406) (lf 3020038157)) (node (lf 30239992635415) (lf 6862999530218191224862) (lf 9224173767756588924964) (lf 30239992635415)) (node (lf 64327135043605) (lf 9372081032898448162936) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 74767730311176) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094462601) (lf 5829873768000938803216) (lf 4966268948) (lf 101715094462601)) (node (lf 8389107771) (lf 9371873823335123632168) (lf 1098976173398507570) (lf 8389107771)) (node (lf 1794139) (lf 141303619682316) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 747672309900558344) (lf 2056315) (lf 2056315))) (node (node (lf 161631833489447) (lf 6641539518842936737816) (lf 1126027458379579412) (lf 161631833489447)) (node (lf 5704851525) (lf 9298122879135705120814) (lf 1098993765584846930) (lf 5704851525)) (node (lf 1056861) (lf 91270269943834) (lf 1056861) (lf 1056861)) (node (lf 1056895) (lf 97859890528268) (lf 1056895) (lf 1056895))) (node (node (lf 11879702695) (lf 8043564128240474112028) (lf 1044926379994693658) (lf 11879702695)) (node (lf 100344827939109294114947084) (lf 9371909862027747311674) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 107760797171780) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 1126015363751493644) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9346855575561) (lf 3457393) (lf 1044942872669356046) (lf 9346855575561)) (node (lf 135802505322663) (lf 9371783745845017919518) (lf 1107975676206071844) (lf 135802505322663)) (node (lf 1761367) (lf 1157515273314795528) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 1125974681820692488) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129237069845) (lf 7600815242275805528080) (lf 1107975676205760532) (lf 51129237069845)) (node (lf 4228341815) (lf 9297942734051098345516) (lf 1098986069003157572) (lf 4228341815)) (node (lf 137453719216338) (lf 141303082745870) (lf 137453719216338) (lf 137453719216338)) (node (lf 140204713140467) (lf 1098953083654324232) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112224777) (lf 7600842268271616311320) (lf 1125982378402201622) (lf 57727112224777)) (node (lf 127007486189767) (lf 8043708256622689763380) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 17247879194) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 90167335747596) (lf 3482023) (lf 3482023))) (node (node (lf 11879686313) (lf 7600896313666168111132) (lf 107757106135066) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 9372026963314640552008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 1044943976006484038) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 107756703088654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 46731190542357) (lf 3473785) (lf 7382581262) (lf 46731190542357)) (node (lf 3825541145) (lf 8855419026968287068190) (lf 882796793812254758) (lf 3825541145)) (node (lf 135804653068499) (lf 1157559253780561928) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 738665108095533064) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882882575) (lf 9297996761853464100880) (lf 1107983372787269652) (lf 52228882882575)) (node (lf 12819226783) (lf 7822230230848925761582) (lf 945864778902487110) (lf 12819226783)) (node (lf 14832853149) (lf 141300532297748) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 97859890429964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104447385737) (lf 6198817663272125448220) (lf 9076680872263355498518) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 8043708257722201391158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1157559255659610148) (lf 15503777959) (lf 15503777959)) (node (lf 3277079) (lf 891810587452260364) (lf 3277079) (lf 3277079))) (node (node (lf 102266796671155) (lf 8043735265026314502172) (lf 137447141359642) (lf 102266796671155)) (node (lf 7583965201) (lf 8043744299713359953998) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324303) (lf 10805428298) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408201) (lf 82468338319374) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 565257) (lf 3195211) (lf 1098960780235292686) (lf 565257)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1126015363751493658) (lf 1482805)) (node (lf 14027432137) (lf 8855419053356566134862) (lf 14027432137) (lf 14027432137)) (node (lf 13503521126143666798638) (lf 137449758998602) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5704687637) (lf 3219847) (lf 1062964968028782606) (lf 5704687637)) (node (lf 12416639129) (lf 9372026940224896368670) (lf 891803993067012134) (lf 12416639129)) (node (lf 135804653068487) (lf 17247092748) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 74771756908552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 104464343359638) (lf 8855337954478412857360) (lf 1044942872669356052) (lf 104464343359638)) (node (lf 516129) (lf 7600878309163263246382) (lf 1126008766681661510) (lf 516129)) (node (lf 14832738461) (lf 141303082745876) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658288700) (lf 129749619949580) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118009301034123400) (lf 6862900449926877265948) (lf 82470754664470) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 8855392018564662329398) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 1157522971909570598) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 1098976173398310924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 747687700647411726) (lf 40134926082057)) (node (lf 134702859460773) (lf 8855193846986918133790) (lf 747687703063347236) (lf 134702859460773)) (node (lf 1089990970954121427) (lf 9372026971011221946454) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 1157560360003092588) (lf 16443662515) (lf 16443662515))) (node (node (lf 117658348617879) (lf 3506559) (lf 891795194289242132) (lf 117658348617879)) (node (lf 138001394393267) (lf 9371783751342576058408) (lf 1107976775717994534) (lf 138001394393267)) (node (lf 8120901657) (lf 108862456250380) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 1044909887320178696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3557105701) (lf 5829873772398985314328) (lf 129749620441108) (lf 3557105701)) (node (lf 1548449) (lf 9298077843139431333934) (lf 129749754937418) (lf 1548449)) (node (lf 14967038159) (lf 1062938032812687382) (lf 14967038159) (lf 14967038159)) (node (lf 115457138711704186097745982) (lf 134148203380748) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15906250925) (lf 8043537106642709839900) (lf 945846087204503578) (lf 15906250925)) (node (lf 1486237360290627659) (lf 8043699252721969889338) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117024664621465768) (lf 1157540564901183538) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178789) (lf 1126008766681628684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5167620109) (lf 3178857) (lf 1107976775717404686) (lf 5167620109)) (node (lf 101717107957927) (lf 8043600158137004769310) (lf 9076680879959936892964) (lf 101717107957927)) (node (lf 119311307530437) (lf 134151224172660) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 747672307484426248) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7969822190145161576584) (lf 9297861653864642740240) (lf 134148203429908) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 8855401018067335692328) (lf 9076843017243103920178) (lf 8389107741)) (node (lf 67626341195803) (lf 17247141902) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732002875) (lf 7231925392399170682888) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 127005875364007) (lf 7600770210677578252312) (lf 137447141654548) (lf 127005875364007)) (node (lf 13691846853) (lf 9371927869829187059758) (lf 9224480052113669275756) (lf 13691846853)) (node (lf 663585) (lf 141300398063642) (lf 663585) (lf 663585)) (node (lf 2105597) (lf 127550328356876) (lf 2105597) (lf 2105597))) (node (node (lf 3288719377) (lf 8043591149838238384156) (lf 1125991174495322138) (lf 3288719377)) (node (lf 120960239378628) (lf 9150666026733141884986) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727060930637) (lf 1157552660737228868) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359023) (lf 1126029657402867724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 44531361882121) (lf 3277173) (lf 108856617779214) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 7600977379558972555294) (lf 9224317882944665042980) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 1157533965012746248) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 882780298318823432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736230924) (lf 7600842263873569800208) (lf 945847186716147732) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 8043699245025388494892) (lf 945863681269973060) (lf 8523341879)) (node (lf 8389369947) (lf 141297310679060) (lf 8389369947) (lf 8389369947)) (node (lf 140204578791643) (lf 9224317867551502254088) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 92919941079177) (lf 9371765728147973521432) (lf 8560027923010472411158) (lf 92919941079177)) (node (lf 126458200129735) (lf 9150566944242804670516) (lf 126458200129735) (lf 126458200129735)) (node (lf 9445732885817342951584) (lf 137449758998554) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244303) (lf 882796790993436684) (lf 3244303) (lf 3244303))) (node (node (lf 16174686353) (lf 9150422815860589019164) (lf 1098986069003108378) (lf 16174686353)) (node (lf 122059751022790) (lf 9298086866831360507980) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104127393965) (lf 141300532625478) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506497) (lf 129749619998734) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 303125) (lf 3342667) (lf 91262015455246) (lf 303125)) (node (lf 64324987412501) (lf 9372062967922403770396) (lf 1108013059601661978) (lf 64324987412501)) (node (lf 14027399313) (lf 9150666037728258162766) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 141301337931858) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47830836387863) (lf 3342715) (lf 1062977062656868366) (lf 47830836387863)) (node (lf 16711622837) (lf 7822203205952626606120) (lf 945847186716442662) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 88520752545804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363734) (lf 74774172827656) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 999903581619609750) (lf 8043708236831480463376) (lf 1107993268392067092) (lf 999903581619609750)) (node (lf 466993) (lf 9150404811357684154414) (lf 1044943972583931974) (lf 466993)) (node (lf 8523604059) (lf 141303619682324) (lf 8523604059) (lf 8523604059)) (node (lf 139105067245789) (lf 82464848642060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1532077) (lf 7822131141761518780444) (lf 9002956946363166375958) (lf 1532077)) (node (lf 128107132035269) (lf 9298122883533751631926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 141298384846886) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195163) (lf 1044942872669356044) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 90164919828494) (lf 110512261243017)) (node (lf 1098979476296319140) (lf 8043555122140730982430) (lf 7231925407792333471780) (lf 1098979476296319140)) (node (lf 133055538446547) (lf 9298239996915272777818) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 141303753916526) (lf 16846315731) (lf 16846315731))) (node (node (lf 117659959279767) (lf 6420151563962208682000) (lf 1098960780235292692) (lf 117659959279767)) (node (lf 16845889723) (lf 9298059825442386935848) (lf 8560172053591711318066) (lf 16845889723)) (node (lf 14564384921) (lf 115459526115340) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 1107960283042889736) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11544101029) (lf 7600761203478323494936) (lf 137447141359636) (lf 11544101029)) (node (lf 2105529) (lf 9150512897748741242926) (lf 135247849963594) (lf 2105529)) (node (lf 14966972575) (lf 1157559254720086038) (lf 14966972575) (lf 14966972575)) (node (lf 140204310257855) (lf 747680004065902604) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 130304812884133) (lf 8043555121041219354652) (lf 1098968476816801818) (lf 130304812884133)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 141299190448178) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 7382581260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 43433863553039) (lf 3211631) (lf 97861501337614) (lf 43433863553039)) (node (lf 105015642841255) (lf 7600896314765679738910) (lf 9076689887159191650340) (lf 105015642841255)) (node (lf 134704470319301) (lf 88519812956168) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 74771756843016) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 801730896981164052) (lf 50031738724379)) (node (lf 12685058221) (lf 9371927866530652176424) (lf 1125997771565678642) (lf 12685058221)) (node (lf 67626072629275) (lf 141298384551950) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243499579) (lf 9224254817156718952456) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 126456052383911) (lf 8855148807692109463576) (lf 882787994900316182) (lf 126456052383911)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 17247584282) (lf 1827025) (lf 1827025)) (node (lf 3219847) (lf 135247849275404) (lf 3219847) (lf 3219847))) (node (node (lf 3288670225) (lf 7896026204447548293148) (lf 1044932977064558618) (lf 3288670225)) (node (lf 1062970472298815684) (lf 9371864833728054919240) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429788193594314408012) (lf 1157559257807093828) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309875) (lf 1108019656671526924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 96767761850504) (lf 3277175) (lf 108859033698318) (lf 96767761850504)) (node (lf 3825655861) (lf 8855364983772758523934) (lf 9224471005331995918372) (lf 3825655861)) (node (lf 65427317907479) (lf 1157540562082611208) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684412239320891446) (lf 1044909887320080392) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1302559) (lf 9371729694952907980816) (lf 882803388063301652) (lf 1302559)) (node (lf 12819325111) (lf 8855364991469339918380) (lf 1044942873072304196) (lf 12819325111)) (node (lf 6241820701) (lf 91270269943828) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034555501134042) (lf 1125974681821495304) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 101716168335497) (lf 9298059816646293913624) (lf 9224110709665224228886) (lf 101716168335497)) (node (lf 57729259987013) (lf 9372062981116543303732) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 891802896977936420) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 1044926379994693644) (lf 3440913) (lf 3440913))) (node (node (lf 168228903354419) (lf 9298059818845317169180) (lf 945864778902454298) (lf 168228903354419)) (node (lf 5436465225) (lf 9150566957436944203852) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413930401964) (lf 1126008769299300422) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3162439) (lf 137447140917262) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1677860873) (lf 3359055) (lf 4966268942) (lf 1677860873)) (node (lf 93091568025198314593337380) (lf 6641584558137745408030) (lf 1126029657402867738) (lf 93091568025198314593337380)) (node (lf 50033618231379) (lf 9372081009808703979598) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011597586640) (lf 1157554862176436328) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1252047977422454807) (lf 3441021) (lf 1126029657402867726) (lf 1252047977422454807)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1098969576328740902) (lf 1531963)) (node (lf 5973401685) (lf 90170758299660) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957162926262) (lf 675614712641273864) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 8855391997673941401616) (lf 1044943972181000212) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9371783754641110941742) (lf 9224480031222948347974) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 1157515274254319638) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345000124) (lf 97859890479116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15772115119) (lf 9150296715071022415900) (lf 1098960780236013590) (lf 15772115119)) (node (lf 128106595131529) (lf 9371927874227233570870) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 141298385141798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 1107993268392067084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 109962438312073) (lf 3514795) (lf 1107975676205760526) (lf 109962438312073)) (node (lf 31339772698647) (lf 8043564129339985739806) (lf 801730901007810596) (lf 31339772698647)) (node (lf 64327135158293) (lf 9298276037806919712880) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1157562559563251828) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 7822104113566684741648) (lf 97859890528276) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 7896134297435675148328) (lf 1044932977064755250) (lf 4094124085)) (node (lf 16711885001) (lf 10805428236) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 738665110645800968) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 30239724216359) (lf 6198817661073102192664) (lf 1108000964973576212) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9298113871936450363438) (lf 8707908153360427843666) (lf 9445588753034933305504)) (node (lf 778273) (lf 90162369667098) (lf 778273) (lf 778273)) (node (lf 1153061709118423230) (lf 1107967979624251404) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 61026049777679) (lf 6862972507520915324956) (lf 891803990382395418) (lf 61026049777679)) (node (lf 59928551661581) (lf 8043735281518988918842) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 891820489163980868) (lf 8255299691) (lf 8255299691)) (node (lf 3424553) (lf 1062964968028782604) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1216014783430656015) (lf 3375473) (lf 891820483057057806) (lf 1216014783430656015)) (node (lf 135801968418983) (lf 8855274911780210950174) (lf 1062939679261278244) (lf 135801968418983)) (node (lf 990910679573217476) (lf 88519813054472) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135043461982863572) (lf 74774172762120) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 945846087204503572) (lf 1270064576834289691)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 1044942872669405252) (lf 16980091053)) (node (lf 122060556427474) (lf 141300532297742) (lf 122060556427474) (lf 122060556427474)) (node (lf 13946306041455445753914) (lf 1044909887320571912) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 22542605918217) (lf 8855193843688383250456) (lf 1062931982679490582) (lf 22542605918217)) (node (lf 179226167279687) (lf 7822257255745224917044) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 141302814277658) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 891802890870751244) (lf 3350935) (lf 3350935))) (node (node (lf 11879702697) (lf 9371765730346996776988) (lf 1107983372787269658) (lf 11879702697)) (node (lf 61028197556239) (lf 9298113886230101524552) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 141300532330566) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359035) (lf 90162369560590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 936845490254913672) (lf 3408249) (lf 115454224449550) (lf 936845490254913672)) (node (lf 3825639465) (lf 8043735266125826129950) (lf 801732000519438374) (lf 3825639465)) (node (lf 135804250415303) (lf 88519813742600) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 1125974681820708872) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870927) (lf 9371765723749927010320) (lf 1044932977064558612) (lf 34636696870927)) (node (lf 12819292335) (lf 9372026947921477763116) (lf 1098986069003452484) (lf 12819292335)) (node (lf 14832853205) (lf 107762944606228) (lf 14832853205) (lf 14832853205)) (node (lf 9298289549712696230074) (lf 1744945164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 128104984289445) (lf 9298239960631389061144) (lf 7748515298953851863062) (lf 128104984289445)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1157552658589745188) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1107976775717404684) (lf 3277077) (lf 3277077))) (node (node (lf 133602945179827) (lf 7822347314543632957468) (lf 1098987168514752538) (lf 133602945179827)) (node (lf 5436448785) (lf 9372062994310682837068) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 127554154201162) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293511) (lf 801723200399654926) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 4899151881) (lf 3293523) (lf 7382188046) (lf 4899151881)) (node (lf 103915996995749) (lf 7600815249972386922526) (lf 1126034055449444378) (lf 103915996995749)) (node (lf 185823505596499) (lf 9150566962934502342742) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445818463007429755056) (lf 1126027460996972648) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118208171548823) (lf 3359103) (lf 82465117093908) (lf 118208171548823)) (node (lf 67623924949019) (lf 7379535391378320605224) (lf 9224317884044176670758) (lf 67623924949019)) (node (lf 8120901717) (lf 97867339808780) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943320) (lf 801715503818293256) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319065) (lf 9298239956233342550032) (lf 1107994367903711252) (lf 1319065)) (node (lf 1564833) (lf 9371846805035894243374) (lf 1108000964973576266) (lf 1564833)) (node (lf 14967070935) (lf 141297311105046) (lf 14967070935) (lf 14967070935)) (node (lf 69827243729007) (lf 115454224007180) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11068316686594672459788) (lf 6715371533333206204444) (lf 801730896981164058) (lf 11068316686594672459788)) (node (lf 8560262138234951729288) (lf 9372062982216054931510) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 1157562554328760358) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 1062958370958917644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5167521805) (lf 3228003) (lf 91264431472654) (lf 5167521805)) (node (lf 65424633258023) (lf 7822230222052832739358) (lf 7305793448880598712356) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 88519813898248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 74768132964360) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 6862891436130552741904) (lf 115454224056340) (lf 119307280507017)) (node (lf 4094074909) (lf 7896161319033439420456) (lf 1107983372787466290) (lf 4094074909)) (node (lf 51133398278219) (lf 141303753916428) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979499) (lf 8707610875103090622472) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 161631833538599) (lf 6715326495137909162008) (lf 129749754937364) (lf 161631833538599)) (node (lf 5704884293) (lf 9371909855430677545006) (lf 1108000964973805650) (lf 5704884293)) (node (lf 729169) (lf 141298384551962) (lf 729169) (lf 729169)) (node (lf 1056893) (lf 107756703137804) (lf 1056893) (lf 1056893))) (node (node (lf 12819226791) (lf 9297942725255005323292) (lf 1062940778772611098) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 8855419042361449857082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 141300398112836) (lf 1941739) (lf 1941739)) (node (lf 3391789) (lf 127550731649036) (lf 3391789) (lf 3391789)))) (node (node (node (lf 26939175854093) (lf 3482023) (lf 1062957271447273486) (lf 26939175854093)) (node (lf 135801968320663) (lf 7600959365160463040542) (lf 1125990074983989284) (lf 135801968320663)) (node (lf 48934106587207) (lf 1157516372826439688) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982617780) (lf 74768132980744) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 33537051025421) (lf 8855193839290336739344) (lf 1125990074983677972) (lf 33537051025421)) (node (lf 4228341791) (lf 9371729710346070769708) (lf 1107993268392116292) (lf 4228341791)) (node (lf 137453853434066) (lf 17247879182) (lf 137453853434066) (lf 137453853434066)) (node (lf 140204713140459) (lf 1107960283043282952) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 89464347826477860678582280) (lf 8043564126041450856472) (lf 6125057705276382412822) (lf 89464347826477860678582280)) (node (lf 127008023060679) (lf 9298086853637220974644) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 134151224066074) (lf 2105561) (lf 2105561)) (node (lf 3514795) (lf 1098968476816801804) (lf 3514795) (lf 3514795))) (node (node (lf 11879686289) (lf 7822257242551085383708) (lf 945863679390810138) (lf 11879686289)) (node (lf 122059751022790) (lf 9372062992111659581512) (lf 122059751022790) (lf 122059751022790)) (node (lf 130307900154029) (lf 1157552660871446598) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375425) (lf 108856348934158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 3556974613) (lf 3506553) (lf 134148203823118) (lf 3556974613)) (node (lf 8120639529) (lf 9150566932148176764958) (lf 9076680881059448520742) (lf 8120639529)) (node (lf 122609976631447) (lf 1107974028146950152) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775440055) (lf 747672307484491784) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86440483642843358226989070) (lf 9371783738148436525072) (lf 1125997771565187092) (lf 86440483642843358226989070)) (node (lf 17114325167) (lf 9150395804158429397038) (lf 1044943972181033030) (lf 17114325167)) (node (lf 14832804045) (lf 10805133332) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366109) (lf 107756703039500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 891795196973989910) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 8855364996966898057270) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1157560355171254308) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 97861501337612) (lf 3293463) (lf 3293463))) (node (node (lf 1089973376620331187) (lf 8855392004271011168284) (lf 1062964968028782618) (lf 1089973376620331187)) (node (lf 14027448525) (lf 8855401038958056620110) (lf 14027448525) (lf 14027448525)) (node (lf 69826438324271) (lf 17247879242) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424585) (lf 945838390622994446) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p38756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ae25e8019002e03c49fe81350116018c08c800300024ffc2658237036e3cac31885c105621be49f8820305f60a0c134868b085e3ee211bd3fd0116000c0008005027208d411b93f105560ac40ca818f1982041c51553ff8006119e0008f1c88c3119c23085488faf22843eb53fd848a1df23a8c7670ea21eb409d53fb90be1e6a121c24301ad1ca639e8728a7f31cfc27a831701ce1f8444a87968a7b0c5c42e885f0fc908de161819f0f7e1f0c3ac875d0fc21e6c29e8236a7ef08f43be53f581ae1e4c3a9880b07591df604a877d0ea61ebc09e53f390da22229bbc38306c1090e9bb878e846f08dc1218316903f18b42b8481790ae228440b4755883a207c323875510d14fc6102862d0c62452a425c88310954fbe9e0813aa7db1d3c9f5c83d0ad130d63e987d50eb21d6c3f08799062e14f629e80e6827304e404a8b298f5e2a96429877c95471d2c3a38745182e17e460847f78e961d1c3a28b53169a171c59446d18e8e1d143fb86c70d9a1b4461a4a9f8e961d245528a9f0b022a8a9f4c5af0e961d1c0c68e090b6a17ac71553918c564e423fbc7470e8a1fdc5e286c517991fde36586bf17851ea641587f68f4f1e9c3d453e7a6da0d523abc7570f654f963d993e386b24f863ab87f8a7bf221c3b253dd890602ba5c2c3d51709272e4e5813ea78b1d2c3a485a50b4e0dac0a9835502761fdc41587b0a77f350c1ac53a388d24e5e1ac8d75883e350e3f88b93910e20625c2c5b526f92026436880883db1d1c3a285c103da1bd4377856d0c4618a4317863117092e260098dd0970b0a5c5c48b851b4e384c9d087cd0ea621045c98b971c192e4e9e38d75001632c25c2c29717122e1440d881d103e1d443a98755101221043e78b93172e4e5c9d08dad0e961d1c2f483af1a8636942dc83aaa72f36cc7139397278e35fa5cbc5b10ad12e4e9d18db0970b2e145c98db1047e38d25c9cb93047e359470284cb277d2e4e3a487451b66350c20f86670cd230ca5c2c29717120c8409a832f04c62e4c5c2841f0836350c5cb8e03099635826a1cda50996350a5cbc74b0e8e07cc3e5874f10d619c43378639271617cc5cd4b938e921d1c6d98e351aca38142658b9327a62e525c7c45917192e163a587470e8a2e3c9e28663172e2e745c28ba10bf62c4c0c585eb15c217246fd84cb1ab12e3e2b1855107c92e2609a8321065e098c3a48daf1c1e38b4717823f03e61f2c3e7874f0eaa21ac40f8b89171e11742348de706ce0e0c9af8e190d3a2e4a5c7ce0f1c5e1d2c3a487470abe1544337841b0d3a18e470c8b8f0b4a0e0c2474b899c1e38b43a487450abe156422a8dcb0866106c5c4866317194f6e21993cca78f1d2c3a393c6a7b3054c09741ed8ab215440f684d6a7af18042fc8b7ea7ab083c68553d38c7618e49e8c1f1277210729e7c82b103d4f2e9e58568a79b15a420e93cb90824f26429881ca78f06ac2f553c58e961d243a28b9f173217dc5c053c3870616929e0c5690f56221c41e53bf883a10dc68853bd8b8215c29ddc41f03e64ee640f882b0f9d4ede0db813e83db170431781ed0ae14ed644387caa767056409e53b19c5e0f4c6f653af847e4e2e2b4938b03e54e463a48745065e0c843478691090a09820f6c5c10e8e1d1431786f1056212f43a5939103da36942dc93af1b5a4e1c2f453af897a36942dc8ca1275b0ed49bc49cb8f561d3c3e581f283db170431787470e8a1bc415881ec936b0ed49ca41ed83da12f49c889b5052e272c1978329045a4e960c7813283db12f49c889b5052e272c3a487470cae196421081ed27494e9e9a987caa74b063c09741ed840e0a5c3a487450ac615440a993a507ca4e9c3498235275207b29d3d3a7047e4eae0f793a98f961d3c3d5813ca74f170c2ac8563079638146708cbf07ae06dc1da8b20a74b0a5c0d9813b0f561d3c3e581f0a6eb08f469849cb8b624e644e5939b26ea4e8e71a93a1847e07ca9bace03026a1d2c2b1855106660cbc2bc857307be37ac0c093751c360f4c3068ab8a73f21042b449cb8ad221043a987cd271e4e5c67649b58e961d1c4da8dfb139317ac0d58d73001632b23d3c8830f4d26d614b874b0e8e1d142ac8335065e0ca42dc9379075e17a46ac939f01d632d41d98dc90696113c7128d07045a036410781331392272c0c585f913694e7e6bc93991c4a4e769cb939ba71615a29ccc7490e8e0cbc19482290cb14e5e10681f0a7230a5c3a587471bfe36bc68593911c4617ac0d5800f1af54e562da9378a7274d5440453918b6a1d243a3938f1c5a195c22780111b954e3e107938d8ad207c49c5c8412713214c3e65387875e4de29c2c66916a14e0e33493818cce30529bfc7490e8e088c32c537da6e60eb29b4c56907a6210c9bd83ac95bb1d2c3a3936915b94dee415880ca6f34dcc1d553778e9e1eac09d53759afa056470d5373a6ba20229b8c235027d4dbe1ac936da6c2201a9b5c7490e8a120434753698e961d1c2e585cd16952b7656e85c715b54d9e3a5874516822d1c2fb83aca6cb15a41ac9363907a4d8644387f0a6bf35746ff84cb1c1d4d763a88b2f907e15a257dc7490e8e2bec597863b16614d6e60685f9180d4d66347825909214d5e2e585cd185d4d56436883ea6a7221c3d5535187a60d629a7c3d307594d362bd8690a6970fe40e885850c21) (ReplayFast.packedGroup 6 0x1a42084c11b0211105e1c083e085b31a4c2b68696856b1d8441c426f8282098209cd3b50ef1041e3ad887881832a741758a8a80cb22543df40198116006c00b801900c6019408c8003000e001407880c1020e0c6c191832d282209bc493893705160a14149893d127e25443a0813901a61e3c3a78779012e03a427084fd0a0625344a4850b082d04e616e813884df0cb404580152819041e06080f10036005c00c806300ca000c0038001000a0054a0c8107124e24dc4a1811d056a0c6418e832104de03a428185070a1225244a28953088604ac49c82c505b1110e1a590d085b313ac16c894f081a168430f85c3102910fe37284da861b047428380ea84df0ad418c80f1002e00540008007000604640328063018250640838927023a24f407484e109fa140c2838509129a25244a28953061a1cfc31f826f0d921c1c44b88990eb61d7441388130886132c1dd4417892e105c2a4843f105e2254412426f85b6250406982ef05ea1e3c49f89550e9e09bc39e8779062e025c3f384970a2a1d7e3af88350a910c3627582b505b6041c00a8001000e04640328017003603c4060941901160c3415b894101a60bbc17a82f10f1e24fc4aa93f70e9e013c3bc8097092e14543348549105a20bc3b18759113e20443948725077616dc26793f4856b03c400b8015000a0004003806500c600640609419020e249c08e8937056a0b4407485070a1232644a2895312721f0e162892e85b313ac2e58814856b00540028001000e000c08c806500c6006400b801b01e20304a0c8107128624dc493893d0f86284c15a832505aa0b6449c8953125e251450b89490c7e04cc0c4895b21b5285e1a1813321a1284e08e80e9066e141c28481dd128a254c49c82c1125d256e2d1865e925f13c42e6881583460efc3e28837102924a63ef87d59142227a3e1c003000a1cec3a287470e9225544a98951058218ec13d821b0fa61d643f0831705c20b9c06980950f1e09b64438778820f005400b80c12832022c08d810702120bf418c854b0a5e03a41364215a4ce132c92f4139856e09bc0f58317027208523e0c8950fa509b6494804f125d04e63e988950fc10306078808b002e006403181190006000400280c10d7a04e4136831b064650443e1893705160a1449e893f057e504ca0582b303d208543ea8c350eb60b8c3e0893b033e062c49c47c386460c6c136828d05220a1ca0d8a1b1432285c15982bf03d208543ea8c350eb60b8c3e08a15033e062c509413981821af409c80f10116006c00b801900c6046400180070002001400a895b283224dc4a18c8d1e323c4c6458c891e2a058c0b48d85066e505449e812b12720b0c3e1894909de4fea3e1c2c30686251427980e70f361d743e181a30b8617344a986550e29505616d82bf282a252427780e70f2e1d643f0831704de09ec49f895104ba509625b86b8a82b0afc16d84b10686251427980e70f2e1d643f0831704de09ec49f895104ba1ae26c2c1a90266087c1648f17053e2502446c0d710361e464368790818304e4078808b0036005c00c80030002001400a80c10636504444689371e26059478a488d865a022ca0640c1802a00140008007000604640318019002e006c09c808b12b6509418c80f1018224dc4a1888d1272509c161942f1e563c4c645822d0c6e36144a484ef2829361649c8d850caa25144a985cd1e4650c62de85eea85f3caca168f14911b005c00a808b12b603c400c80050002000c08c8063027250940608937111a04ac789488d802a005c045895b01e2001400080030232006400d806302725094060893d1e563c4c78a942d1e2e06fc15781ab27ee2504791804f019e07ac78e80950b6a0eb44468778a85b0ab4127942b8c620812060c31f01160302a12c0f1284950a62d186baa84b506449b942512720b0ca138c8d1e26322478a8163066e0b4c4a984f527f7067c07393fb0f85509e0998f12a84b07746468f13191206a419b4c9983ba0b3c0958c979932325c19b5419811625caa09c2bf2831361620384b10686504c8704d819b02361419b5423823e4fc42af8336a84321ec3ea541f8c5215c2a06c2912819257e31193bc92b7046c083895b019e257aa0ec12b059e08aaa0dc2bb04da0a341488287142e2864a0cc1eb05ba30d410a54178aee15c2a0ac0e70f321e743ad875f104e226c2228707093e254c328895092e7047c060495f863e042417e854d0a4a14bc9f8895f009e25caa09c1690745504608d8106a81f0d0c1d149698b7a15c24adc31f02120bcc17e854d0a5e4fc44b4804f12b5503650e84b90185502e50d8291128150262b586f8a80f0f541aa4cf199de33c419b54058a4a135a9fbca3327ee24ea5c9cb930ef1500e00190d4a7fb15f42b853f7823e12e406353f1823e031a515c11b05e6041a3b2c765111b221c403477d9012206a121c00100063c5a11bc82b111904e607881390032005c001800127ee3c5a09cc019002e03c49fe8003000228ac11b8243027206dc027877d1f5d35d62358d7506ad1df62dd83ad27ea201c14b874f040a1de411a80948273000400193fd0272090e3168f28827304e411a8205052e090a11bc019002e03c40318119000208dc0db8fcd0032005c9fe800305624fc411a877c9457000c0008a2b099e3c72a00c05927ff1eb43b3c86d0ecd)) (q (ReplayFast.packedGroup 6 0x2e7c5198583153a00b447b81290ac615641e7834328265034570804113af30d44eb540d8e8a1d2c5ce8749173e160c54e81290e8e0ccc19481b1281a04ac32f54138e8e1d145d08749173e2e3431c81290e962e741998329196a32f42e4865f15c24f8609581b0946704a43a2874b173a1d1c5d085630ab2504c2e38b790f4e4f8451983c48f4f1d143a48b9f0abe0cd4197828128321e9a9f0c7450e922e7c5c68747174218e43a58b9d28261724570812906660ca49f08c7318fa197c32b856d036204ac2d353e18e8a1d245cf8b8d093e1d1c5d086390e761a9c43e875d0f721d2c5ce94130b8e2de42e48ae10252158c2ac833306524f841e781b1072e048c70d81610cbe04ac54e541382521d143a48b9f0e962e743a38ba10e7631d470b839727c2504c42d875b10f25064a0a8b8d0c72127c35354158e8a1d245cf812918ea506470b83970e962e749f0941310b61d6c3db8dc9282a129c4b3802f153a004c0b0541984fe0a0454e802f12cd50560948c751c2e0e5c3a2874b173a4f84a09885b0eb621e43a48b9f0e76157c2ac86a70c6e116aa09c1290e8a1d2c5ce873b0ac6156430983f527ef0f3c5bc53e183a2074c54e802d11ed28ce09487450e962e743a38ba106862de42e38c75072e385a094c5bf0e8a1d245cf874b0e8e157c2ac85e9025228cc24f84a3171a2ddc1a18456a76b133c6fa4d7f83a60ff43094d6b85821c2a519c1290e8a156419a8329171e2c6451985c30e8a1d245cf874b173a1d1c5d0873b0abe0cd419784f5058e1c2c6788893061e09fc1408759153a259c42c80c90c2600bc1fc8b76971f1d143a48b9f0e8e2e842af85590c6e18e45c74cf1858e13d4353870b10ee06d644a889282531d2c3a38a330b861d143a48b9f173a2e8439d8559066a0ca40948a9d04fe074467881b50d4e21dc43c87590eb6224c42d86130a761c2c1638b18836b06d4091874b0e8e16fc2f485eb0e8a1d245cf855f0ab2126424f84a317222e345bb84230686116c9cc853f831e08120daccf10e8a1d2c5ce8129153a07443a48b9f04fe28cc2e1873b0abe0cd419781b50d4e14fc253861312ce216c064875b002a1edc0b04cf18b7e1d1c3a28749173e2e8419783290c6e18ec5aa8a8ba78e08ca442c74f11ee00843d3c0c912cd1d3e2b18335066601da0dac7450e962e740e88749173e09fc51985c30e76158c19a833310f221f43ad875d10b61ee4309816107fa005403b88f682531d2c3a385bf0bd60674519874906660cbc194832102a606d431286590ae2081c0958229040a0a5c44285770ae61d3c0078cf102521e9c09e474f86660cbc19483211ad635fc6bd81ed0e9e3602442cd77001e34120dac74515161d2c3a385bf0bd60cbc19481b528162d523a7c13d0b6e1eac3d7874f0ea6221443786db0ce22c4e25e845d085d06d63a28749173e2ddc251874b173a0fe43a38a330b862e8439d8333064218ec13d8e1b0d4e16942bb88791b3238b43ad885b0c2606d40e08b1295171d2c3a385bf0bd217ac3a28749173e2e8419793b527c2166c2b88633283a2d5431d8a8aa7c31d142df874b0e8e17ac2f493b514661d245cf8ba1065e386c31d8b5527c250729dac7490e8e158c2af86250cae15c41a1859b27ee0e62519c5bf0e8a1d245cf874b173a1d1c2b1855f0afe160c2c08a9d16ee4ed451986250bd617a432b93f706860e62519d4130e8a1d245cf874717421d2c5ce8583153a0cbc2df85eb283a2d5431d8db1278e1d143a48b9f0e8e2e845aa863b146635f2a09d3b50b7e4f8631982050e961d1c0c785eaa76b1d143a58b9d0e922e7c2c08b770b7e1d1c9da85eb0bd24f841a1940ca82321ec44b540d8e8e1d145d08749173e2e3431c8c8aa7c31d143a58b9d0e922e7c2c18a9d065e0ca49f0940b825608ca9fdc7610f194f863a28749173e1d1c5d08b550c7638442af855908aa373c5c684351a1d4ed63a2874b173a1d245cf858116ee160c54e857f0b7e1d1c2b1855f0bd64f841cc93f70c4e4ed29fbc7490e8e0ccc19785710cb215f40958180a76b157c2ac84570e8a1d245cf874b173a160c54e8747065e0ca49da865ea7c31d2c3a385bf0bd217ac3a28b9d0e922e7c2c08b770b062a7419783290686195c32f8627276b04ac114537f9c4237e42648e0aa1b7344434e8d049b0b033c3648d68994b15a43f688831075322e6878009197930d62ac8335065203b258cc0ed13ad2a2e6b08cbd0e8a1564194833501d6275c06c8d0e94bf0ca419081ed056528ce1058d0e943337c41e98e32942f189c9bf4a13a78204fa4d8c7b327c20d5a4aec48306d1256e3a587470b7e17a24aac7450a5a159a4a8c2f30219253e2cf86ba92930774095817e928b251415e82b9136125164d682c513d124fe24c874104ea0b8c33383170d4a041c3f14693880e1a4a49ec3210aa2043249dc54d07c924e63168204913f152439287d510590b46168889e926f0bdc0eb89298282070244fc11d01d120d6027804d1275205631185708d270d0c1cd44178a421a4c20b478f9946329419b4779868613fc1e3461f8e96187a3b1c52107c91a4e27b84f9069514264a3804b12b9141e3f083168a07183430340198032000c0008f10882f100420b856689fb13f4027804d146513f652f804b163113ae494831689c304ac0c444438c42) (q (ReplayFast.packedGroup 6 0xccc197817f073615dc2d249719c06132471b490d872e0d1a3a7c74b0e9215dc0b985a6837306e44ad874b0e8a2fd43a38bf906520ccc0d88ae9127e24343a78c3513e924fe1998563066a01ca41dc7610ee920761a887f7a6c615a23f6c7490e8e157c2ac86590cbe189422b41b98246256c3a4874517ee1d1c5fc874b17ea157c2ac8335065e0ca40dc85810b062f3c55985c5121a1fdc08c87ed02562d6c16080ed13ea2074064897100f6342c3068d06903b09ec00a802f12e2129c03d80bb04361f043c247ed8e8a1d245fb874b17ea06e42c08bcf0b062acc2e2890d12b61d1c5fc8559066a0ca43f647f78e8a1d245fb874b17ea06e42c08bcf0b062acc2e2890d12b61d1c5fc8559066a0ca431d8b5b02561fb6574874f0fd917162b18335066600b403b41b98e8a156419a8329037217143f6c0ed13e906e63f68b8d0ea61d144ad874917ee1d1c5fc874b0ac6157c2ac833506660cbc55985ad037218e45f4845b072e01dc064890d12e2008462f8c7503da1bf464141b9971a1d2c3a4874517ee2acc13f85ad0ea6048c0dc47ed971a1d4c3a281230e922fdc3a58559066a0ca431b80ed13ea171455985ad04fe06e63a2874717f20ca42ac833501da27d416384f5022a157c19787ed121a06e400a8ae083731d2c3a28bf507fa07443a38bf90e760ccc19081610f6a1edc3ac875b11261dbc3f1885b0e1601ac18b8611037207043fb47ed8e961d145fa81d10e922fdc39d8563066a0ccc03b8015005605844b887b9094e1d7443e86a68b8b1d142e28b5b171a256c3a38bf90e962fd42b18335066604ac0be8ae900ee1d3c48647538e961d242bb81690b4d17165c6895b0e921d145fb874717f21d2c1978321040e18ec2e28e25142e19646d6856d0c42169c71381690e9b322c6ca45c58e921d143a38bf9040e2e343a58bf50ac60cd4199832f064217145ce8a170cb215b431086250b4e16940be816900ee098c48681290232074c2b4836b040e1d1c3a4865f08621d143a58bf517f2172457482c117ee157c2a8883b10821d343a987ed103a0d045c781eb1756062c3fb893f17d6106c24783831b852e3e2188db3171e369a5cec7450e8e2fe43a48bf704f60b0431d8207171a048c39d8d7d042e1f4c3ac88770d4e128c5e781310b362e726becb8d0e921d145fb874717f218ec5ce81e9065e0c842bb85731b3238d4645c263173f08fc0944b9d8e921d145fb874717f218ec65e8b8d0e96169c0be8b91800231f25c7c66708352e3665980091a092de641d856896ef15a49c983a895c300845704b558f2e22543c24b198eba2172570c0c912e12a7631b823292cf158c19a83330f4e04ac03980348f4f0ccc19481b08e9f17240208cb486771d2c3a485a7005e1692162c74b0e92386c6be817d0b590736353837d10fa217c40041298e961d243a387450e76157c2ac8ba1173a2e7c3d38b7707f2128c2c0833b058a04a457081cd0b92184c42d875b0ffe1d3c47bc96706f914fe091823282531d14162874b173a1d245cf87a716ee1604094874717420cbc19488f70c762d5429f8b790b8e385c119874b0e9204ac2d649678672116a29fc74f0e8a1d245cf8747174223dc31d8b550a7e259c140874b173a1e9c5bb858109460fe409485630ab20ccc19483cf03620ce4091812b06fa2a7440281d102c228ce3b087bc91ef1d143a48b9f0a7e259c14082c50e962e743d38b770b02128c1fc81290e8e2e8439d85630ab2389435385c710fa2de43ae88010e9e0df419c83ce8e9f1d1429f89670f4e2ddc00a80230e9e23da29fc2c5191628cc16287450e922e7c3a38ba1065e0ca431d8b55171e08b4319853e94670b143a2874b173a1d245cf87a716ee160409487471742157c19a832f06522b842e48e171c4a18ec5aa82330192275e0be812e858b1d143a58b9d0e922e7c3d38b770b020fe43a38ba10e76156419a83290c6e275c57081cd0b920b1430988590eb2224c38584f51631275e4eb87490e8e1d2c3d385a50ada19642d6812906660ca49f049d78e8a1d2c5ce8749173e1e9c5bb85810e8e2e840948e170b8e2de4442c5630ab20f2a19dc7a706921d1c3a28ba1171a1d2c5ce87a716ee04a42b1855927ee171c19d8dc88f4f1d143d38b79146600542b18335066601dc4eb88f68f4f1d143d38a9d146600542af8335065e22123d3ca33002a04a43a285630abe156419a832f06521e9c5c8857f07460d0c5c694131a0d2e463d38129282a389470b941b146604a43a287490e8e157c2a886570c4218947138e0d000e37241c18de3091e11a45c8541b82521e9c51983432833001c6e454158e8a1d245cf87471742157c2ac86370c722e34a06c34308b51e9e09485630ab20f3c3a2874717421e9c51980150e922e7c39d855f0ab20cd4197832906720d0c5c68639093e13b4a06857f0d4e21dc3ac8825088a504e064896700fa2c62a06c7470e8a2e841a18b8d0e922e7c31c874b173a28cc00a85c915c20ccc19781890256197c70d860d1c5928ce09487450e922e7c3a58b9d0e8e2e842b1855f06660cbc519857f0b062a74a068c75074606242e485c715c22de4095834316aa197c31d8c7ca81b1d143a58b9d0e922e7c5198583153a00b447b940d16f2275e3a2874b173a1d1c5d085c7025232d402189d6a81b1d143a58b9d0e92) (ReplayFast.packedGroup 6 0x24843a38c3b09ea045403087590f2e126431b8749187218ec5b683792866010c0dc80ff1836157c031940e86f31d2c3a280ff1836158c199833500ee24844088747187613d42af8559065e0de4064845b12f20ce41a181b900860fdc3d083be89331d2c3a280610eb203fc60d856306660cd403b892111261e5c3a38c3b058e13d439d855f065e1c2c2e18499019225e403d8b6d06f2018c1d183430372010c3d0cab3189a04ac0108ad286f31d143a58335065e157c064897900f62db42b1833300ee24845ee8ae906f204ac0208af689331d143a5856306660cd403b89210e8e30ec27a81150ab250cc02181b9079e0d0c1ddcbdd0e8a1d2c2b18333066a01dc490855f065e0324629802312f103fe3a2874b0ac60ccc19a80771242224c41287970e8e30ec16384f5022a1d2461c873b0ab218e424f870b0b8603fca19844500860ce41e781b881ff1d2c3a2855f066a0cbc03e80fe86f31d143a5856306660cd403b89210abe0cbc626802301ff03244bc40638ea61d143a5856306660cd403b892100c21d6440887970e8e30ec16384f5022a15642a8806306720d0c0dc804307ee039464e83bb03da330c26d944080c71d4c3a2874b0ac60ccc19a8077124201843ac88930e8e30ec27a874918721cec2af8559073615d42d380630082010c57b81b902560f3c5b685c31ad5018e2af8559066a0cbc64880c908ae116c2418a1717d602aa030c7470e8a1d2c61d82c7022a1d2461c873b0ac6157c2ac833506661e1443b806316da01844bc84a7050202e405b801500fa01dc60d89210042008c5698bdd06f2048c0958af7008212641d180ff08b512660e58339068606e41fb892e86f31cec199832f065208cc0c480ff8c6e15fc35340618abe0cd419780c510ee1d143a4874b18721cec2b18335066603fc613849906f2248403b9455005200ac56985ad04fe32cc68286a501b201821bcc7450e921d2c61c80ff184e1e8413f837915a51e863a2874b01fe309c3f081150e8e1d143a58c3b058e1cec5a68317105e0de419a832f0abe032402d80350e8a1d243a58c3909321d1c61d84f5022a1cec2b185510f422a1c28b854907ee0fcc0dc8c13287a0e141f047a18e961d142a88335013a04a416e895117910de619a832f0abe03243a287490e9630e424c882f0e8e30ec27a81150e7600bc5ee83fb0a92145c49e8a8681ff1d143a587e10e8e30ec16381150e9230e439d809f01422a1c094827505ca0c5c3a2874b0ac60cd41998b4d0ff9018e3f087a10f0a1d1c3a2874b18760b1c08a874918721cec2b18335066609eca29897901fe14d424c84a3184e2f74a1f809f01422a1c09482e5062e01cc49080630e961d142af832f060a073c02f8ad3020a00bc543809f27e1018e3a2874b0e9230e407f84a317ba126461385350f0a514c4bc827b0fc21e843a38c3b058e045439d8c91013e0284543812905ca0c5c08281cf00c62b4c0178c4c81ff1d143a5874918721e14a29897904f61d1c61d863b10ee1db408a873b0abe0cd419786a706f202140648c1b002a03fca2a892128ae2d3403654578e961d141fb83fb03722f741a1943c969b1d2c3a281cb038e2bdc0c68b4ca8ab00a40158ab081ff0cd419787450e961d2461c878528a625e42af8379018a09ec3a38c3b0c761cec43b86a30fc21e8416381150ac60ccc06c8061184e027c0508a8702520b9407f831700be1ff2030c82f0f421d1c3a2874b187613d408a874918721cec2b183350666199c094809d150e145c2a4810100c21ff6039892086f31d143a4874b187209ec3a38c3b0c761cec43b86a30d4e1e14a298979040e323468787470e92197c19a832f0abe032400a8661105e1ff43a2874b187613d408a8c390e7615443f68339089e340ca2a834317ba2ac4014892107f615241bc8465069a123c61354558e8a1d2c0dc8347008600ac490545384f60454253807b016d514608b84f500f650ca86dd0db1a1d513e3a487450af6095c31686908f73217c3dc5393822e4e4a221c7490e8a110aa26c7490e8e113c3128656a8970c5c05c87e30f0f21ec3c354498fc60c5a63ecc7d0166343aa23c29f1791511608b80bb00da510e3c3887b0edd51062678c30a87f0cd4197855f018950f62b18559078d50ee43f9439906e1e2aa1bc1c90c252e762c28b9ca86b377c6fc83d31c3150ce16380e687db1d2c3a283f507da304a6b5c63b1ad52f3e122812895631d2c3a28ab10b022f3a558c74b0e8a2ac45ee44e186660cbc270542f8e961d243a385a50ad617aaa13d4111059506e2a494158f0e21ec418475d8eba1dc2a09c857282322843cf53f7a822209a9c9c0bb16aa039a9bac74b0e8e1d1454485c7150d35f63e5886b910e21aa685c1670261322e3a487470e8a188434786910cb2117411a820718bf106c9dc81ee97d31d243a28be897ef1d243a285790d212fd63d38ab297d71d243a2832f0642098413186210af22fa6246868e96b7378c70684691c4d2ace3a587470e8a2acc5ad8c3a8e9b36b4713832f06421d325e7c58715a52eae6e883b11c092ac62c18ab0973b00946394b8f89221a3a5c6c7490e8e1d1461e866718592d6e2e58af895671d2c3a28ab295d31d2c3a485ad0e8a30e44bc8ad317ba161c0138c7295c336cc9ba8d9a9567171c2e68af693eb1d2c3a485630abe)))) (q (q (ReplayFast.packedGroup 6 0x249456b81d307fa160c7058ddf11c23874350862110f2195c43d83430ede2fe4021806c91c31d1c3a2855f0aa21984234848f185907361fc858109460732464c26510ed224e3129398842f1d243a387450abe1544248821717420b643ac48778eb22e82413c621104b15cc2b847fd8b3615c23f6cb9d17c11e8627a94330f421c2a3f0c483014d03fe3a5874701fe06e23e9c385068d1d663a38745171a1d6461647bf8c42322c21886568f4b045c14084a7016e50ec35347a191361e7641b879c8f2f18842b847618e961d242ba85a68eb70e1401b4759812234c23a6c1910ae114f629e8a0913d603444cd453d888a29740668bc4893332cc6ab80d91a090eee1a183ce80c31d1c3a2806087731d1c3a285590aa2136c26b85bd0c5e1bc21d2c7610f490de63a587470bd5019e033856306660cd40398559065203ac3a28379079606e455983b9196a0e9446443b99ab232d406c8d0686f31d2c3a385bf0bd502ce29e861280cf0cd449e8563066601cc2ac832901d601243a487470e8a15441978193031e0f941dc837900ce0f1c1dd944d0302135c37a874d01661d6424c8a0f0b0626aa3acc0490e921d14491858311c11d361c28034893315642a884d7066a24f43a280b30932111464a8ccb00ba316224cc0490e921d145e58583154d111606780cb15050de62b18559142e06ac5f583cb03720de43a6862117ed0de62ac8329066a03ac02487470e8a171c1bc93751422032c5e643bb8e961d242ba85a706ca0e0c1dd43b98aa2158c0c683e5031e064c2ac8329066a03ac199832f0afa05441b28369029a08d422e83bb289a0e141c1857109ae0624311862703560ee405983ed1aba38cc6d7935f1c1e0a7c9dd43ed80921d1430685fb1ab238ac6fd84cf18190eee2b18559078e019c09587ec80cf0ccc194806687731d144e087470e8a2d4c5a38d85162d0e960218045136502ce2a8855909aa158c199833500e61d146598df918e6336c7058e2100ba132448e40639b26387411f8daa80931d2c3a28559066a0ca402480ed141901862de86f480931d143a58563066a0ccc197832906420124045806100ee508c490897900c606e40218c4d0166323207fc5f1156632d2071c333065204ac033c95b0361018e3a287490e9630e4199832106520cbc024808b00c2508c4bc8563066a01dc49087471876018c03386390c76306c5b6877917ba2ba40118c4d0082502c57b406780c61d143a5833306420ca4197804901160184a118c7d12f1018e2b18559078e0f2c2e187450e921d2c61c833306420ca4197804901160184a1189790502129c19a807712421d1c61d82c709ea045439d855f0aa218dca26870b11261d6441788770d4619842498c2708da11bc6588c6f00ce1522030c7450e9600540318c1b01fe25e43a38c3b09ea0b1c03087491872129c140807901c50de66a783b51929038e08a80e280c30124045874b0e8a157c2ac8551066a0cbc190810b150e032c0668bc91862136c376806080c7012404587470e8a1d2c61d82c709ea1d2461c873b0abe15642a88335065e0c8431c849f06f2042c54380cd1862136c26b86bd082a1c1c44b875b104e110403e806286f31d143a4874b18721d1c61d804901160b1c27a855f066a0cbc031849f022a0a0403e80e381762d540714217865e0c84130857b04c9067e0fa82b281ff0124045943e80c30184031c0c512f101863a2874b06421544024808b066a042c543855f011e023461381290842124c34686850ae101263a387450e9630ec16384f50e9230e439d832f065201843ac889300c601242e18d6b0e162a745b64049910a018c3a5874506660ca40dc895b03622bdc55980491969018e0308759112620443a387450e9630ec16384f50e9230e439d85630abe15642a8806301fe067c2e1870b0e1218dc31c86bd1836085c0dc845b06720e141ef8c1307da0ee41d283ba842f1d2c3a2874718761d2461c82c700c21d6444984f50e76067c2e1870b0c72306c31b80ff0abe1564a06419f8ac615641e580610eb2018c07f819f03721d2c3a2874718761d2461c855f0ab20cbc19482170c6e18ec5b68459045a18cc1bc8cb50dfa2acc6618193031e1bc21bcc74b0e8a158c19a833306f1085e03087590372224c3cb87470e8a1d2c61d82c709ea1cec2b1833506661c1c10b837980861ff210bc6bd0e8e1d143a58c3b058e13d408a83290642039465e8a170566511c650419f8372224c3a387450e9630ec16384f50e9230e439d8c1b0c72127c38582170696067a10bc8250f2e13d408a9433076e11120cfc74b0e8a0ccc1978329064201f44bc802b1242010c65683b10f1d03fe09180610eb2224c3e987470e8a1d2c61d82c709ea1d2461c873b01fe0de40cf8b6d0c7609ec383821703d21af43a387450e9630ec2ac855106520c841598bc90d920eee26d8c3086f31d2c3a2874918722ac42d68cb301b2355a0cfc12300c21d643df87450e9604ac57b87470e8a1d2c61d82c70ac60cd41998073124201040e5819e81ff018c2b18333066a1d143a58747187613d408a80610eb21e5ca19874918720b1c3e9812306f22db43fe874b0e8a016c02080ff15ed0de631d827b043503fe095803480c701843ac87470e8a1d2c61d87491872126431b863b16da0de41dd87450e96158c199833500ee) (q (ReplayFast.packedGroup 6 0x1d1402483350ac60ccc1cd40e9805203f402487470e8a1cec19a85630666336c6ef82c501d218441cdc3fd067701cc49240e9805200ac70d80fd002a1d1c3a28749187a0cbc194885d10c6217c3f587bd01d225ec0178ad704fe058409181cd9a0a08cc1098b7081d31e2443e8c451bbe1d1c3a28749187a1cec2af85510502129c35280b90cc211c404580e881fb01243a3874503a2074c56b802d124900a600a802b0e8e1d143a48c3d00921cec5f083f9094603f44bd81cd1c36336c6ef8d0502060df4401883710c20b14308934b03a62b5c0148924858b1d1c3a285630aa20f6419d410380561d1c3a2855f0ab20ce421e8102839b1d143a380fd12f61d243a585ad02e600a449280b18ac615441998321016103f607e808b0e8e1d143a48c3d17c2128c02483f9002a1d2c39d8117050202e43c5878d106e1fac43f88050d4e0df419c81cd0b5a05f413ac02b0e8e1d143a48c3d0abe156419783290466116c5b8863d183907363a387450e9230f439d828117c2128c00a80fd0116045c05c804907f21e343f58839066a154419081cd0a9209d40868a8884eb336c07c8d56839b01243a3874517c20fe400a8749187a128c0458117050202e43c687eb100a0df419c873b0f1620dc43f86a70056157c2ac8439020503f63a3874517c2005401583350aa20c840878a89287e25ec0e68e1b19b603f469241cd8e8a1d1ca1f897b17c200543a587490b5a05f416287470e8a1d2461e82810056012439d855f0ab20cbc194823316e209d40e68d0f0672020c08142c58e8a1d1ca1f897b0aa20c8419a810f15122f8400a802b058a345c07e8ccc84eb1d1c3a2855106420cd40878a890426339c66380fd81fa09d219dc3e7182d09d608987470e8a1d2461e84a3009216041fc802b0e76157c2ac85510502023c61684950cc21a9443c887d10fe21ec42f8837106220043c5854906fa02ec21d83390207116c60e40b187ce07043a38745182e01245a985fb0161038e633805d195102c63a38745182e2d4c0278cde813b20dc3b9407783a60ff4034402b813a15fc31b87470e8a1d2461e874b0e760cd42af85590aa20cbc194832100ee00543a780b1071a03b45088115005625ec14084a70d4e21e443f887b106e1dbc42d878b0172022c07185c50b4e15cc24a826910ed038e08a80150afe01243a387450e760ccc19489250062074c1fe8d7f02fa038c036402b8e8e1d141948559066a03b45088115013a01dc0588397002a15fc3a48c3d0ac60cec015802f0ada249456b865704fe040c021877917f1040e02483fd03a61cec2b1855906660ca40368773106e1eec43081611afe048c2e181b1079e03fa074c495185902c6194809d00ee1d2c3a485ad0e8e16942b686590aea1d1402483350ac615642a8832101da2844058897b005224940748967031e06341ef810d179a0ee45a98c17088a17ec6ae40e98e8e1d142b1855915f250bc02083cb01fd02c603b83350ac60ccc05880730065038e02085c303622be203bc5630abe03a403b8067073501de3a387450e9230f419a832f0abe03244bd84a7050218dc04e857f0e761a9c43f88370f16045c081808b017203a42b1855906660ca413a834317f203b403b8a11124a514c010804316e22b5c07180fe84eb1d1c3a2873b0c6e02742bf8335065e157c064897b0e9230f4081808b0f4a15641948c1d00fa03b4508410380ce03a43a387450e9230f431b8335065e157c064897b050202742bf873b094e1a9c43c887b10b601243a585630aa20c841cd944d0922040c50b86270cae0d0c5fc83f5042e1d645d082690aee169c0a08b53286e170c5fa42178e921d142b9868e8207157c2a884910e921d1410b81030c421a3a081c7470e8a0cbc19088c881d31d1c3a28749187a18dc19a832f0abe03244bd8281013a15fc39d84a70d4e21fc41b878b0e961544199832117c216b42d285730aea15dc0bf8a1704c62e8407484950eb103a63a387450e9230f44bd84a70502045c19a85630666022c35080b8813b0cd42ac832901d20272050c3b7079e2fe204ec09d0ac6157c0508067073102863a28747013a1d2461e804917c2160468280111b8d02763a287471422045431b8749187a012439d83350abe0cbc19c944d08c22f841fc8581094634147058771002a07341be8303061e09d413f82810ff6200c3ff8ba115ae25ec450883710f600a4062879f10fe1dbc492808b0142027434f806d185a2a2406c846502051dc602487470e8a1d2461e8581066a158c2af8333065e0324639897b0d43008c03b892488c31d143a38a110ac6157c2308067074111863a387450e9230f4230846f84fe0a0456b802f12f511861c28015289a18dc3a387450e9230f4024873b0abe1544350897b094e11842c18ad7005a24940e983fd123a1a8c330848f185a11bc5fc8343183a01f468188e119f911be08a84f3008601b43ba87710fd6217c41c87890a9211bc05c491d80920ff40e987470e8a1d2461e84a7022a21e443f887b106e1dbc3c5806d0176010c03e8bf906863072230c7470e8a1d2461e86a112f6129c1c28015289a045431b80490e76157c2a88d051c161a9c03e887910fe307443d8837068620c43c58bf901720fd4279808b08c2124461646a1870a0054a2681150c6e1d1c3a28749187a012439d802b005e) (ReplayFast.packedGroup 6 0x244243cc333066a158c039893d0e8a15b42b5874710021bc40ca85590e96063c2f583cb03da21dc402887d0aa21bbc26b84bd0562157c43c812f076a0ecc6ca8dc90aee15f40b383a1068d21f6472890b00a2234a43cc56b0e961d1c2f5832f0652224c11589b51c4635e46d68e2507ae083447848058e8a15b42b5874710021bc40ca874b03da063c43b85630ab217ac1e58335127a201465a8cb910f20f5c43e8adc900b1d142b6856b0e8e200437881950e9607b40c788770ac615642f583cb0aa21bbc26b84bd05620cd449e832901d60174460812f11920f5c402804b1642010c4dc48c99b2e059c63c48c18e9615ac3a385eb065e0ca4449822b136a388c71283d715f621f6025880490f30f5c3ba48778ac615642b5874b0e8e17ac1e58551190e33646678cdd0afa0ed41f28cdf19ae0f4c3ba485d9be238ac1ea83b517c627c40668a6690b7158c2ac83cb0aa2136c3a58747190e33646658ce319ba133c1da878c900315642a884db066a24f419480eb0666158c039874506420f944008d4f1c1233646ff885b032a070429e857b0e3e381242dc74b0e8a216c42e8d8f036e23ac47385f711dd21763a2857d0af6375c70283d90e3e245242dc74b0e8a216c026804f147217dc51d48018ab2154426d8335127a0ccc2b180730642200442e83d707aa35747198de7099e15f40e0887711ae01444744877809a013c51b485d8e8a0ccc1908cdf1996338c1e984cf19ae15f42bc81c119c21c7c02485fb168d20062a8856307ca156426d8335127a0ca4075833300e61d1c3a288011aba32e466f8e33099e302c4fc8c0d121e29b4361804100962ebc576818b165920062ac855109b60cd449e832901d60ccc2b180731002338c6b4885d031a063c402885b11f2032c460485d998615ac3a587470ac615642f583cb1c560ed43ba485b900a012c4dc80cd165920163a5874514ea29bc2fc8a34900315ac3a48745065e0ca440084cf0992354c402944d1ac2216c0148c150dfa18ec6ac8a8b16c1216e3a386cf0d822a8c5d98195166120162678c950e8e158c2ac83c71a8e0ecc0dc86c117cd20063a587470e8a301c6058c0d0bf21b0c5968195175d1fb61eb8b768f7b133c38f8c0c8f4b133c3cfc5bb26f11e365f88bed0b922b9a3c5c56926c60d523bac1b90e961d1c5f285f715ca17245f3477389fa24023b8c11500fa09f405d47618046072c02094448eb3192c2b8473b8e8607442c286128d43077c03946118b72181c1d485c5a6f62152251c5230e711266294848e88df2c3c9c28b3a873f18142c1866c873b0e742ae839e88cb101c27c856688c31d0c3084445881e01ca21dc6550a021c5a21cc747051e194435b43b98c5a10ba1dbc2c70e110e6e29883010e721cdc19dc6290ae625a2162c54b0a9e0f2a13fc4ab0a4e10042b342758a92509c08242178232010c27980e6839b0454161804101cd03f614084a701d31524a0a80b6814318a43784061936204f202dc3b900c100b63a587490aea4f0a015c579014100a6016802900b603a41c6838300561d1c3a283350abe156419783290466032413a845b16e225ec0e68d0e81d3016c016802900561d1c3a28749187a01242af855906660cbc194823301fa2dc42c18ad7031206041c2802f01d2116c4bd81cd81063072081c10d0149016e01687470e8a1d2461e804917c2160402d80fd8056386c6bb87470e8a0cbc19481cc80b71d24014874b00b503b63158216816316fc9e3408584fe0582016c7470e8a0cd42b18333005a0cea02dc5750b4900b6014802b0e8e1d143a48c3d00920cd42af8559065200b40768a1100b60e141c6845b0162307470d8d0f197a02142c1804116e22b5c0958af880b71d1c3a283290ab20cd401680ed1422012402d8749187a2f8401a858102fa1262058c7470e8a1d2461e802b0abe156422d8c1d01620cbc1948437020618f46e18dc716e21a741168dd10c6615e49b540b19a1e33e486d84330af2340c050c62b26d500b63a28747066a0cbc2af80c912f6048c014802b0092156419480ed01fa284403e807b183a2dc422d802d0082010c57c8bf902560d0c56b87610fd900b619c87470e8a1d2461e8049065e0c84626802d00422f8456b8343193203fa014c7470e8a0cd42b1855f06660cbc0148075124a03244bd80fd01420b1405883a0858b1d143a3856306660cd40148075124a1d2461e804917c216041628cdb18e6017465942c58e8a1d1c2b18333066a00a403a892501631d4c05840fd991a314c02e8cc6805b129c1fe81d302321604011806d06fa1dd43f5880480531d143a380490e9230f4014858117c2160c56b802d124a03f40b380b081fb01243a287470e9230f4014858117c2160c56b802f12f615fc199832f03020284074c02b0e8e1d143a48c3d065e0ca486d8d0f046633b4a278b71041a33d2050c02b0e8e1d1419a8559065e0ca40768233142201ec5b840298e8e1d143a48c3d005211bc01480fd01d20e5c1cd87450e8e24fc4928119002a0edc41b877300d601b405088630fd61ef442e885f10fa1d2461e873b08722b5c017817d12f6129c13a86a6814301243a387450e76158c2ac86110c260b142e180a11b7110e60af813501610ede3a28747127e249401480e901fa00543a48c3d0f7602c409a817315ae09fc0af439b8e8e))) (q (ReplayFast.packedGroup 6 0xc840f688e504c6297c0fd85bf07be136c0318e091c6636d471d8e211c56286411f860d16fd018e2b1855107be04d4190832f04c623bc03189c111e218340248b4d0e3e26cc59f41fb91ca07ec07f85710c4a04d40f68a0d06420cbc13185630aa20f7c3688e091b6a38ec7108e37143208fc34e8b8117791b462ac81ed0aa2136c09a8a5f06420ccc3688569107a221c3f881c1026a0c84197826314be15640f6855109b623bc4e0856307be28345078b2d16da2f324e0cdaf047e38ba472c1ed03f603fc3a585630abe15642a886330ae216fc1ef84db085e12545ad8205046a028c4728d691c1238cc7108e2b143218345d88c0701a229ba472c5bf0b5e284c2ac81ed0aa2136c2b183df1766309c596871f1182270447488e4984f37fc7118cdf10022e125adc0ff03f618cc0cc8570965b15640f6855109b6158c1ef8d6519c238145b681b7099e2cb20fdc1fb0b8216fc5ad8bb39bce37b46ef8df117ba2ea638f804896b715642a881fb0b8213542df855f091e2ba45a98ba912162d345da8bb30c1a2d6a5d4c19903f707ec5d4813506420ccc0f68c2714192ea607f85710e921d142ac8551172a189c26c8ba9172a07ec09a83330642309e0e085510ab213642af848f0e8a0cd42b1832907ce24f457480eb15aa242c5da84690e3e14f46a941fb94be03fc2b887490e8a15642a88b950c4e13640fd8ba99bce37b46ef8df11a96376c6f5871f0d3a133461941fb972a03fc2b881fb0c4e04d41998321038215442ac84d90abe123c3a4856307be2ba45a98ad508de2ea4a1a880516e238b434e8c1e9843017402b4c1d88ba2a7654e81f298374d843e54c1791de0a5c4e54c138466080a601c0ff27892fe614b93ba97ef03fc3a487450d221a3c11a845d12392fd6a00813e8ed320ac3b44be788e20d625f2c62d26b21a425cac7470e8a18c45ca4be1899a107a545ca8b1b3d2f7e6cd81b71c5d2e063a4874517024e040944b818cc619a45c04bdd9bce18346f14bc7978e24725e6c7490e8a4e0c1ac4bcb8d3a19ba59cc63916712f262dc83ac978f198c5c04bbd86b219bc3fa886f90a621ba445c85311152eee26b86ee975b1d2c3a487470e8a2eb45ff8c051802300c55b85830d863882544ca8918092ed65b88e2e975315442ac84d90abe123c3a587490e8a06cc5d48b8d16a630246038c0d0cc617e47174ba9927e2ea47194b8d9be22e3471d4ba19742366a575c74b0e8e2ffc60185c915d52ece6ef8e1d08d2382a5cbcd8d07b2365a5b6cb9716da379a5d4c5590aa213645854ba58192029a5d0cd8d08d236425cec5831c2d2e5e1eb83d91bad2e5615886f0971b11a470a4b7b8aa2158c1f38e331bce37fc5b88b7587aa2c2a5b8cde708d2383a5b6c3d51bfd2d862dc936896a72d4c9da8d5296a713342648d4e959f1d243a280491866160c56748ef91de23a45a94b558e921d1438f866718652d4e3a3812911de1b0c5ca4b4d8e961d1c0248c2f0d862efa59fc74b0e8e01243608c10967716c49cf4b2195f21fca58bcc83000a3602585c7470e8a300c60286c117f9242e3a38745121623a45de86c117752bee707846b1a552be6436885095ef132c5fe4ad58e961d147178e051c260f4c2648ad495d32ba450c8e0895d338ec70a8d691c122b9626593a295c316dc38f8ab295b720f45cb4ad98b76133c1d64ad5a6b62cb2485c7470e8a242c5dc4ab38db62ac69ae8888954f1f7454fc5b110892a769f187d0951736d411e8d34950f1b0c4e54a0d86420cbc1318de71be237b46c68a0d1b4528ee2db871f10da21443044a37946e2a1c6f64a37947628da49fc74b0e8a24fc5954a0f941e338a509c1b314252a265bd866518012a1e6ed846d1a3928ee23484711a4128e633293ba93674ec470248f99366346457082411b0d161e4cd874b0e9223e43618a9f178e161c5d248f98e961d243a388f8946f384c2358d30946b1ea41ac499b8e921d140248ab1133616145ef4a118b022c7a507c321065e098c66f8ccf19c23344506c71f173d28263a48745009230ac2c18aca93e34e2c6d949eb8cca4e2a4e0c8050e961d145d885f917691b3622e93648d8f1b1c366802893734f2c20f49b395c208fc1228d1a93634f0409e499b8e921d145588ad492f708f49c549798e3e18224b3c47104822dea237c7490e8a11ba4a8c5510abe12543a587451c6638ec6f88a191a6a11c449fcc050bf22ffa237c46f127e19943318b0a927f1d143a4846f0252199c59f492f900e1824427c887109d2486197832104c6018c094491da7ca04fa488ce351c2651346e8490b98421b0c6114845908a15a247ccc3715a2161c5ed48f19b2a389c11f8dac91df1d1c0948b730d822dd2474c6cf0d9200a2473c8e1181a1b0c60548e5900a1d1455186c3181923863a38745175e2ed43608bb291931d1c0dc8ba90d822e9a460c74500522d1c3648b1690fb2b6c2fb8ad890f30ebc5bb487795c61b0c57a48058c0217ec02448019aba133c71940ff8ac615441f2880103da1d142b6856b0e8e1bc40c788770e9617ac2ac8329066a03ac199856300e603fc6568dff1b1e37ec2bb857d1bf2375c30683d913f62bbc020891081ff1d142b6856b0e8e200437881950e9607b40c788770ac615642f583cb066a24f41998073100a21f443c8cb5197203fc56e83d70bf2) (q (ReplayFast.packedGroup 6 0x1a3c22e8ae90b5e2bac1f680ff0142018c57485c10b7e158c2a883df16561d243a2862b0d2208d47198daf11d2337a595c74b0ab21544a278d971b26367c6ca8d8f0c1a0f4c59f84db180d2c2e2db83d926c92ba61f680ff01422a76315857091d337fc0c886c596da4e2c9b988e9075902861f6806301fe1d243a387450abe154456786c50b8218a405086ef0d221a3c14b84bd046a1174248825f1b0e4eec6c846c587da03fc2af855115d21b1454e845d0922097c0a88b0b19c60f641ac87f1110e20f49f48568961716dc575c7b326c92a761f68ae90d8a1d143a482d904be15442b183e7159e156426a87b3153a0a5c0fd8e151a6a11ac596893e8d8b2ba41f68acf1c66383c66f86c508ba2db46ff86c789924e5a362ce0f1c661d243a282d9046a097c3628afb11d21b1c4dc4ae987da2b3c03183290642365c4708d9e953b08d45748e151b6a34d42358a9c95d308d42db938b1b4e346c365c46b26c91b167198daf1c1e2bec9dd938b0d961b140144acf81fe1d243a2855f0aa22f924adc3d9274525460058d7a87db0fb407f85630aa20f7c56789510f66256c553c5c1154d242e07f890a92b738ec7108e090b724dcc1d683a9097a0ebc4ad86cd085d256e3a587490c4a256c71b8e2b0d3a18346074951959e1ecc4a88e131c0a35942dc84cb26f925461f685630aa20f7c0318a89159e25443d98ae90e8a17043a3855909ae1bd414b855f091e297c11a8aeb08d2369c6fa85b927152bae3a587490e8e300449f8bff0282062c55b8aeb0bd62e7251bc5510ab2135c2af848f065e0c841328a3714be2ff47098e0509963592574c55f0aa2123c3a587491c7638845c68a5f180224fc5ff858302822ada50cc5630aa20f7c7048a1915d1254603183ed1512158c2a883df0abe2bdc71d8e0916162864319899b040a095424a8d3512a211c45958b2d82822eb2585c3ed15ee2b3c2b1855107be1ecc5744af78b822e52574c5510ab2135c2af848f1c1238545c68af71ad12b3e1f680ff1c6617045518aa78c5e15c2551ce2f16e2383c66f8b6d26be4e5a544c5630aa20f7c3a387450abe0cbc1908d971b36363c6cf85b907a617045ca826314be123c31786ef14df12f49be4a5f97021d243a28a8893d703fc319857091cb1d243a28049182a16045ea43ed8ab21af42a883ed0ac60f7c4f587b309b607ea1f6c8e507d908de36d8237101928e62db8745180a1c7c5378e0491cb018c47289eb0ac615441ef8a5f0d7a157c2ac86331471297e3a487450ac6157c6c98d9b1b1e1c7c1e98049182a1a742c08d9917aa51341cc49eb94be36bc71786bd0e921d142ac855106520c840c88dff09b60acc6ae8801053e2f144f58bc094df2c2c1ac84bd1411297e472863300c6365c35e855f0ab2154451cc99b040a095424a8a1389b610ba4cdc63301fe157c2ac855109b610bc24a8255121706540a848e59216266c4724a0d86520c84470c2b311c128269b683ac936715642a886bd09aa157c2478ba11b1e0f4c585490b9336157c2a8848f1b5e38bc5da8e0f0d7a1d243a285590aa213546ff890b09920a5c60f8a391845266e4cd89b3127b157c2a8848f066a158c1ef89c1146e095449e80ae938315642a886bd09aa1d1458583d31c0a2d4c38f8c229367157c2a8848f00c60ccc1978d931b362e8438f89b314121a740c08a171b31266e2af8551091e266c71749b38d7a1d243a387450ab215446148c2b0d82136460f499b8d7a15642a884d511e32dec66f48e7825238cc3a587490ac615441ef8e0927ae28645e3458783da2ba20c8c5b70b7637fa031c06301fe1d243a28587032215bc2e086910d1e38246f88e33046a117450c891d036e338a0c8c5870ac615441ef806301fe04d40c893910ab2239c0508e1509aa382471985b91c4235a42658a190e961d243a28c0d1812301c2c185f927dd02863a387450141239e0c88a5e8b0f018c07f813503224e443a487450ab2154435e84d50b0e377c6ed8da31bae1324473856f0b7e1a443478bdd046a11745fc8b4c91cf161c6eb806301fe04d40c893911bb613246ef8de70ab2154435e84d50ac60f7c199832f11ce07ec5a68bdd0bee4f1c0c08ace91cf06441f645878322018c07f81352722161c472c3ed11c315642a886bd09aa158c1ef81fb0f672db41e98cd883f7238447481fa8b0f018c0c880ff026a4e447078dff099215642a886bd09aa158c1ef83ed03f62db466f43ed8d7a0ca419082b28323018c07f87490e8a18b4347845d0ae216bc2e081911c1237c450c93648323158c2a880ff00c618b42b883df0b7e17043a5855909b606441f68ddf1a96375c5ee84cf180e2d34402819716810fb62ac855109b6158c1ef855f0e921d1407f862d0d1e1a4412c8491026a1d1c199832f0f661964a268a1703ea0e640c083ed1aae37e4a1a84cf03f50fb61f6899b0bee161a3d9c74901fe1d1434882350f662fdc1f68aa31c2e1bf470d47b3900a0f4c09f8dfb0da32a9c3d943ed8ab2154426d874b17ee2a8c1f685f90d82301a0c8c0ff00c618b43a487450d1e154434885710ab2170426d85af08ba08d46f38e191bfe20040c88b4d27da1fc43d583570b0a04f20fdc7470e8a239a0c8c5bf1c4637fc3a587490e8e06440fa86591c5a1bf49ca8af50b9630ba031c1350e96158c2ac8551065e) (ReplayFast.packedGroup 6 0x1d1439947138e8a1cc2368c7470e311b363a387168d8f1d1c38a430d8e8e1c4a16ac2d506191b1618b87e30d2f21ec3db45878df61bda15ac3170a920ad43f443e989960eb21f1c36b06a90d463ef8316866b08fc07641fb862e1fac3f4419382b226c2076c569107a210444388530f561f3409e812703dd03ae23486c6815b15a49aa885081430fa42a783e280c703fc05080ad0c564ef40768df1014202b403187470ac61544197832907be064c3a9944f1ae2368c07585bf1126378c6f5822b041a1bf466b8b6d16bd064e0768de70e9202b407f8745014218ac348823500c61d2c6c680eb0b7e169c6f1815302071b4409e40ed815a028403180ed08ba040c3a9944f01d616bc2df889315d60ca4197822b0ac615441ef87471c6636bc66f8d7b1c4638b41068b6d0dfa2d7a081c749015a03fc3a280a10c561a4411a806301da11743a580eb0b7e16942d3836b02a601846cb8d8f1b2a0f4c1ac87f1110e2b6a075c0a1015a03fc54e40ad814203fc55380ac81c70ec49ca40c78b7216c46fd40ad80c61d1419a85630aa20ccc05683e7018e335c6f38df11bda1c7c3a7807516da038c48a40c78aa2158c1f380a1066a156419483510ade16fc06381030d2e028c0cc819309b6216c07583cb16da07ec2c346978ab2154450940c78d8a0cbc1908265018d0d4605686c50aa2158c1f3832f0642040c13286970f661b3422e80630ea6028407f874b0e920ca419085a50b4e1d3c2b889f506d61094211835106960acc3f883af03f6221c70488070f7b16e41d446cd80c60cd42af8551065e0c843a7810d17491a5e2a8856307ce337c5b680630ea635ec6ff8daf014215642a8832f0652224c1158e2d041a136c4008b5c8207154403180ad01fe0cd42af832f0642031c0a781730192040a087c5b712f1031e03180ad0aa2158c1f383350abe0c8424a810f0d9a1ecc52f8e3b1c0a34c42db8a3914de0cd42af832f0d2e0244049874f018e251a366c5510ac60f9c7178cdf16da297a362c063015a1d4c05080ff0e961d2419783290c66169c3a789f51336513460940ad8e8a158c2a88333064202b46f38df11bda363438f83df19ae07045b681b7166502b603180ff0e961d2405685af0b4a0dac3628a0f16da1e2a362c5590aa2136c05680a101fe1d24031874b0b4e054c2d2836b0ade158c2a883df0e8a10bc22e86c5046a01846cd8d9f1b2e363c69f8ccf172e1ef2362c0ad0ade066410245879c1235a442e8cc2815b158c2a883df015a283c5b6858700c60644190832f04c61b3407f8a5f1b362f7c9e246978e8e04a45c186c116f9161e190832f04c61b12221c1bb10ae0fb645087c6815b27ac050c7470e8a15642a880a10b8202b43148bba815b02840568ded0b822e546d1855f0aa2123c2b183df169a335a056c5510ab2135c22180a10b822e5455187b30ac615441ef80630abe123c07f874b0e921d1c3a2833506421bd414b810d146e169c3a780ad046a050449f83ed0b72161c9c58da68b0f11a44f840ad866a157c19780c90159110e050844303da3632221c0a10d7a161c54440a195d2028440680630ea603fc199832f06520c8441f825f029e05cc58b80ff0e92018c3a580a10e8a203441f825f0b4a0dac3a9869708ba110c2ac855109aa158c1f38acf032222243d9881c91130ca4197822b1b5e383c6ff8cdf1c5a35ec26483d5041a2d7241fc5590aa213542b180a107ce2b3c03180ff0e961d243a2855f065e0c8424882d90b4a169c1b5826f107e38cc70a8d350f6611ac49f483f8e921d142af855109220b642b183e7159e20fc3d9893f03f60d5414b87f1110e1f2c4448da708d6346a41fcdff19be2bec5ba480d80c620fc7198d9f19c61ecc406483f8642028456780630652238441f4889846a07ca41fc1911b2e383c6ff84c9107e11744dc483f81fe1d2c3a4874505b208d42d38153136102860508a19141a20fa050c0a1107e24f450c483f8ab2154426a855f091e23c4717480d836e300a050c321066607042a8856307ce157c24780a11c662e343d9893e814315642a884d506420ccc0e0856307ce157c24780a111e22b52362cd9f1b6a38ec11f88e6814315642a884d50ac60f7c2af848f136627042db80a10ad10fb670284691be9028641e88870f5602840fd8b53100a0f4c09f8b551c09028641f886d1112210c415880d0b6e0a5c5a986db0e3e4d3c70240638142379c1f686c50e8a17043a3862f1bae16e45ca8da30de20a5c0318d8d271608d448546c5814237c41f680631b1a03fc3a4874519ae2394a27862b1b461a4411a8de70b6e1b146eb48e58142335c2a8856307ce379c6f883ed1bda1c7c5b68ddf0e921d142b1855f182a239434e8399289a37aa1f6c0a11bbe1d2c2b185590aa20f9c66b83ed0b8216fc6f88bdd09aa2db459f8c0687db018c0508d8d01fe1d243a2855f0aa22cac1f6862911d21a421f6cb2b0142335c2a8856307ce0fb46d1855f1bda123c5a6cde70e8e1d146eb8b6d0b72297c2b4823510864e2c4158297101a1bd4596c4bd07592cae0508ae999ae376c6f38df10b6e15a4421882b101a379c2db8dd716da13241d648e984be2e3a1f6c0a11bce018c6c685630aa22bdca278df11bda1c7c1f38cd71be2376c3a285590aa2375c26a8b6d09923032050c0ff0e921d141f680a10c56))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc592487d95de21f456f4aef900a1d2c3a28aef0bf22bc26a5c2890d711ede08c87c70f6e1d743c3806b061e02ea6a3c07300e2078c01b4d3f89ee136a69ac1db0c350bf617e810c9a6300bc14880c89a5712c425483609a3b0e041a44d1b9d76000c8704d198746153c2494d1780223c5a56ac60d15a9343e1e983a89a0f11a41ac4d05983607ba681c2f704c933f66928d23066d33e625780c899eb1c1c678c1b50a0d33b6236841a99cf04c411a8b8c982b05f41c68c15025e0d940f08b7e99c708fc09e4ce1840e4e3266fc34b19b710c43234cd7833a4f62668c12d199f0c94195822c999b0b4c1164ccb848207ca663c2cf03aa0cda661c167025d32ce37d8c9899631be437884fb17f132be6588caf066d32a66a98d51066d328634e858e993b08fc0f74c998d3a190a64ac385030d23c6318821f11e1324625a80c4991b078430d4c8b840e04c2643d39f27124fac9a98c7d847e316609e815318b131ce597856910121ea45ef4c6782fa04c244ac469112931665c68130986715dc6194c53a36a004485a4c4da07600447ec4c458e02139c15a4c3d87aa0ea261dcea3000642ea599c46d166530e62348356986f100c1b24c3382d20532275c4eb0e4d30c61458186985b2cbc2b48809279e0ea420d83d108ba0d8a615c223040130a62658b2f0ad220249e78882984f05ec112c2250261308e00890e2983f102c3504c1582fa0e342d4483f965e15a4404883e982739a40018fde981f0f4c5f34c07897a2e5422e9350980b2cbc40483d30ad220fe3d4883e8713120c4ae836708020d9c5ca83891761300e0088e7c980318bc216842b08e62ec25ffc6f70de20bec2514bfd8df21bbc166871a97f30b4c38d4bf785121ada5f2cbe524c52fa600890d697cb003c89a4bdf87aa20fa5eec01304d7003c882426784d60c6c133483f907e0d525eac29727412f36120938a978f113c1a44bc582b604f25ddc2930d6d2ed6007911a9767003c72f4bb189a2134c2b34bad87060d1a5d2c3af0fa52e8637b871b06321cc25cec84b16f12e5e227834a972b18bc2174b8f8aee2e3a51ac3d514692e3e0b8824b029d2e3610381ee97030f4c5bb4b7f8806186a5bec3ad16f71df420e4b758e3a19c25b8c00f000a3a125b6c60d0b192d6e0098b5a96bf479c21b90b896bb10dc20d48678996219a5adc00f22012d561208a12969b0e5c1a44b3f80224362599c24501352cae00790e0962f0e141a44afb86fe0d9237ac57507060d92379c6f50ade1bca575c7f726a12ba61ff8346951315d45444adb87a60d4a56ac69d0b112b3e00890cc9547091409f4871908621c254ec6310ae12a261c18366912b1fdc44a834908622522537c7f706ad297e1d88b7694730d241a384a909fe159a51bc5a90b4a0a4c50cc4ad0d6d284e10681ee941f0dac506c431069127d600890b293e346a44f5c00f218127061ba835693670ebc4cdc431069525e611a8153029d253e34e86449293210c2b4493f87aa4dbc1d4493d868e0d2c1b5843106ae24566a1841a9217075409748f1854e080a474c22502ca04c2473c3d116ed23960f780830835238610781ee91431b742b8489586d60d5a449c2070cb522269178011219d221e91f801121a5220e41983ad10f711741e8836890db132c1b2836707a21174433c3ad0efa20ca432c2d70e35217e21b820f18bd21761b583d106c9216e311870f0ded215e1d784310689214e31882550409214634e884da7d621ac33748499ee6002487448478ebe229a416c2971059210e9e7841a90834db41d4483f875220f61b58139875e0d1a040c087010207bc09c809890730e140194837876a0ea241ac7d1101d20ce265841e90630f541ac482f96321f1a416c671083e1c7425e86f8905716e49b3476187f61d8207ec11701f91e8608a87a090271cfc6784811822a4fe21cdc7450735142641a85088ee312843b843b78e7e0eda406c7411ad5200e3a1943690031d244a7426f850a09ba3f5c74928511a9e3a086a68d4b1d04352469f8e821a7a072c11501c9039e08a80e68e4b1cf439247278e7a1c9a391c73d0e451a8e3a086a28e0b1cfc382406d823201b2034c11900d1184e3a186128177045c05d40b7822e02da05ac117016902e608b80b88e0f1cfc383470b8e7e1c2a381c73f0e051c2639f87088c1f1d0c30747db8fd61f6a3eec83710051e8e41b87a28fa31f743e847818fba1e023cac82b0f291dfe415877e8fff217c40947f190f61ffa3f4c89510211f9e42988668f27214c3c9477790a61dda3f2c86d10991f8e44388488fbf220c43247cd9106211a2b4c8430ad1152641c85488f8f20cc2a447b7906215223d9c82f0a911eae4168548862f1f9c18b473b8fca0c5a080c113020101ae08c806a820b044c08243f987f21cea251c745094510ee3a3843a8ef31d24a1246a182421a82222c121088901de08c80768e9f1d0c6bf473981fe2fa2349c4b10d251cde14589488e6b101c3bc473385165072038c12100e101be090806e80eb048403a4073824201ca085c11b021518763a5861c8c371d2c30d46198e96186230bc74b0c2d032608f80c88187047c06140c5823e031238dc7470e351aee3a486ba8e631d1439c46b98e921ae235bc7490d6d1ad63a486b48d671d24359410d8236043238cc7450e6d1c5e3a287348e2b) (ReplayFast.packedGroup 6 0x107a237c4c9137107e6336819190de4e7a02dc0631af200b43a3874b0ade03fc02d814d0bd6158c2a88333065e06ac0c483850c6902c69cd81ee80b71d2c3a3856f0bd2158c2ac83c70162016c318819080b702c402d8629032307e42dc81911c1107e62af874b0e8e15bc4e4405b8e8e1d2c2b785e900c600b40fc80b100b620141d78749065e0c84131846f0bf217fc27085f31b4a363c6fc823f0d3a2e622f9c0b100c61d1c3a5856f0bd20ebc02d81f9005a11bc40285ff16ed157e3a3874b0ade17a4058805b100a21e2237c32f0642098c4028049124204a42fa846f09c32ddc702446f81fe1a742b4939f27d64dec43787e30cd611741b3836b0b1e04dc1d48d8e83f335ec058806303f211bc2af802d09c1157e3108627118225446e844e180c607e4313846f17d61884312862300b602c43a587470ade17ac03385590aa213546bf84e10bf21d2c199832f150e1c7c6cd8e05026e132456681ab030113863a585630aa20f949eb446f816235ec03184e1005a11ba270c8c100cd11be07f8063029a1d2c3a3856f0bd617a43a484e083f302c402d88050e8e1d2c2b785e9075e35dc701405b8e961d1c2b785eb00c603fc3a4874503f205440a6882b005a016c024802916a2019c2378e1b0be6284202dc05b0e8e1d2c2b785e91056018c01680ff03f205342f587490abe138634283850686138432f468581fe158c2a8863587ca0d922afc82b00c603fc2af85590be60d9c1a4842308b117ce4158cbd00c60e145c8405b905603fc03181f9029a05443a587470ade17ac2f487490c6e016c31686850e660d9c1a185f3169e2c0431e8b368be723e431a405b8c6e1d1c3a5856f0bd220ac03180ff03f2054405887490abe154402d85f30c6607dc12a8d7f09260d9c1a18d11086e361231acd81166917ce07f85630aa20cbc19082650c6a0f944ae405b8c6e1d1c3a5856f0bd220ac03180ff03f2054411a814d016217ac31786310e6617cc7028db30b724e2c14b805a8be700b43a587490e8e25c45a58b4f160217cc331869d0c7a15a44218e0a92e300b41d7874911f225c434e863b1bf2382c57e85b9068630b24b8c74911f203fc3a58b49166a17cc1a1939f06ce21bc22e866e91f318e4545482b80c603fc0fc814d1af602c43a587470ade17ac3a4855f0ab220ac4608dcf11f2374438f89711ba62d3c317863108aa1ccc59a8a8b8c7e2bfa47ccdcf005618a43168dd311f236824b8c8c11b9e03fc3a587490d3a371c2d28753071a35b40028c629183188c3108dd30e3e3742415c0ff00c607e40a681511af61d2c3a3856f0bd61d243a2802916a211bc0338dce88df18dc31d8b0303ee1cca0fccd7b00c61d243a2855f0ab211bc0148b51105607e401586211516018c3a285590aa200b426a8b4726fe00b43a4874516a20124199832f118107e63a4874508de2d440248d7b00c60ccc19781f91ba200b44608e1c83f320ac3a4874508de2d440248d7b00c60ccc1978af1005a07e449088c18b0616045498c95163d07e63a285590aa2189c31984d5168e07e44b88e1083f31d243a28b51005218ec34e8b031c4207e44604af18e921d145a880290abe15644a886270c662a2e6e78455167125466c5832f0642098c5cf8da0905711bc6bd832f064218a4318882b04c6362c6d08b9f1ba111be6bd80b10e961d243a3855f0ab20cbc190846f0c4618bc314863104c620ac6c58da11ba211546e7823f16122c3c31c8b1090571d1c3a5856f0bd2018c01686290c4602c41d7882b03da3662415c1ed1b36364c4a88d8e88df35ec05887470e9615bc2f483af00c611bc31686271056374c71d8e37005a382471089518b721a745788b76905702c4237862d0c6635fc2ac85510b6e1c7c70284d5099215a49bd882a88df018c07f846f17d625445a048f99b8615642a88dbf09aa13246b4446f9af602c4031874b0e921d1c2378b4308ba12342418a8b161e2c3458885f711f22c1c6e9835b005a361c5824b4380c603fc5a0c5630aa20f941b44a8b81621d1c03185590aa2117424684831afe2a1c38f88f91c0a13542648b44950f367c71d823f1b6923e60588d7f0e9615642a886c109aa107c6908b4088df35ec05887470e96018c3a487450ab21544237802b0c420b6447c8d2f15162a1c5a586c109aa2d02543ca8b08ba03fc3a587490e8e17dc5438b4f16620d6c2d28b1d0b02364c692823d1b552a1e3a485590aa21b0454384d5168534be6d88d2f047a3662543c6c10c722a1c6d384191a434f3c6b84a878d823594690823d1b2123e607f874b0e921d1c5878b0d162217dc583835b0b4a2c142c08e211c16386c6d586c11ac911be3a587490e8e157c2a888f9161e2c44543871f08de374c2498423289a354c5844a8791f238ec6d98a871b35361e2c08e2096132e1c2fc8b0892a31a144a884830c69361659a8b371b0318ec57e4d7f9c261c7c70a4d7b867235e63a3874b0ade50f42f44d778b722dda688cd150e3e34426b8c5f30ad135ae24682d89ad31d243a38745168e2d0c5a28d658d864f4a4a8c55f0aa20cbc19082650c66124a058ccb9016225426b0d3eb0fc6163a6aec3d30b721e2a6abd3e70751354e31c8e3690fb1d2c3a2887c9aa307d409948a596322292592c16702992bc6402874b0e921d145a485f716a12bbe2de881495bf)) (q (ReplayFast.packedGroup 6 0x3fe9e7886880cf163466b85d280b7059c0a7404982a604c2014c05b0ac615641e5802900ce0f14024874b0e8e1d142b185590aa22c3c26b86f3031e0654115935f07ca03fc43e87750b9a172c60843c580b622121bcc43727990d0621b820f16c50cce28e82ed113d0cbe9f587e316d90ca64c8808d12650c864c2808f1255018e4f98a6901962e9a014c02900c634520dcc97f145e033c51641298842135a07fc80515ba1d2c4028ade80c700a403180030022320c3e98dd2818f11b44a4406780b603fc0148e2b00ce2a9c706406780b604a403380c70ad24f3c4198d5880cf018c07f845d168100b63f1886b0b1e25e4337402b8c524ef2014c05b00c600a4016806700c600a401681290f1e0d042b1855900b6018c014802d078a1af42a8802b09b61d32015c02b0682158c2ac805b00c600a401683c500921d2c3a3833306421b045f985f903822c9a015c3410ac6156402d8063005200b41e280490e3e1d2c07f87490b4a0e343a9802b15e235b2024c049037108ae3a5874709aa2b9c57a85c715e500ae34280290ea60d042b1855900b6018c01683c502520cbc19485f30e9a0ec45d5802b289e0de46d087391b9e08ac1068a8a8e9b1d2c0dc878d11922fb40c585f916451a160318029005a1d2c07f87490b4a0e3409484c90d0a00ac63780071b851a160318029005a2e222f9c5590d7a154426d44d5833a1d2c3a393570f190d060318029005a1d2c07f87490b4a0e342f940678e9603fc3a485a5071a506463a402980b600a4711806309aa00ac02d80291c4e1d3409487490e8a158c2ac83330e3e0f2c0338cb5037238943c7869d0fa601d463a892300ba3372014c06309aa00ac3428415025216ec3a4874700520d044888e35076218945a4865686831d341a0860d17510d0601484d50d0a04a42dd87490e8e38b4a2686250cae372c21883b1068100a637e802900c61354015874d025216ec477860d165e1f942e783b5108523be03184d50e9a105409485bb0d7a15642a88b390d3a4e7c3f38c990c8210c49ea8daf0f7f18cc5b4474d80c61354015805b1c2e38743df8e1b0dfa1d3401447bf80c613540158e1d00b6385c09485630ab251341e28dc7076206e43a6c71f1c311ce607f87490e8e1efa26ac1290b76135439c812900b6158c2ac83cb26f21e3c4cd93cc8e7316ec02d8333065e0ca41908e0d275a32ba26ac05b0ac615641e581290e961d1c199832f06520c842648e0b1c1a32bc1da81b90d822fcc3068e0e86f3016c70683b11b8507b61e98d5682bb08f40f7412980c6016c2b1855909aa36fc09483cb0fa504a66ff81ed1bf21a1402d8dfb160204a407f8c6b06f236949cf8b7927121f345b6815302ba053c6738d7286f331ac39c8e0309aa36fca2681ed1bf21a1402d8dfb160204a407f8333065e513c3138a171c0a35cc0c4815d029e0de46b047399bfe016c6fd81ed1bf218343428b01025203fc9cf8b7927121f345b6858902a6057434e814f1ae6381411a944f02622e346d244d5801a32b21bccdf5273e4e2411a81290e921d1c34e8e030cae19642188207129207bc2368b911b4907b60948753005a0de2056c0ad0a0504a66c7812903da3822094c7391b4a018c6c7832f064213540158e0504c608fc09444d580c6336439c874d1b4a363c07f85630aa20cbc1908dff07ca06dc1b484d50f4f123413144d58ab21af42a884d50f4e381411f8c168f4f1d243a28d6a8e9b369435e8d8f0ab2154419783211a3e098411e812909aa23bc14b81f30f964d4c9db8dfe825304a4031802b12e2381239cc0631b1e03fc2b18551065e0c8457b8e090e7200ac7028dff07ca1c7c4ae8d1f04d22f3a39cc74d1732156457b855109aa382402d8dfb0e8e1d14190810d1a9e2d4c3d38c350a7a2e7437e86c30e72380a5cecbc30196281a5cccaf71c12016c6fd85b3052e2d4c39c8e0315631bf455886d88e732bdc70480630c4e1ce47028ae11bfd1e9e02d8dfb0e961d1c53e8a810dfa17247018a2f142e1e9a3a6c55915ee154426a8e0919b2016c6fd80ff0e961d1c190810b1a3e2e646a78b5301e229f454086fd0b92380c51786270e992e662ac8af70aa2135470487470e8a353c5a980f115062a043618a549723095468f4b6b890610ba5b4c4db085923263a381b917e21b0c4644b67899e4de23c6c74b0e8e1e323c7c333065e0ca41908b67076a1e3c1d88b6780b637241d98cb496a30954052466b89961072063c05b0b6a031c7114191832219aa5a7d38903dd2d262188340809301242e38028968f4f049db49b988da26e25a2ca53148602444a04a5d8d8229722f9c5f31b952d0e2da8b76967338bc0158e0e966b0f546ab4b1f8b6a2e02588c46912912076331881c961f03fc553484d84822132586c1b727dd2c263308724960f11641a44b0382ce00da580c5b50b6237fa342c36b0d0a018a335c71f0cd517565ce85d495ff1f7c5bc4afd82b204ea578c00718b92a2e3a487470e8a2d9c5b48d6516d50d066528340950f054c6454a118c6608d410243799ae6004c6df405b80b616fc0c68378939302b408749718e3e37fa4a8c91506b124861b7878a91f31a7433548c18f520d52421ccb90e3e32fa415c433129118d60db813a80b7016c07f85ff8b7e15c22fac3b316ed17ce0038c788abf06d43d944e18992) (q (ReplayFast.packedGroup 6 0x370c6408023004227b42d189a69b87048408f8dbf0b4600c26dfc121023e00ca6dcc553063e1cc437d811b023a264c40e86bf023e19cc33e867b13a202a40468d331b6b170437b46bf8aa60c7c35e87190d7d36c6090811b119e074c52b4bb98236047452c80cd13cd0f1608d811d078924b608d811d023e24b40668940929b01dc06c80b690ef28140658a7e908f032c27a8a80903b046c08e811f129a032c49a46bf8ab60c9c35e86d10242046c08e85650a7a36b46d588fb1b621afc0e581d310ee32345df46bf823a278c2ad83270d7a1b445e184f5058e046c52a851d05da047c4b5812111f61cf408885650662211c18b81fb1152220439486611b6a2efc30f857f0d7e2f042ce8ba307f6129415a46bf823a278c2ad83270d7a1b445e184f50d7e046c52a851d023e25ac09088fb0e7a044433184a717721d7c35383fb07e61bf45d1881d175e0d6c6f04db5822207ec431811f12d6048447d8561065a0ff466382b50afe129c35c8bc0908f046c52a851d05da047c4b5812111f61cf42b0832d022209f4139828104f22a845b98bc116b236cc5df83fd1b6a1ae40ef86610d022edc3948bb9092e211a6dac57f0b4611845d18861094a1d7a6d9c5650662167c30f4db18ab60c9c35e86d10236047429e8dad1b56154c2b283310c362efc2fb8daf87ca2eba6d6c11b023a1b3c36184d49b57046c08e86c1078b0f1452d4da78aa615941f24da5850609a256dc46916b908de2dc829f099e2b6438f823690830f4c1a4834b06d60ebc4208ada9b470bfc0e08da18af61cc242dc4f910b5367e152820297d736445f54d9b86de29ba6ccc28d1b2f12d40644d95893e18e435141df851e194c35d407583be01d26c9c45108a60cda3b2c3d7036e1d926c8c36708020da26c7c0f1012936363148d8b8b7a1be26c3c5bd0c461c3437b4d85880618726c0c38506cd35fe11186270cb9042e1778133021604c26bdc435083935e62d88b789ae71404282834a9adb4a142d892869ad715d41c185a887c70f8c1a34d698b6e15a23d3c32d02360c7c08f80a50f4e029a6b2c5b727dd1d5637e87549ab311ac11e885e9aaf0dac0194d53871a06023f0c11b023e1f826a7c6a90cb1175637e85d49a630d5c6a44d2f8f0e5122692c2c70e0d34862b085530af615f424a4d1f8d5216aa68ac121023e054c010803918951ba637487189a230ddc1b78c649a1f0a1c0a74cf585160a0c0a7412989ee147c0944ce7871a0d92324c5a70b5212dc14786490d6e18b4116440f806200dc20786a099bb235404688b899b300dc01884ab081e0cda66bc5b91a1d331e0e983fd08c132fe14084a7017232f6a21806a997312ac2474cb580960ba40824caf850a075c0a08186995b0a0435140a38c66028c102847f94560bcc086847f1959028e31982f901460434656c525085d3296266841c992b15bc2b58151029e080410282f103ae0a2c1108230990712c4254836698f31a6434884770d7531d62a5855707c906be0d781ad046131be169843a84ff0d6c13f834709fe0d2261bcb23186e1872635c57d110a0da425583a298c715dc2d44c5d8af6507a61ac25b02a130b6235841a982f077c0974c158aee053a600c1670aee30cc0988cc317e7053c17b828300512fc6581828d02612c0e018844516052fb6363871b0a9613ec39886f897d70e8c1b34bcf860214c40864bb189f61b425d5c6d10cb92ea60df8230973f05a4097818d18652e660d585ec972315d40be812f035630525c6c57300552e260ec807296fb148c375871696d312dc259834896c71bcc37c86230e3509fe13f8527069212a419b44658a3e11922f7c1ab0bdd2d4e29582fc96a31bf43234b4989922df25a0c55f0e0d2ce6099828b025d03fe20e80ff129d2c9e0bc81309647103430e4b0f85a621f2580c16715ef04bc167813095eb12340554af382d204ba43dc5bf03520c9418c819b026604bc0e082d302d221ea1e6c3ff07c90f261e6855707912bc625686ba95cf14b438c4adf8522029256ec57d02a1266e264899a951712e46984a398b460622517c2d7046128b60b9814c88cb12ac2324a1787ae0eb24cdc3ad0efb1df420f497f9a9619dc2b8410b850a0b2a051c2f9014614ac085497985f214bc05083e5021615f420080a306cd1d961d6876500b125c62b581508597077416582308db7133c36d493382d215dc2d549238242047c491492b8236047c5a8492382ce00c22e9c5790ba52446319842a91df0b4c2f0843b069523262f585ed05a61414366489f8806076c30e48858afa0d9243ec56b10f717bc434c5eb1087102430e48058a5604223f5c09b06b21e3e3c087f88f1b18c41014775844607fa3a9c63104011d365fb86770cfe25a23a5c4ad0d71150e29c85410a861b0c1708cf48e931214315842a83430a4c3f5406580ca068213dc27b0c761a8a3a3c2d70bce1b423a2c4bb052a032239cc4ab097202aa342c627044207fa2c9c5f30ae2164c30e45f38bb2186a2e9c48d06d1173627c84ff0859172e9ef826d00b221ec04d417182e209340a740298052331a1c4c029071116360148a388acf00a4600456380522ec2232c02908c909fe014827e882f00a420b43378052159a118c029066d08be1188323045d156633486088aa32bfc32144d5973a2a021e2c0cd13d108ae21882070c8d) (ReplayFast.packedGroup 6 0xad418b80dd01c20274a1c807701e202da07dc1d301f50cce0e984a705020b1c19980fb81f603e407a8317013a50e44a64333858e13d41fe81d3094e0a0415a854901ee03cc41d807701b203f213dca39020e047c4b5811d13c6048447d811b14aa1afc2b0832d02220c9c2ad8a7f04f609f4139827915422dcc5ac8db30cfa2efc29e83fd0a3a2d0438d86b703422e743308ba309ea12941994b41823e25ac08e89e30236295408886370ca619445db8b9d09de12845a04a39820e159419887430a7f186c5df427b820e331c53f827b023e25ac08e89e3024223ec08d8a550d7e15841968111064e156c19883170a0e5124a1c87d7036a1a5c5d18a39154200843b88bb70a7e1c6c35d8b9d0afe167427a83b702c22efc09185c903622b8a51cc107198e29fc13d812111f61afc6d98a3907fa2efa663c11b14aa047417682e50a7a19f45b94a7f823a041c4f1811b14aa0c9c2ad82bf058e2d646638b9c9473047c4b5811d13c6048447d811b14aa158408883170a0e50e40da87d71746068429f8bb709de128403e82b501ea02da3ebd439013a12946ca453f8c6e193c5ce84f50e0d09ee09088fb039e074c5508db3177d041e35f81210236044408e881d04f6032c15d88d7020e14d42a085390942126c25284a714ee29ec5308a7f0a7e19ec29e86a50f7207ec0e781d3144a36a453e47b98ac2046c13e8279144a290432981a08d4b1584196811b1152227439286610d6e18dc32787d68cf7154c18f867b0e6114fe08d811d05ba0b8452382a18cfa14f2083c11b04f6032c09088d7057620741968111023a0c9c1508a250042073c13e86a50a7a1c8c53e874307fa281c16e8a470cfa29fc2c187b9288a01b403d876f1482041c34b86a7010a18dc29f47b984fa073c010811b023a0c9c198804101b206e405d81b10f12048c3dc8084940f09f40e78021062e34bc04e8a388d4b207413e81210236032c46b81cf00420aec088856506621cf41708d2f062e036404e806d07fa1a92150c11b04f6032c09088d7103a1afc088811d064e156c50382a1060609cc1408279148e29fc5208db314fa0ff433e853d0e4219843408a7b0a2a1c94453875f108e331e328871a8e43046c08e80cb0cfa14f409088d707fa0aec2b0832d022210e435c8bf7108e2a04379857f0c6e38e4383889911362c643af8721198d19f62a9831f0cfa1cc2150c27b0196046c08e82a105ba0b84523853d1b8e36e62a9831f1b71371e2a983270ab60c7c368871b0dbe1cc434488149b731cc438c86291b690a8613d80cb0242046c46b856506620a840e986a58c3629f2150c27b0196281c090811b11ae0aec40e86bf0ac204440fd9449062e22743c3809d1b2a29843528a41054229fc0d086370ca2211c3ebc70715010a8613d80cb02361a94520881d0242235c0888a07057651243c38317013a36545308da914fa0d443eb81fb113a0c9c2ad82a10e3619543998a768d4b044413d80cb140e0aeca248787103a01ec35280ba8e6701f400b80ba854309ec15d80cb0d7e046c08e884715020edc383863b0b9218dc52081b90e6607a41504da98aca0cc42d0861e9b2b008c1fd8c43817628e606c806c940f046c3a1874114fa36cc53f46a584f6046c065881d0242005c46b427b903a0cb4090811b02220474193855b0662264c46182df04f6281c38d86370d4a194432789c713fa0adc13c80830942310c69789a71b66280c0e994490f0e508405d821b002a008c0918a3913d934be01081cf140b34bc05d46a58ab60c9c08e827b140e1c6c08d899305be20742b28331140a1a9430f8a031b72365415c82b7053226bc4e38dc7134e160c6d482230361371e193833127c1365608e81211186074c25382810e8218dc2a98111063e07ec4408d949b73047413d8a070ab60c9c37fc6d10e36188c27546a58ab60c9c368871b0c460ee4275c5c10df10ee62a9831f0dbe209c398427b823604744c982df0242230c40e8565057a36e45028281094e09ec352857f07721bec37984a705021cfc2a98111063e07ec44084ea8d4b1bec14084a704f61bcc39f811d0242230c2a981110aca0cc418f861f1406074c0fd831711020274a1c86ff09d713ac35246ff913a047419885650c3e280c37d86f30d7e046c2ad858113da1bfc38287090c7213c44fe83bb00c51bfe08e83310aca187c50188810242230c1fe84a705021cfc08d899302221bfc2a480f901ea01dc00480b68dff129c2a9831f0dfe365665684eb8cc21cc213dc73f023a0484461811b13261afc2a981110aca0cc418f8e2904f61c5c29e851d1b2a15fc30f8a0303a618342754d95823604744c9851d0e7e048446181110e46280c0e983fd03f60ad444086ff0d4d1c8e2b283310c3509ee39f811d0242230c08885650cc209ec2bf86a5110207ec1dcc1cb03a626bc6468a0284f7198435f8e290e7e047409088c30ac2046c08885650ab60cc430f8e1f140618340e985810b06171c2e481fb13da269c03189af1152220439186a31b2a09ec29e863713fa271c399834308aa18b4102868b077136e615e873f0df6046c08e899305be0484461881d0d7e158419681110aca0cc46dc86f30a7a38a46e3861f0d721aec70f8a030cc218dc30681d30e46228c45481b503f61c1c13c84ed138e372632989fc9b8f1afc08e81211186)))) (q (q (ReplayFast.packedGroup 6 0x2364021899c8e470cc418f81c103351afe6a68d5b0b721afc5bb46a38fb622722a1c107192616fc2a181b30d45150e6648d5b0e46150c6b1863f1acd1c8e1eb8d4c8c7f16dc4e445438aa60c7c6ad87190a86369c31f46ff9ae2181a31fcc931ace353431f86bf87ae332231fc107024204744878c0d175e27e436180410086302c57685e717c5150e6648d670aa60c7c38c86bf020e324c2df8121064e156c19881c10af61e5c366854300ba315c491863e8d7f041c64985bf0d47066c34bc1ab0c7f002c69c46058c56120421745d5840a15c421782551a41171e38f86708877080c21d842c8a87150c36486c111fd150e47e86cf124914362a9831f0e31041e0838c930012041c67444c58d521692261c6a90b4d0f3e427860487771df41d543b989924de2182c5b30ba90b0638c827b84f61b243618a8284f7297452a410782360474083827b01a2033c3918995023e249c2a9831f060a15ac1dc82c10e621a1c4138689015226444c280911a52349c3068d2285830ee431b83050ad60b0408e810704f60344090811b019e22f4391899507fa074c3a1811f124e1afc08883270ab614f45b182e10da238a471889990c1a139c15e87071c3e226c44e85770aea1d7c0fd8d9d1bde126c252827d04e601821dcc3050ada15ac160811d020e09ec06881210236033c45e8723132a0ff40e98743023e249c35f8561065a0c9c2ad871b0772266437b853d09ce0af47148e3105c218341e78e1f094e15cc35b8996860b0b0408e810704f60344090811b019e22f4391899507fa074c3a1811f124e1afc19385650ab60c1438d899909ce0af41dc853d0de60b8471485c713160f3c25084a5131e0eec4c443cf8236047c08e89270ac204443d582b50faa09cc1408725130a265c3308bf68773156c193871b1b710c16160811d020e09ec06881210236033c45e8723132a0ff40e98743023e249c35f81110c6e0c144cc84e7057a1c1c44d875f0942126c253898f1322265c329867b130614f413c8542860b156c19386d10d46156c19386d10c461b7c2b842c1820e09ec068811d0236033c2a9831f0a16143c26284c30a1a264429e8305131909ee090811b0aca0cc413d88cf05820ff430d8a5685831594198861b020e24b41608bb9094e044408d811d04f6261c27483b9079e14f42878696879f041c49682c11772129c14083b90236047413d898709d2048446781110aca0cc41e785490c3618fa34bc54905020484467863f9b62005c2e4d3fb1076310a1e7c107023609ec28584c5098614345298a4f0aa60c7c182c7310aa615941ef84811be50b061dc811b04f6041c08e85c905820c14285850f14a619ec29e43b9823609ec35f811d064e15942ad83310e861cf439f8c4914ae14f452d861f07721c6a160c11b04f604744c38107125a158419684a1093612945288a53149619ec29e83cf1b6218fc34b86b90d76077c340864f147a290c1e282c100f609e417388108d2f0f3c6d8811b14ae172409088cf06620c7c2bf85a31436008413e806d0ede027434b886102be118409a85f9038228c231fc11b0242233c08e89870aca156c02183bb14990f3e2b28331079d172608d8121119e159419883fd07f6295c52583cf8b3a187a182c1070236047413d898709d20484467892d02221594198875f0a92226c3dd883b27f60c1452b861f1b66167450d8a4b039e09f46ca4305820e046c08e827b130e13a409088cf125a1afc2b0832d064e15942ad860b03a60c1431b871b0d761adc1e2857f0ae60edc2e385c9149a06e431f8a51079e28f413c8d950776292a1e7c3270aca156c19881b1079e04ac1a185a88c7f046c09088cf064e0cc431f8a3d0362048c0958a1b004209f40b0430582360484467811d130e0c9c2ad8d2514b61c6c327865114a228f413c873284f70c142ad83270dfe09ea351c5c116c509ee090811d020e033445f872313ca0ff40e9811b060a14f439e827b0a2224b435f8111078a1bcc2738e291c62183470f86a317720a0425382b50ebe1c0443f86a68d47048408e88bf1b863204011802113b2168c4d04305823a041c066856506620c1430d89e48a7f005c0354305820e033408e8737136e09ec09088bf0a2224b42a983270ab60c7c39887190a7e19843148bb9094e1a8c27389e90e361b7c31b8305195a1a1c344887513c22734a08809319691cde13d8107019a154c08e8331063e1cc438c86610c5214fc5dc86a309ce27a436f8da306091a8e083892d094e0a04090811d019a22fc1fe87430a220444193855b0ebe21fc35186370e3636d229fc553063e1cc4090811d019a22fc1fe81d30e861444496832d02360444193855b0662047c33e867b139a02a44f0808d04e6349c24d8d290c1a33f4354871b1a5a31141e24305823a0c9c2ad84e709c627a44ef87590e3509ee090811d020e033445f892d02360c1417680f701e60b9429e89cd0e4619f44f28bb907fa005c65f4107820e1594198853f023e041c4b5827b1782129c1408a39023a278c09088fb023629541968111064e156c19881d307fa0ccc5ce86d10e36188c4a680fb057e0b0c06d80df16b22b8ca22801500422a840958737031215dc9de494d823e25ac09088fb0236295408e82ed01ee03cc17482e50a7a32fc58a8b73077200540108caf154103ee07d83fd03a6) (q (ReplayFast.packedGroup 6 0x159419880e781ce07362bf861c834713d438540e78e82170c40986a7178622042f181fb03962b8a06fc0b700ee036c09088fb023e25ac1a081070b8615841968111198e037c62386bb0afe02cc5df88010b3a2a8401c802118f5037e1a08cc7016e01dc06d812111f6047c4b5811b14aa041c2e18111023a361c286853d0e7a037c5df81d301f607ec29c84a1113a2edc385864f1785037e08d811d0682041c6c3850d10ea14f205bc07701b6048447d811f12d6046c52a8341020e170c088811d062209cc14082790d7e1cd45ac867d0a7a147405b86510ca613545db84f5094201f438587a111360104021875f15c6018c1fe85e5177d02de08f896b05021cd413986bf04fa2a8418781070ac20cb4193855b10021d345df86cd01be135203bc11f12d6041c2b083270ab618dc0738bc30d9a01dc13982810d7e1d3439a4077820e0c9c2ad863701ce2f0c36685bd023e25ac2b08553065a0c7c03b807d00f62edc5ac8459045a18bc1028b950ae21be4346873080ef048447d807715c6072c06d811f12d60d0408880b70a8214e425381cd0e6a1e746638316816f041c193855b0c6e039c5e186cd0b7a048447d807715c601040e5811f12d60d042b0811b023a15943b08ba3016e14ec27984ef288a018c5db801500420d0c55083a308aa18bc3fe40b7824223ec08f896b00ee2b8c3b08ba30082072c31b80db023629541a08561022207349c987990f3a00843c38aa1016e068407987350e820c5a073c2170e6a18e45db863b16b2047c4b5828101ce048447d807715c601040e5863701b60d0408385c30ac20cb4193855b0466116c091834303462e8c3eb87c4842f18dc09088fb00ee2b8c0e580df177e1cfc06d811f12d60d042b0832d02221aec66388010b3a2a845d1827d0fae0c5a073c637024223ec03b8ae30396037c5df8041023e25ac2b0832d174e039c39a86bb1002167468a8aa081cf048447d83f700ee2b8c02081cb0c6e158419683270ab618ec31c8b59176e08cc22d812306721f0a03bc637024223ec2b0832d064e01dc26a80e7039e074c5508bbf10021cd431d940b16b1039e03b84d5024223ec08d8a55020e154c2b280df177e17945d383f70086039c3ae8069009a36ba073c12111f6041c03b84d501be2efc2f28ba70086036c08f896b0ac20cb419385650ab60cc43cd821728a201f45ac822d176e116c22c83470c66164a06fc4f50e7e036c09088fb023e25ac08d8a550682041c2e18561065a044408e833307fa1cd435d8cc70afe1d3c4308863163202740fd887704e62a8435f81a10cfa2e8c29e84a50a3a1f1a03bc0db024223ec08f896b020e178c2f38bbf174e010c27980770f36039c06f807b16b1037e083832d064e06ac1194077824223ec1fe81d3020e170c2a985650eba1ffc58c8077077a183c1eb8dae81b70d04083830906160b0c06f82bf01b60b1c5718b591786178c5df894d024223ec1fe811f12d6041c2e1856100da511404e84a1094e21845db87350c2615fc0ef494d824223ec08f801712d5249638583f70abd02ce0e983fd0165243e08e81211186278c1a081070396074c4d785e30fb5192e08f811d126a189c325864d13fa271c0418cf2920b17846d5482f87fa20bc3a748ff87ee010c3d987e9077923f608d8341020e361c46c8811019a24b43278a5100fa23f2408c34111b224b40838d870c6e170c08d811d0a1a14f4408864f0ca2277c4e1808311fb344c2678cfe9023046c08e898705da144409088bf125a1584196811f078a36ac2738703112222643ea8b190e4a198435c857f0e9e27942cf859d1022268246cc1071b0e18dc1a085c30ac20cb4090811b023a047c06780d1117a249c286853d0d9e143c17088d913320af4382889111321f5458c87250cc21ae42bf874f132a167c2ce881112f9236608d811f023a249c3278651131e260c0418d128433046c08e8341020e361c286853d13260b7c40e863702220a6c6d6829f0c9e19444fe89c704f2020c28387c104311f6e08d811d1406032c53e4717823604741a08553063e1c5c29e8561065a1ae440e8121023e167c2ce803910fe1f6c0108027120921fe08d811d134e032c51248758efa21d243bc02104fa01b406f81fa90eb158419686b9024223ec08f896b0b3e16745508811807200843edcc8118fe1c7c63b477d8aca0cc4354861c8e6b0d0439a8bc089ab0d0408d811d09a91d662b0832d064e156c03e807b045a11645ab47378356066a39ac11b023a21da35fc341023604745b98a43019a273234bcb790a871f7c323434199261a5c2a186bf0aca156c1e387370c5e18a40838d870ada18c418f8327065a0cc46548d630ac21adc1a08d5f160e15942ad83c70e6a20643be841a8e6b0dac3ed43419a8215942ad83c71abe0cb4193845d08d2352454483671aaa1cd4674822d0d3a0d0235fc1070a86361c2b0855b0eb218bc35f845906951f6e9b0802d1aaa0e0c698402d8d3a00b23bec43719d11d662a181070b7a1be42a9831f0e62150c08385bd0e461a5a39bc1070b7a1bdc37c8553063e3684399c5bd11411c8e2bd85708d7f00346a246979a9a041c2a18d870b7a159419886bf075e1c8c34b861d0bd91a5e34b81068e47357c1d783b31a8a34f41968121023a0c9c198890d18ae1c8c0d58d3902fe33a411981570426) (ReplayFast.packedGroup 6 0x230c0e987db00c6243c26a81cb135e17944f984f107ee17640e789a7038e26f418783150236264c08f89350b860cb4088831f094e036c05c808b011a023c07a89d114021d7c0a0826f113609a440689c703ee1a342b840db80ca012c48784d5023a048446181cb135e041c1a089e303a61f6c2f289f309e20c2c2e18785036a036c384406981e203e4a0d80b880c7047409088c3039e269c08f89350aca0cc401180df13d9012e08d811d00ca264c08f89350242230c4f18341020e0cb4193833101c2085c078804b137a0c5c07d830905720a6415b89af138e17740348735094e018c05c80150042008c4d389ed02560624119864b0ff9018e083811d00ca038410b811b13260484461804b137a0c5c4f180fb056e271c034873506820ae44d785e30fb614f410c80f900c60b7c2e187830f121f5458c829b0c26160c43f40fb823604741a0810700ca038410b89930242230c02589bd062e14f439e821901f203c44f182df023e24d42b0832d02220b04199873501f60d44a2487d50f0e1c9405c866109421adc32789fc8667129c140944a862f154c198831f1b461ccc38c42c1823a019409088c3023e005c49a429b823a0cc418f87250cca24a44e84219823a048403288c30236264c10b834101e203844f182df023e24d408883270ab61af414d86cd0a1a14f439e82190e6a129c14094490f0e0aee00b80b8842f0384031811d00ca278c1a0811b13260b7c08f89350242230c08883270ab6085c35e829b0d9a143429e873d04321cd4140873b0eba14fa10bc11d00ca047c49a81211186005c0708063023a01944f1811b13260b7c09088c3020e1584196811100d6027410b82bb0e6a1adc07d84391b0e271c62482b7062d0aee08e812100ca230c031806b013a03844f1811b13260b7c08f8935020e15842a9832d02220c7c3a08281197e0c5c045808d011e0ae415b89d1140226bc4e3826504d2124c2ee81f70ba9085e08e812100ca230c031806b0ed61f5404e89e30236264c16f811f126a0d0433082170e6a32fc046808f01ea274450087250d1614f210bc0e1023a01944f1811b13260b7c083811101f60aec18b82b9056e26bc4e385dd00d219cc10b42bb823a0d04083811b0e7a312429e85bd0dba085e33c857081f7047c08e8065126a09cc13c89d1138e19f403440e180c6047403289e30682046c4c982df0242230c070853301b636e429e80fb057601ac3b582170faa2c2215dc11f023a24d409080171185085e06d811d00ca278c26a82bd0e7e046c4c982df023e24d408385c30ac20cb4088876d013a06d418b8705050218dc35b873481f7046c08e80651326048446185530aca01341f289f881c3135407080db8d7a154c18f811b023a0d0426a806501b6278a070c11d00ca278c15e873f00c6046c4c982df023e24d41a081070b86158419681110e12224444d889d0faa07ec139828104f2274439a89c70cfa14f428e87250ebe19842508dc90d6d018e08e806513c6046c4c982df023e24d409088c30682041c2e181110662151429d83f707fa0fcc03187db13f217942f084d5128a0384384889d03f609f414089a70e6a167c6c240e18682154c08d811d063e1af406dc6c300ef1c6429e4065868201dc06580db01c2019408d811d05c214f416e8a4701cf154c18f87190e621a2401540e18242046c1a080770196235c08387430e7e1f6c54085e114d2010c62040db8242046c1a080770196235c0838553023a0c7c0e581d303721f6c2ec85e301b61c6439880dd8c521bda06dc12102360d0403b80cb11ae074c3ed8107023a072c0dc85e514d2010c2f184d50de609ec660406582360d0403b80cb05762074088811d064e156c03285350a72126c25084a7094a29ec53b873514c219ec3dc853d03f61a9435e8dad0c9e1b32032c11b068201dc065881d020e170c08e806504e60a0413c8a470e6a290433e853d00d2135442386f31b5a0edc44d88910faa036c28a8a7b0d021c5c39087da81b7048408d834100ee032c46b81110ebe0ff439287db0cc21c5a034c1070ac20c9c2ad84390ca2363436640658242046c1a080770196235c15d881d020e170c2b08111023a159439d8507062e2c64a1c87d714c20194503806901b60ad442384f301ba13bc03180bb14ee178400a83430fb60e8c2bf80b281b70d0403b80cb0236289453081070b86159419880db0c1e1f6c06fc5a10c39036e08d834100ee032c2a9856507b60f9453640b78e661bda034c11100ee0aec283806503f6227439d875d0242046c1a080cb11ae041c2e18553023a0c7c07080690a66010402181b900c6179c26a87090d7a0b02032c12102360d0403b80cb11ae0aec08385c3023a0fdc1fe80630fb617940dc804100c901de1a081070242046c088811d0aca0cc408f8a5512d623ec06d8077016e037c39a8741094e085c6c3850d0a7a0bb407d80e7177d038639d82b50eba03840344217823e25ac06f8735094e1d0405b80db024223ec08d8a550682041c088811d064e156c10b8bbf0666074c1fe80fb17860bb407b80f305d20b94366853d197e2c5435f85bd0dba0054010802315422e8c3fe8cae842f046c52a8341020e154c08e856506620c7c10b82ed0a7a187438c833b0e610afe3148968842f047c4b580df0e6a129c05b807701b6048447d81070222))) (q (ReplayFast.packedGroup 6 0x5c034806a808b04740258341008203342888063125a129c3a081070b86154c08d8111063e03dc07089a100ca15243e3875f10761ffc44d80f9135a01144ed85e101e601dc1e240f981ee04742e1832d064e178c1e2880d2816270a022c121023a22fc2b085650396011403683bf002a008c19c89d90b420e8a079c0f70b8604742f285e1128a1c241e2406580960d0402080cd023a03844d08121117e0fec4ec85a100c9038608383410096033407b8121023a22fc2888063125a0a0425387410aa6046c088831f01c20fdc4ed85e1078a03cc03bc6bd0d8201da079c0cd023a048445f8111125a144407b80e107ee276c2f083c50bca251401081cf0b8601ec38480f3112e1e1c05c40f7823a139c27283c50bc2276a070c021039e037e0348549107601aa03dc121023a22fc2e181110a760fdc4ed85e50bc225141e281fb113a1c22020c3410096041c090811b023a233c4c3807b0a7a03e407b83f707fa293452b85e50bc206e43798041198101ee08d807b14360484467806300960d040838553063e037c1fb83fd149a295c39887190bae178406e40df925a046c09088cf0042073c08e898709d20a0425387410b86154c08883270ab60c7c2e4889d10c6152426383b7078a1b3436e80b714ae01944b485730e6102de2c1874e80f7046c09088cf0682041c08e8565066201ec6d881cb0372179452683f701f202dc30e407b8096046c08e898709d204844678063068224b414084a70e82041c2e1811100f614f428780e11496037c07b80f907ee0ff41f98a4d14ae293c2f285e1113e06e41e28a3105861c241758cf081f30d04025811b023a14f407b850f130e13a4031892d094e1d0408385c30ac2154c1968111064e156c18f811f0ebe226c1db83c50d9a16f46c686f90c6218bc3ac80fd011609942498b4481ef0c9c2ad86bd0d9a36aa06fc11b0242233c088857f0b42037a070c02307f602d62e4854880f7012c08d811d130e13a409088cf00c60d044968281094e1d0408385c3022201ec05a857f016e037e4178a56816f154c18f85950e620afc38c40b5823604744c38121119e159419880b50c3a295a05ac553065a0444198831f07fa15242e487310e3200542de86290e46061a03dc11b0096041c2a9831f0a16294c39887190d061a1c2de80b680cb1594198861c80c7012c1a081070b86158419681210236044408e811f00c6033427480cf119e250452c807b016a068435d8801149615fc0328a571b6212943a1874f10c21f5c3af82730a1e0a8435f40b580f6012c1a08063019a046c0678a590aca0cc405a8db101b7167c30e40b58c6e018c1a0804b019e033408d8a5911fa0f1416384e9020e170c3858899163222443ea811d1b0e143429e8dab0a1e01ec09088cf0ac20cb405a83030e4a198435c857f0b3e01943098a56816b18dc03183410096033c066811b14b223f41e282c709d2041c2e1870b113a226c08e8d870a1a14f439e807b022207ec05a82e70d7d02d608d811f128204844678561065a1f5c52585a30d7219fc2df897e80f7012c1a08063019a046c0678a59023e250409088cf09d2041c2e1811d1436008405a86371b0e143447e853d078a36ac163870b112e1e1c3b88a510ca628f403d8d12816b0d040258063019e047c08d80cd128204844678021039e296408385c30ac20cb408e86b70d7615cc03280b500da010402181b9149a179c2ef8571078a19cc33b86750c5209ec5a280a91a6502d608d8121119e0cb42b086bb00ca15fc08f89410042073c2ad876f013a1e1c3f888610ee2184c5288a570b3a292c25288f680cb0ff41fd8a570b3a292a031c04b0682041c2e18561065a048408e80db1022019435d806301be24b445f80b501c20ff41fd89e50b3a2762070c121023a22fc4d08021039e038403540b58242047445f89a10042073c13e811b130e0cb42b086bb0afe170c088832701e2013407b89dd01f227943a1874f016621844319439146602d40b08123042208cc4e140f98ae6154c0908565023e167401c83e718aa03d6246836681c3048408e88bf134200840e7811b130e144419685610d7615fc088855b023e1dbc04e883b0fe2218430989e50b3a00e44ec8c3f094a0df42a4833909c6116c4ef40df865a158402588110d7615fc1a0812102360474193811f01a222f4493897d04fa073c01080df132a167401c898918ee31ec25283fb01c21eec0b0815f024603d4035876f0f0e02ec1098233130503d609a811b023a0cc418f81b703822602070c11d0242046c45e83fb023e249c25285530aca02743ee806b06f60d341ec83e71319037e08d811f023a0d0402580d1124e048445e8021039e09f408385c307fa1d3c4308863013a28cc036800b02c1018e1a0804b01b60cb42b088110d7615fc08385c300c606840708121023a24b445f89e501be2762070c32d0ac2012c40886bb0afe0d0408385c30242046c08e811f01a222f449389951312037e0e983fd0e9e12940118861013a1f74036800d06f9036e08d811d177203444cb40658096158419688110d6d018e0258561065a047403189e710222002031c04b06821584196811b023a03444cb88d91001012e1a08561065a048408e806513c6230c02581cf03a6269c3ed80630e6a20042cf877d0d71018e083806500960d0408e89e30242) (q (ReplayFast.packedGroup 6 0x6822a0c28f0d7514fe2dc8aea8a771f9c32345398dfa16cc34b451189921d52287c22f04660ac414180fa8a1b3274285d3b90835141e177823089e70bbc1788adc89e3155c63a8c6a89d3092c56f814e89cf0bc40a844df8462093426f44e58a96153422d44e38aae157422d44df82de053a26ec5250211136680b901f07a6405226ad0730d3a41aa263c2870189130621584c1085d13162d8907a898716c42b444c189ee116a22acc4f0877000c662443985fe1c62202c3a51101100627d830c87f71c7434843f786d606821f6c4cb07550f6e5c98098878b095c10043bd85261aea1dbc25504010e8e0078fe887131a6c322435b841a32721a8c0071cd106ee1f681ba86830ac407c433b871a0d9a199c26d01310576106815c865f0cbc2dd85b320f50cbe84185b5212d0c5e26485bb27990c2e34d869486130a7c26693ba8607136401e42ed853e13349e842df8026037a16ec00f1fbd0b5e2dc88408587059c58140ad8b6202b20c8c5b703210b063a1882e857716e43b242b98ada192215ac57918f10a862d8832e853716d452f427b8aea0e220e4c16717e102de1ff80b6808b0724022426f8b7e1cda10cc5730989085e2b984c2830b18cc2174183830a0cac0c1421183aa17ca0b8c57302e1077e3138774839b13d41db404185ea01020e5c4b303bd071e2be8368837315d467341a18afa0d9a088c9231801041e17a8b7c81fb14143a340fb8c66081207cc633040503de0d5813281e7053c0a8816502c62ea2073c29101890386202807281bf00447eb40dd85ae033e28086d0816f10041a340b587b206dc48e40b385ee075c0e0409d89be152c26e407b836e4edc2d8860915f21eb203bc57b04be0542036c62d04b20802034c6270cb50196146822c80c70b3437086cc8097072423040458bf61182021d06b21220f4c83c40418dd6148c38c403d8aa6046c08e831f020e0d04020853d007a1c6439885bd01b900f608d811d0682010429e804b007a03440678107008a010c285899100c61ccc28640638aa60c7c3438730808b1af428640438682012c01e80cf01a2046c08e8043008214f416e80e71309010e08d811d0682010429e8063009600f4067811f01a2249c14084a7024222f43a081070b8615842a981110aca0c7c022806503720ae402184e709ca138c4cc898b131e17844ca80b30afe16044c487190e620d0c39985790731010e44e85c30236044408e85490e12010c4cc4065823a048408d88bd022201942a483f707fa262c2f2899480cb046c08e8068808b018c1a0804b007a033c08d811f023a03444938281024222f43a08107022201940dc804500d3139c27289990bce262a022c341023a046c025803d01a204440318741019e048445e811f124e0a0403281b9008214f425381070b86154c1968331063e01144cc80430f8e2c642ee85e3132a074c41780b7056a15fc4be82b70e321cc44c186dd025615c42bd818080cb0ae40e581fa808b018c1a0804b007a033c08d811f023a03444938281094e048445e8741020e170c08882bd0e1207ec44d81d303961d7c4ca81b907ee17944c5404180c60d04025803d019e046c08f811d01a2249c14084a7024222f43a081070b860444367850f05c201044cc84e7057a1c2444d889d0ebe07ec1fb83fd0396262c4ca85e50371010601e82e10096143c36780630682033c08d811f023a03444938281024222f43a081070b861584088856500821394271898b131e17842f389950372074c15c80b303f615fc2c088a913121c9c39283430bee198c1cc898d06b62642020c1070682012c01e80cf01a2010c170850f0d9e1c74031811b023e04744938281094e048445e8741065a0444193831f0f5615243ea93fb0e4a19843328663130a264402280170172022c02040458236047c08e8927024222f42b085530926022c15d4043823a048408d88bd07ee0ff44c585e11329010613286331b1610ea01ec04b023604741a08107007a361c02080cd0a1a14f42878121119e13a4031892d094e1d042e18111008a010c47f84cf1981011602583410082033408d811d020e00f46c3850d0a7a143c274863700c624b414084a70e82170c2b28331149a011403285e1078a0734409406582360484467811114ae36c41fe80b4808b046c0908017119d01061a0804b125a048408e88bf002e046c08e8341020e00f46c3850d0a7a012c4c38511024222fc31b8063125a0a0425387410b860444020804513ca019418581cb135a17942f189db124a0f12032c11d022224b409088bf0236261c288804513ca0bb406f83f700f624144ed404583a60ff406f4041823a0d04083803d1b0e012c49684e709c613041e289df0caa270c03f8d12807b018c1a0804b125a0a042538741020e0484088811d0082144406688bf008a27940e983fd007a26b403280df09ce13941e285e713b5019608e804b068201040668121117e005c496403d80960d0402080cd125a01dc08383410096019402080cd023a13944ed84e313be048445f804513ca0ff40e98063125a0a0425385c300d203c405c87890eba00f40364077823a048400b88be80d3048408e88bf07fa074c2b0855b00d60274430874f0b02116c1a189d880cb048408e804b0682010406688bf008a27941fe81d30a22018c4968281094e1d0408885491076) (ReplayFast.packedGroup 6 0x81c59080b08db317cc21984350862133414f85b7225619ee310897d14a2081c37d81f10cf61b62590c5af104d2c5692881111da52106266829f194a20843e881f3012621022f9cb1508ba15cc2f993070676001c7704b1588364f3c2b485b7161300347da4b07801a3d8a581c6211a9d23061e9887506de2302576c70d2861140e2818b2106a92b9e0048f7c90fb1c3443e4ae383562b7e38685ea959f16e45234ab18fea1fe49c48aa18eae31f2024c46900912a0e0068f28866702ec1994a81a49a16e49254a7fa5164a24942846d0482260431185bd0e1a106c14b88190de229f64358b74867b11ac120833d14a635d42e487cf0fea332c55280d1013529ee32e8657040e1a6c0f78a779afa19ba285c57b00550126285841b103220849a987d100923272534c36b0d3616aa494c92d190224a2530c23d18b107ae0b48c148093081c0f580488d9f1b3c301450b88d2142c9d04a5f8226045c04a461b8812186a52ec56f0ad6054434886950a5210e252dc36b0b9129662d5861b83ca186a494c929125a3ba252bc4690835295684d85b92105294e3d493cf0b920cf46164a518c421aa432b4a4f81262f82391c6210e4529362dd8a46949711ac26483d3272d291e2658a3394664f32521c3d301d529062669306947b497c2db925894731c7c36949c9939216ec90e4a33867e4de2518c013246d28962dc85bb259d286e12981de93c316e44f04a07844604ca501c5290e2528065c9841a9107132c410880f110527f62b6870d1b0e1bc443e831d094527e621e894e93e7081c0a993aa93db0c0439849e988da10cc2858b548303078c0c0484d848211b462f45c78b6e171a063c0c7048211b4426490f8e1a243c6c349e78e1a19724f2c23f276d172e07885ca93c711b44c3841e93c3132c4dc4987847a261a4efc29f194a4ee49d049dd89ae00f24edc5bf0f2d27664ec85bb0b724d124ecd32b0b6e4c9a4e8c4cb16f60fb24e6c5b9228d27262dc85b723f9271e2dd84c927b50c0e18f855b064e0acc18149c3845a03da4dec4cb253526de87685bb21c926be10782ec935b26b42dd85b7230d26b68c685b92335269e4648132934314a438c499d8b624cc24ccc23f267d265e10680b093270a7c66548938afa4a52426c0b1109a10c4449481390261a3a4c4c46d04824e7c9c58aa527922ccc068841e930f206441093530fa204f45438c9c80cf16c40334983801a3f2a449c69b1125171e9cf886f0b8d2606236850b199524b6491892c92ff004487240678c1a019a454c62112f91ca69bd8874874b1ca408283a5115125f6354865a92e70044894496b8d521a3a4a6c4cf07552516354813301bb196c06e8658928318c49de492d96022c940b38cc3029e04c40ea82f719ea08c2494cc3302d204c45f9812e924b083c5a84049809204f248eccf5005123f69e088fc922b03c49fa490f8dde241617a873091ff089c09948fd847a02c4543813c91f7197432b88f7851e1d2a46cc29f275d235e103865c919f0a7c57048c38af200aa3e4c7c90fbe253a45fc213129d227e164822c9137248c628488f841e02c2446c5b10a05217642e8b6c910316e442247b98b6a1ee2360c6c103e521fe2dc887787ae4df243ac5b90ad1137e0de81bf09bd21c60068ef290cf003478d461187ae1842431c4cb01c511de236824110e22f2a1c5c47707160d9a42bc0f11081211e34e846d10992106446841c90774f0440e482f840e02c240ec23d276d204e34a82fb15cd204612085c6901b16d44a44801886e10723ffc3d924b11ff6007909e8fe30a2435d47db87aa282441847d7801e440a3e3c0091f151f1623588328f870dac42b47b98b624a52351c6a305451e86219866a8f37004c3ba479980220034788478b801a3c7a3c4c00d1f511e160088783801a3c723bec0130e151dd600890d48ee3003468b476f801a1d92353c0f10d4d1db600491048ed7002486b4055807e01523b2c0111e3d1d8600490ee8ebf002c0078f168eb3002c3ac47479eaa002c3a34759801e3c623aac43318591d362e48d4318591d1e00490d08e8311ac21989150b911cee39d800d0012429239dcf3100223c3a39bc737001a002488447379f22004479147358e6a003400491108e6b3e640088f2a8e67133414f87218b662ac238bc031088a00da2c3c5b11af24f349c787df0b0d0e263ef83888e1700340088f128e0b10d421991408de7082c79346eb886e30b20afc15f1466218a370c15d274e1a0236ed1a1001e42e2360c0d70f2a1f3a35fc01324651a9e238809a8d4b004c5674697802243d2135c26b24851a2e0098be888931124213458f8d36163a2c3c297097a161c32346878b6615a2340c1590d011a0e0a882850299016e12b805a8d0308f409e467f829a054414281888cfb082c058467b8fa2223a33bc00f222519d6002864a8ce7004c8814663801e0014743464f887a4cea325c00f1d1119260018eb88c770dd43c5463988d6183a2f0c00500261782307c4cb272d18262da886681cf039c01a459d8b3a00c22f9c4cd0b6e4f322f0c00f1d05177e12b86948bbb10cc21a911c8bb311ac9df8c2c8bab10dc4a445c988d60d5a2d1c0130b3d037e06f902a85bf0b7c815859f801e3f722cec973018a12e401a45938a4234fa2c1cfe10b03000c735454988ba071a2a2c36b08ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db61e983d719a900b601693ea93bb154c2ad818f13b92da60008c8896c7001c62747738242046c3b94b59802200346444b579a2231c41b88ddc96a3001c0088c508ee713f43b988e300a223423b9c12102361dca5a2c62d040107760ee81869683189c6154b2189fe116258ac165043a04c2517c1310266058c5174b098a4e124a578cb690d712a062b68145040101a6111806894ff05d460b803894f7278c0624a6782620b2c0994a618a460612280c6c70e36134428087ba94bf18cc52f82090396088c578891094bf1ae43a584b308552976192823294a7053c0eb8150949f16f45ff4a418d8e2ec422686d093e71cc42518529030927a614686c493c712bc25a842a8e9b18b49a6874d0a8312b42a049e1a07e410c1e9903c914b12a428083368e4f0be405581088a8f0b4c36642a7854e1e3229bc46123da290497e446186f64c3426791ee86f7132c26491fa86270d3c1bd43078a8e0c4c18385370bee11844528726937b10241e34053a7fe014a4d7c3d714cd26260d2898782ea04ba085c6270446042a226c44d0a85141e141850692fb1c342de8d870de2148c27b84d692f310dc4d749298c4e080a433c3b704aa15b40a748578aea15c2420d01920ee133c84647ff8ffe20ce41984cb099a4b82419d2ed099e4b523ffd1eb23be13248ee4215842a46cc8d384c92349085610a84cf099a494a3e2c0a112f214bc17e8adc8f831f0494f91bb099e4a3a3e0c7c1099a13248dc47c1937a471a3ddc63308591ed62018d348bdf16fc2f7467b844604b2274c48504b202ba124c24709d2092433d477b8bca32323a6c62d04ae15ec34c474181f6369407c4723900e213c08746d9a3561bf48d746d7a3621c7c8d6424984920a3405245dd82c61772362c63304011046208861c8cf715b410046718c5a18c438a463984aa05222eec1a5025d042e08582028a87189421644df82d204c2108c1690aee2bcc108814a88cb12dc35943fb8c46197432b84b7051e1ae21f6c625089e10aa1e2c3c506910a2614182890cb10f161a5846508590e2e290833686db06dc610433f8f621f3c530433d8dfa150a19dc57b09bd0b0608c82c080b715ec02d41c986560722199c5790715082631583c4808b0fc4022416d8aea0cea07ac57901e90166104846b02da01641b78d9b0e9a1d046ba85af067a132c0068fb10e463eca02cc011001a082402c8fe51f560b0e1ea8638843715f449642098412001c008800d011607a40b6877d1c7e15f40b38b25029e06fc0de81c9058609941c580c482db003410d878502da0ce4431873705db08f414cc1ab04ef04cc4f9812e8437004c006879b1ea2132c77c80f105763d72104c01110cd05c631185bd27f9031e38686ee810b10346464059800e00440068e3f002600340638577010a04440b98171046a11ac0a681b31df203c404d877b04da1d9c40c80590f8a1ffa0b6c0111e29031e2bf8085018e0586008800d1e29031e0038011002611ac11e8a530f621f3c09f813d03e607bc0e2829904ee05843dd87b528721f0410d87550e8220641b68332810b022c20a816d010a00340098007018e08245cf8e44818f001c009808502da0bb4063846d04820c2458a857712bd031e2368241018e03c404d826d1032177420d42eda49e044476842098aee06e419d838d02e6149c2d584ad092505c62bb8173029d031e83889e91cd20444816408582da021400680130022031c2ba80070022004c006895f02e211b412083091ef2004c008857512be11b4120830921be261c4198b0882e343745c88e92818f447c23682410612031c4c48a81130e20cc7cd40c7848211b431b928d0c464a1c06385b11ada29fc386843114f502160b68171001a004c0088007086615fc176846d0482260420d829d05322064410826d26a621ac3e8809914be07bc13c8207010a0824098817d1c8d0216338866f154604f439e81c50d8a0212176d0dd1f661e8441087d105da081c0f7823d1eed0bb6098817d1cb5082691389e1245505c60b68013001a3ec47af8fcf1eea132c4f1416d971a05c4003800d002615cc2bf816d12523d8a0b6ca4d02d905c60b8816d002600440038209067e0bb41fd83ed21d90fee17685731066117419d8e9487db08f440c882104da4d4c3e88a5f03e607bc14e8299040e04f413b83ec85db132c176420982da003400987a11032208413693530fa229347bc823d14be07cc0f7829d0532081c10483ed800e15fc09e813f02a6071409881611b061b1219fc01122920034265829f0b760fec19f83ed10161e4c9c493c901ae293c0f943fb90820c2411e8f7482e305b40098171000e293458a4171899600440b8912105db16ec176843107f505c6006867b08661e8441087d102e207cc14f8fa682e308f40b8928c8cf700347d143fb853e19ea0b6cb8d02d90bb63548621053e13342b98ca505da206c410820727e61f4458181f30df608d41fd86d68be7001c75e4171853e329441087d103e608f4611416d82da05c40edc011228d05c60b684cd053e076c0b88431086617cc996417182e241f22f9c7230b5e19ea0edc29f099a4a5411e81f30f9e4f3c6bd912882e30a7c266885682db15cc2f9843108661b645908e0726661884354872312fa29440b88a5d05a60974118816d029a076c10b4b21a6664a6c310897d047a) (ReplayFast.packedGroup 6 0x48408f8327002e006c004800118a220e44918cfb19de007c22e8d09198a00f404680b4803f00240008c511246047c3d381211072166c00f803b011e00f66848cfb0aa6048408d856506620c7c08f8cc503820f9c1ec8509116900ee004800118a2248c677811f0f4e048441c818719f5007e2cd81210236047408f8093065200ec66e401b802e166c64980f11909005e090811f007a005c00d80090066312a00dc0171b7e314200bc11b023e007c00b801b128500f61938097007a322408f87a70242000c6258839194e154c08d811d0aca32ac1ef8cb707a6263403c8946807b1e9c2cd85610242046c08e856500120004023834301a600f413083a1124633cc41b8cee84c31e9c090811f084500f601e832d063e226c13040d388ba1e9c2cd8121023e24446288d01107211ac67d40478242046c08e8047117a00fc4c540478242046c023803b11a5025e1b583270f4e166c01e85610aa6048408d811f012e002400088cd07c2314441c849119f618cc1ab87f30fea1e44552809b046a081414b8ce901ae034c25e8047007610b41a188d287c3000400487a70242047c1f08423907231421f0c36b0b3615842b283a1124633cc67d8cef047a0d5c3c7809a812f0c9c1f0836b0f4e166c01e85610aa6048408f8c890006312c41c8923092212546538c9b0c560d5c3f987f50f222a9404d8097046a08f403c8c9f040a0a5c0698c9287c3046c08e811f1322252c03c8c88864f0c9c0058422864f0cb41938331063e0f8464b48cd8242046c08e88d50076264241bc23d130a00ec46647a796b21e9c65147e18b76266a3d3c00919ed1dce47781328ea30ebc5cb459b807a33940048c8e803f048408d811f11a2007c45645038b62140a2adc57913b510ee0d5812e873316d441b41958c620ac41024083856203ea030c5b513b100f601e8b69000600f6030803d032a020c3d34195994e002c6b74083810624ac19681210662047c6df8d53006100f604185530236156c08f83990fc2029426b89dd1aa200f2030c11b023e018411a80a4819b1d44000819480c3020c49580cd19de000c03040cd8236047c06680610876018405a80031a11018608d811f00c2033622e80a680c31d44041892b00c2326c00680091b12020c495818719dd020e04180cd193d11561eb83e98b720fa2212c32d064e0cc418f8c970847003c64443e1801233aa1cccb7319f50c0e5488abb00a228a20cac00319110336041800919e5020e06680830fc2065401e84bd19aa37541818b6d26f90c0e2dc8de4832b033404187e1023e046c66a80a5046a0a5c0f987cf26f6065425e8dd51bca2db45e44195832a0c0c041811f023602940f48121006205142cd4303810607a4196811b063e047c18180a6832b020c3f08b7b019b15942b0842301061f8406683991b7e2d42066c0cd08aa06545538082832b07a4196811b063e047c2bb857312690336211808303d20cb408d8327063e047c01e82b3172a12140668935010618bc21685c10ac2156c2bb881508b5033604184230fc215842b283991b7e020c3f084230aca00f42a983e1032a2d5c2b2856107320332211c08303d20cb4090811b063e047c21180a50062029c2428263028a10942cdc03d064e0c7c4e244258106108c08f811b014a048401880a703d20cb418f848504c6051421285530ab64ef426d44238106046c08f8963084610840534423807a07a41938083065a258c227822d084615843f0856507420c7c159862f277a166c098877292c7020c0f48327063e258c01e842d0c5e0aca4e2caa70565258e04187490ac21f842b284230742258c2bb8aa708a9258e0f4832d02360c7c08f893584c6029222ac5530ab6136a211c121023e00cc22a80830fc2047c08d80a7014a08d40f4832d063e1214131842307aa0d24210803d052e3072211c121023e00cc1a48421084600f40ca8199282e2df23b9c7730f4f31440078c5a8ee700140018cea8ea32e4c6284303814a121413141ed8ea2015a066c77316c6334a041c1e901060c0c08d811f0056029434680a6819716e40f6408381060d342b085530236047c24780a68107032c04181e90ac2154c08d811f06060294053848f0d1a257a065c08303d21e9c2be895f0605020e5ce81e90ac2156c22c808319f633a406587a712462da462840cb9a1a07a4193832d045a048408f8ceb041a032c21980cc81b30e0c1a440cd99ee20e40028c50810707a4193832d045a156c2b08459173a047408f80831abe083c21b89c500f2258a041cb9d019a083c04180d91975020e107855b0ac2116408e811f010601fc49840838ab6154c08e811f010628fc26b8934947f132c70040cd83d20c9c196822d0ab6158422c8121023e032c21a84371b9a37a441c800318f5032e08d811d138a28fc06680cb27a12e765ce8dd88ddb1bb440a4b9d973a340408f812117450c0e2a98302974720e40018c6c80c3048408f80310066054c1b58060830f048408f803100660e5c0c34b9d9a0200446e04b7d98d22e746ea4b5796fa2d5c6db4b9d973a37da0a5c1690aee052a5cec5610aa615941a6837507c20e843b94b938012312a5becb571b8a0dd46304187865a0484198811f02a6061c6ab806096db2df46ea8b6d1bc92df61ea83d91bf92dee67d800318c92dce0048ca696a32d4467b800318c1)) (q (ReplayFast.packedGroup 6 0x16f431185710b7a1c342f586230cae164406d86f70de219e408340db8562279c311870d0cae0b2414780db045127f628983ef0e7e157a06dcaed0c461c3432b85bd0bd6102406d812e820f16f408389fc96fb0e541a484b500652cce12c831f090a01060208b32961f082412b857b161d28261e98a0926a12cce3628633030a244459986990ae6072a12ec51f092a155426d424d84ba093411845e5836e1792450c1e90de6083c1068f128dbf1b7c450477b88121dea5bdc36b05412dd6315842e96e700e4595c28d19211a963528b2b24492db6259839296d316fc21d891d17312d8e2be814c84c305f41cb8260952718c415882028c0f15d41c185a5096603622b1c3d90c6a06dc3d68af90c0d10d61c1856286531c341a38aed065217a2208c411215e45ec21a918e88231044855843d22ed104621b84332149079e0f384108a2b002c78843a585d20e9225dc5130a2a2af2171c1e50c390a5625d82950d71030606082e705c62a4a379cf5f0de63e1a2edc5050bb61b42372c6e517612d663198255161e08025abc54f0aba12425a8c3d30f524dec5a3ccd7075e0f8a4f3c62313cd2cce07d804105b105fe354856b043216ac0f2817e965306dc05640c78c4616f406345d987b21762591c6c5161f233407d4543889e150a4d0c6950d220bd44d048cd94a6054467a88cc961311ec57bc44b06592ba657f894e9503101c1e54a678ada196a51fc349043210241f34a2f8c1a180a2b1c36706ca158c4a14a0d86ce2c241b2447588ea02fc05545c98b920dac5068c2c892716ec2494a0188da28045994a1788161f4a503c5bb07aa124a31ec469177a0d644a8863d1a0921ce5e5809b0f0221ca452c56d11491c5628f84da8a070f64281458d848a163235dc177025d177e2ef8671802200340038e3e8bbf177c74180011e31177e00480031c9507561348163046105060a081d5028604ba0eac14105fe19c458a81d50e32268438a854d0bbe2bcc50386ba83ab0ac40ea49dd9cde000c7f249cf9c7a000c77941d585fe2c5433881410406087c11881d7025d062e004910082830bfc58a81d50462062c014867103fe050457b492f8b7224bc4cd487987aa21e41a549c58f524dec5ef48d382e6234a4cdc5b9142d2646077845d015d26362bc8481085e148621583691b22148427b8c8306591ba617a86e8931718ac24084c0930b12e425a896b8aba15544b1c349078d255611881af161e04ca383c70727ee110220cc2c90831252e29083ff0659251e25b86b69287149c1c5493982da2d343e981b9095213fc2938563065924d61c1857509020d9a165c2ef026604c414282ca925715cc4b547c9841e1f2464e48d38aee05341cb890d006a102c5c4481794f612d426389e890232f9c60d8cca83ef1a746b041f583ea07dc5ff442d828e10b23f9c57d029d09fe44281a107fe09fa17ec25f00ee0bf405747b787aa2d0a322caff0c8916161b48d91066114765f384710fea21bc40844e9814613a2252c25515b90fe61da830487bb1454469419f85920bbc0cf40db83ca036a074c11709de01f4074415f87f200942c2815e874b1474028860107490116022805105d21fca172c3f10bf6011440b83dc820b0b9428d81048047008c13984a501710c56105820f235d005e00b8b4086231edc1888315017732f405d4923855e08c20d1c2c70345157e08a84f50abe073248ec1e50b422c8a1c9c39306912396292810c87e7044c1f9804d11c923be064832d050e149c05748e58a3609d203ac40b00e9235625d82950d6d234e3348724919b0b24178823089cf04cc09881fd1502139c16548bd8afa22960a6814f026204bc216c2f70859226e3fb8c38906f001c60141ed87b206dc0f647f3a82604123f0c0051d5d1e563ca85688e4f1c9c08647a7801e432a3c8c2131e2d1c16863820b23a9193e3d387910e0a193a3d3d2e525e610dc8844791a2121c14899478f80123f1a391c57d038e3644290832c8bcb2a8c2cdc0f128010cde29084f7088e0cb419b8ae8823b029c05784b50239164e2ba895d090609ec2b0458d827e2ca404d43018a620c042e087188acf16dc5a345658f96206447243cf8b6e0f5c39183ac82df18341e793ea82d705ac0b782308ac70ffc1c783468ac310ac2c9842e8aa71894227810a8a0f18bc4b4448f8952123a249c4c926f90f161ea87e082170f142154017802e042a1e2c017078910b600b891c884b005c5174423802e229220cc0170a0d105e00b8a668677005c19d43e7802e364a079c01701e506be00b81ae87c3005c66c43df802e325213fc01704fd0b2e00b82ca8053005c014427b802e09ea1c5c0170b190d7600b85668687005c2b14337802e105a198c01712a90cb600b83368463005c118432983c22c8a193cb750df10c7e12c893884c304bc0988347069217942d485ad0ae612cc329828f0d6d061e0d681e5025d048600b857909ee115c2408d9107160da208fc0a7023b0a1c06440b5802e0e14241836306ce15b405a834916d617341ff84470715006e00d8364823715ec40f40d38b7a3172066c57526ed02d61ae8346812f0ca44e7408d8c5e109a023ca0f083100f61e98ad8807713241d5401f8902071a00dc5790925005e00b801b003e00240058cea803f109400dc0cd0f4e048408f839702fa00e200bc7a70b36) (q (ReplayFast.packedGroup 6 0x7520fdc633102d074e1eb892e83a310dc3e441cf8b760ee20e6c2570e9907162de8ae2838716ec5a440bb817604ca0d1c5b71471057e58a8a5e823318844954117802620da08ac2e707b9044e16686e4820f13e44a541058aee28b2074c53113d9036e35486210cae0b4c45440c18d2a14a434840bb825e0d2c1a38c6f123a17c204bcb69068d024e2ba843481230d1c2b98a3f04321aa42a78a58811f090493f407180e200ca03ed19724324bdc02c933c80e30cb4257807300e2078c1f04075a19244b4265913680d7228437987911ea5013e83d905f07663c1a026c39107820d1a022d161001e428a013c343172900864f380db059e188c3868657051e00840f08231055e16f438686230de21cac01385910ae1009e30e855d0d71009617f82f10de1008e08390408043279c06d86230e1a195c14785bd0b8618dc35e85e9017615fc52886af05d200e403a80230ae2215c2bb859704c6057c37b86f1013e0e6c28484a3065a307c16d83eb0042126424a841501160b5408980e9022a009c03e81d3012e011404981cd061e09c444c802511610116060895312ee09d44b0402789de009c06080450882208c4149411163204645428b9b020a013448f40458a6a12745328bdb008a2c72013c4ef022a024c16381cd04e21c1c4488535093a50444798a45196a2c12010c6230e1a279c2de8657051e02ec52885710aee098c2f482e90d5e057c04f832d0dee0fac37884a305b6036c01c8509183e0e6c2cb885700ea008c2bf85c30d7a074c31b82d500d6045c13e8091012603040e181d100fa00840278027123e023c61240938e7e0b1c0e68899113a2c640fd8119038a073c47540918122044a035c097012601ac0e78025113213b40d18930812703044a9897712ca25d44b0809304eb146c022406b8f4622e424b88b6804b1d7458c806b023200944b641d3806a1d120dac52505e604320afc9e70c461c3432b828f03a6036a074c1c3039a224444c9411163204640744113822606d44f788c7141626fc0af89d484e714a448241d1894212744b741c397ae30645c5891902be2cda074cbfb14f22e1c0748916836b1c0c276853313fe27dc4dd8045131d044e448889928222c64089811983a2184a089c9fb13a6265446280e9809a0412027c1d101d2184c43087dd009d03065e98b831662244c0af8c10809f03042fd804f1fd103a6484891b11ea23b41a781370bf64a1a060cb37167a2c7424b80250625027e37b85230de101d62cc8aee80730ffc4a58331018d008e311870d0cae02ec3578a510afe16f42f489e701b60b3c14785c30c6e1af401c857110ae15dc2cb826305d2030437880c700520b54171851f07d6102c24a808b00ea027c17982310386008c0898ac315ae2abc54d89a912b21cf424e827315761464074411389da068c4d24023912e22643c38b190c262ab44ab88df00462a62060c57f0b861af41cd85090a520cb424a83eb0816022c16a807580ea14cc0608859036a1c0c55d851b14510306060851b11ba1d3c55c40c1944e200c50a407580ea268c55488dd15722ad455d84f5093a0b0203ac0c100ea2b445488045145103065108a8f008a2b0203ac0c109da22bc448849d282228745468cb511b500e605d86230e1a195c2de80390b2e15c201cc6230e1a279c2de8657051e02ec5288c6304c615fc2f480db0b8618dc35e827500720fac20580750a1203040898ab714462aac55f8ac90a360bba089c1130a26145c50f411382262e2455d8ad1155e2a44181834f05c9044e54b8a21151e2ad433c8ac08183044c08c88ca80eb00e41f580bb04ea188c38689e70b7a195c1478a5118c6098c2bf85e901b6170c31b86bd0de200a416a80c1060e12ec1d280750e7e0c44334899f152a249c54b43118abe2b12183cab715962aac55f8ac9158e0c1c28c82ef893a22ba01cc0bb00721c342de85e914a20ba41e3407595ae19a454d40398c461c342de8657017617a406d8b4d00ea1d1401c42e98b7a188c456427581761c342de85e90c460e6c215832084c707d45ff82ef04c500e638685bd01b6188c32b89e7051e00e4392402985e200a201cc03904ea2f1c2ef427593ce188c3868657051e036c2de85e9059e09d411882f50e5a1bdc42d84d684eb1c3405d8a510b7a17a418e87310a96153c4b140bb8e1a16f42f489e70c46195c1478b930d720fec4b5408f822e144c4578a0b169613bc03e804f06210086277807d0042241c5ec8bdb17a22c6c531873f05d2023c1f940218e860084471890111a20fc417480511206045c289808f04e900860e8827d004213f41fe80ba8f4722e445588b5116627f445d47258de2074e16781a71245057e0e9815e874b1c9455f8a971442024c1d247258abe1c9445188a7036a1e8c2768ac9153628a41818abb012604122afcacb15ae2af456989ab092e1cfc1f8855e874b2b145108a8f074a2ad25c9c9e70c461c3432b80db059e0a3c2de8b9304621cac15786f09727069c06d4b89892e22ba493c49d0abd13b62768702915f1cfc27688ae921f15542ae83c6915f1ecc0da8702915b152c27c890e8cf3024c022450985fe00a20afc271026e057a190c0c709f25012171c4f90a3e0cb2114c5eb08120b8a083d00f20723fd402c903a812f142445a88ad00a222ba048c0970642024c048892681b7) (ReplayFast.packedGroup 6 0x18cc3dd88fb0a3e13ec21f466f8c6619bc2b846e3a17a00247a1466f81f6109e3748690877f29443dd84fb0dc6136a1b4c845273e4fac3ab886f26c204f4337835702a629a2083c427172e1264083836886e7120423d8473089e1c24381832c869f139469f42cb8d8a0b2c07c40bd817a09662dc91ac817b4e7c9e480bd022b2d7485940bd965e20249f5884f1a7634dc231845f017a42cc0088379097e132440b8373069e46b43d587b30012335c3ea87e9077e045451740bd88d6096422e80bd1d360dd440b40bda29a18dc20a90b306f2223c10a919f0c5201b416480ab017a08ca12cd14d273e4e2411a8259233e2384859482388d2214240bcd5d2359140e0db8502889b1344226429b87ae0a6a401c1b71ac91fc622e846b0856469a1cac5b5273d0e461ca83908fcb42cc0048f388fbb207c37385248f93113c5cb8349075e0dac0654429890610a23d1cf131e423c5c78a86e11e4d019e7b78f6b00ce3dda073c0e70065010e02187a326460f5498747a387b20f5c97f43a3874640d2062c55d01891e460028eb08f0f149c196476d8992133c8e64765a33e1c9e00790b68d1f1c9c05342f985f22392341c2570c5a081412b857b119a2d1227bc12909ee50140574445888a03841b14401835602ea186c30d0802112c3dd45258d1e1fc434c437f890625741b186830ada0dfc2928af708551d76241811e850f0324061828727b90b3624680ae819f0b340674753853e07c23a7c63305a915862a5854d08b10d8608e852f0a4a1a0a013cb09004e15841b04381888e0e041a2411f823e02ba39ed18b23061a748c4434386ce15b43b18b6a86470d0c04640fd8ada03f435c8323051e2eaa07ec56d14ce1cf432b407981fa01e4368474da112423438f908a8e87421c30690848e7f446489086fd22391cf616986d0884f113c31284268e5b10bc214862509c91cae5b686c88e4b04cc59c889e8e4735cc36847098c4a23ec2828b968e0f1704377cdb504e61bba381c37f06911bce1478a188dcb2ff41398ba08d9315d41c182fe87230e4419646bb87062f1a357cb9715022f1a283c5750a0d1a8e26389e901891a362ba8615146d01e6169813280cf1a340338f6d1eea3dcc79d84cb0b7201e2346cf51001e3c5203cc3791e29019e7ba80791eca1a347bc85bb00ce054c0fb836b069210c4574820f1e29019e098812f00ce06ac7b8468d9eea01e47b286a31e2a04c410781530d1a2ba450781f68d1b1aec78a40798afe18cc0858f1508621abc57485bb0b6a3de47b880790d191aee2dd85b51ef23dc435180f70d7501e679d8f6b1e2a12f431785bd0ae21b247bb85791ee62ccc7b485b91e5e0f4c04183ad046a201c4058efb04da1e4c07880791b1d1b2635e86a306811af622780208d77003c7a8468d9ede18bc21785430b7a15c41a080830d461a347bb46af840e084c36280f905963d42356c22f0c5e143c041832305a6098a351cf6b0c5e3dd410386a30b723dca351cb790fbe253c21ec4310215019e1038f6b0b6a2cbc5bc87e50f9a1f7c4a78431087a3d9c1a4834b06d60ebc0338f72887b16d45bc87df129e10f478a468396d6120c2b683688cff335c9b6935085ab15f421582d5085d19e623587da8cbb002400580011cf9115e27f84568c3f08cc10042c9840a0b24100461b801a3cf2309c76d1f19184673380011dfd17ee3388ecc8be300247b645e99e1e002c85045c5a19a002c78a45a58012443a2a2c5450012003488245458eca3e32280c5010016000475a45018a023d520f6c6bb0461058e0b181650461017602e81ec871307dc2a28850850315ac2d7868f07122de205cc281017112b635b88d5095a02aa2ccc34916420d1a2cbc06d063e08742c8c2ab046115963198add040a065c2b8455f88d220c203ec07d259914d62d885b51f5d018603089d90b662672167c2a5059d06c60d8819a859f0b3c0cd4533837a14c6152823082df1c7c0b7451b86de226a28cc4b31221145e7d485b91f71144e2dd88448a13080c102874105060c641194501800a392a27ec00f1e3513e6356823289eb278c26041d9890a1302018c0370062076422242a78a020b4c15340eb87aa03aa1f5c1b707d513be078846b013513b61038cb303e90b9e1738200803715742a7801b16ad12ae142828b0d891246255849083f31a740fc44bb854e1d4c1238230894703c45004497892e434a250cf610012437204cc565013112760018eb289330e042398366892f00247ab4495a7822f12220c00f21c910d640281090a5e0da21fec2911a1d05be2d8816e84cb0544341867f063a09921fdcd7901621f3411a8151029e06cc0a9885d01590fce34e846d048229dc5aa43f1801e42a21f5c59b10390e6e0028e8e81ab08fc1cd407980f203521f0c7cb03dd0f761eb84550b8a22321e3c0091ecd0ee6265887e8617117418543a5899620021cdd3a914250c860df8230811f08f404743138b6a30a2188d10700123e3a187c3af13a1093612680f2860f003c88843038b56186c2d242ff94b21692178c1670ce10bbe32c865d0966352a174c1b70c210b9e466820485cb13e416284da85c70f241e5861f09fe2d3216dc6c90d461c2216ac4f719061c8a163c20305962d12160c57d04fb36041c2827512860d9213ac0b715f509c64be8020843316e450441d5850a)))) (q (q (ReplayFast.packedGroup 6 0xac371862b104a27242ed88b7273e4e2400790b7041a057484f862b0e9212141404303808e216c18a802b0dc618b44e4835b077e109c90391ef24064fac5bc93610fbe17fc8ff86fd24020f4c1aa836b06920d1c21886410605109e3168427046a003c86590c50ace3f521dfc81f062a0efc43045ab8c5a268410243bf889e150c1f6851f077d0d6e49c893506b50c5601586e32366469c2dd862b216616ac8cf85db235e0c542ff91ab0db20e5405887e7047a191c8a684310e91176e3158825089e036c52885db069516ae49a91a30c561b8c8d985bb09d2154c213914d235e08d42ff91ab0db246b459d868707a61f9c4d887a906b20d540a987f106d610c432085aa884f1b1407d82c9084d224607a88910b1f0dac2c74691a3b23ac48ae823d0d2122462e9848d1025216643091a6875b21641d6488b8c5617fa140c431050210ba320c69b0c81011e0238837a33a1eae00790b4808f011c41b4369800a1c5c757420b841642ea115c5bb0f55055e00287171d45011e0ab83690456216c02386e28baf0e141b34047939220342eb84c9008d217e0e789b3062d011e9cf93c90cfa11a40238a6e901b09f421e471791622d322ebc89523f510f600285d686d308ac0ab885b06d210f438b86e3113a1fa69f5884526a61f44393823f027a056486088e124191c5e115885b02ae0da421e88610dc627249f5800526a6175c30a93b313d519f600790ba8c2b18cc11a86c5059208cc19584ab051a1c5a2ebc00f1cf510f642d815704560da4286886086d30da42eb86e30c2a0e5c21e46158f4e144c3ab843d0e4e08fc09e81530b56235401b45d78dc6154c90391cd0b7622622e7c23f0cf910f63c885bb087a3a7c7568e7b08df08fc447443d8b761a4411f872686d31b8c3d3846f0b9e21842dd863306d24fac9cf8569000a4d843f3937b0bae10f41cb8b4d121a2f7c21883031faa408434d82130c8910f67568e7b1d52084c37e843d0c8d175e8f990bb1d4647dc37e821319b62d322e7c46f0f4e1b8c2dd85cf23de4fac2b4936126f62f7c80c45cf8c4e1b8c2dd844f0a860fb45a6851f08ba136c2e6834506d600145378ea288df1e9c237860710c2182c49c86e30b7618cc1c08b79000a212c7548ead0dfa173c1d78bac870315c41c185d70c2a0e04013834488df24e435d835a8457055c42d86e3236608ac2dd87e908de468a3f4c27d11651c5638a91ae8f6716ec38ac3792165181e6b593c30c0e2eea115c15723661b8c2dd885b234e08ac38a919f047e225c2a991a68e2b46a48d986e30b7618cc28691af0d3a4e7c3f385ff0db23264320820708621b1448882351121143622783ed0a861c2438a422ba34e1b8c0ab91b30b76216c115919f047e225c8d3844f169a22ca115d1b30dc616ec3198553235e0da48d586d9072a1f9c44591ad0dae068c36a84bd052e1eec115820286d318cc2ff415786d220a40ab83690dc6257c286836902ae257c4b4863113d605643f488b68a1b250428687b302b21fa606a87268f6748243d991ce8a1b483490a87e923a90dce0028ea686b70014752415786d220a442d83690dc60dcc42f88b912be055c5a684311282203428685b5072a4e241ad8895239514368f991d108d21432406d1f7242a11a440648b99272055e4af894102ae001475487b31d3d055e90a8ead23aa16d40ab48b5801e430a42fc4150b7a2bbc54e88b510be0e5c5a684310e4e08fc45b80d5041a054c62f884d051611a48a848b780163d3245ac93910bf215c0028e9f047e083405885b91d55215e0028eac86e72a9c430435d8e060d721b4c85b23620da455391a72352257c8d7894110ae467a083c373020d0da68d886e3154e469c4a0919f047e22d48d1846910be46ac2da836890bf11a44a0919f15de46bc42f90b2916b24e4459ce9b00023ce242dc85b0db922c62188316915f13242dd939f279235ec85d88ad8b7611ba454c6270bfd0d9e4548366915705b4454c45d09c111be234846e914f1eec12e891091470ec461e48a18b7616d490b489f8416430244ec5bb0f4d225e44b91ae913308fc33e90be912f223c859489188ba2142430c00f217d217651d87ac90b312f442c485b802627d2286c20d0a191ece11f87b30729216622e818490af07448594837a36220a600790c88a43120c2908b6a8fd308fc2da81928fab004c8f447b3a712284a0abc1570f5708fc4d8469182ae26c22e4c0a516a602aa17ec1af134d0b362e9848d059a14bc17e42b595ba18b40a082b489230dd444d427f84fe0d1a21cd3cf0b9101de2bd86910d2a030421c807716ae12441c546e98c5a095c17346e796c61fcc0d982350c7e171c2a4c3d10a910e7e0a98b630fe606cc11a839e8dbf10c458845a1810a16aa27cc3050dfa0ebc66f448781ee10ec0d585a1119109d62bc838504e90a2e01b8285817e166213ac36704ea121c1c5417f8ae61884354882702fe16ac18d8285051603043488b030dbe1c62213c8250ae6109c35484f8884f030421344b5870a2c5c2cc847916fa12d41b18a7f01c1012655880490d67283c61c4281850219a629186e71a7d044e3198223168203e417780f7022501060c2804101f503a611a8475015e1acc5b2866901d22dba21fc18d029100a60b38cc3005205220a5c14b00522bca1efc0fb0c66113c1ef8b0f282e) (q (ReplayFast.packedGroup 6 0x45442d80470dc6175c17f830b1052175c37189c9116e4e7c007938916aa427a185d1b3236246a48d785bb229a090436b81f885ff12644ae80b50f8a1d7215ed025203e290c80c428587aa2f9c84f41fda2a22d548fb4189808e04540fe818910b6234c37189c927d62cbc9b088090c822f7c363423ba3f647d480a83d70c7d07f642d8681008d0626049885a81c3045442d86e301c206248ec91cb0b764fac5979361101219ba0c4c0e103fa045442d80470dc608ec0c4828523f248848ad9205078a408a142c18913924fac597936110121b2c5ef915106f647ba0c4c25502a2053c52981bf0b920ff4299818904621a1401782848477011c08a80e10dc6216c4e48b5903fa1434591823502fe185c414417fa362468c8a691a9235e11c442840e183fa216c070919f04fa05fa070c85b04fa011c08a80e1047622cc37189c9057a488490d920505b705cc81142bd89c23a9400190be8477129412a81bd0b921fcc0ccc3fd03110386023885b022a1b8c286874f0aca2d6422e8235139200cc459885701c206642e38851242107f6023885b0126234c33c885b008e234c08a86e304760a3c32081fd057a408c910921b22b648142358b0a857b27249f59361057a48749009159063e407a15ec3d3057a4d420fec8d3171e09540a881bf0a6617240fe8d990726032215ecbe708d2454a147d1b32362468c80680eb234d08ee42d804711a6045437186330616176c4e485ff088e22cc61d828f0476109a147c6b717ee0a3c100423b87a64fac9b0835506b20dac22e82ff030a153c69f4115808e142c290811510b6011c55386e30d3e163c2e08815116e1b642dc85b513d6480490d820d203e47d41ea855f274618f43f787f5097e08ec3ef9389193207c415e82da8db31b8c41493eb26c2002c7a28ef70abe3d022c7c8d30b1e16e421346cba032225480a458f91a61f8446986c70ad2163c4e291ee8d8f001473140e988ba03a234fcaa71282472c8eb91cd0d3e16e48e9469fa7d64d842af90108a43216c406811484b3003c7ea4115808e142c42d86e323621b1c08a91a30a4209642b487a90abe403208ad1a923621a7c2e08815235e096408a914d108e148655391a6822b170440a8521234e15a49e788b3235e360422e81148d8f1b8c42d91b1154e469c8068093234611a41ea895108620b5c8d6469f9282467a34ac2d30d8d1a4622e84bd04311a0646988b28cf33a7c00190b68cdf2f7c808437b86f626e230bc7fd001e185a334ca350ad1185e85d90cb218a11c42e345db889e0c2a070cb5900660382270c569279e00147588e9708da13822ebc6bb020d163e00288951d45131e120899681c33abc00190c880672c8c24c8385098e2214019803703c603822a4d0c92182214486345218c5e14821e2c46b0789117e234853e86e7004c8ed417387ae124a082c173020a0e340dc87b50b510b36249854909c1097e12f82cc862b095c0ca430b96b2229a0ccd20b10a248620c1d21f16aa45720aec5c1054e0d040fa8082817b0dcc9e6407b87a62482023c83702ba01ec42d80470dc6060c22f819906160c5405e44db89920c5c1b9c431270e0d2a185d20d242216ec2648379218106660ae845f033201ec42d80470dc60dcc18585bb04fa1e42185c30b27d64e7c9a993c9087a175c6c091d9091a1a048ae43738dc605740c1845f082a46bc8d982150f650c2e8d492110b764e7c9e485d706e5060e0ae807b10b6011c37186210ae216bc0c1895f0bfe136c2c7815927d64e7c9a987e32792003c86290cb218604f430684e1046a0c2c2c5458f882a1b8c8d191b3042a46b418b879f0f86357226dd1f12422482c231c3d30925060e42d80470c4215c42d7819902ba105403d86e304fa060c2e085ff013a118c26d815927d64d4c3f188910d220c5c26484310e06185c566858f0d02456430691568b1f474430691d289b7467c74d91ad2356056c5bd89b101ea08f48a6446386e646a20ccc15d00f6216c02386e306b6118c0cc431f899219e20ccc02b0c5a272440f819909b60c7c05e44dba3e248449058a4b22a90c7e0ac831e817b468c05e91ae88c70d6c42d815d12be136c231431fa7d64e7c4d887e3279208d418f831709c210c422e83490b1e1a5218fd1fb22ba0c0c90e419983320c7a26dc3150dc5118e20a86e32346085445491ab170a40321adc35b04fa216a1adc43d1165057642c815d00f6216c023835b08be1f944f587270dc618ac4e485db0e9212142258447085e118c26d4641800a3a8a2edc159136208f43fe447d8b7216d4909435b8aa6216a0aec07b10b6011c0ae835b10c201ec02386e308be27244f58159136208d402086c508fa15043374523846a26c2231c5230a49117e0158046884f0014755435b8aa621820aec62d0dc6469c8d4815d234646b41ad85ff2355101644683bf938a21521adc3d3165240320aec62d090218140838911103e19a4223852480f7057442d80470dc600ac03d831590be1e9a0bfc0051d3d040600790c480f70574371804710b600ac20a809d236608542dd8715236615fc33086370c421aa4413817f13b6468c8d691ab14960f4c9cb845d08be118c08c869510261c741808235181201ec536869f080a0402181c3d30d95057642d8047062a0c0c0ae886085030e5c145417f92720e0c0bf415d862a) (ReplayFast.packedGroup 6 0x15f48fa407b80f604048d6407b8dc616e403d81cb03fa21d43d4937b0cfa230418f41fd839604544f541cb8dc604548d4807b234616e4105407b803e15f40e587ab0396007c2bc807b0dc607f444087571052056431a8ce3202107f60e5801f0af21b8c2dc807b022a473c907823f113e02c20e5c01f0afa15e4371807b233a467c0e591b080f701ec080807b03fa1b8c2dc88750f524dec009800b001e1b741478f40832f15ec8e0407b8dc6007c0cb919d235a16e40fe91a30312469c2bd91b108d204548d4856d0ad601ec8d0822b056206545498bff0caa0b5a115d42d0b72469c8d7881710460dac1ba8303046a3a6c8a682c902d60a2a0fec197003e1b8c2bc857d238216e443a8b7926f61f7c15891c1238a04548de8189003e15b42b586e3032a1e3427691c31e76403c13883d7073246fa0cbc1970dc607f42dc810083fb065c0fe93eb26a64ecc11a819483fb04544f581978dc646b42dc93eb26a607f20c4c01f031215ec41b801f0dc608ec0c4822b032e27249f593530af22cbc33e801304b24d84404830a84b305648f28635202508ae0c481970dc6007c4e485790476468c8d6820b80f64684142856883131b8c0cb89c9041608ec3f28197022a007c37180130dba143433e93eb26c22cbc4048b790fbe0622105c22b0fca082c00f422b8fca20a437181970fca22743718115032e08ec3f28259045614343f4422b8faa056400991eb0456472212cc7e50476065c08a86e310b614343d38513087a1d5c30a93b2830302d458b8385088e07ec073875b0956060211dc11513e1065e371801f0476065c0098259020221d49bd87a90b720c7e36e830b801e0a3a15ec3751ab90a3e5ef8fd484b3082c33e41978dc6007c11d8197002615e400790bb217208248624197851e1b8c00f823b032e09640ac87271052003c11f89b1027a16d43d7938903de083485c88b50d7a1c1212cc01f04b21b8a0cbc23b026a15ac00981970db90a3e371801f022a27ac11d4259802608ee4fa91a10476467c12c91a3235a16e443a8285938a403212cc5790afa46c48ce91ad039716e411f93eb26a6072a11dc56b01060d044fa91a10aa6143c18c8325059e051c0e0422f8af615e48db420b8afa1eaa0c4c00b0ada042c5ef84311e9e3f5445f902082af113c58b4115803e1b8c2bb85730aea06240ab91c5238204548db4157803e15cc0c486e30ad615b42bb8575045e082c0ab9221240a004c1b491e882af15ac2b685770ae615d4117815704b208ec142921d2402001438b8eaa850b15ac2b685770ae615d4117815704b208ec4e4811b1392481c80c83d3036e0efc087425982ae27242ba8259243a22bc900425987a6117c2fa8f44847747ac8ef8a4323c9055e2ba857323f247ec8f788af02ae476a105c573105215cc2ba823b04161b8c08085b90ad21ea49a8846910c1082e37191f923ea472c2dc823f041602c211dc573105215d411d86e3020216e4158856927d61ea49a9935108d250ac11a93b7203108ee37191f50b724fac9a98195046a4edc80a422fa33a46c48d391a3235a0a3c23493510fea1fe49c493c910de1d5c0fe919f047e20b49d041fd832a08d40e5d3b72019062600f857703961eac0e5801f0dc606244e485750ae607f41178553116e15a43d4937b047620a44e48bdf1faa11bc808423ba3f2472c23790ba845f1b8c2b9857503fa08bc4e485690f524dec11d8bdf203d08ee37189c90ad24dec3d483d3075a4d42117d1f923ea40540db823a83fb1b8c11789c903fa15a49bd87a90ada0f4c9a8845d165a10ba117c57506e507fe0db810e8397062400f85750ae615dc371919d236646c48d191ad07a618fc0db900c8313007c2bb86e303121eac371801f031215cc41486e3003e06242ba85730aee072c0ff810104130f4c2dc883e83ff1b8c00f8573031215dc2ba81cb01d207f600991e4839715ac8fa85b90026476c85d81970b9e472a0cbc3410aa61ab20c4c575234646b4074c5b901d1046e2348aea822b117c8dd40e987a615a49be87a9180d03863fc935080ef244434887ba803f216c00f835b022a07f437140478c5a095c0238151029e046c03b81bf0676065c34281ff077a07342a68718808f095c5a285ab03960d241a58407096e0e8200fc115003e03a2020d1d3202247643b6887e803f011c42d80e10312045400f862b0bfe1b8c4e48041041208bc2b48259001e27147ea4259a7d6213c8fd91f123ee40548f991f510fe4e7430683d70d9d08be37189c9178e0dac5cb83af0cfa2cd46ae901e8413468c8d6900d235627142614041808e216c08a80e103121d9412b820900820f7c2a085aa803f18ac2eb84990902007c6c8852518ea0cc20bfca0d0a4e15741f240e181c2045442d86e302fe0a3c0fec00f03fa16ec86541fd8ad23f544e290ba83070af480a417f81c2045442d86e302fe09f412c80051d623a940b98eaa82ff045407080e98dc60854806887f235903860c480e1022a216c371830b01d205fc41486e3139214349f5939f001e4d849c4818303fa0a1480f84d90a3a3fc20bfd1b32362468c806914d0b760904238817f0ea224fa074c85b0dc60454070818906161434074800f0a2903a60f491b32362468c8d4900d235e16ec1ea85690d3a18ec3d4822f21663a6c418888f041e03a2185c18901c2))) (q (ReplayFast.packedGroup 6 0x134408989e308b5101e1a081950562087413482f704dd06c62e081b102b906d6317848316d6134c34789e3036a1a4426041b58b7a141c317870d036a098e13182ee836b18bc0da4323972e113c2eb83491a3a101c1af832283bb04c40ee8132845316fc0d58097045210ea1a1c3850fa620e42058d46857718cc24189110982138c258834306c503be0db899b0576201c077935326e24f7219bc483016a0436061856d085e0cdc08540c3816a120c6c8895d021a126463a852f0186029a2a5c5b50b764bd227ac5b90b764d221c0c633090613d405340cd8c0e0e0406643dba58e4b241ed92c489cb16e42dd926c850f16ec52a410d890602d424c868f050e043406444bb8b6a16ec8ca43db87ae06dc31f43c1911e3f4a066c3db0c0e152c1e080cc880716d42dd93468783100c33942479d9e000c88841f5848e093c25d823105a607d2110c5dd0462087c15280f8824315e4319812083630d040ca82b1044608843a0831d05ee06c21a2c3c106890dfe2be8151029a08d40a98388866f0cdc223837f023d0fde2da85b9212902362be81c71b220f943b184e501190e7e5978af90d3a1c7c0c8839f08ba0fdc65045eb92762faa17fc57d12ba120c6c883e50ec61cb42be82fe80c717742be85bf035617fc61b85eb0bda1414031887b0d991a6e0a9843a8d2302d408e41b596d64f745e781b50de1199e1b5815303ed15463338550856b095c15a43818aea0e021a1c48306850b8e20482e289cf2c54273468d8c422512115c54d04551a162be86e8870f0e1c346454b8aba1caa1b0c48306c113ee2278708858f18b4163430d8a9613ea153c2a70619181e2ba86068c2319c43084533837e14ca340c447161101e62828078897750b425d45e38bc61dca280c62b1319060e3128182894f15cc44541058aee041205cc4a70171045e08b85008cfb16f456f46798b7625322a7c1230a9d030e47780c284c70a0c13143298b7a0ca21edc9350aea0f6a339c5750c0e1b245bf832b0d6d19be2dd85b9255119069bd8d6889f713ec21187ba8c7b39d431dc0031fd9185e82e83d725dd18562be8a8907b71bd423d83cd07ca100c5cb86068407153c18540818c62080a03fc46d0102317c20d807f07b502663fa9361154a0262302c5b9072517d62c99134824f11b4093841e8bb7132c05e45cf8b6a4bc22cdc23d01d9164e1e98b468b1f00247cd43a18b7216d477542178026442a042c3a1010a085a2c5c5b90b6a4c422b2cedb0b623b622afc46908d645f2187cb4d061e24322acc3970121153e068807a8a83422c05a90088a47397c49c8fde84e7361c13980c6804b16f4311870d004914863fb855e8a3b00147644515a152444c8928e8722061b840ab912a8a2718d44e287b08a1f0f5c0db859b0c691436007912889fb444c88182751d0d13b62bc93bc87d30f4c1f444e187ae1ef226cc00f1fc104763178b6b0906134c215868f023a365c18d88e481a3003c00580d11de511e67fc80e320050efe800900910a2401a1aecfeb1fca1b847e943258c5e2dac24184d304561302068c0d1001608ea167c7a91381074e08e842a804f15d4317893507060d7422784470c0e009c2048bac82431204302898b085615743b18d2a81a30f3c0e9862f059e0344192812107aa003c005801303d204d41df8479096e03c411e87eb08ba0fb43d144b7801e17a223cd0a507d6442a1dfc62f1e5212142178f25097a21fa090c00f00163c6c0908f28864b004c005800f047e07a47908f192766154c3d7806b169d0346007800b00260f3c16781d301a218bc2e088251e51034631783251e4a0f5411f81b70b72272c5fa83bf01a2201c4cd4325864a17a41f5911b12723c621f5c3d707d50c962c98f1a8243048424085791b010b3e3af81d30682170409a80130016003c78c85530a1e0c6419281c1059d11be238824510e5048630284810666048421541d385b6002c00781d31e3d1126007800b1e4910f60078672824f20843e8881926a6338c0938c9c884f1bc427d871a87fb0e342ba886c87bf15e461441d3801e002c1e78f25099611540db83d70b72201c9bd81d3109e1bfa1e7c00f078b002c78e43bf836e0f549b09353109e20c42ac93b6877b16d445143ad979e02ba1d0c5731a3d0e4e3e9830f162d080e6588202861f10c4187437b852e09c6311827086e716e4586436980b2464a1adc71d0b161a6c16c433b8e161d1a198cf5d0012436218fc65d1c8a000c789430b8ed63d6a181cef900123f5a086c31b02190b6e005800f1de50a3e009875885170f64594428590421fe412cc6b314ad08ee00780051c7d08ae23c80bf0d1d085600584fc83fb0014734418388e6112206acfa10012446a020c04104561b8c03d821508c61e9a020c6e300f6062400f804103fa0354230887f03050356371801f008201ec0c4857d0f8221fc807404184561b8c0c4807b022a007c10a80410af2118443f90148083010416d9220808308ec0ac85b927d64d4c31a8b2f27e615b412c87a70992068c37d83170862010411f80d50162235c810425982b216e49f593530c6a096414b902509922b8212cc1590ada148c102423ba422132480d822f836e0f3a10ac6e3031201ec10a887f201908ae0c48858832f065c90d420ba43615e48fa41fd845e47e42be91c4839716e444a4101a382) (q (ReplayFast.packedGroup 6 0x1168b2854f22e100fe3ba92408033011403385530c66060419b810b059607ec10f834305da1a7c0908501019a134c173839f048a0b541eb93b7036e1ec43d6876926f62be402b84e1021e006401f8e5c85ab0b5400180091cad0b9e2be82e7117a093c0b141218302011403382cb043e0cdc2a98121061a0e06203815c861b50b40b188bc8303011403385530c66140406680ef05820602033c045051e0f1c28080170c66028c1c085df0e6a0d7417c873b172216ec22e847308f6086c03380f1099e0f6c1f2832d061a17342f7873707c2038c9be83d71f250f86004800d076a26bc88543db8aae138c3df43c7851e0114090801704f6177c0ae8407069f06ac661426984d2187a191c6330a110c7e58a8303849e0882033cc5300ce479c8f091e9048a214217cc185069e2442033c011219209142a44055a1da00449404045808a019c02a41e39b2217aa033c579154d0156022805500ce078c121423b84763a0400290ce8477003c24e4067808a0154348806703c61a7a033c0450c5e015401381e309a608ec176832305f2000c00480671c860fac72b42f981de091c16a85b911f90b5679280011d1d091e1238f14847703bc2be88bd04fe4ff4083815306d616bc25041e38d220e1458b844701ce285c34880730656078c648875a81df0c7c32e823a814f15f412085cb07c1015602a87710bf601562ef80450c5e0d7414780550022003417c80a70e76120c5b582d5097a3c540778f24814f23f405342f98b723c9202ac35d008a18bc02a873b09062dac16a84bd01be03bc0c9cf930012442a02ac28f0bbe086c02a835c821b16947cb40df878e4382047cbcf086a1374515940880ab023c02a88fd0b6a16e414c92f080ab3d9c93e91b50b720f5c0788b2f16ee1d9c02a406b900a13745ca405380a62a8a022c501008a01ac06f80b506b9037e02283370c2201ae02280df066e01ac08681930bf604340c987350b760be40048f9711b23cfa17cd0b911b2443a0c9c011001a3c5c7888f2b0b463ca2086c21b021a0f1c10d90e0821b003400880a784363c52035c0df008a120c035857d173e06845f58c8309721ce421482f9014d01ae06f810d00d6064c2dd830307b608fc35983c18982000479f4303990e14ba08bc9b1150e02c2086c6711a35037e02280df016a0a3a06fc0450906043408b4045808a037c7fb900b201216ec205830304363fd411f86731ff2055c1e04673801a3bd2205c04501be402c2dd90091fee19cc7f98013066a3fe41608ff481bf011406f8303070a2c5c3e98447075e0a1c073840b0d02239c1b14303808a0bb64e780090002397a06fc0df008a0c0c10d8c4d05da23f4263cefd001a412a1aec35d1dfe00247ee435d802221c2181c0450c21037e022867301be055c16084c71272055c181800f06ba1d7a263d049208e409c81c90450b76131a2d1c5bb11b1037e02280df008a168a339c04501db03b45d98e6481db00140018fd6808b011435680ed0ce61cea359c29f099e4e844e586c10f9e01449bd8ad88d5b03b434fc69f00060024720469f9cf2000478745ed847e09da076c5ed01da0114303867382ae0e1458b87d3088e039c2058073183e05d466846078ee217ee3b08f7a8bdb03b4121c2431c920024740452f800e003472443db9d8e00047bd40ed808a03b429783db047a17b411e827711fa16d40d58fc7001a4bd22f6c385162e1f4c22380e7183e09da297c52f0b3639740048e948b3700040018f2a8a5f03b41ed80448a0f2eb43bd860689833a840068e4287b716ec47e40ed808a03b41ed8b9102ae0e1413e8b170fa615ac225844701ce079c60f840b02660cb446482c487b703b402283db0a0e15f45cf88bd04fe041c0a9836b0a5e12842608ef08a5f16d42dc80632689141e76280011ef10f6e02280ed0b760f6c2be8b9f117a09fc083815306d61284269c4c11cb6002474944c18002000c79444a1894213040048e5303ee3962260ce8b03ee3a42250c00100063c9c1c48f2087b70f6c76180011eed0f6e120842f1d3a000479d439f80ce0024123c0011cfd03b602280ed0326091c10d9280848f004410d90ec832719c412340ed808a177c076821b24fe00347bb40ed848210bc6298167039215f45928d03029d01ae2fd8003000e443a022c06b008a03b40c9916f22da16ec46c8188832726b40078335216103b625b915f22de45b42be85bb01da024c8b3810722d64e7c5bc886f0f9a0e7c8b440eda2c60034796406b80d603b40c99237247a48ec1eb81b710ba2a8a0c9c0ed094203b4007800521fa28941228e811272064c1ed40ed81da1394260883b24d9130611e842f0fc903b6076800b0b3616e47e6406b80d6289426084d3244648dc91e923b0afa18541eb85d7246a18fc91c81b306fd134e035875e89a321fc93b44c191121286009800b1ef501ae147806b09ca128491692710afa09042eb926f111e437a250c4a1048210bc0c4406b851e01ac258c00b001e3caa035c00f001600142dd8f291c7e055c49c8b1708623c9c0358ae91e410a3e147833a89332c1c924445b87ae4be2076c23d0b7603b2217c0f1053e133c360438984820e221e0c3c1200d0bb62dd832f05da4152090c4810af218bc0c28911002e048401384470fb9048600b812084f709ec051862f09061a445b580a71222) (ReplayFast.packedGroup 6 0x7ec1a18580804f007400c80270a024202013c01d0032413c013866100c60cdc7fe8241012a00cc81f802d11f900ce04d8032812b006400e8661004e0cdc7fe8241013618bc04a8103207d026e00e8019004e2e7c35d903f0a0e09da04ac019003a41e401383371ffa15f445e93fd020e054c2d7838920fd023e2db907c80c7006400e809b20b100b614c832e803b00740168337003242a40048f34803b009c01683370032018c31982cb02162cac1a1801d0a020f8200ec027005a018c19b863302160b2c5958343043e0b9c21882070aa6006433080a718de02d411486e300c2023c2b4884501e209144d8877f0eae02549db801d1db502d631980cc814f1984013802d00c60cdc31982cb043e0b9c053408fa52e2ba49484063823a1404013801900c64cd499792bf0b6e23f494c857d125a0f82031c02d023a009c00c85530126018c122808f25824aec95e82ff256d023e05a88fc80c7024c2a98019004e023c93a92bd256e22f413f80630ccd023e04982410aa60064019929b252a4a5c17f92908067154c013801900c64e2c0478032823b0064013862f0b822a9c9fe8579023a4a6495f823d0205047601f82450206044e879810f80123dfa081c29911fa03f42d88535001244a207ecfad0012449a01fcf6b00124392016c027005a00645c886711d96000c881402d805a0064280803e81cf46342d9918481873ed42d98fac80a716cc96c402d8cc2014c06180e7005a18cc01389ad16d6044c15d402d81ce006401380c30c6603f44228b790eae1f7c016823504022d0410382bb2312460c4fc90a8805b00b40138019276e461c00b82ba81cf006407e802d048a040c04580fd004e014c06186330b5e01842b880f70356088c46482f903ce11cc1af80e70ce1040e4228757276e25ca07ec0190f8e440a061c053005a009c00c80c325764adc96081b7100605bc0a9843b2571030e00c802d00a6030c013801912e608fc4f29353016a4faa061d2ab25b60e7c97040b585320182029c02d0cc204d40138053014e09ec01340a7880e06c2029c053013700643c24053805a198409a801925564b6c4f2875700a645d40da805f953e4b62029d2db13ca1ebc9c487b10efe06dc11f8dbb1b7a332c0f782b70dc63e2c078829d0012014c0008d8f0b1a017c24d8279140900fe96f8011225900b60168019007e140494c403f8afa009c00c803f125a120476f800725bd023677080011f6900ce999888f225d00b600c802d0066009c2be8b1506062c8a016c019004e00b42418033007f15f4496809a805b00b400c808d007e4a548b8929124ea4a5c94d871f0482099201fc661004e006410d809b08ba00fc8c3918d0e7a064204dc57d03c6071a01fc019007d018e0318060811b00b400c808d252a45c493a929b0b6e2f34047c29f0dc502360138625003215f410d808d08ba00fc8c39175231a460c74c83770dce054c15085ff230900fe371803f2556001c764408d8afa071c5f58d910ec6060a01fc0f10cc2090404d867104da1f2c087402d8cc2009c01f808d005a0e0401388f10afa2c54591942d046207544858b62811b0c9408e402d807e0064016808f22e100b600c862f004e15f4046821b014e25a422e918722ea460c8c48e99230a0ddc2d8802c811f00fc330801924f2099c93a824100324a4494b869d0c5e198401386e301e217cc0478a49052a119435a8179006d029e00c8027011a117410d86e301e219c495592d725ba0904439403f803200fc03385f324f1019e2be895e807f0064013821b006725fc93c40278032009c26c902e804f00cc01f8019004e49742bc84811b020faa013c033007e0064013893907d5009e0138033007e006492a806724be4964090880322ca056c05a8eb680cf019c00c80330cc2009c09a803f0d22029c158832280cf00640198027246208fc033925f0ace4962053c15707d5019e0138033003248c411f9255026a00fc3488045014e496c34e9231047e04d492c80670f5e4d4c43793eb0cda06242fe85e4814f495435e815724ae3adc0ad810324b100ce01f8501006618cc0668019007e009c2808033014e02d433140a78a9e029c319813506460aac1528269095603f448881fb018503f623986a301871d6c3314033807e006401989390cc500ce013854f007e00640198483016a030c2b6842b16d60d8469f40a7820e113c1f684fb08e611ec1af832d068a03f2019c339069a0014007851521e5009e01f8019004e029c913857d16b200cc1f5d4031d6d033635d80cc814f00642208027003200fc2be8b590066198a013c0a7004e0064280925c804f029c01f80192462489c2be80270186024c92a857d020e496c92f923122ca090492c82ff8e3e09962db81f8804f15f401f80190c5e009c4b49255020e435492b925924b6083c13240a7814e006428082ff25310f8676f800322590bfe01f8501003200141608ede84cb16c41fd40a7807e00641328441031200fc2be85d7014d0996330801907c1029e00c8661007e15f417f82c104ca06cc28e83f1014e08340028edc87c324e430a80051d790f6e5018a610e250c9e14b8326878f003c897439f847e159a186c00f1fdd0bb64a385a68303004c8324121848a159a087d2df13264b8201fc019007e006421e4067a462489c40e925880af1e6c7c5800b2481))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc14c816f00bd019e11f854f25c20a7c18493a108ba1f2c0b6935327664b5a02bc01d024e019c4bf801d00ad049e009812682730084386826309ee031c13983ac824f00743eb40578436015a090c87d12bd041e00c857d11264a643e088cf2535038e7da8009225d021e7d880092255019e93c821b2481014600e8784809f4ebc96f897b27162acc8ba82350e3a013a011c01d00324ad4011827505824c7c947823f263601442db85b126424c642a7829924a5014600c82c1251e09d498f823f00a2045c92940518a9e4ebc14f93208047007400c92d5003a00643c4401d80a2008c00e893900ce0e4c2dc8a2500b2153c91b80f704520b4c1a1870d00c9019e160860524ed0146011801d09960e14028827504fa0d241c987d30ad615b421885b90b6a0ebc20e88191036208443588090fa20e9c1e8836308ba04a4033804d071612242948087019b03dc5958342810f16e4265808709ea025409389ac810f153c2758bd524d5019e0309343047e0c9c9d040518582132c49c838504ea0d241c987d3086216e43378103075e107495092a7009a206c40483a707a20d8c1c58129091209cc8b984772549008e00e83850032008c96185b9068e0ebc3f6905080470064011801d070a09fc13a8067068e0ebc06687a500a24d02033c08700cd033600c838504fe09d41a383af019a041c0718116820f09f42b6856b070a0d1c1d78275273e4de45bb88fd10de12f41e883d70a820d8c11f93af08ba0c9a066d041253a009e1eb8d768047007400c82c1004e00645f2801d0582008c00c8ba500a32cbc40484e110824de2011c01900a2008c394838502721382028c2032081013e2468698804f16e407f802384064a7200ec01d009e008c52385b9004d008e01180510436013c00e904b24e64acc22a880726a60332028c04f003a014452380598b7216d49654051803a013c01192b120964acc5c892af07ba06dc10d9272809f007400c92ad00321a5a00ec059009e041c00e8579057e0f7c2dc85bb03b50076011804f020e01640288a47003a16e40ab8982803b16e400e41078046014402c804f024215e415f81070046014402c804f07be04860ad81210b724182090c12102b6418c11f882f01ed056e0ad812082df1f44550415b82de203c22a815a82df1d5c066815ba5f2055e11f8298819b1a6c31a404f80b2013c066857902e1033606683de809f016426580510046055c0ad886307ee013c9bc415b82b6218c0bf823f10c605bc08b417f87724d0a0b8c863185205be2dc800d1f85056e43183b92545055e265815720be16d49bc83b51dfd055e06681570996045c9be823f08b5055e1dc927c820b183417440ff8b7616e49a040878b724a74071829880b3021c02c40e393324a72043c0190edd019e2dc85b52671016600c861280a3086c011c05102de2934028802300261262028c019004620cc02c815700ce0144924902b244a16ec14f80ff22c6038c92385790ba6220c1e890d10fa2070c04381f081c708bc922405180ce01441ef85bb060d0146028903b20c6168c832405180ce041c1fe80e3053e1e5406b8493108a0f5c30b80510eae2bf493e40ff847a10ba071c87f25f501660118019106601642be807c81a315f4614407d820e30a202cc01925da416c95685bb053e016412f917701e24fd41eb92e680b3006497692eb25ce0f5c11b402381fe034403e8023066618a42bc805907fa25a42dc85b524d1016626586290af2038c02c848d0ba631d42c2852515de40cc43f926880b3132c0bf805922d20ee47f940ff81a200640ad40d181a2153c35240d18026008c03e85790626034c97883b920bd008e01180ff02da06e422e848907a201f41fe86090b7206e40b683e502e2041493480d1254505c62ba8aef070d03fe03e80ff0996004c0b88a3282ff48dc43f902882e316e459f40ff899603fc0abd04b10fe4aca07fc01902b6153c07f8121a4fa0ee481d40ff8a9e132c2be8121185216e497b92f925de083407f8437221504862be8157185101f60b78067803209aa011c019004605b40dc8575071a05fa011c0670032048401186bf159e28c2011c121003205bc2658059004601f48cc9169232210cc10680fe8047132c2dc802327b6153c8b5416f80321a2a090c01902b6153c09092ad00464aca090c12100464bdc8bc92f907e64bba011c4cb003216e4614937d0afa0f5c011412180324b9c93d92eb20b64b8c8bb92e90b7215f41bf824127d606cc2e540678032019c2a7815b024216e40b792368243153c5978809024248dc8148455246504862a7812102df45a402c926282432cbc40493eb26a6153c0b793af06f604820b7d03708aa4992090c12113ca132c02c847882b7491492183b92055019e03385b90b6a055c0ad927702e24b2a0adc01902b609c40b88021052e4a748b992a7086226020adc3692671055e2dc927d02e20332033c019165e20240338c29099615f401184d108aa45cc02c927c80cf00640339229002649ea090d03124c60a6c930411d9db616dc77041078b7616e497d41038b7216d495140cd8b72173a05ad12d00123eca053d0f300224aaa04dd2930b724a8a04ac4e51479017e02f92da80c71c7c36d403380123c22016cf37001242c2013c00d1f0900760068f728033006400e80270c66018c19b810b1fc2) (ReplayFast.packedGroup 6 0x640418341154e0ac42e081f5028e066c0d38cb10aa62d6a03dc023003219da023c87722fd011673680031fc5008e009804517ba01142cf802b0d060114023802300161ffc03d83d527463e5a03dd2db12b64b7a023c023008a00ac1588853003e157c11d843c808b008c007807b1fc6008c02288d3069a00ac023802300f6003c89191350b7203d203dc00f005601ec3418fe11fd2072c7f6407b808a234c1a6802b008e076a022c67501da00ac341807b000a002c1048005008a3b7c0ea8ef0808b00142348521008901ee01582b110a601ec00f407d857a4212022cedb16163b82011c0230089011e2bd8941008d01160079115001e04d4022911309963f7c007887f2235008e011802b17ba073c2be800f026a011403e91028047098c049802b0d0a0664011867484c7024c01586850afa00140058135039e06640118045041230a43314209809e395a011c57d004506662be802b094a09540de85c90fe60b040cc413987aa04e2015c02b041206d212fc4cf122909267f7816d1fd1082614783cf001e002c01582091e4903d62b48c730f5203d211dc3d50c1d076e00f800f00160f3c78f81db07aa2b92047c287011e295202fc3f700bd03d607a912284570f541cc40f581ea44b20f9c059257216c495d419787aa19a4589937c81d714fc5898b6081b71aa4312865701b6290203dc005001619d472782c31c81007e09a807b003e1b8c0c48041032e216480f80eb2439044e1ea8ad881eb03d489440d78f264e249e4829f099a2f840f9811301ad013e2db85b91dc100ae015804f1efa0024878404f845600ae015804f092d08560ad90d8809f013c077402b842a013c3318135005508ce0018e4e845f001474a422b803a08ea106c15b0661082e7d48b511f71080e1d08564840316f431180210e1a027c1f341ef88d615a44a487a903dd07fe527814883f70f4c1cc41ef8862296c1a441e7801e451a07fc0ff264216dc98d41e3801e44820edc00f00163ca20eac4631dd9071e1ba8a6e83870bb42d4415b838600640ad8496838707540e192290406076a0e1c1c3038e15f44a081db83aa40c4933925307ae469c3208ad883ab0cec0ea85b900ad07560e1804101de0e4c02b41cf8afa25020e3c0ef003a070e0da84968373006424b41b58662056e0ad828e836305b40c441838c720924299417f81060d0414185530b820c5452e81f482e318cc1db825501f60b2423f82490aa608ca0b6c4cf16c1056e10480568273070c2188878824f12145ba4113846a2642083c437124904061ec81fe81eb0f6468340d1899a0de2066c0f108dd02de86f80091ec5029e9e782cc80570014053800b03d200ac2dc8e56814f002c05381e900560d3472380d10089029e00c80a721ae07a40158648814f00140f4802b0032192a00ec01d0dc6009e0538385068e0ebc027801d23a6009c80840a7803a013c8e4804f003a186a01cc4370071013e00e86e3005700ac053804f003a02dc86280091e9502de1c28347075e09d405b8027204502de2dc8c8680370e141a4834709fe033400c82c507960f3400d8362814f013c00e834d00f61f9400f804113920cd4105404f8056007413e834d02020e1413f8347075e009c8074023870a00646c0802306c9011600f8041020100ae00e8799005500be11f807e8057011400e804f0dba00648ef8f3f005647ac053843b053208d411e823f229e47a401780f4814f478c038c3b5039d00ae8f0802b0af247948f4823f20260f5c594829923c500ae01591e9047e045c14c85b523c5008e2938a0d0aba008a022c01d008a314a028c3b3039d013e5c88114808b086c2be801d003d00e61078ae8805f00bc57a4023895e1554038401d804600740894023809e09d401c804f12720e1400e802300a20d2421880a7008a025403080f718de08a2022c01d0046013c1c28939007201441a48431014e1f4c022932f24ba16c44c49329108603dc11481c5024d011600e8023009e0e1449c803900a209f41a48431014e1f4c27f856d0b5e08fc02280b702b6006416283cd09ae1b941b14045886216bc09a8019205e496425185b1008a495c09c822b08b1029e2a780a7264a4204997933502b2200a053c54f13be0f1a028c01d009e00e41c28023069210c4028801d0046013c01c8385069210c4053810682b703dc114812785a601941a140b792721f4c13e898910860e141a484ff086215b400c81c507960b1405b84d706c61c1c22e865508364e9440c8a7d09d5041e1c28349086209f42b6856b0fa621144a493cd0fa2117425e8363079a14b437c8297055e4ebc0f8925d040e2c9c20b40a78a9e014642293cd0eae1334841933513ca4cc201cc04f04ea01442d7804f12720e1400e802300320b04948929904fa0d243e9856d020e10c43dc9293009a3dac01c9297001611dc91384b522e100e627f845100721c341f383630a3e1bba033c441244d01460278275009e007401182c10882489c13e8939070a0d1c4c48843069213fc2188019020e252422e8363088a0ffc5be8459038a0f2a027c04f003a029a027c051009d017e262907c80af43540048f58809f015c011801d00be15e401592e1009e16bc2b8862125ba25e4881404f8af200ac970829f003220cc00a834d09fa25e496e8621009d017e02b801d00464b7c033924125be)) (q (ReplayFast.packedGroup 6 0xe0c06c8bad0b3215841e68d2a8433176c78841a381863c720c2c009046505d60d1827a823f00240008e8c81c700247f040c380023a1a043c561058a0d2a041cfad0a723ed2018c633026a00c408582cb002e111c10f8083010d028e00480031c99021e04380310596081c00b80190432030c00c8633021610c40da80a30529030e88e80091f45028e5bc87df0012191c7d386fd1f3d021e01882cb043e18cc0858447002e04d4041808700620b2c10380170432030c319810b08621b8c07580a28187431c0048f4c8147487429c9212810f00c4165821f0c66042c2238017026a021c041c2b10106250415d80a3054e01ec6da82fb0d1210840ba811f0e81021e01880170432030c1618633010e16ec0718f2722820ed45b340e38012018c78540c38062086416582070186038c1478f2b22860ed48a380cb0cfe0dac22e834705ca0612147c0e3043200247e385b518e63c3210cc2cb002e18cc0d585bf0bfe100421d88c9030e165442140c38c66042c2188539018603f4319810b08620a3c89f84cf07a6086401e845d100e06149b082e507c5030e319810b086200241668fad01860a82166c633021610c400485bb051e31cc78342c980123ec2161d14900123f42160c0090006396215fc0090b363972018c019006209f20aec1a502ee19ea018c03102ba23c42e082b101060d0437182350446087415d807b05f608c40d2819b036604fc23e93c082bb00c43cc815c82eb2624165821d0461057631991eb2026018c3714031803209f40188017050d011e7cc803d1f2500c631986370bbe011c47885c10562020c1a0821d057601ec17d8231034a05d40cd803114f613a40ae42bb887624dc13740478576011c3c18011057718cc15d91111fba018c88142bb8f8e011e31b82f908ba1cd4023835c856f08c40d78986856b3d0437189b523e50a8619e8b7884a7094c1558204853b4274574909285371354322428f8dfa0a3a14ad11d2226446439f828f8a760e52143c2871f2a00447934287801a002488642819f3a002488a427d83163c6c0088f88831700340c5427b82fa275c6338397121a2d3460f8b7284f31e6479f42758b1e444a139c28b1e0509c67d28009223d09b60048fcc84d7429c0048f3284bf097c57642698006000478f41078b662bfc083426789922002132c3c308a60d2a131c0790d26195a04cc23d08d6026421c833e84bf243c22b425d9ca2002474442498c32028420940538a96014c97042419f7a16cc7db423b8b6a16cc9904221a40e16cc8ff4209855614c20dcc403037107e6464861d1086155c2a385ee83db069411841e38b722e020edc4270df107562da8894839f06bc0f64183a6024c1c0c19066839719e40e4c8350ea506d60da85b50b764c4a0decfb900023b920dcd3350b664ca20dad3010b664c1a0d8c83d0609069e26d904e834705f41404199876a1e920c1d30502e24c0a0bfcedd00023ec20b8cb3b10061f9c0a9816b826204bc103819d09f101ee2e0807a828f2c5415a40f58032283202bc3cf00ad03c658a822080ff090403f40e788920cc2047c1c9003d02060ad922a80f70ac4040406b8c5a2092031c5bb032d008e2b48471059d007e0318023003e06e41854063803e06d2011c415004500ae54585988047007c0da8497003e0c2c2be801f0056008c8d692591852073c04a402382b6007e01586830046007c16f405f80320b72011c05f00c6007c0158023003205c40bf8ffb201606c48024063803e008c01581711ff9017e02f807b0056008c319808b003e16fc0bf94170312023c0358b2f27e6018c007824880c70064839906f20ea41ac83880630e3e0a5c50881f880f700ac011805f0c66022c00f80e7210241f42df8471282e41e40bf908303221a74035907e80bf017c045807b0016007c011802b0c6603b60758f0880f7008c0c4801f07ee00ac00c907320da41bc03d907500d6133c8388b2f0dfa4fcc0d1405f8116007c015802301ce017c840907b20fa01ec23890830e3e171c597823527e603ec14b806b0daa1bf483f40e78032419a035c01900d501de25d80e680d7150c12e83ec808f16ec023401f8056008c00f80a30c6612dc0b8825501f60b240c182ab02d61782023c4cf0fb5007e015868300460064050806b008e00ac051801f002603c403b83db01da11744888185097a002c007914b1f660f5427a93f514ea0a5c36180f918de29ca076c0f101160064005800f22963ecc1ea84cf14d6097453640778c6617040ca834105622ffc0fa81bd0336069c03d815d25f24b7c32a807680d7011c0118019005611c41e783d5106202843fa8aa500d60f6c238808b003200ac051801f01e21a9c53a8a6b046a199412e86c514e21eec32986f280d700640508471011600aca16806b003e27cc07886a714ea29ac11a86650d8a03ec53888f70de6194c2bb86ed0f7501ee2a9815c808f004c07a802b0046006402392d102e245fa023c07b0b7203b401180190312011c96984cf10ed011e03d8023031216e4076802b01ea00640b89181099e011a07ac07b004600ac07680f5003206240a38b0f2629051e00c83d70b72002c0a3825f052e03ec12b8fa4828f0064341931681eb008c076802b0cc20f6c00c807b0142028c0c48bb501e200641eb8a750e3e078a076c02b00460c54a1689f30c66) (q (ReplayFast.packedGroup 6 0x12f463e9145226a049c8564089804e00b404480d121f10226013802d00ba00dc87b8f17076a43ec0828fda80bb177c0448027051e00b43928133167208b443d8027016a04bc0a9802701623c74743912900ba3f82058c0270b6a31cc5978ef310120ed466b8fe88113177c0d58027016a009c147802701123c74743912909861da47f083d906d9022601385b5165e31cc404808900023bca044ce3f03f63a3a02cc2910259009e01380cd004e00b402c80838bbe007413e4059804e02c4004854500223cfc2658b610175009e01382c9011203fc004820f00b2009c0588fa91f3610dc06c80831f5607444618fb281ff0164076c02d01c90166058802700b2022601680d080b30024016810f041e3ea47d684370092020c7d98faf0b8218a42c3402780b20224004802d1f46009c160408980b200b406880091f8a16d40764059805a034407f80b100b200b40048003021202247cf80271ca902262da88fd011104267ce802700a503fe016805901cb090c004801d1ef9016601680d100b202c4004800301fe356404480b99f8616e42ed8f48811310dc18b820f0b6a0de41ca888f271e176c32284bf0eee1f9c11c86470e020a8c3ec94390f3a02e4072808881ff00247db85b5041615a202cc0b1005a00247c080d100b2176c79e40b18162033401680d1016200640048275030a03f401b80cf9f5609cc7d740cd8f0a1f1a032c0090bda3eca01bc9d702fa319c1cb81a900ca00da058c0b1019e0a1c016800901fe3f440688fc50b6a03346438fce819b00b40688fc50b6a00647d18b8d1f823f241e980cd1e1503fe00c8fa30b7603b66398f0a81ab3d047d38f9f03960ebc20040b1819e0354076862f016216e405d40b1841e02c411f823d046a00442ef873b021a11d40ec40ed81da16ec39a40ed841e4e7c9c4873500121d4c13c40d5819e006401680d101da162c10780b10ad223f411f937b0032002406a826b04e2049c25e899b1e0103b601680ff01a203b42dc85b500123f0a076c62f18e6002407640ff819e00b4068820f003203fc0da939f271200247a087531f4d03fe10780ff273e31cc9c480091dee1d4c78640ff8b7616d43c740cf805a181c01680cf01a306ac07b8725167221ec11640cf819e00b400c8ae6819f00b40f9810f005a00246028f84819b06dc20240c98c5e042a05fc02d048502f6618832b199e0772059c00d21dd01de303802d826a00b403b82b1035609bca1580b3025d01ae10e806b11e20ada05dc011052902d608f8f2280f700047424077805a0ac403b8223125101de01686310b8201ec15881db016a01dc3988bed013d01de01680771281021e2e082b10c6201ec0ed80b5010e250403b8730816b0bec0ca407b843e367a03bc07b0d120652036c177025e07840e1406b855a0944a15406980123ea2029c26904b900b601682230c4e014c0ae8069035619ec6cf892902f61642034c02d00a605741118627168224a415582a504620a2435880cf00d1014e01680530446189c07b8989043a04cc0d480dd046209ec1558a1b0d71014e01682230c4e03dc09a8031826604c40ee829301b900b601680530ce200c2029c5bf035626244eb81f9026500c60168053006201dc2ef802d035616fc07b812f1672121c10f81530692073c21882ab04de06cc09d87b1279e3294335808c806300b40d58031026a1b8c1e080bb01ee04bc03680d916720ebc10f8153039e0aac4e4826f036604ec3d8937b07560ea416a83d308c1014e018805300ee177c01881ab0b7e027405d80f7025e03640358b39090e0ebc1e1821f119203240a9859906920b440e7860b0a9a12a415580ff0e261a3c08481bd0a7a1d34174856325f901de09a806d8b7e06ac07b812f1192061c61840538b7e06ac371901923be02ec07b83af1192182c1749200805b00b4018805306721cd42dd878480a71dbc0298569279e0ce414387a10f09014e37180112196271c863402d81a208744c48031013a00b402987ff016a319c0be89d7043e08c4155807700da094425682050ada168415c40b5806202d41e4821d131201dc03686b5279a193c1438311021a0de434e91031e320ed45f740b59f1a4b544da92e480db01b410f859680ef15a49e78545279a107c5af841108d611b413e8287021a15e46148379220500b601881750062021c129821d005a12d4153868f017e16641b58a8b025e06740308077016a018429b82b50bb6060a05ac89b016a4fac9b094070bb6408a03bc06127d64d841508077263a4c64990931b02e241da03bd4071aba4222016c02d162e32441a1402d819a00b403b81b9065e06d414282450f0213bc45086e2805b00b429b80bd04e900b62b493cf27d64d8401640cd848208ec110807703720cbc0da933b019a4cda120c2810ad20aec120402d84b207bc01642bb8012448c4e28fe284a708744c4862d058e087c129823083332cbc40493eb26c2066400485f5224506667d485931f7103460cc85df00c2086415d85db1d0e3b740688ee08433000c00082191e390aee3718eb11d5201c472140c99b3203244c2834a854f32e4247834885434bf4984930b1f3a0fe49864199806209a476a8e511dc63b9c0cc8ea484833ea41208c731e090a560048f92851f3a140008f1a84f7155425986d11afd08ce26686e2843b087459340d98aea) (ReplayFast.packedGroup 6 0x17b401d805d13ae134a01dc02f0056009c07b8227040e06ac59c8265006e00b409a80691312013415b807316fa0cb40248401075e0264013802b026a00b4034804d03562ce407b8227056e01242f6802f053208d411e803a80930abc100403b807616ec4e6403b8aa600ec7f691370272452a01dc0f70e5e08a432a865110f20b642458fd2806f00bc013802d21e2181c2a990f5216e041487d402b805a00ac04b8036805700bc015817b005a00bc01590f3222600dc013855322460124048912c806f00bc015802d1e3a00dc00e80c2806f00bc0159125222600bc015812d224d00c62dd803a805700b4015834d010600b4015801d006e00bc04980b5006216d400c80270002014c03888451d2a021431184ec806316d40138f211c7e125447e884502de08d478780311e5100ae0158737005600bc03d818b1e3501ee0178088805700bc013802b223201ec899913f020a430a03dc7c9227d00ae0178027015200ac78d80b300f500ae054802b006e009c05980bf00a502a601585b5005e02a405d9114815300dc017802b01520ed43db8b4307a63fa2054cf211e3e02b40684099a176072c8904037805a00bc01b802d005e026405890f0813300b4017809921fa43e401380a9005a075487a40a98f9243ea04cc02f005a3c5c87c80270c42026400c84ed21ea01c487f4099805e00b487d90f91e2e0ed458f90f0808f024c034402f805a011c017801d030900be023802f005a025e1a68093010500be017802d008e0074013813500d306ac21d813318620794113831d03ae19f4159826e805f000c01740318c4215e42e9848d09da1e5c40986990e8a0c04054402f808e00b400e83a1008e00b400e8069005e04d40138031108a02160b784d2806318842bc85d3091a13b440986ab17d600c4329834b058a0f32017c003010a011c016801d00d2006402980091cb600bc7204085808e00b400e80270c4213b403080270c4213b400c834d005a177c004810909b60afa034c02d008e0d34072405d8b7e209a023c04700ba09f2032c1af11fe0ada023c05d019a0174013806900ca01dc00480111f3206ac0998f3f040e072402340778356008412f81ab038a11344de8aec80d30044034806500ba009c2ef8009032601dc4eb817d010a0434234816f01c101de39b8f8f05160d72034c009002201747c68f93004e1894075406580ee017604b858f012e009c02e81ab0b7e10ec2a981530dc602e4034809900ca00240c288271e6a3c0c4c48faf0c6a04843d780d71f6902e6016810e80bb025c02e80fc812f017404b80b901da002407b82070b7e06ac01380d50bda188c0e28aed1f4a20940c38842812f030401380b90b7e03dc06780490012000c04b83af019608a413088271cb5032e103870d0caa0d241b580cb1e96072c7e640cf805a002479e81051f0902e6060805d001202e2060c05d004e03042a982808183009c060843b0aa6054c0048f051f72145c28940c1804e00247db87c91f850176060805d04e90306060805d001216d42ed8f408183009c02e80090aa63e7202ec05d0056030400485c31f5201247d980cf0123009c2ac8090818300242da802b00ba170c01380ff022e012405f8559061e3d3a05fc0bf0123009c6138621012215cc5c686a9071e1a341318227069624f41f3845d0182046411a872f03da09da08bc053072e275c0be890d183e00d207fc0d101fe02b47df8f47020b0f4c1f4880710164d849e48355141e19aa056c5b50bb64fac08b93610fc6213c11a8f4b26a20f4c306845d015a180c09b835a81ff16d40cc40d982f20892068c5b501a201242ed8f4e81a3321c7dd40bf80a60124269405d80ba03b205ec2c509ad02ce4c480b280bb00242e18027017e262402e80b382fa319c4868b4d072e194c17185ac80bb00b47c18f85005a3dfc059836b068e0ebc02e40b3805a140c77e405d820a3bf2015c553004f00b4015834d010602cc0158027005a007409a805d016902ce015802d069a020c013802b005a00740d18027005602cc016801d0b6a176c10c8e7a816700ac00c802d003a014a058c01d048501760d5801d0032036407b80bd025d00ae0158287004e00ac016805d0056009c88e80b1225501760689140805700ac13e802702f600b40b880d10e6d00de0598f16805700dc02e80270056444c013802d01fe057488c40ff8b6a009c05dc5db217500ae01b841500ba009c07f802b0176449a015c02d004e43cc4c481ab0b7e013421d82990e4a01cc11a823d03362df4854802b0b9102ee013802d21e60124896817722522e3405d912482ef44bc39986e281ff00b401380b102ba03fa01bc027006e3c6c013802d222605dc068911882ef009c88a802d21e216d44da88fd097a429c0938c87223d00de013803702ee05ee3c1910282ef01dc0b88545004e05dc39b843b02a60d740068373221505de0138f191e463c940bb85b907a6129c4908f2082ef009c79181571e5105d6541910e82e3009c044c5b50ad24dec04483b519ae003488540899e320ef4779403780ba009c0168089006e05748934037804e00b401b9125025b44a405dc28b1fc1022602e802d011202ec096815d835603dc130822902772ce4666412d804e03fe89f85b918e63f9a05dc0270b6a23f41ca8c73108a15a49c48ef30eae4dec1da89b519ae)))) (q (q (ReplayFast.packedGroup 6 0x304a010c33900421844012c01f01ca342c012820701b2033a015c0d300be00b2012c01f0c461c3401581671a16023c18e8025012e07fa010c4310866008202fc01f05e210ec00f402d80be007c016905b21162e7c063908520ee013c2b487a9003e0af46078e6d00d63ffa063c01f0b7a032a016c5bd003e00b483180c7019e032e311870d282e08a2063c04f003e18dc0f790090c7639d4035cd0b1602023c035822c805b007c5cf804f08d2007c016905d038e02d4733402d809e11a402f801f018e033c0448329005a0ebc25e83bb01c5031e02784690dbe0d241b580c705ae41e2063c04f0ad21a749cf93eb0f5221bc3f1835311f217dc2c4405f8b7a422484c805f20c20186027889480bf013c234851b105642440678623282d008601080ce80a33f6402780c720824e7c9e4903f074a403a025c04f0ad1012602793ca807b166c73b4007800e00de019804300a215cc58780c7004e00dc06788a901b6113c16f4037809e010c0288037094e2cbc404901d212a014402184a7003241b40199097007a41ea01bc03700a22c3c0638027031100de0288b0f018e009c106805f00a22c3c0638027041a00cc186804300a2012c0248b0f018e009c1068687000a4dec070803d169a00dc7f0404980a22c3c02480c680970144587804f008615fc0638061004e03e4362820d052e08d406b86fd01962de459793eb1362212c9f9935302aa049436a813f060a174417583f50bf2110c02540d7804e0834019818080a3010c06b80e500a1038e0718f0281cb044400f40d781ae039406340d7808618cc00f8b1501ae15dc0b49417038603a4499840d042204bc12781af191903a650c85190d6d039600c80e5004e07f410640e5809e009c1068005165e202473980e19cd600cc73b803d0311010e0218051818e009c16d820c808700cc00f815f008615ec12b85aa8087013c00f80510596087c1038633021610c406b80cf162a00cc00c829d0a7203640218255049e058c09780a9035e39c4847837501c10366027829a8087013c00f8051059618cc08580fb162a00a421882070032035c0678b7901c203641b58347075e41e40218b7681c3013c00f8051059618cc0858431040e006406b80cf16f24fac9b080d900860d5206cc7df129e18f2028c051018e007c58a80d90d8a03ec014861081b30144063831f003d035e00b801e8077013c7ee8fe500763f8206ac37106ea4172008c35120ad001e2a984c70aa6001c06a8011202503562a980070aa600cc06a801120c903560278027018e154c14f861119c2342a003c04f004e031c0198fdd1fde3f5414f939f000e4e2472f81f1040e342a068c2551681033e7f580091e1502a658a81670152330a066c1690875018610380330196419403080c68197013c00c80c7004e083437e86870a722de44228b2f000a1ea421887df0eae4fcc3dd89110c8612f422e849f0e421b4c14b82e101f608d4030905706ae04f409f93b306b20fbc1be81550c0206ec3fd40c7a01e00cc824903f003240f42678b61208500de2188036818b023c05440c3825e1c94033c143033500ce01980191fbe019c0018e6880cf019c060c0b5003d00ce06080331fd1030607480671fc2007c05a858080cf019c05fcfd900123bea05dc5dd016e02ba059cb15015e177410440af8bba09bc43d8320812b009c106404f809e005404a85b905a9025604a8467009d016605280af19f20a3402c4071802a01c204ac003009d019e01380b280c3009c3be404f812a009c02780670cde009c033804f1ed600244db404f803e01840d58cc3009d01860338060817306ac43485ee8163004c888409580ce025405885b90b6e0f1a058c0670a1a16ec0f3404f80ce013c08e85bb1ddd026e0048e4680cf026c05c8067016202ec013803e817705e421d8027020502c604d80b900ce009c75e85b51d7e06ac59c409b80ce02ec05c8027013602c40d5826f10f6275c4c381330382048417b8195045902ee05c8067004e0aa4157809b056e02c205cc067016a02e40b2843b040502e603380b50bba02dc05c826f040502e62ee81bf046221ec10140b78552248a05ac08f015b059c2ee8cc316020634118814904b602a2033c0b3015a007c03340ad8b72007c056820c8167153c10640b19d7a16e476040ad8a9e212204dc7b9013502a62ce840f018a1a8204cc08f0459025e20c80288123095c2bd81df0a660542044c8e9035e04bc099822702c5017649c805d001e153c117408590ca2fe409940839ed201ee00490e280ef3cec00490b480e7391c0048e7e80e3000c123406980063b12032c00921cd018e091800f0b89015e013805680bb009c05b4051804e0b7a024c0270745011e2648232806f084c29c402f804e03ba016c0c705ea361a015c0d900c9009e023802f006e00b4879802b004e01740ab912c808f00ac01380470e1a08a403b4047805e00dc01690f3005644bc0239123053208f4854802b035600b4017803721e604bc0a991291fc21b8c31a80d70f5d011e0178037004e154c0bd403b86de24846ae83d51fd100de016802f006e006409a8027003a00ac02380770076156c0ab817480773c5c87a90ef00a243fa01bc03704fa009c015803700ee00ec2a2835d140e1cd201dc02b006e009c03b80270c4a0d740318734806f00ac0d58037004e) (q (ReplayFast.packedGroup 6 0x7c00d800d173e0304285804300660b5400080cf00a200e68409079209e3f8401c907680a3033c01e93c900a2014c06780551faa408c80d80392021015601e93c90112132c33589b50c9d01467828ef3074a3bda000cb9f009e0f5c000802b101201441cc8e4d1ca201ac72140519dc60ee475440018006177c029800101123c42027c04f030a119a027ced51d923a1c76b8edd00723b7a026c0cf21124264829909100723fa2021c5c1001a006c2ee81f5032900ce00680c1003e00342ef80530a160184269401f803600345cf8019003e008c050803500860b541218099009a1704317850b154e032401984d30186112c1ec81a9031e02140ed8bff0dee2f3c09481d312ce1a7a026c04d000600042cd8f1d02da3c42026c02b10120134004811f1cbe08ac743404d9c86393c72e81131c790116125825b0461010e01185de807f10640cd4023801a006c0b3812f0046031201dcb39050610fa01ac00d003617740d5809f027603da014c04d0aba00d2012c0430019008e00d800d005200ea00fc0f1049e0aac07d401d879201bc1ce82488037007c006c077001a008c0328f6c801b00fc2658045007e00341ea80be801b018c0408083003a008c006801b21cd0076041802300e2007458b8343043a013c648401b804a0034028801b00e10146012800d0046000c04d804f896a005c00e40258be2008e00c80231ed2008c00c807a8047008c012862500d1008e028862f00aa18ac3198161003200fc011808b009e49cc93f82372369022e05f808f24f9014601f808b00a101a601f808b017d015602a80690032013c9464069807e4a7c02a80b9251a01a48e340b980aa013e027803e813f16fc05c402380462782043c1a5013d00de5ad8886802300dc0084069a1da021c034400d81be00fc05f800d1e760ee47b940b58bba15ec126409f8af6027a054c12b029e10b40a640a384da451a035c57d00d5027e0d4824c80e7132c02d407180e201ca04cc0a3051d025e121805309a6213434f4093972e1414357404f811e02fa01cc04f00710246027829c811f013c639408b809e065a044c04f0bb5021e027839280fb013c2a8406d809e30f2035c04f1851017e027888e80b7013c1bc4045809e4df201ec04f273d00ae0278b2e804b3dd400490ea8047008c94183d7250d008e1ec83d52529008602793ee802300840088025003e00f402d802b008a137c011405b84ae2d12015c0210022009401e8045003e005c235801f09be013c0678569129220ac3d4843106ae0dac1a4802a807b011401280210022007c58a8223043e033c02d824f04ae08c401e857700d9016e00f8223019e01140128021002207ac02d803d807a008e73690850046422a02dc1eb044615ec0e6814102a1008e0278022808b009404580a9003d00f6027939f27921d540f786eb1fb900960108011003e00940b3805b00523ffc8048469007a04c2014c167114a2c5412a886700520812012c04f00420044003801f004a093c022868303d60344067806b27d6421c8458e6d210a42243f1837515a90116341805e804b1a0c01280210022007c02f81eb01a2033c022806b809e4e7c9e4863d009e11a456d8e5f038e3f9202fc04f0042004400f8fff1cc24024234803d026205a42489000807b013c01e4025809e0084008801f04ae09547ff900908d2009401ec223019e17547e94025809e095c12a8235003e2c54098842502d20efc31382ee8043007c010857d125a005c0678611009e007c13f88bd01260dac0a980250c7900d65f58d1901e900b63a587790341008658a8091006a051a008c01f000e004483a8021016a021c3084021803e088c6858c12802341a40108011009e001c00f8017019e41b49cf87e702d6054c0b4906b005a0b1c0999073033a06c40fb402d840e14e421b8fde8043013c003906d003e03940b38683002e41ac83980cf273e1bf43f38c8b1931001e016805f000e00f460940078042033c003801e80bf0084067801f11d2022427980ae809b13c42be8c6b07ca15343c38bea807b0084067803d008715ec4ed403d805a160c029804f09a6046c16a402d869e007a010c01f0c6e008401b802d0077342c5808098805b00840198637005a007c02185dd0b7e02e401e803b0bc6017a01dc003007500f60278e731c7a39ac1e98b77075e0ecc2008e66804300b41a68021009a01ac0218583007a422403e8e6c807b013c26d803c809b013400f406b803e1844026c0e5125a342c6618b01035a023c4aa8097009a007c0b388a5049e0812026c637045900b6026802d003e086c308405f835616fc4d3404d805a013431b805f03d2007c45e806b063205944e1406b803e22f40b2827f123a16fc17e405f809e007c45e815304fe0dac0268b9f0c6e006403581f700bd01ae00f821b13b9017e02f8147213a422c26d908080bf013c82a81a720a1013600f857d12d222940b280ba8087033400f402d803e00b42bd892d182500d658a82570c5a2d140a58204805b00b40728c12805b3f7c839801f005a41340219069004210dc83a831720cd00b6027939f0fce41ac34e820f13f2190c82b86fb045100ae06a8e66804b07dc4ee40218b7a317401590690b7a007c0109057005a24b402681671a16330c012808f0ada1a840d68431012e00d41a583c30bce027c1c8402d8056) (ReplayFast.packedGroup 5 0x200c77940078002009c073815b0016003c16d8f21036e05640104003804e015c00782db01ce143c2f44001801a006c2ee800111d2002400b80030b82257c05b800700ce04ba003c00d0002006c00480170006257c2be88e90bba02dc31185c1000e2e7c0d4818d0462004400e814517fe0bec09886550e1e13ac2ef8553017a0d2a00ecb9f11d2188c00e81490256196c21885df0aa6007c16a809900a61a7c0c285d91fc1007e16a809900a6117c269401d95e2177a008c045029204ac008865b0cb2365c05580a50a56108c24780930039005e00d800d000223a405640098002006c00680b5010e23fa001c0070036003400088e9173e177400481a9046206fc0018045186a05242b6812b01ba00463a2874b0155000e00d800d000223a400481a9173e001c00185df0012003400d800111d206a40038017173e154c5788723002210c416a809900a6134c121869f0bb2117c03f8fe08023195c32f856d0151000e2be802d004602a4391865f08621a7c00c80110092000a008c01900a5000e20e8ced008e01d40018ef08013004400f8008804715f400c8028803f003400d85dd000223a40998227046206fc2b6856f007e03ca008c00d0036177400088e90266089c11881bf008a00e417980588013000400485530bbd002600d800d173e04cc1038007000223a400b85df15e2002421880968013195c03c834a800f006c006800111d2005c5cf85dd000e16fc0d5809f087603dc05780250176330c388864d02c60a5c0cf82f327fa016416a809909a6090c34f83d91021000600d800d173e000405980348003008c00f8053004600240008011011a028c2cd83b91d61004600d800d002200cc580817f0062002201cc971033500ce00d800d0072342c0194039801a006c2ee80390462058c01d40398036003418d822d049e0aac079856d040900ce00d800d016a002400f8b9f006604c2008c0090022006c0068b9f003e342c0998087026206a4019c163006600c40274033849e139a008c009000200c434a80108063008c0b982d48023011c00f809d001a006c2ee8b9f0c32016c8949127224a1bf43068c2e80130004006801b0bba2e7c30c801f0022033c01880b5010e04cc10382d3013a00cc004904f1fc241ec08390828013002481280731fdd00260048511007210dc7f440099fce0024783403989921bf42888c2f086e18347f24033813a4224843908d0e86210437e8c2e8063033c008804d007200c48458fe320a2421c842908d0d3a083c02f86fd00fa0642018c03d27920044018843704ce02441079054806300ac404804b1fde3f9c42f8463014e00c41d890568003))) (q (ReplayFast.packedGroup 4 0x2c01382150026004423180052202445c38b8e84802b002c0008027042a00240038011099200ac404899b00260d347ee8fe5000a148a008c0130002153c89e914b2222017422f91208017000401382150a9e002489d91470016446c01e93c911560e6a005c007228a000401382150a9e22b48a340078002009c10a800b042e002c0008027042a0e6c004800b2276000c89a8717000d002e005800708c6000c003800b02da42fa005c001000600240138215001644c488a800d800a3a2449c878b2209002e0008027042a001c004800b001a004438b8b708023009c01b400d8002009c10a8007007a4f2445585e1000e00f49e4857307060d9a005c02b101213244cd8fe4800f00240008027042a153c89e80072242017405840078002009c10a854f002644440478fee8007000c0008019004e00dc0008027042a000c2a7800722164444881816d0081001e000802700260852001c001004e0854001839b0006006401588092236002489d890d075e3fa403691288007000400c8027042a001c0058015121a0ebc00683970ae624340008b4d09fe129c1e584090b52054c2a78027022a0b940938002801b153c015880915f2003429181e31fc10036270912f225a0404889400b805e0002004c001004e08540ac8027042a002c2a780e70962) (q (ReplayFast.packedGroup 1 0x2001c00f0002000c01383c50429000e00180090002009c10a854f000e00148989135227244dc006911507a618fc0db8fe2800b00540008009000e) (ReplayFast.packedGroup 0 0x3012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38756 : (runProg 6 (evenMask 217) (s38756,get4 s38756 0) p38756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h69 h74 h85 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38756 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3656,(R Z7062 u71 71),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5178,(R (R Z7470 u77 77) u119 119),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z5825,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,(R Z6618 u101 101),Z2807,Z2807⟩⟩,⟨⟨(R u2 Z474 2),Z3864,(R (R Z7150 u71 71) u101 101),(R u2 Z474 2)⟩,⟨(R u32 Z1432 32),Z5305,Z7596,(R u32 Z1432 32)⟩,⟨Z2229,Z6026,Z2229,Z2229⟩,⟨Z3035,(R Z6753 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z746,Z4860,(R Z7248 u74 74),Z746⟩,⟨(R u96 Z1608 96),Z5519,(R Z7771 u101 101),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R Z6206 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3176,(R (R Z6892 u70 70) u71 71),Z3176,Z3176⟩⟩,⟨⟨Z1037,Z5059,Z7369,Z1037⟩,⟨Z1846,Z5684,Z1846,Z1846⟩,⟨Z2645,Z6398,Z2645,Z2645⟩,⟨Z3430,(R Z6985 u70 70),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z158,Z3706,(R (R Z7079 u71 71) u77 77),Z158⟩,⟨Z1340,Z5201,(R Z7488 u77 77),Z1340⟩,⟨Z2110,Z5855,Z2110,Z2110⟩,⟨(R u113 Z2921 113),Z6672,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z3881,(R Z7174 u74 74),Z548⟩,⟨(R Z1488 u21 21),Z5368,(R Z7619 u119 119),(R Z1488 u21 21)⟩,⟨(R u48 Z2255 48),(R Z6060 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3074,(R Z6783 u77 77),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4900,(R Z7264 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5551,(R Z7802 u101 101),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z6268,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3228,(R (R Z6911 u70 70) u74 74),Z3228,Z3228⟩⟩,⟨⟨(R Z1119 u21 21),Z5077,(R Z7401 u77 77),(R Z1119 u21 21)⟩,⟨Z1869,Z5707,Z1869,Z1869⟩,⟨Z2673,Z6496,Z2673,Z2673⟩,⟨Z3462,(R (R Z7005 u70 70) u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z261,Z3771,(R Z7100 u71 71),Z261⟩,⟨Z1376,Z5242,(R Z7523 u101 101),Z1376⟩,⟨Z2159,(R Z5879 u70 70),Z2159,Z2159⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6715 u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4760,(R (R Z7196 u74 74) u77 77),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z5399,(R Z7711 u101 101),(R u32 Z1532 32)⟩,⟨Z2305,(R Z6098 u70 70),Z2305,Z2305⟩,⟨Z3108,(R Z6814 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z967,Z4926,(R Z7284 u74 74),Z967⟩,⟨(R (R Z1733 u33 33) u50 50),Z5577,(R Z7829 u119 119),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z6306 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6937 u70 70) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5114,(R (R Z7419 u77 77) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z1962,Z5744,Z1962,Z1962⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6542,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3530,(R Z7024 u70 70),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z357,Z3831,(R (R Z7133 u71 71) u119 119),Z357⟩,⟨Z1407,Z5272,Z7547,Z1407⟩,⟨Z2193,Z5990,Z2193,Z2193⟩,⟨Z2999,(R Z6732 u71 71),Z2999,Z2999⟩⟩,⟨⟨Z680,Z4798,(R Z7217 u74 74),Z680⟩,⟨(R u32 Z1576 32),Z5453,(R Z7747 u101 101),(R u32 Z1576 32)⟩,⟨Z2348,(R Z6164 u71 71),Z2348,Z2348⟩,⟨Z3138,(R Z6862 u101 101),Z3138,Z3138⟩⟩,⟨⟨Z1015,Z4977,Z7309,Z1015⟩,⟨(R Z1812 u97 97),Z5631,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6340 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3339,(R Z6957 u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z1242 96),Z5142,(R Z7447 u77 77),(R u96 Z1242 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5788,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2774,Z6582,Z2774,Z2774⟩,⟨Z3615,(R (R (R Z7045 u71 71) u74 74) u101 101),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3665,(R Z7066 u71 71),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1311,Z5186,(R Z7474 u77 77),Z1311⟩,⟨(R u112 Z2070 112),Z5829,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2813 u51 51),(R Z6628 u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z482 u9 9),Z3869,(R (R Z7154 u71 71) u119 119),(R Z482 u9 9)⟩,⟨(R u96 Z1446 96),Z5312,Z7602,(R u96 Z1446 96)⟩,⟨Z2233,(R (R Z6034 u70 70) u74 74),Z2233,Z2233⟩,⟨Z3043,(R Z6757 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4866,(R Z7252 u74 74),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1632 32),Z5525,Z7777,(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R (R Z6218 u74 74) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3182,(R (R (R Z6897 u70 70) u71 71) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z1041,Z5063,(R Z7374 u101 101),Z1041⟩,⟨Z1852,Z5690,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),Z6410,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3436,(R Z6992 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3712,(R Z7084 u71 71),Z184⟩,⟨(R Z1354 u74 74),Z5206,Z7494,(R Z1354 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5860,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),Z6686,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3886,(R (R Z7180 u74 74) u101 101),(R Z561 u73 73)⟩,⟨(R u85 Z1501 85),Z5374,(R Z7629 u119 119),(R u85 Z1501 85)⟩,⟨(R u112 Z2269 112),(R Z6068 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3080,(R Z6788 u77 77),Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4907,(R (R (R Z7268 u74 74) u101 101) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5558,(R Z7810 u101 101),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z6278 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3236,(R (R Z6915 u70 70) u74 74),Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1126 85),Z5086,(R Z7405 u77 77),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5723,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2677 u114 114),Z6510,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3498,(R (R Z7009 u70 70) u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z267,Z3794,(R Z7106 u71 71),Z267⟩,⟨Z1389,Z5255,Z7530,Z1389⟩,⟨Z2165,Z5951,Z2165,Z2165⟩,⟨Z2976,(R Z6720 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R Z617 u74 74),Z4767,(R (R Z7200 u74 74) u77 77),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z5406,Z7722,(R u96 Z1546 96)⟩,⟨Z2312,(R (R Z6110 u71 71) u77 77),Z2312,Z2312⟩,⟨Z3115,(R Z6831 u101 101),Z3115,Z3115⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4930,(R Z7291 u74 74),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5581,(R Z7851 u119 119),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6314 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6941 u70 70) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z5123,(R Z7434 u77 77),(R u32 Z1210 32)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5749,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2749,Z6552,Z2749,Z2749⟩,⟨Z3553,(R (R Z7031 u70 70) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z377,Z3848,(R Z7138 u71 71),Z377⟩,⟨Z1411,Z5280,(R Z7557 u119 119),Z1411⟩,⟨Z2203,(R Z5998 u101 101),Z2203,Z2203⟩,⟨Z3018,(R Z6739 u71 71),Z3018,Z3018⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4821,(R (R Z7223 u74 74) u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1580 32),Z5480,Z7751,(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3146,Z6873,Z3146,Z3146⟩⟩,⟨⟨Z1019,Z5004,(R Z7316 u119 119),Z1019⟩,⟨(R (R Z1817 u67 67) u97 97),Z5645,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6348 u77 77),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3388,(R Z6962 u70 70),Z3388,Z3388⟩⟩,⟨⟨Z1254,Z5146,(R Z7451 u77 77),Z1254⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),Z5801,(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨(R Z2781 u114 114),Z6590,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3619,(R (R (R Z7049 u71 71) u74 74) u119 119),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3672,(R (R Z7071 u71 71) u77 77),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1324,Z5192,(R Z7478 u77 77),Z1324⟩,⟨(R u112 Z2076 112),Z5833,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,Z6644,Z2865,Z2865⟩⟩,⟨⟨Z522,Z3873,(R (R Z7159 u71 71) u119 119),Z522⟩,⟨(R u96 Z1456 96),Z5338,(R Z7606 u101 101),(R u96 Z1456 96)⟩,⟨Z2237,(R Z6040 u70 70),Z2237,Z2237⟩,⟨Z3047,(R Z6761 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z777,Z4879,(R Z7256 u74 74),Z777⟩,⟨(R u32 Z1638 32),Z5530,(R Z7787 u119 119),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),(R Z6228 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3202,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3202,Z3202⟩⟩,⟨⟨(R u85 Z1077 85),Z5067,(R Z7384 u119 119),(R u85 Z1077 85)⟩,⟨Z1857,Z5697,Z1857,Z1857⟩,⟨Z2659,Z6424,Z2659,Z2659⟩,⟨Z3445,(R Z6996 u70 70),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3760,(R Z7088 u71 71),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1358 u74 74),Z5224,(R Z7514 u101 101),(R Z1358 u74 74)⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨(R u113 Z2937 113),(R Z6698 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z4739,(R Z7186 u74 74),Z565⟩,⟨(R u85 Z1510 85),Z5381,Z7692,(R u85 Z1510 85)⟩,⟨(R u112 Z2279 112),(R Z6076 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3093,(R Z6792 u77 77),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4914,(R Z7272 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5564,(R (R Z7814 u101 101) u119 119),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6288,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3258 u119 119),(R Z6922 u70 70),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z1147 u70 70),Z5100,(R Z7409 u77 77),(R Z1147 u70 70)⟩,⟨Z1930,Z5728,Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6524,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3505,(R (R Z7013 u70 70) u101 101),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z320,Z3821,(R Z7121 u71 71),Z320⟩,⟨Z1398,Z5261,Z7538,Z1398⟩,⟨Z2176,(R Z5962 u74 74),Z2176,Z2176⟩,⟨Z2985,(R Z6724 u70 70),Z2985,Z2985⟩⟩,⟨⟨Z634,Z4774,(R Z7205 u74 74),Z634⟩,⟨(R u96 Z1557 96),Z5413,(R Z7737 u119 119),(R u96 Z1557 96)⟩,⟨Z2327,(R Z6128 u71 71),Z2327,Z2327⟩,⟨Z3125,Z6854,Z3125,Z3125⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4934,(R Z7298 u77 77),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5585,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6322 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,(R Z6946 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1219 32),Z5133,(R Z7439 u77 77),(R u32 Z1219 32)⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨(R Z2756 u50 50),Z6564,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3561,(R Z7035 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3856,(R Z7142 u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1418 32),Z5289,Z7566,(R u32 Z1418 32)⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6743 u71 71),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4830,(R Z7239 u74 74),Z735⟩,⟨(R u96 Z1600 96),Z5487,(R Z7759 u119 119),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z6184 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3153,Z6883,Z3153,Z3153⟩⟩,⟨⟨Z1024,Z5028,(R Z7324 u101 101),Z1024⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6368,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3395,(R Z6966 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5157,(R Z7455 u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5809,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2786 u114 114),Z6600,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3644,(R (R Z7053 u71 71) u77 77),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3699,(R (R Z7075 u71 71) u77 77),(R u2 Z153 2)⟩,⟨Z1330,Z5196,(R (R Z7483 u77 77) u119 119),Z1330⟩,⟨(R (R Z2105 u9 9) u33 33),Z5848,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2888 u119 119),(R Z6660 u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3877,(R (R Z7168 u71 71) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,Z5359,(R Z7610 u101 101),Z1472⟩,⟨(R u48 Z2248 48),(R Z6048 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3051,(R Z6771 u101 101),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4887,(R Z7260 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5543,(R Z7798 u101 101),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6244,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3208,(R (R Z6907 u70 70) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5071,(R Z7393 u119 119),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1865,Z5702,Z1865,Z1865⟩,⟨Z2663,Z6440,Z2663,Z2663⟩,⟨Z3454,(R Z7000 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3764,(R Z7096 u71 71),(R Z193 u66 66)⟩,⟨Z1371,Z5231,Z7519,Z1371⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨Z2958,Z6710,Z2958,Z2958⟩⟩,⟨⟨Z590,Z4745,(R (R Z7192 u74 74) u77 77),Z590⟩,⟨(R u32 Z1521 32),Z5393,(R Z7707 u101 101),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R (R Z6088 u70 70) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3103,Z6799,Z3103,Z3103⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4922,(R Z7277 u74 74),(R (R Z957 u3 3) u17 17)⟩,⟨Z1712,Z5571,(R Z7823 u119 119),Z1712⟩,⟨(R u48 Z2461 48),(R Z6294 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z3262 u119 119),(R (R Z6932 u70 70) u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1168,Z5107,(R (R Z7415 u77 77) u101 101),Z1168⟩,⟨Z1945,Z5738,Z1945,Z1945⟩,⟨(R u49 Z2693 49),Z6536,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3512,(R (R Z7018 u70 70) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3827,(R (R Z7129 u71 71) u101 101),(R (R Z326 u3 3) u5 5)⟩,⟨Z1402,Z5265,(R (R Z7542 u101 101) u119 119),Z1402⟩,⟨(R Z2185 u74 74),(R Z5972 u77 77),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2994 u114 114),(R Z6728 u70 70),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z676,Z4786,(R (R Z7211 u74 74) u119 119),Z676⟩,⟨(R u96 Z1561 96),Z5423,(R Z7743 u101 101),(R u96 Z1561 96)⟩,⟨(R Z2344 u77 77),(R (R Z6140 u71 71) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3130 u57 57),(R Z6858 u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z993,Z4950,(R (R Z7303 u77 77) u119 119),Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6332 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3331,(R (R Z6951 u70 70) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R u96 Z1235 96),Z5138,(R Z7443 u77 77),(R u96 Z1235 96)⟩,⟨Z1996,Z5775,Z1996,Z1996⟩,⟨Z2764,Z6574,Z2764,Z2764⟩,⟨Z3595,(R (R Z7040 u71 71) u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u2 Z470 2),Z3860,(R (R Z7146 u71 71) u101 101),(R u2 Z470 2)⟩,⟨(R u32 Z1425 32),Z5294,(R Z7589 u101 101),(R u32 Z1425 32)⟩,⟨Z2224,(R Z6016 u119 119),Z2224,Z2224⟩,⟨Z3030,(R Z6748 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z739,Z4851,(R Z7243 u74 74),Z739⟩,⟨(R u96 Z1604 96),Z5508,(R Z7764 u119 119),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z6196 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3157,(R (R Z6887 u70 70) u71 71),Z3157,Z3157⟩⟩,⟨⟨Z1029,Z5053,(R Z7358 u119 119),Z1029⟩,⟨Z1840,Z5679,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3424,(R Z6970 u70 70),Z3424,Z3424⟩⟩,⟨⟨Z1287,Z5167,(R Z7459 u77 77),Z1287⟩,⟨(R u48 Z2047 48),Z5816,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,(R Z6608 u101 101),Z2796,Z2796⟩,⟨Z3651,(R Z7058 u71 71),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3658,(R Z7063 u71 71),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5183,(R Z7471 u77 77),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5826,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2808 u51 51),(R Z6620 u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z475,Z3866,(R (R Z7151 u71 71) u101 101),Z475⟩,⟨(R u96 Z1440 96),Z5306,(R Z7597 u101 101),(R u96 Z1440 96)⟩,⟨Z2230,Z6028,Z2230,Z2230⟩,⟨Z3037,(R Z6754 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z747,Z4862,(R (R Z7249 u74 74) u101 101),Z747⟩,⟨(R u32 Z1628 32),Z5520,(R (R Z7772 u101 101) u119 119),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z6208 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3179,(R (R (R Z6893 u70 70) u71 71) u101 101),Z3179,Z3179⟩⟩,⟨⟨Z1038,Z5060,(R Z7371 u101 101),Z1038⟩,⟨Z1847,Z5685,Z1847,Z1847⟩,⟨Z2646,Z6399,Z2646,Z2646⟩,⟨Z3432,(R Z6986 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3707,(R (R Z7080 u71 71) u77 77),Z159⟩,⟨Z1342,Z5202,Z7490,Z1342⟩,⟨Z2112,Z5856,Z2112,Z2112⟩,⟨(R u113 Z2924 113),(R Z6676 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z557,Z3882,(R Z7177 u74 74),Z557⟩,⟨(R Z1490 u21 21),Z5369,(R Z7623 u119 119),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),(R Z6062 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,(R Z6784 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z883,Z4902,(R (R Z7265 u74 74) u101 101),Z883⟩,⟨(R u96 Z1648 96),Z5554,(R (R Z7804 u101 101) u119 119),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z6270,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3233,(R (R Z6912 u70 70) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1121,Z5080,(R Z7402 u77 77),Z1121⟩,⟨Z1870,Z5712,Z1870,Z1870⟩,⟨Z2674,Z6500,Z2674,Z2674⟩,⟨Z3465,(R Z7006 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z262,Z3773,(R (R Z7103 u71 71) u119 119),Z262⟩,⟨Z1377,Z5247,Z7524,Z1377⟩,⟨Z2161,(R Z5887 u74 74),Z2161,Z2161⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6716 u70 70) u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4763,(R (R Z7197 u74 74) u77 77),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z5401,(R Z7714 u119 119),(R u32 Z1533 32)⟩,⟨Z2308,(R Z6100 u70 70),Z2308,Z2308⟩,⟨Z3109,Z6816,Z3109,Z3109⟩⟩,⟨⟨Z969,Z4927,(R Z7286 u74 74),Z969⟩,⟨Z1749,Z5578,(R Z7844 u119 119),Z1749⟩,⟨(R u48 Z2467 48),(R Z6308 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6938 u70 70) u77 77) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1201,Z5116,(R Z7420 u77 77),Z1201⟩,⟨Z1967,Z5745,Z1967,Z1967⟩,⟨Z2734,Z6544,Z2734,Z2734⟩,⟨Z3531,(R (R Z7027 u70 70) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z359,Z3832,(R Z7135 u71 71),Z359⟩,⟨Z1408,Z5273,(R Z7548 u119 119),Z1408⟩,⟨Z2200,Z5992,Z2200,Z2200⟩,⟨Z3005,(R (R Z6733 u71 71) u77 77),Z3005,Z3005⟩⟩,⟨⟨Z694,Z4816,(R Z7218 u74 74),Z694⟩,⟨(R u32 Z1577 32),Z5459,Z7748,(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R Z6168 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3139,Z6864,Z3139,Z3139⟩⟩,⟨⟨Z1016,Z4984,Z7310,Z1016⟩,⟨(R (R Z1813 u67 67) u97 97),Z5635,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6342 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3341,(R Z6958 u70 70),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1244 96),Z5143,(R Z7448 u77 77),(R u96 Z1244 96)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z5791,(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨Z2775,Z6584,Z2775,Z2775⟩,⟨Z3616,(R (R Z7046 u71 71) u74 74),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3666,(R Z7067 u71 71),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1315,Z5188,(R (R Z7475 u77 77) u119 119),Z1315⟩,⟨(R u112 Z2071 112),Z5830,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z6632,Z2840,Z2840⟩⟩,⟨⟨Z512,Z3870,(R Z7156 u71 71),Z512⟩,⟨(R u96 Z1450 96),Z5328,Z7603,(R u96 Z1450 96)⟩,⟨Z2234,(R (R Z6035 u70 70) u74 74),Z2234,Z2234⟩,⟨Z3044,(R Z6758 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z773 u77 77),Z4868,(R (R Z7253 u74 74) u119 119),(R Z773 u77 77)⟩,⟨(R u32 Z1633 32),Z5526,Z7779,(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3184,(R (R Z6898 u70 70) u71 71),Z3184,Z3184⟩⟩,⟨⟨(R u85 Z1070 85),Z5064,(R Z7375 u101 101),(R u85 Z1070 85)⟩,⟨Z1853,Z5691,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z6412,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3437,(R (R Z6993 u70 70) u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3756,(R Z7085 u71 71),Z185⟩,⟨Z1355,Z5208,(R Z7497 u119 119),Z1355⟩,⟨(R (R Z2133 u73 73) u97 97),Z5861,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),Z6688,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4733,(R Z7181 u74 74),(R (R Z562 u67 67) u73 73)⟩,⟨(R u85 Z1503 85),Z5376,(R Z7689 u101 101),(R u85 Z1503 85)⟩,⟨(R u112 Z2273 112),(R (R Z6070 u70 70) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3081,(R (R Z6789 u77 77) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z920,Z4909,(R (R Z7269 u74 74) u101 101),Z920⟩,⟨(R u96 Z1652 96),Z5560,(R Z7811 u101 101),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z6280 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3250,(R (R Z6916 u70 70) u74 74),Z3250,Z3250⟩⟩,⟨⟨(R u85 Z1128 85),Z5087,(R Z7406 u77 77),(R u85 Z1128 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5724,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2678 u114 114),Z6512,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3500,(R (R Z7010 u70 70) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z308,Z3810,(R Z7118 u71 71),Z308⟩,⟨Z1394,Z5258,(R Z7531 u101 101),Z1394⟩,⟨Z2167,(R Z5954 u70 70),Z2167,Z2167⟩,⟨Z2978,(R Z6721 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z621,Z4768,(R (R Z7201 u74 74) u77 77),Z621⟩,⟨(R u96 Z1547 96),Z5407,(R Z7723 u119 119),(R u96 Z1547 96)⟩,⟨Z2313,(R (R Z6112 u71 71) u77 77),Z2313,Z2313⟩,⟨Z3119,(R Z6840 u101 101),Z3119,Z3119⟩⟩,⟨⟨(R Z984 u81 81),Z4931,(R Z7292 u74 74),(R Z984 u81 81)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5582,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R Z6316 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6942 u70 70) u77 77) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1215 32),Z5126,(R Z7435 u77 77),(R u32 Z1215 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5751,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2750,(R Z6556 u119 119),Z2750,Z2750⟩,⟨Z3555,(R (R Z7032 u70 70) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z378,Z3852,(R Z7139 u71 71),Z378⟩,⟨Z1412,Z5286,(R Z7562 u119 119),Z1412⟩,⟨Z2204,(R Z6000 u101 101),Z2204,Z2204⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6740 u71 71) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4822,(R Z7224 u74 74),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1581 32),Z5482,Z7752,(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R Z6178 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3147,(R Z6874 u119 119),Z3147,Z3147⟩⟩,⟨⟨Z1021,Z5007,Z7317,Z1021⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R Z6963 u70 70) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z1255,Z5147,(R Z7452 u77 77),Z1255⟩,⟨Z2030,Z5806,Z2030,Z2030⟩,⟨(R Z2782 u114 114),Z6592,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3620,(R (R Z7050 u71 71) u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3675,(R (R Z7072 u71 71) u77 77),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1327,Z5193,(R (R Z7479 u77 77) u119 119),Z1327⟩,⟨Z2079,Z5834,Z2079,Z2079⟩,⟨Z2866,Z6648,Z2866,Z2866⟩⟩,⟨⟨Z531,Z3874,(R Z7162 u71 71),Z531⟩,⟨(R u96 Z1457 96),Z5339,(R Z7607 u101 101),(R u96 Z1457 96)⟩,⟨Z2238,(R (R Z6042 u70 70) u77 77),Z2238,Z2238⟩,⟨Z3048,(R Z6762 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4881,(R (R Z7257 u74 74) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5531,Z7790,(R u32 Z1639 32)⟩,⟨(R u48 Z2406 48),(R Z6230 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3205,(R (R Z6903 u70 70) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5068,(R Z7388 u119 119),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1858,Z5699,Z1858,Z1858⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,⟨Z3446,(R (R Z6997 u70 70) u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3761,(R Z7090 u71 71),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1359 u74 74),Z5225,Z7515,(R Z1359 u74 74)⟩,⟨Z2144,Z5867,Z2144,Z2144⟩,⟨(R u113 Z2939 113),(R Z6700 u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z567,Z4741,(R (R Z7188 u74 74) u77 77),Z567⟩,⟨(R Z1515 u77 77),Z5389,(R Z7693 u119 119),(R Z1515 u77 77)⟩,⟨(R u112 Z2280 112),(R Z6080 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z6795,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4915,(R Z7273 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5565,(R Z7816 u101 101),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6290,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R Z3259 u119 119),(R Z6923 u70 70),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1148,Z5101,(R Z7410 u77 77),Z1148⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R u49 Z2686 49),Z6528,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3506,(R (R Z7014 u70 70) u101 101),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3823,(R (R Z7124 u71 71) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨Z1399,Z5262,(R Z7539 u101 101),Z1399⟩,⟨Z2179,(R Z5964 u74 74),Z2179,Z2179⟩,⟨Z2988,(R Z6725 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4775,(R Z7206 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5414,Z7740,(R u96 Z1558 96)⟩,⟨Z2333,(R Z6130 u71 71),Z2333,Z2333⟩,⟨(R Z3126 u57 57),Z6855,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z989,Z4935,(R Z7300 u77 77),Z989⟩,⟨(R (R Z1787 u3 3) u33 33),Z5586,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),(R Z6324 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3324,(R Z6948 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u32 Z1221 32),Z5134,(R (R Z7440 u77 77) u119 119),(R u32 Z1221 32)⟩,⟨Z1989,Z5766,Z1989,Z1989⟩,⟨(R Z2757 u50 50),Z6568,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3564,(R (R Z7037 u71 71) u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3857,(R Z7143 u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1419 32),Z5290,Z7578,(R u32 Z1419 32)⟩,⟨Z2217,Z6008,Z2217,Z2217⟩,⟨Z3026,(R (R Z6744 u71 71) u119 119),Z3026,Z3026⟩⟩,⟨⟨Z736,Z4839,(R (R Z7240 u74 74) u101 101),Z736⟩,⟨(R u96 Z1601 96),Z5499,Z7760,(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R Z6190 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3154,(R (R (R Z6884 u70 70) u71 71) u74 74),Z3154,Z3154⟩⟩,⟨⟨Z1025,Z5031,(R Z7328 u119 119),Z1025⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6372 u101 101),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R (R Z6967 u70 70) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5160,(R Z7456 u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5812,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2789,(R Z6602 u101 101),Z2789,Z2789⟩,⟨Z3645,(R Z7054 u71 71),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3701,(R (R Z7076 u71 71) u77 77),(R u2 Z154 2)⟩,⟨Z1333,Z5197,(R (R Z7484 u77 77) u119 119),Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5849,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2890 u119 119),Z6664,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3878,(R (R Z7169 u71 71) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨Z1476,Z5361,(R Z7611 u101 101),Z1476⟩,⟨(R u48 Z2249 48),(R Z6050 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3052,(R Z6779 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4892,(R (R Z7261 u74 74) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5547,(R (R Z7799 u101 101) u119 119),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6252,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3210,(R (R Z6908 u70 70) u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5072,(R Z7394 u119 119),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1866,Z5703,Z1866,Z1866⟩,⟨Z2664,Z6444,Z2664,Z2664⟩,⟨Z3455,(R (R Z7001 u70 70) u101 101),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3765,(R Z7097 u71 71),(R u2 Z258 2)⟩,⟨Z1373,Z5234,Z7520,Z1373⟩,⟨Z2155,Z5871,Z2155,Z2155⟩,⟨Z2959,Z6712,Z2959,Z2959⟩⟩,⟨⟨Z591,Z4749,(R (R Z7193 u74 74) u77 77),Z591⟩,⟨(R u32 Z1522 32),Z5395,(R (R Z7708 u101 101) u119 119),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6090 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3104,Z6808,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4923,(R (R Z7279 u74 74) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5574,Z7824,Z1723⟩,⟨(R u48 Z2462 48),(R Z6295 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3264,(R (R Z6933 u70 70) u77 77),Z3264,Z3264⟩⟩,⟨⟨(R Z1172 u21 21),Z5108,(R Z7416 u77 77),(R Z1172 u21 21)⟩,⟨Z1946,Z5741,Z1946,Z1946⟩,⟨(R u49 Z2698 49),(R Z6537 u101 101),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3514,(R Z7020 u70 70),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z353,Z3828,(R Z7130 u71 71),Z353⟩,⟨Z1403,Z5266,(R Z7543 u101 101),Z1403⟩,⟨(R Z2188 u74 74),Z5974,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z2996 u114 114),(R Z6729 u70 70),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z677,Z4789,(R Z7212 u74 74),Z677⟩,⟨Z1572,Z5427,(R (R Z7744 u101 101) u119 119),Z1572⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6148 u71 71),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R Z3131 u57 57),(R (R Z6859 u101 101) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z999,Z4968,(R Z7305 u77 77),Z999⟩,⟨Z1796,Z5624,Z1796,Z1796⟩,⟨(R u112 Z2480 112),(R (R Z6334 u77 77) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3333,(R Z6952 u70 70),Z3333,Z3333⟩⟩,⟨⟨(R u96 Z1236 96),Z5139,(R Z7444 u77 77),(R u96 Z1236 96)⟩,⟨Z1997,Z5784,Z1997,Z1997⟩,⟨Z2768,Z6576,Z2768,Z2768⟩,⟨Z3596,(R (R Z7042 u71 71) u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z471,Z3861,(R (R Z7147 u71 71) u101 101),Z471⟩,⟨(R u32 Z1426 32),Z5298,Z7590,(R u32 Z1426 32)⟩,⟨Z2226,Z6018,Z2226,Z2226⟩,⟨Z3031,(R (R Z6749 u74 74) u77 77),Z3031,Z3031⟩⟩,⟨⟨Z740,Z4854,(R (R Z7244 u74 74) u119 119),Z740⟩,⟨(R u96 Z1605 96),Z5513,(R Z7765 u119 119),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z6198 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3158,(R (R Z6888 u70 70) u71 71),Z3158,Z3158⟩⟩,⟨⟨Z1030,Z5056,Z7359,Z1030⟩,⟨Z1843,Z5681,Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z6388 u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3425,(R Z6982 u70 70),Z3425,Z3425⟩⟩,⟨⟨Z1293,Z5168,(R Z7460 u77 77),Z1293⟩,⟨(R u48 Z2048 48),Z5819,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,(R Z6612 u101 101),Z2797,Z2797⟩,⟨Z3652,(R Z7059 u71 71),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3660,(R (R Z7064 u71 71) u119 119),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5184,(R Z7472 u77 77),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z5827,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2809 u51 51),(R Z6624 u101 101),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z478,Z3867,(R Z7152 u71 71),Z478⟩,⟨(R u96 Z1444 96),Z5308,Z7600,(R u96 Z1444 96)⟩,⟨Z2231,(R (R Z6030 u70 70) u71 71),Z2231,Z2231⟩,⟨Z3041,(R Z6755 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z749,Z4863,(R Z7250 u74 74),Z749⟩,⟨(R u32 Z1629 32),Z5522,(R Z7773 u101 101),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R Z6212 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3180,(R (R Z6894 u70 70) u71 71),Z3180,Z3180⟩⟩,⟨⟨Z1039,Z5061,(R Z7372 u101 101),Z1039⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨Z2647,Z6400,Z2647,Z2647⟩,⟨Z3433,(R (R Z6988 u70 70) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R (R Z7081 u71 71) u77 77),Z160⟩,⟨Z1348,Z5203,Z7491,Z1348⟩,⟨Z2121,Z5858,Z2121,Z2121⟩,⟨(R u113 Z2927 113),Z6680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3884,(R Z7178 u74 74),(R (R Z559 u67 67) u73 73)⟩,⟨(R u85 Z1497 85),Z5370,(R Z7627 u119 119),(R u85 Z1497 85)⟩,⟨(R u48 Z2260 48),(R Z6064 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,(R Z6786 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z894,Z4903,(R (R Z7266 u74 74) u101 101),Z894⟩,⟨(R u96 Z1649 96),Z5555,(R Z7806 u101 101),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6272,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3234,(R (R (R Z6913 u70 70) u74 74) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1122 85),Z5081,(R (R Z7403 u77 77) u101 101),(R u85 Z1122 85)⟩,⟨Z1873,Z5713,Z1873,Z1873⟩,⟨(R Z2675 u114 114),(R Z6504 u101 101),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3467,(R Z7007 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z263,Z3774,(R Z7104 u71 71),Z263⟩,⟨Z1380,Z5248,(R Z7527 u119 119),Z1380⟩,⟨Z2162,Z5930,Z2162,Z2162⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6717 u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4764,(R (R (R Z7198 u74 74) u77 77) u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5402,(R Z7719 u119 119),(R u32 Z1534 32)⟩,⟨Z2310,(R (R Z6102 u71 71) u74 74),Z2310,Z2310⟩,⟨Z3113,Z6817,Z3113,Z3113⟩⟩,⟨⟨Z971,Z4928,(R (R Z7288 u74 74) u119 119),Z971⟩,⟨(R (R Z1759 u97 97) u114 114),Z5579,(R Z7845 u119 119),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2468 48),(R Z6310 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6939 u70 70) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u32 Z1206 32),Z5120,(R Z7421 u77 77),(R u32 Z1206 32)⟩,⟨(R Z1971 u101 101),Z5746,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2736,Z6546,Z2736,Z2736⟩,⟨Z3533,(R Z7028 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z360,Z3842,(R Z7136 u71 71),Z360⟩,⟨Z1409,Z5275,Z7550,Z1409⟩,⟨Z2201,Z5994,Z2201,Z2201⟩,⟨Z3006,(R Z6734 u71 71),Z3006,Z3006⟩⟩,⟨⟨Z695,Z4817,(R (R Z7219 u74 74) u101 101),Z695⟩,⟨(R u32 Z1578 32),Z5473,Z7749,(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z6170 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3141,(R Z6865 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z1017,Z5000,(R Z7312 u101 101),Z1017⟩,⟨(R (R Z1814 u67 67) u97 97),Z5640,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6344 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3384,(R Z6960 u70 70),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z1245 96),Z5144,(R (R Z7449 u77 77) u119 119),(R u96 Z1245 96)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z5792,(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨Z2776,(R Z6586 u119 119),Z2776,Z2776⟩,⟨Z3617,(R (R Z7047 u71 71) u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3668,(R (R Z7068 u71 71) u77 77),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1316,Z5189,(R Z7476 u77 77),Z1316⟩,⟨(R u112 Z2073 112),Z5831,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,Z6636,Z2841,Z2841⟩⟩,⟨⟨Z518,Z3871,(R Z7157 u71 71),Z518⟩,⟨(R u96 Z1451 96),Z5330,Z7604,(R u96 Z1451 96)⟩,⟨Z2235,(R (R Z6036 u70 70) u74 74),Z2235,Z2235⟩,⟨Z3045,(R Z6759 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4875,(R Z7254 u74 74),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1635 32),Z5528,Z7781,(R u32 Z1635 32)⟩,⟨(R u48 Z2403 48),(R Z6222 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3189,(R (R Z6900 u70 70) u71 71),Z3189,Z3189⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5065,(R Z7376 u101 101),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z6416,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3439,(R Z6994 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3758,(R Z7086 u71 71),Z186⟩,⟨(R Z1356 u74 74),Z5211,Z7500,(R Z1356 u74 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5862,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),(R Z6692 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4734,(R (R Z7184 u74 74) u119 119),(R Z563 u67 67)⟩,⟨Z1505,Z5378,Z7690,Z1505⟩,⟨(R u112 Z2274 112),(R (R Z6072 u70 70) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3087,(R Z6790 u77 77),Z3087,Z3087⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4910,(R (R Z7270 u74 74) u101 101),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5561,(R (R Z7812 u101 101) u119 119),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6282,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3253,(R Z6918 u70 70),Z3253,Z3253⟩⟩,⟨⟨Z1134,Z5091,(R (R Z7407 u77 77) u119 119),Z1134⟩,⟨(R (R Z1897 u5 5) u33 33),Z5726,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),Z6516,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3501,(R (R Z7011 u70 70) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z309,Z3813,(R Z7119 u71 71),Z309⟩,⟨Z1395,Z5259,(R Z7535 u119 119),Z1395⟩,⟨Z2168,(R Z5956 u70 70),Z2168,Z2168⟩,⟨Z2979,(R Z6722 u70 70),Z2979,Z2979⟩⟩,⟨⟨Z622,Z4772,(R Z7202 u74 74),Z622⟩,⟨(R u96 Z1549 96),Z5408,(R Z7727 u119 119),(R u96 Z1549 96)⟩,⟨Z2314,(R Z6116 u71 71),Z2314,Z2314⟩,⟨Z3120,Z6846,Z3120,Z3120⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4932,(R Z7293 u77 77),(R (R Z985 u67 67) u81 81)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R (R Z6318 u77 77) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3318,(R (R Z6943 u70 70) u77 77),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z1216 32),Z5127,(R Z7437 u77 77),(R u32 Z1216 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5752,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2754,Z6558,Z2754,Z2754⟩,⟨Z3559,(R (R Z7033 u70 70) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z379,Z3854,(R Z7140 u71 71),Z379⟩,⟨Z1413,Z5287,(R Z7563 u119 119),Z1413⟩,⟨Z2205,Z6002,Z2205,Z2205⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6741 u71 71),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4824,(R Z7226 u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1582 32),Z5483,Z7753,(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z6180 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3151,(R Z6879 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z1022,Z5017,Z7318,Z1022⟩,⟨Z1820,Z5649,Z1820,Z1820⟩,⟨(R u113 Z2512 113),Z6364,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,(R Z6964 u70 70),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5152,(R (R Z7453 u77 77) u101 101),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2032 48),Z5807,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2783 u114 114),Z6596,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3632,(R (R Z7051 u71 71) u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3677,(R (R Z7073 u71 71) u77 77),Z141⟩,⟨Z1328,Z5194,(R Z7480 u77 77),Z1328⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨Z2878,Z6652,Z2878,Z2878⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3875,(R (R Z7163 u71 71) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5353,(R (R Z7608 u101 101) u119 119),(R u96 Z1458 96)⟩,⟨Z2240,(R (R Z6044 u70 70) u77 77),Z2240,Z2240⟩,⟨Z3049,(R Z6763 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4882,(R Z7258 u74 74),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5537,(R Z7792 u119 119),(R u32 Z1640 32)⟩,⟨(R u48 Z2407 48),(R Z6232 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3206,(R (R Z6904 u70 70) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5069,Z7391,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨Z2661,Z6432,Z2661,Z2661⟩,⟨Z3447,(R Z6998 u70 70),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3762,(R (R Z7091 u71 71) u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨Z1360,Z5227,Z7516,Z1360⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨Z2942,Z6704,Z2942,Z2942⟩⟩,⟨⟨Z586,Z4743,(R (R Z7189 u74 74) u77 77),Z586⟩,⟨Z1519,Z5390,(R Z7705 u101 101),Z1519⟩,⟨(R u112 Z2281 112),(R Z6084 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3100,Z6796,Z3100,Z3100⟩⟩,⟨⟨Z936,Z4916,(R (R Z7274 u74 74) u119 119),Z936⟩,⟨(R u96 Z1657 96),Z5569,(R Z7817 u101 101),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6292,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,(R (R Z6924 u70 70) u101 101),Z3260,Z3260⟩⟩,⟨⟨Z1155,Z5102,(R Z7413 u77 77),Z1155⟩,⟨Z1934,Z5731,Z1934,Z1934⟩,⟨(R u49 Z2687 49),Z6532,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3509,(R (R Z7015 u70 70) u101 101),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3824,(R Z7127 u71 71),(R (R Z322 u3 3) u5 5)⟩,⟨Z1400,Z5263,(R Z7540 u101 101),Z1400⟩,⟨Z2183,Z5966,Z2183,Z2183⟩,⟨Z2991,(R Z6726 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4778,(R (R Z7207 u74 74) u101 101),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5416,(R Z7741 u101 101),(R u96 Z1559 96)⟩,⟨(R Z2342 u101 101),(R Z6134 u71 71),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3127 u57 57),(R Z6856 u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z990,Z4936,(R Z7301 u77 77),Z990⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5597,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6326 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,(R Z6949 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u96 Z1229 96),Z5136,(R Z7441 u77 77),(R u96 Z1229 96)⟩,⟨Z1990,Z5767,Z1990,Z1990⟩,⟨(R Z2759 u50 50),(R Z6570 u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3566,(R (R (R Z7038 u71 71) u74 74) u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3858,(R Z7144 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1420 32),Z5291,(R Z7580 u101 101),(R u32 Z1420 32)⟩,⟨Z2219,Z6012,Z2219,Z2219⟩,⟨Z3028,(R Z6746 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z737,Z4847,(R Z7241 u74 74),Z737⟩,⟨(R u96 Z1602 96),Z5501,Z7762,(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R Z6192 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3155,(R (R Z6885 u70 70) u71 71),Z3155,Z3155⟩⟩,⟨⟨Z1027,Z5045,(R Z7354 u101 101),Z1027⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6376,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,(R Z6968 u70 70),Z3399,Z3399⟩⟩,⟨⟨Z1281,Z5164,(R (R Z7457 u77 77) u119 119),Z1281⟩,⟨(R u48 Z2044 48),Z5813,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2791,(R Z6604 u101 101),Z2791,Z2791⟩,⟨Z3647,(R Z7055 u71 71),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3703,(R (R Z7077 u71 71) u77 77),(R u2 Z155 2)⟩,⟨Z1335,Z5198,(R (R Z7485 u77 77) u119 119),Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2891 u119 119),Z6668,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z544,Z3879,(R Z7172 u71 71),Z544⟩,⟨Z1478,Z5362,(R Z7614 u119 119),Z1478⟩,⟨(R u48 Z2253 48),(R Z6052 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3054,(R Z6780 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4897,(R Z7262 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5549,(R Z7800 u101 101),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6260,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3211,(R (R (R Z6909 u70 70) u74 74) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5075,(R Z7398 u77 77),Z1095⟩,⟨Z1867,Z5704,Z1867,Z1867⟩,⟨Z2671,Z6446,Z2671,Z2671⟩,⟨Z3456,(R Z7002 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3767,(R Z7098 u71 71),(R u2 Z259 2)⟩,⟨Z1374,Z5236,Z7521,Z1374⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨Z2962,(R (R Z6713 u70 70) u71 71),Z2962,Z2962⟩⟩,⟨⟨Z599,Z4751,(R (R (R Z7194 u74 74) u77 77) u101 101),Z599⟩,⟨(R u32 Z1523 32),Z5396,(R Z7709 u101 101),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6092 u70 70),Z2295,Z2295⟩,⟨Z3105,(R Z6810 u101 101),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4924,(R Z7282 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u2 Z1727 2),Z5575,(R Z7827 u119 119),(R u2 Z1727 2)⟩,⟨(R u48 Z2463 48),(R Z6298 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6935 u70 70) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u85 Z1175 85),Z5110,(R Z7417 u77 77),(R u85 Z1175 85)⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R u113 Z2712 113),(R Z6539 u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3515,(R Z7021 u70 70),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z354,Z3829,(R Z7131 u71 71),Z354⟩,⟨Z1404,Z5267,(R Z7544 u101 101),Z1404⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨(R Z2997 u114 114),(R Z6730 u70 70),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z678,Z4791,(R Z7213 u74 74),Z678⟩,⟨(R u32 Z1573 32),Z5429,(R Z7745 u101 101),(R u32 Z1573 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6152 u71 71),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3132,(R Z6860 u101 101),Z3132,Z3132⟩⟩,⟨⟨Z1005,Z4971,(R Z7306 u77 77),Z1005⟩,⟨Z1797,Z5627,Z1797,Z1797⟩,⟨(R u112 Z2481 112),(R (R Z6336 u77 77) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3335,(R (R Z6955 u70 70) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z1238 96),Z5140,(R (R Z7445 u77 77) u101 101),(R u96 Z1238 96)⟩,⟨Z2002,Z5785,Z2002,Z2002⟩,⟨Z2769,Z6578,Z2769,Z2769⟩,⟨Z3613,(R (R Z7043 u71 71) u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z472,Z3862,(R (R (R Z7148 u71 71) u101 101) u119 119),Z472⟩,⟨(R u32 Z1430 32),Z5303,(R Z7593 u119 119),(R u32 Z1430 32)⟩,⟨Z2227,Z6020,Z2227,Z2227⟩,⟨Z3032,(R Z6750 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z742,Z4857,(R Z7246 u74 74),Z742⟩,⟨(R u96 Z1606 96),Z5514,(R Z7769 u101 101),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z6200 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3163,(R (R Z6890 u70 70) u71 71),Z3163,Z3163⟩⟩,⟨⟨Z1031,Z5057,Z7360,Z1031⟩,⟨Z1844,Z5682,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3427,(R Z6983 u70 70),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5173,(R (R Z7467 u77 77) u101 101),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5823,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2801,(R (R Z6614 u101 101) u119 119),Z2801,Z2801⟩,⟨Z3653,(R (R Z7060 u71 71) u101 101),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3663,(R Z7065 u71 71),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1307,Z5185,(R Z7473 u77 77),Z1307⟩,⟨(R u112 Z2067 112),Z5828,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2810 u51 51),(R Z6626 u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u2 Z479 2),Z3868,(R Z7153 u71 71),(R u2 Z479 2)⟩,⟨(R u96 Z1445 96),Z5309,(R Z7601 u119 119),(R u96 Z1445 96)⟩,⟨Z2232,(R (R Z6032 u70 70) u71 71),Z2232,Z2232⟩,⟨Z3042,(R (R Z6756 u74 74) u101 101),Z3042,Z3042⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4864,(R Z7251 u74 74),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1630 32),Z5524,(R Z7775 u101 101),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),(R Z6216 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3181,(R (R Z6896 u70 70) u71 71),Z3181,Z3181⟩⟩,⟨⟨Z1040,Z5062,(R (R Z7373 u101 101) u119 119),Z1040⟩,⟨Z1850,Z5689,Z1850,Z1850⟩,⟨Z2648,Z6408,Z2648,Z2648⟩,⟨Z3434,(R Z6989 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R Z7082 u71 71),Z161⟩,⟨Z1351,Z5204,(R Z7493 u101 101),Z1351⟩,⟨(R Z2130 u97 97),Z5859,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2928 113),Z6684,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3885,(R Z7179 u74 74),(R (R Z560 u67 67) u73 73)⟩,⟨Z1499,Z5372,(R Z7628 u119 119),Z1499⟩,⟨(R u48 Z2261 48),(R Z6066 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3078,(R Z6787 u77 77),Z3078,Z3078⟩⟩,⟨⟨(R u2 Z897 2),Z4904,(R (R Z7267 u74 74) u101 101),(R u2 Z897 2)⟩,⟨(R u96 Z1650 96),Z5557,(R (R Z7808 u101 101) u119 119),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6274,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3235,(R (R Z6914 u70 70) u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u85 Z1125 85),Z5083,(R Z7404 u77 77),(R u85 Z1125 85)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5720,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2676 u114 114),Z6508,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3488,(R Z7008 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3793,(R Z7105 u71 71),(R u2 Z265 2)⟩,⟨Z1388,Z5253,Z7529,Z1388⟩,⟨Z2164,Z5943,Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6718 u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4766,(R (R Z7199 u74 74) u77 77),Z616⟩,⟨(R u32 Z1535 32),Z5404,Z7721,(R u32 Z1535 32)⟩,⟨Z2311,(R (R Z6104 u71 71) u74 74),Z2311,Z2311⟩,⟨Z3114,Z6829,Z3114,Z3114⟩⟩,⟨⟨Z980,Z4929,(R (R Z7289 u74 74) u119 119),Z980⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5580,Z7848,(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2469 48),(R Z6312 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6940 u70 70) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1209 32),Z5122,(R Z7422 u77 77),(R u32 Z1209 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5747,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2748,Z6548,Z2748,Z2748⟩,⟨Z3536,(R Z7030 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z366,Z3847,(R (R Z7137 u71 71) u101 101),Z366⟩,⟨Z1410,Z5277,Z7551,Z1410⟩,⟨Z2202,Z5996,Z2202,Z2202⟩,⟨Z3009,(R Z6738 u71 71),Z3009,Z3009⟩⟩,⟨⟨Z697,Z4818,(R Z7220 u74 74),Z697⟩,⟨(R u32 Z1579 32),Z5476,(R Z7750 u119 119),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z6172 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3145,Z6868,Z3145,Z3145⟩⟩,⟨⟨Z1018,Z5001,Z7314,Z1018⟩,⟨(R (R Z1815 u67 67) u97 97),Z5644,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),(R Z6346 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3385,(R Z6961 u70 70),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1247 96),Z5145,(R Z7450 u77 77),(R u96 Z1247 96)⟩,⟨(R (R Z2028 u71 71) u119 119),Z5794,(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨Z2780,(R Z6588 u119 119),Z2780,Z2780⟩,⟨Z3618,(R (R Z7048 u71 71) u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3670,(R (R Z7069 u71 71) u77 77),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1317,Z5191,(R Z7477 u77 77),Z1317⟩,⟨(R u112 Z2074 112),Z5832,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,(R Z6640 u119 119),Z2864,Z2864⟩⟩,⟨⟨Z519,Z3872,(R Z7158 u71 71),Z519⟩,⟨(R u96 Z1452 96),Z5333,(R Z7605 u101 101),(R u96 Z1452 96)⟩,⟨Z2236,(R Z6038 u70 70),Z2236,Z2236⟩,⟨Z3046,(R (R Z6760 u74 74) u119 119),Z3046,Z3046⟩⟩,⟨⟨(R Z775 u71 71),Z4878,(R Z7255 u74 74),(R Z775 u71 71)⟩,⟨(R u32 Z1636 32),Z5529,(R Z7783 u119 119),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R Z6224 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3190,(R (R Z6901 u70 70) u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5066,Z7380,(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1856,Z5696,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6420 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3443,(R Z6995 u70 70),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3759,(R (R Z7087 u71 71) u101 101),Z187⟩,⟨(R Z1357 u74 74),Z5217,Z7512,(R Z1357 u74 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5864,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z6696 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4737,(R Z7185 u74 74),(R (R Z564 u67 67) u73 73)⟩,⟨(R u85 Z1507 85),Z5380,Z7691,(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),(R Z6074 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3092,(R Z6791 u77 77),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4913,(R (R Z7271 u74 74) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5563,(R (R Z7813 u101 101) u119 119),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6284,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3256,(R Z6919 u70 70),Z3256,Z3256⟩⟩,⟨⟨Z1139,Z5097,(R Z7408 u77 77),Z1139⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨Z2681,(R Z6520 u119 119),Z2681,Z2681⟩,⟨Z3503,(R (R (R Z7012 u70 70) u101 101) u119 119),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z310,Z3820,(R (R Z7120 u71 71) u101 101),Z310⟩,⟨Z1397,Z5260,Z7537,Z1397⟩,⟨Z2170,(R Z5958 u71 71),Z2170,Z2170⟩,⟨Z2984,(R (R Z6723 u70 70) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z628,Z4773,(R Z7204 u74 74),Z628⟩,⟨(R u96 Z1556 96),Z5411,(R Z7729 u119 119),(R u96 Z1556 96)⟩,⟨Z2315,(R Z6120 u71 71),Z2315,Z2315⟩,⟨Z3121,Z6847,Z3121,Z3121⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4933,(R Z7297 u77 77),(R (R Z986 u67 67) u81 81)⟩,⟨Z1770,Z5584,Z1770,Z1770⟩,⟨(R u112 Z2474 112),(R (R Z6320 u77 77) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3320,(R (R Z6944 u70 70) u77 77),Z3320,Z3320⟩⟩,⟨⟨(R u32 Z1218 32),Z5132,(R Z7438 u77 77),(R u32 Z1218 32)⟩,⟨(R Z1976 u70 70),Z5760,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2755 u50 50),Z6560,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3560,(R Z7034 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3855,(R (R Z7141 u71 71) u119 119),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1414 32),Z5288,Z7565,(R u32 Z1414 32)⟩,⟨Z2208,Z6004,Z2208,Z2208⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6742 u71 71),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4825,(R Z7238 u74 74),Z724⟩,⟨(R u96 Z1599 96),Z5484,(R Z7755 u119 119),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R Z6182 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3152,(R Z6880 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z1023,Z5019,Z7319,Z1023⟩,⟨Z1821,Z5651,Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,(R Z6965 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5155,(R Z7454 u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5808,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2785 u114 114),Z6598,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3642,(R (R Z7052 u71 71) u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3680,(R (R (R Z7074 u71 71) u77 77) u101 101),(R u2 Z152 2)⟩,⟨Z1329,Z5195,(R Z7482 u77 77),Z1329⟩,⟨Z2084,Z5837,Z2084,Z2084⟩,⟨(R Z2887 u119 119),Z6656,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3876,(R Z7166 u71 71),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z5356,(R Z7609 u101 101),Z1466⟩,⟨(R u48 Z2243 48),(R Z6046 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3050,(R Z6764 u77 77),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4885,(R Z7259 u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5541,Z7796,(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6240,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3207,(R (R Z6906 u70 70) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u85 Z1083 85),Z5070,(R Z7392 u119 119),(R u85 Z1083 85)⟩,⟨Z1860,Z5701,Z1860,Z1860⟩,⟨Z2662,(R Z6436 u119 119),Z2662,Z2662⟩,⟨Z3452,(R Z6999 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3763,(R Z7093 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨Z1368,Z5230,(R Z7518 u119 119),Z1368⟩,⟨Z2146,Z5869,Z2146,Z2146⟩,⟨Z2946,Z6708,Z2946,Z2946⟩⟩,⟨⟨Z588,Z4744,(R (R Z7191 u74 74) u77 77),Z588⟩,⟨(R u32 Z1520 32),Z5391,(R Z7706 u101 101),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R (R Z6086 u70 70) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3101,(R Z6798 u101 101),Z3101,Z3101⟩⟩,⟨⟨Z941,Z4921,(R Z7276 u74 74),Z941⟩,⟨(R u96 Z1658 96),Z5570,Z7818,(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),(R Z6293 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R Z3261 u119 119),(R Z6930 u70 70),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1167,Z5104,(R Z7414 u77 77),Z1167⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u49 Z2692 49),Z6534,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3510,(R Z7017 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3826,(R Z7128 u71 71),(R (R Z323 u3 3) u5 5)⟩,⟨Z1401,Z5264,(R Z7541 u101 101),Z1401⟩,⟨(R Z2184 u74 74),(R Z5970 u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2993 u114 114),(R (R Z6727 u70 70) u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,(R Z7208 u74 74),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5417,(R Z7742 u101 101),(R u96 Z1560 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6136 u71 71),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R Z3128 u57 57),(R Z6857 u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z992,Z4948,(R Z7302 u77 77),Z992⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5601,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6328 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3328,(R Z6950 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z1232 96),Z5137,(R Z7442 u77 77),(R u96 Z1232 96)⟩,⟨Z1993,Z5772,Z1993,Z1993⟩,⟨Z2763,(R Z6572 u101 101),Z2763,Z2763⟩,⟨Z3589,(R (R Z7039 u71 71) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3859,(R (R Z7145 u71 71) u101 101),(R Z405 u70 70)⟩,⟨(R u32 Z1424 32),Z5293,(R Z7584 u119 119),(R u32 Z1424 32)⟩,⟨Z2223,(R Z6014 u119 119),Z2223,Z2223⟩,⟨Z3029,(R Z6747 u71 71),Z3029,Z3029⟩⟩,⟨⟨Z738,Z4848,(R Z7242 u74 74),Z738⟩,⟨(R u96 Z1603 96),Z5505,(R Z7763 u119 119),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z6194 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3156,(R (R (R Z6886 u70 70) u71 71) u77 77),Z3156,Z3156⟩⟩,⟨⟨Z1028,Z5052,Z7355,Z1028⟩,⟨Z1834,Z5671,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6380,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R Z6969 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z1284,Z5165,(R Z7458 u77 77),Z1284⟩,⟨(R u48 Z2045 48),Z5815,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R Z6606 u101 101),Z2795,Z2795⟩,⟨Z3649,(R Z7057 u71 71),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z3704,(R (R (R Z7078 u71 71) u77 77) u119 119),(R u2 Z156 2)⟩,⟨Z1338,Z5200,(R Z7487 u77 77),Z1338⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5854,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2892,Z6670,Z2892,Z2892⟩⟩,⟨⟨Z545,Z3880,(R (R Z7173 u74 74) u77 77),Z545⟩,⟨Z1485,Z5363,Z7617,Z1485⟩,⟨(R u48 Z2254 48),(R Z6058 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3073,(R Z6782 u77 77),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4899,(R Z7263 u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5550,(R Z7801 u101 101),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z6264 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3222,(R (R Z6910 u70 70) u74 74),Z3222,Z3222⟩⟩,⟨⟨(R Z1116 u21 21),Z5076,(R Z7400 u77 77),(R Z1116 u21 21)⟩,⟨Z1868,Z5706,Z1868,Z1868⟩,⟨Z2672,Z6448,Z2672,Z2672⟩,⟨Z3460,(R Z7004 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3769,(R (R Z7099 u71 71) u101 101),(R u2 Z260 2)⟩,⟨Z1375,Z5240,Z7522,Z1375⟩,⟨Z2158,Z5875,Z2158,Z2158⟩,⟨Z2965,(R (R Z6714 u70 70) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z600,Z4757,(R (R Z7195 u74 74) u77 77),Z600⟩,⟨(R u32 Z1531 32),Z5397,(R Z7710 u101 101),(R u32 Z1531 32)⟩,⟨Z2300,(R Z6096 u70 70),Z2300,Z2300⟩,⟨Z3107,Z6813,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4925,(R (R Z7283 u74 74) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u2 Z1730 2),Z5576,(R Z7828 u119 119),(R u2 Z1730 2)⟩,⟨(R u48 Z2465 48),(R Z6300 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6936 u70 70) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u85 Z1185 85),Z5113,(R Z7418 u77 77),(R u85 Z1185 85)⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6540 u101 101),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3528,(R (R Z7023 u70 70) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z356,Z3830,(R Z7132 u71 71),Z356⟩,⟨Z1406,Z5269,(R Z7545 u101 101),Z1406⟩,⟨Z2191,Z5980,Z2191,Z2191⟩,⟨(R Z2998 u114 114),(R (R Z6731 u71 71) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z679,Z4795,(R Z7214 u74 74),Z679⟩,⟨(R u32 Z1575 32),Z5430,(R Z7746 u101 101),(R u32 Z1575 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6156 u71 71) u119 119),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3133,(R Z6861 u101 101),Z3133,Z3133⟩⟩,⟨⟨Z1014,Z4974,Z7307,Z1014⟩,⟨Z1799,Z5630,Z1799,Z1799⟩,⟨(R u112 Z2482 112),(R Z6338 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3337,(R Z6956 u70 70),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z1241 96),Z5141,(R Z7446 u77 77),(R u96 Z1241 96)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5787,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2770,Z6580,Z2770,Z2770⟩,⟨Z3614,(R (R Z7044 u71 71) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u2 Z473 2),Z3863,(R (R Z7149 u71 71) u101 101),(R u2 Z473 2)⟩,⟨(R u32 Z1431 32),Z5304,Z7595,(R u32 Z1431 32)⟩,⟨Z2228,Z6022,Z2228,Z2228⟩,⟨Z3034,(R Z6751 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z745,Z4858,(R Z7247 u74 74),Z745⟩,⟨(R u96 Z1607 96),Z5518,(R Z7770 u101 101),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R (R Z6202 u74 74) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3175,(R (R Z6891 u70 70) u71 71),Z3175,Z3175⟩⟩,⟨⟨Z1036,Z5058,(R Z7366 u119 119),Z1036⟩,⟨Z1845,Z5683,Z1845,Z1845⟩,⟨Z2628,Z6396,Z2628,Z2628⟩,⟨Z3428,(R (R Z6984 u70 70) u101 101),Z3428,Z3428⟩⟩,⟨⟨(R Z1302 u81 81),Z5174,(R Z7469 u77 77),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z5824,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2802,(R (R Z6616 u101 101) u119 119),Z2802,Z2802⟩,⟨Z3654,(R Z7061 u71 71),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38756 ok38756)
