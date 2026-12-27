import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22525 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1157515273314795528) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593222676) (lf 5682272791614206427148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232909840411) (lf 82471291338774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162451) (lf 107759387852868) (lf 3162451) (lf 3162451))) (node (node (lf 5301854223) (lf 738678859641421846) (lf 5301854223) (lf 5301854223)) (node (lf 16980091067) (lf 7748515293456293724172) (lf 16980091067) (lf 16980091067)) (node (lf 2105567) (lf 84669643505690) (lf 2105567) (lf 2105567)) (lf 7822320286348798918672)) (node (node (lf 972878685320454280) (lf 17247944746) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119310502109321) (lf 78072573673486) (lf 119310502109321) (lf 119310502109321)) (node (lf 113643749955258445950812216) (lf 945846087204782116) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7896017198347805163550)) (node (node (lf 98967590576260) (lf 738665108229881864) (lf 98967590576260) (lf 98967590576260)) (node (lf 185823237144659) (lf 7382319124) (lf 185823237144659) (lf 185823237144659)) (node (lf 3326231) (lf 111055640870954) (lf 3326231) (lf 3326231)) (lf 8043618184630142189620))) (node (node (node (lf 92918464454789) (lf 1157507577001721868) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424633159703) (lf 7231817308207136849932) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 909809595349286934) (lf 120410684874907) (lf 120410684874907)) (node (lf 3539297) (lf 1126007667170312260) (lf 3539297) (lf 3539297))) (node (node (lf 82209907429036952849055752) (lf 141297579278362) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325179) (lf 945832894810177548) (lf 17114325179) (lf 17114325179)) (node (lf 958501) (lf 7748542322750639390746) (lf 958501) (lf 958501)) (lf 7379508360984463310872)) (node (node (lf 981886983952629915) (lf 17247879238) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 59928551661581) (lf 78072573902862) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654822838458) (lf 1125990074984267812) (lf 139654822838458) (lf 139654822838458)) (lf 8043699237328807100446)) (node (node (lf 3959808043) (lf 1125974681820905480) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 945866977925742612) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227943) (lf 115454224416810) (lf 3227943) (lf 3227943)) (lf 8855364996966898057270))) (node (node (node (lf 614413) (lf 88520082243596) (lf 614413) (lf 614413)) (node (lf 8120639513) (lf 9002749775282748817420) (lf 8120639513) (lf 8120639513)) (node (lf 14832853197) (lf 7231862351899992031258) (lf 14832853197) (lf 14832853197)) (node (lf 3342711) (lf 945866979670638666) (lf 3342711) (lf 3342711))) (node (node (lf 1243039678521868309) (lf 90170758578212) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1515697) (lf 675618011981463566) (lf 1515697) (lf 1515697)) (node (lf 69826572574799) (lf 90164651409444) (lf 69826572574799) (lf 69826572574799)) (lf 8043492070646436053020)) (node (node (lf 17044242358287) (lf 17247944814) (lf 17044242358287) (lf 17044242358287)) (node (lf 52232104534087) (lf 1125982378402168852) (lf 52232104534087) (lf 52232104534087)) (node (lf 2105473) (lf 111055640870950) (lf 2105473) (lf 2105473)) (lf 9372026945722454507560)) (node (node (lf 61026049810471) (lf 882780301674709000) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 693636813906198550) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277107) (lf 7382859818) (lf 3277107) (lf 3277107)) (lf 9371873833230728282170))) (node (node (node (lf 95118293082253) (lf 141296774594574) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705696443) (lf 945832893065019404) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038159) (lf 1098962979258679322) (lf 14967038159) (lf 14967038159)) (lf 3506557)) (node (node (lf 100615985488019) (lf 137449758998566) (lf 100615985488019) (lf 100615985488019)) (node (lf 116561924391109) (lf 738668411462385678) (lf 116561924391109) (lf 116561924391109)) (node (lf 139104933028053) (lf 90167872667684) (lf 139104933028053) (lf 139104933028053)) (lf 7527172387765978988572)) (node (node (lf 270367) (lf 630578722541502472) (lf 270367) (lf 270367)) (node (lf 7583965261) (lf 90167872618516) (lf 7583965261) (lf 7583965261)) (node (lf 3383707) (lf 7919419430) (lf 3383707) (lf 3383707)) (lf 9297996778346138517550)) (node (node (lf 11879702701) (lf 6051171644292049518604) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 909809593067290646) (lf 8120901705) (lf 8120901705)) (node (lf 3162439) (lf 115454224416818) (lf 3162439) (lf 3162439)) (lf 9372081009808703979598)))) (node (node (node (node (lf 13221568645) (lf 88519813414920) (lf 13221568645) (lf 13221568645)) (node (lf 134153036562613) (lf 675616913275142156) (lf 134153036562613) (lf 134153036562613)) (node (lf 104576584825608357357895706) (lf 882787997585014806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293523) (lf 1126007667170000964) (lf 3293523) (lf 3293523))) (node (node (lf 113810124972175) (lf 141297310842902) (lf 113810124972175) (lf 113810124972175)) (node (lf 12684992669) (lf 882782500697964556) (lf 12684992669) (lf 12684992669)) (node (lf 2105565) (lf 882790194058133530) (lf 2105565) (lf 2105565)) (lf 9372080975723843518480)) (node (node (lf 50029859676187) (lf 17247862834) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 78070023602190) (lf 1663051) (lf 1663051)) (node (lf 1153058410180837560) (lf 1125990074983956516) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8043600158137004769310)) (node (node (lf 161631833538599) (lf 738665112927502344) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211795902611) (lf 111055640870932) (lf 118211795902611) (lf 118211795902611)) (node (lf 3522841) (lf 134148203626538) (lf 3522841) (lf 3522841)) (lf 9372026952319524274228))) (node (node (node (lf 92919001391241) (lf 88520081588236) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465954168982) (lf 9002704739286475030540) (lf 104465954168982) (lf 104465954168982)) (node (lf 8191345281055680184474) (lf 945838392502534166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 9224471022924181962820) (lf 3285391) (lf 3285391))) (node (node (lf 114908697059465) (lf 909815645750247450) (lf 114908697059465) (lf 114908697059465)) (node (lf 516145) (lf 9224317869750525509644) (lf 516145) (lf 516145)) (node (lf 1646761) (lf 909811795043631130) (lf 1646761) (lf 1646761)) (lf 9371765728147973521432)) (node (node (lf 15944730714125) (lf 945866983227408458) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082829) (lf 909805197302775822) (lf 114912724082829) (lf 114912724082829)) (node (lf 114852675792889672121417788) (lf 1125990074984349732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9371909846634584522782)) (node (node (lf 59926403915789) (lf 909801896485928968) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771155) (lf 111058593857556) (lf 134704738771155) (lf 134704738771155)) (node (lf 3424553) (lf 7919419434) (lf 3424553) (lf 3424553)) (lf 9371900852629469298742))) (node (node (node (lf 352283) (lf 88520215838734) (lf 352283) (lf 352283)) (node (lf 16711622837) (lf 76969169698828) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 738675008532152346) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 111058594136138) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 10804871206) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105521) (lf 6051225688587089690638) (lf 2105521) (lf 2105521)) (node (lf 1648379043718479918) (lf 90167335764004) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7379454319987958022172)) (node (node (lf 86441664369572614550798350) (lf 5239505895649074839560) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 61029271330887) (lf 909811792090447892) (lf 61029271330887) (lf 61029271330887)) (node (lf 1056881) (lf 107756837699622) (lf 1056881) (lf 1056881)) (lf 9298140892434703007788)) (node (node (lf 104465417232526) (lf 7748542312855034740744) (lf 104465417232526) (lf 104465417232526)) (node (lf 122060287959250) (lf 7231862349700968775702) (lf 122060287959250) (lf 122060287959250)) (node (lf 3424567) (lf 134148338384938) (lf 3424567) (lf 3424567)) (lf 9298140900131284402234))) (node (node (node (lf 112710479093893) (lf 90170758299668) (lf 112710479093893) (lf 112710479093893)) (node (lf 137451705688218) (lf 1125976880844193804) (lf 137451705688218) (lf 137451705688218)) (node (lf 14966972575) (lf 882790193923702810) (lf 14966972575) (lf 14966972575)) (lf 5829873768000938803216)) (node (node (lf 963870386419859607) (lf 107762944606250) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 179225630408775) (lf 78068681326606) (lf 179225630408775) (lf 179225630408775)) (node (lf 138555110105300) (lf 909817289648783396) (lf 138555110105300) (lf 138555110105300)) (lf 9150566931048665137180)) (node (node (lf 1319071) (lf 639585921125171208) (lf 1319071) (lf 1319071)) (node (lf 7583965201) (lf 111055640772628) (lf 7583965201) (lf 7583965201)) (node (lf 3391755) (lf 1098989367538040870) (lf 3391755) (lf 3391755)) (lf 9150512897748741242926)) (node (node (lf 16174686381) (lf 7231763265011608305676) (lf 16174686381) (lf 16174686381)) (node (lf 14564384969) (lf 82466727870486) (lf 14564384969) (lf 14564384969)) (node (lf 3293511) (lf 111058056986674) (lf 3293511) (lf 3293511)) (lf 9372081014206750490710)))) (node (node (node (node (lf 882795696314450053) (lf 141296371859464) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1499191) (lf 675616917301673996) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 9224254824853300346902) (lf 121510733439131) (lf 121510733439131)) (node (lf 3359067) (lf 9002920942854914785348) (lf 3359067) (lf 3359067))) (node (node (lf 113261375783055) (lf 88520753250326) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228341791) (lf 76973196492812) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 882790196742488090) (lf 1777825) (lf 1777825)) (lf 7379400274593406222360)) (node (node (lf 50031738740763) (lf 141304022384690) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410416455883) (lf 882783596988366862) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727731871803) (lf 9002920925262728740900) (lf 68727731871803) (lf 68727731871803)) (lf 7822257243650597011486)) (node (node (lf 31338833174537) (lf 74769609572360) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380739747986) (lf 909834881834975252) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3359007) (lf 909834881834975274) (lf 3359007) (lf 3359007)) (lf 8043618185729653817398))) (node (node (node (lf 756688309946753156) (lf 1157532865769537548) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655861) (lf 738667307521572876) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 1098960780235997206) (lf 8389369947) (lf 8389369947)) (node (lf 3457393) (lf 1098989367538040902) (lf 3457393) (lf 3457393))) (node (node (lf 10403111059) (lf 141297579835418) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 1098955282677874700) (lf 1564857) (lf 1564857)) (node (lf 16711753897) (lf 1098962979259252762) (lf 16711753897) (lf 16711753897)) (lf 8043681219631762702360)) (node (node (lf 51129237069837) (lf 115459526328402) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912724033677) (lf 78072708431886) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153060609204125884) (lf 111055640805414) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9371927861033094037534)) (node (node (lf 846773498580074636) (lf 1098953083654062088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134704738771141) (lf 137447141638164) (lf 134704738771141) (lf 134704738771141)) (node (lf 3244331) (lf 1098989367538040874) (lf 3244331) (lf 3244331)) (lf 9150666024534118629430))) (node (node (node (lf 1155085) (lf 1157532865903755278) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 76973062012940) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087631) (lf 9224110711864247484442) (lf 6376087631) (lf 6376087631)) (node (lf 3187075) (lf 115456103776338) (lf 3187075) (lf 3187075))) (node (node (lf 1252047977422454807) (lf 10805100582) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 46734412161093) (lf 693632415188598798) (lf 46734412161093) (lf 46734412161093)) (node (lf 140753663295664) (lf 90163309264932) (lf 140753663295664) (lf 140753663295664)) (lf 8043591149838238384156)) (node (node (lf 122606218076303) (lf 630578717441228808) (lf 122606218076303) (lf 122606218076303)) (node (lf 122609439694991) (lf 90162772344852) (lf 122609439694991) (lf 122609439694991)) (node (lf 2105585) (lf 107759522054182) (lf 2105585) (lf 2105585)) (lf 7600878309163263246382)) (node (node (lf 3288719401) (lf 9224281838754483224584) (lf 3288719401) (lf 3288719401)) (node (lf 122060287959190) (lf 738672809508896790) (lf 122060287959190) (lf 122060287959190)) (node (lf 3375425) (lf 909834881834975282) (lf 3375425) (lf 3375425)) (lf 9372026963314640552008))) (node (node (node (lf 918820095555379332) (lf 107762944606228) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094074909) (lf 945832893065084940) (lf 4094074909) (lf 4094074909)) (node (lf 778321) (lf 84669643440154) (lf 778321) (lf 778321)) (lf 7379409277394614468624)) (node (node (lf 31337759301653) (lf 141300800765994) (lf 31337759301653) (lf 31337759301653)) (node (lf 48933166964805) (lf 78072573640718) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135043461982617780) (lf 90167872733220) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9372080982320913285148)) (node (node (lf 1351717) (lf 675614713446580232) (lf 1351717) (lf 1351717)) (node (lf 16174948557) (lf 134148203528212) (lf 16174948557) (lf 16174948557)) (node (lf 3457297) (lf 115456640434214) (lf 3457297) (lf 3457297)) (lf 9150548926545760272430)) (node (node (lf 168229171789875) (lf 639588120819515404) (lf 168229171789875) (lf 168229171789875)) (node (lf 16711885013) (lf 945838390623158294) (lf 16711885013) (lf 16711885013)) (node (lf 3457353) (lf 115455969345586) (lf 3457353) (lf 3457353)) (lf 9372081028500401651824)))) (node (node (node (node (lf 40134926082057) (lf 725157614727577612) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239992635415) (lf 6051225687487578062860) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1098960780235685910) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440993) (lf 9002956971651933814852) (lf 3440993) (lf 3440993))) (node (node (lf 26939175854093) (lf 141297311465494) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228243487) (lf 7748542315054057996300) (lf 4228243487) (lf 4228243487)) (node (lf 958573) (lf 909811792090808346) (lf 958573) (lf 958573)) (lf 7379409281792660979736)) (node (node (lf 120407060603027) (lf 141300398391364) (lf 120407060603027) (lf 120407060603027)) (node (lf 14631403723) (lf 882783599672721422) (lf 14631403723) (lf 14631403723)) (node (lf 139654890217690) (lf 945846089620799524) (lf 139654890217690) (lf 139654890217690)) (lf 9297996769550045495326)) (node (node (lf 101716168319113) (lf 74774038757384) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 107760058925076) (lf 1744981) (lf 1744981)) (node (lf 3490079) (lf 1098986069003108394) (lf 3490079) (lf 3490079)) (lf 7896107283534492270646))) (node (node (node (lf 900812294652559497) (lf 1157540562351046668) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639449) (lf 7453223273088327909388) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 1125982378402955286) (lf 6241755165) (lf 6241755165)) (node (lf 3211639) (lf 134148204101702) (lf 3211639) (lf 3211639))) (node (node (lf 29139004497941) (lf 90170758348836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548473) (lf 78067875872782) (lf 1548473) (lf 1548473)) (node (lf 68727060930605) (lf 1125984577426210842) (lf 68727060930605) (lf 68727060930605)) (lf 9372026936926361485336)) (node (node (lf 85837127663781805736230924) (lf 141303619682412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 990906280989720716) (lf 78073245319182) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826975227999) (lf 7919190054) (lf 69826975227999) (lf 69826975227999)) (lf 7379517376979811090472)) (node (node (lf 1433647) (lf 74774709944328) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716100) (lf 7231817313704694988822) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3506479) (lf 115456103563306) (lf 3506479) (lf 3506479)) (lf 8043681238323460374586))) (node (node (node (lf 24740957921293) (lf 945844441963970574) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 76969169731596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6375989279) (lf 84667093270554) (lf 6375989279) (lf 6375989279)) (node (lf 3391869) (lf 134148204118124) (lf 3391869) (lf 3391869))) (node (node (lf 100615582834835) (lf 17247862822) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747322053) (lf 738668407033200654) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727597867061) (lf 945846087204552740) (lf 68727597867061) (lf 68727597867061)) (lf 8043618171436002656284)) (node (node (lf 8191210140627843104918) (lf 7453115184498247565320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 122059751022734) (lf 909817289648668692) (lf 122059751022734) (lf 122059751022734)) (node (lf 3449251) (lf 111055641034790) (lf 3449251) (lf 3449251)) (lf 7600896323561772761134)) (node (node (lf 7583703085) (lf 1098953083788886024) (lf 7583703085) (lf 7583703085)) (node (lf 5973401625) (lf 82466190966806) (lf 5973401625) (lf 5973401625)) (node (lf 3506497) (lf 1098986069003108402) (lf 3506497) (lf 3506497)) (lf 9298140911126400680014))) (node (node (node (lf 1171471) (lf 10805411860) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 76973733199884) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 882790193923768346) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7379517363785671557136)) (node (node (lf 119307280507017) (lf 17247862826) (lf 119307280507017) (lf 119307280507017)) (node (lf 12101460473106039078920) (lf 882783596853936142) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826975031351) (lf 882795694300626980) (lf 69826975031351) (lf 69826975031351)) (lf 6862963501421172195358)) (node (node (lf 99517145063557) (lf 693629111956094984) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728595) (lf 4697964564) (lf 1728595) (lf 1728595)) (node (lf 3293461) (lf 1126034055449444390) (lf 3293461) (lf 3293461)) (lf 9372026949020989390894)) (node (node (lf 29140480991253) (lf 76969169551372) (lf 29140480991253) (lf 29140480991253)) (node (lf 9150562459341049888920) (lf 1125982378402332694) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457357) (lf 7919730738) (lf 3457357) (lf 3457357)) (lf 1157503178686709768))))) (node (node (node (node (node (lf 1196164) (lf 88519813185544) (lf 1196164) (lf 1196164)) (node (lf 134702591025317) (lf 6051207673089068548108) (lf 134702591025317) (lf 134702591025317)) (node (lf 67626072694859) (lf 882787995034877974) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195219) (lf 107759522070596) (lf 3195219) (lf 3195219))) (node (node (lf 5301985295) (lf 1157515274254319638) (lf 5301985295) (lf 5301985295)) (node (lf 12685058221) (lf 882782500026875916) (lf 12685058221) (lf 12685058221)) (node (lf 1826977) (lf 84669777723418) (lf 1826977) (lf 1826977)) (lf 7896107262643771342864)) (node (node (lf 1269787) (lf 141304022384682) (lf 1269787) (lf 1269787)) (node (lf 13490495625) (lf 1098956382188945422) (lf 13490495625) (lf 13490495625)) (node (lf 13872528070710259286072) (lf 90167201808420) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043591150937750011934)) (node (node (lf 1324087980348211239) (lf 738665108498317320) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 185823505580115) (lf 134148203560980) (lf 185823505580115) (lf 185823505580115)) (node (lf 3408153) (lf 115454224252970) (lf 3408153) (lf 3408153)) (lf 8043744285419708792884))) (node (node (node (lf 110510650499205) (lf 725164211797442572) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104730989123407855654) (lf 7748326142271943819276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 9002920917566147346454) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244397) (lf 1098986069003452484) (lf 3244397) (lf 3244397))) (node (node (lf 79724190736521) (lf 141297579343898) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292335) (lf 945832894944395276) (lf 12819292335) (lf 12819292335)) (node (lf 565285) (lf 909811794372542490) (lf 565285) (lf 565285)) (lf 7896017195049270280216)) (node (node (lf 981886983818403986) (lf 17247944774) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 100344237589254090412032012) (lf 78072708120590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2072701) (lf 1098968476817408036) (lf 2072701) (lf 2072701)) (lf 8043735266125826129950)) (node (node (lf 1342104577880981547) (lf 74770146476040) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 102762974726248130400632852) (lf 111057922768916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260711) (lf 7248330794) (lf 3260711) (lf 3260711)) (lf 9150512902146787754038))) (node (node (node (lf 221199) (lf 1157562552583929868) (lf 221199) (lf 221199)) (node (lf 16711622839) (lf 738667312621846540) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 738675005982015514) (lf 14832853149) (lf 14832853149)) (node (lf 3375481) (lf 9002956974950468698186) (lf 3375481) (lf 3375481))) (node (node (lf 1243039680132481045) (lf 909817295487451172) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1515681) (lf 675618012249899022) (lf 1515681) (lf 1515681)) (node (lf 69826572574767) (lf 909817289648685092) (lf 69826572574767) (lf 69826572574767)) (lf 8855148809891132719132)) (node (node (lf 52228882915351) (lf 141304022384750) (lf 52228882915351) (lf 52228882915351)) (node (lf 61028197556295) (lf 738675003700232212) (lf 61028197556295) (lf 61028197556295)) (node (lf 1056895) (lf 115454224252966) (lf 1056895) (lf 1056895)) (lf 9372080988917983051816)) (node (node (lf 61026049810447) (lf 9224254817156718952456) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 738672804811276310) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309875) (lf 134148204101674) (lf 3309875) (lf 3309875)) (lf 8043735281518988918842))) (node (node (node (lf 112710479126669) (lf 1157562552718147598) (lf 112710479126669) (lf 112710479126669)) (node (lf 1126004373065261210) (lf 76973062045708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587351) (lf 84670314496026) (lf 17114587351) (lf 17114587351)) (lf 3539325)) (node (node (lf 118208171532435) (lf 141304022384678) (lf 118208171532435) (lf 118208171532435)) (node (lf 112163609419908) (lf 9002749776382260445198) (lf 112163609419908) (lf 112163609419908)) (node (lf 139104933028021) (lf 1125990074983727140) (lf 139104933028021) (lf 139104933028021)) (lf 8043681221830785957916)) (node (node (lf 270365) (lf 9224002615577585745928) (lf 270365) (lf 270365)) (node (lf 5436448785) (lf 2818883604) (lf 5436448785) (lf 5436448785)) (node (lf 3178761) (lf 137447141326886) (lf 3178761) (lf 3178761)) (lf 9371783754641110941742)) (node (node (lf 11879702673) (lf 639588115450806284) (lf 11879702673) (lf 11879702673)) (node (lf 5973286937) (lf 945838390623125526) (lf 5973286937) (lf 5973286937)) (node (lf 3211591) (lf 7248330802) (lf 3211591) (lf 3211591)) (lf 9372026969911710318676)))) (node (node (node (node (lf 11074117765) (lf 141296371548168) (lf 11074117765) (lf 11074117765)) (node (lf 134152768102564) (lf 7231799293808627335180) (lf 134152768102564) (lf 134152768102564)) (node (lf 104576584816600607743361050) (lf 882787997719232534) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3342675) (lf 7748542345840383574084) (lf 3342675) (lf 3342675))) (node (node (lf 113811198828687) (lf 141297310908438) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091053) (lf 9224254819355742208012) (lf 16980091053) (lf 16980091053)) (node (lf 1810593) (lf 7453367395972985421850) (lf 1810593) (lf 1810593)) (lf 5829873772398985314328)) (node (node (lf 50031738724379) (lf 17247879218) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302231115) (lf 945833992576712718) (lf 5302231115) (lf 5302231115)) (node (lf 2056315) (lf 7748542328248197529636) (lf 2056315) (lf 2056315)) (lf 9371765731446508404766)) (node (node (lf 1384489) (lf 9002749773083725561864) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 7248166932) (lf 120410819158163) (lf 120410819158163)) (node (lf 3375389) (lf 7919255594) (lf 3375389) (lf 3375389)) (lf 9372080995515052818484))) (node (node (node (lf 110511187435657) (lf 88520081621004) (lf 110511187435657) (lf 110511187435657)) (node (lf 12349530262) (lf 693631316348059660) (lf 12349530262) (lf 12349530262)) (node (lf 9224371956933029675162) (lf 945838393039405078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375473) (lf 1126007667170394180) (lf 3375473) (lf 3375473))) (node (node (lf 7674638256168252850316) (lf 945844442769276954) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 499761) (lf 76973196804108) (lf 499761) (lf 499761)) (node (lf 16712081609) (lf 945840591391571994) (lf 16712081609) (lf 16712081609)) (lf 8043618169236979400728)) (node (node (lf 33537051025429) (lf 141300801060938) (lf 33537051025429) (lf 33537051025429)) (node (lf 121509793849541) (lf 9002920913168100835342) (lf 121509793849541) (lf 121509793849541)) (node (lf 114852675792886373586534460) (lf 3355787302) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8855419026968287068190)) (node (node (lf 90673421238059478307602444) (lf 945830694041763848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330785989) (lf 1126010965704917012) (lf 121510330785989) (lf 121510330785989)) (node (lf 3457321) (lf 137447141326890) (lf 3457321) (lf 3457321)) (lf 8855401025763917086774))) (node (node (node (lf 614427) (lf 141296773971982) (lf 614427) (lf 614427)) (node (lf 12416524441) (lf 882782497342275596) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 738675008666370074) (lf 14832738461) (lf 14832738461)) (node (lf 3473785) (lf 1126010965705195594) (lf 3473785) (lf 3473785))) (node (node (lf 47832447000599) (lf 17247322150) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105505) (lf 693632410490978318) (lf 2105505) (lf 2105505)) (node (lf 1648386740299874350) (lf 1098968476816818212) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 8043537106642709839900)) (node (node (lf 86441664369572614550765582) (lf 5534653800828964536328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028197523471) (lf 84669643309076) (lf 61028197523471) (lf 61028197523471)) (node (lf 2105599) (lf 909834881834975270) (lf 2105599) (lf 2105599)) (lf 9372026947921477763116)) (node (node (lf 12752126127) (lf 909801898767892488) (lf 12752126127) (lf 12752126127)) (node (lf 999917878962176150) (lf 738672806958759958) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3359035) (lf 1126034055449444394) (lf 3359035) (lf 3359035)) (lf 9371927876426256826426))) (node (node (node (lf 112711552835717) (lf 90168610816020) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124085) (lf 882782497342373900) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 84667093303322) (lf 17114587295) (lf 17114587295)) (lf 7379400270195359711248)) (node (node (lf 963870386419851410) (lf 10805100586) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 179226167279687) (lf 882783596853903374) (lf 179226167279687) (lf 179226167279687)) (node (lf 138555110105268) (lf 945846087204618276) (lf 138555110105268) (lf 138555110105268)) (lf 9298140883638609985564)) (node (node (lf 1319069) (lf 738665108095533064) (lf 1319069) (lf 1319069)) (node (lf 14027448525) (lf 115454224154644) (lf 14027448525) (lf 14027448525)) (node (lf 3375377) (lf 111058593857574) (lf 3375377) (lf 3375377)) (lf 9298086850338686091310)) (node (node (lf 16174686353) (lf 639588117598289932) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 882787994900447254) (lf 16711885015) (lf 16711885015)) (node (lf 3342663) (lf 1098989367538040882) (lf 3342663) (lf 3342663)) (lf 9372026973210245202010)))) (node (node (node (node (lf 1122313) (lf 141296371875848) (lf 1122313) (lf 1122313)) (node (lf 31339772796951) (lf 9002686724887965515788) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 909809593067552790) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178845) (lf 909834884787814468) (lf 3178845) (lf 3178845))) (node (node (lf 113261375897743) (lf 141297311399958) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341883) (lf 1098955282677547020) (lf 8523341883) (lf 8523341883)) (node (lf 2105553) (lf 9002893898167406329882) (lf 2105553) (lf 2105553)) (lf 8043483061248158040088)) (node (node (lf 6107389979) (lf 107762944622660) (lf 6107389979) (lf 6107389979)) (node (lf 119860593524939) (lf 7453367389375915655182) (lf 119860593524939) (lf 119860593524939)) (node (lf 69827243499579) (lf 909817292601770020) (lf 69827243499579) (lf 69827243499579)) (lf 8043618172535514284062)) (node (node (lf 26940786647049) (lf 74770146443272) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661972979858) (lf 945863679390810132) (lf 117661972979858) (lf 117661972979858)) (node (lf 3408159) (lf 945863679390810154) (lf 3408159) (lf 3408159)) (lf 8855274924974350483510))) (node (node (node (lf 900803498022609028) (lf 88520081850380) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825655833) (lf 738667308058443788) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 82471291813910) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 111058593857606) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 141297579900954) (lf 14161207443) (lf 14161207443)) (node (lf 1564849) (lf 1098955282812141580) (lf 1564849) (lf 1564849)) (node (lf 136355549610152) (lf 84670315069466) (lf 136355549610152) (lf 136355549610152)) (lf 8043744270026546003992)) (node (node (lf 51129237020685) (lf 141301337931858) (lf 51129237020685) (lf 51129237020685)) (node (lf 121509793800333) (lf 1098956382189486094) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089087) (lf 115454224187430) (lf 2089087) (lf 2089087)) (lf 9372026940224896368670)) (node (node (lf 103365905588388) (lf 74774709878792) (lf 103365905588388) (lf 103365905588388)) (node (lf 134705007206597) (lf 6051225692985136201750) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326251) (lf 111058593857578) (lf 3326251) (lf 3326251)) (lf 9372026953419035902006))) (node (node (node (lf 1946296333) (lf 141296774201358) (lf 1946296333) (lf 1946296333)) (node (lf 67623924949035) (lf 1098955282677284876) (lf 67623924949035) (lf 67623924949035)) (node (lf 8523604059) (lf 84665214222362) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 1098993765584830546) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033067543) (lf 17247551526) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 5167980613) (lf 9002704740385986658318) (lf 5167980613) (lf 5167980613)) (node (lf 2007157) (lf 882795691481841700) (lf 2007157) (lf 2007157)) (lf 9371756723147742019612)) (node (node (lf 122608365592731) (lf 630578717978099720) (lf 122608365592731) (lf 122608365592731)) (node (lf 122059751022794) (lf 90163309215764) (lf 122059751022794) (lf 122059751022794)) (node (lf 3219847) (lf 1098986069003108390) (lf 3219847) (lf 3219847)) (lf 7896026214343152943150)) (node (node (lf 3288719377) (lf 945830695786921992) (lf 3288719377) (lf 3288719377)) (node (lf 122060220809366) (lf 738672809643114518) (lf 122060220809366) (lf 122060220809366)) (node (lf 3408193) (lf 945863679390810162) (lf 3408193) (lf 3408193)) (lf 9372081006510169096264))) (node (node (node (lf 918828891648401540) (lf 107760797122580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107765) (lf 76973062111244) (lf 8389107765) (lf 8389107765)) (node (lf 761945) (lf 1098962979258712090) (lf 761945) (lf 761945)) (lf 8043492064049366286352)) (node (node (lf 84628054252200188107210772) (lf 115459526115370) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 40136939708425) (lf 1098956382188912654) (lf 40136939708425) (lf 40136939708425)) (node (lf 69827109511255) (lf 882795691616272420) (lf 69827109511255) (lf 69827109511255)) (lf 6862945487022662680606)) (node (node (lf 3557105701) (lf 675614713715015688) (lf 3557105701) (lf 3557105701)) (node (lf 14027432081) (lf 7919157268) (lf 14027432081) (lf 14027432081)) (node (lf 3490065) (lf 7382859814) (lf 3490065) (lf 3490065)) (lf 9298122879135705120814)) (node (node (lf 168229171806259) (lf 738667307118788620) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368537) (lf 82470620184598) (lf 14564368537) (lf 14564368537)) (node (lf 3539273) (lf 115456640434226) (lf 3539273) (lf 3539273)) (lf 9372081032898448162936)))) (node (node (node (node (lf 1188972293469110281) (lf 88520081440780) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 65424633258023) (lf 693631310979350540) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003676356811) (lf 82471291502614) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473761) (lf 945863681806843972) (lf 3473761) (lf 3473761))) (node (node (lf 26939175854089) (lf 738678859909857306) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341855) (lf 909804097791148044) (lf 8523341855) (lf 8523341855)) (node (lf 892997) (lf 84669643669530) (lf 892997) (lf 892997)) (lf 8043492068447412797464)) (node (node (lf 120407194820755) (lf 107762944950340) (lf 120407194820755) (lf 120407194820755)) (node (lf 14631420107) (lf 9002893891570336563214) (lf 14631420107) (lf 14631420107)) (node (lf 139654890217658) (lf 9224317882944665042980) (lf 139654890217658) (lf 139654890217658)) (lf 9371783745845017919518)) (node (node (lf 12416524453) (lf 74774172975112) (lf 12416524453) (lf 12416524453)) (node (lf 64327135158341) (lf 1126007667169984532) (lf 64327135158341) (lf 64327135158341)) (node (lf 3522847) (lf 107760058925098) (lf 3522847) (lf 3522847)) (lf 9371846809433940754486))) (node (node (node (lf 122893) (lf 88520082161676) (lf 122893) (lf 122893)) (node (lf 8120639541) (lf 7748371178268217606156) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 738675003834531866) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 7919730758) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 90168610865188) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548465) (lf 78068144308238) (lf 1548465) (lf 1548465)) (node (lf 62129722466349) (lf 90162772361252) (lf 62129722466349) (lf 62129722466349)) (lf 9372080980121890029592)) (node (node (lf 990895282853224602) (lf 17247944812) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1695823) (lf 82470620020756) (lf 1695823) (lf 1695823)) (node (lf 140204578693311) (lf 137447141097510) (lf 140204578693311) (lf 140204578693311)) (lf 9371765736944066543656)) (node (node (lf 26941189349415) (lf 7453367386077380771848) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 7453178242589612261398) (lf 1761367) (lf 1761367)) (node (lf 3162419) (lf 1098993765584617514) (lf 3162419) (lf 3162419)) (lf 8043699252721969889338))) (node (node (node (lf 42333143965709) (lf 1157540562485264398) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393243) (lf 882782497342308364) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523603999) (lf 909811792090546202) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 134148338385004) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 17247879206) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342661) (lf 7231862345302922264590) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121131093) (lf 90167201579044) (lf 8121131093) (lf 8121131093)) (lf 9150422815860589019164)) (node (node (lf 8191210140627843104910) (lf 7748263089678137262088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436465225) (lf 945846087204503572) (lf 5436465225) (lf 5436465225)) (node (lf 3482023) (lf 115454224416806) (lf 3482023) (lf 3482023)) (lf 8043618181331607306286)) (node (node (lf 3288670225) (lf 1125974681821560840) (lf 3288670225) (lf 3288670225)) (node (lf 5973385289) (lf 82466727837718) (lf 5973385289) (lf 5973385289)) (node (lf 3522881) (lf 107760058925106) (lf 3522881) (lf 3522881)) (lf 9371927887421373104206))) (node (node (node (lf 25840603766799) (lf 17247879188) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 1125976880844259340) (lf 12685107381) (lf 12685107381)) (node (lf 1827037) (lf 84667093368858) (lf 1827037) (lf 1827037)) (lf 9371765723749927010320)) (node (node (lf 828750302635278472) (lf 17247879210) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14027399365) (lf 78070023536654) (lf 14027399365) (lf 14027399365)) (node (lf 1684415537923154006) (lf 882795694837497892) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8043555122140730982430)) (node (node (lf 99517413499013) (lf 693629112224530440) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033618231379) (lf 111055640805396) (lf 50033618231379) (lf 50033618231379)) (node (lf 3211543) (lf 137447141720102) (lf 3211543) (lf 3211543)) (lf 9372062977818008420398)) (node (node (lf 64324987412517) (lf 909804095509004300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 882787994900512790) (lf 1794139) (lf 1794139)) (node (lf 3490125) (lf 137447141638194) (lf 3490125) (lf 3490125)) (lf 141296371138568))))) (node (node (node (node (node (lf 9463472261) (lf 882794046778015752) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460773) (lf 675616912469835788) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626072694811) (lf 7453367393773962166294) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227987) (lf 1098986069003124804) (lf 3227987) (lf 3227987))) (node (node (lf 43433863667727) (lf 141297310810134) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058205) (lf 882782500161093644) (lf 12685058205) (lf 12685058205)) (node (lf 1810649) (lf 84670314594330) (lf 1810649) (lf 1810649)) (lf 8043681215233716191248)) (node (node (lf 2080612379) (lf 107762944606258) (lf 2080612379) (lf 2080612379)) (node (lf 14027399305) (lf 78073244762126) (lf 14027399305) (lf 14027399305)) (node (lf 13872528070710125068344) (lf 90167336026148) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 6863008537417445982238)) (node (node (lf 161631296618535) (lf 738665109035188232) (lf 161631296618535) (lf 161631296618535)) (node (lf 185823505596499) (lf 7919190036) (lf 185823505596499) (lf 185823505596499)) (node (lf 3424537) (lf 7248166954) (lf 3424537) (lf 3424537)) (lf 9150548929844295155764))) (node (node (node (lf 92919001325701) (lf 738678858970333196) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465954168982) (lf 693631315676971020) (lf 104465954168982) (lf 104465954168982)) (node (lf 138003407790235) (lf 909809596020375574) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211631) (lf 107760059269188) (lf 3211631) (lf 3211631))) (node (node (lf 97316511015053) (lf 882794047985975322) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325167) (lf 9002956940865608237068) (lf 17114325167) (lf 17114325167)) (node (lf 2040009) (lf 909811794506760218) (lf 2040009) (lf 2040009)) (lf 7379517368183718068248)) (node (node (lf 981886983952621714) (lf 137449758998598) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 100344827939109294114897932) (lf 78073244991502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727732084845) (lf 90167873224740) (lf 68727732084845) (lf 68727732084845)) (lf 8043744273325080887326)) (node (node (lf 1417261) (lf 882780298319052808) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 111058056986644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3309863) (lf 7382548522) (lf 3309863) (lf 3309863)) (lf 9371873831031705026614))) (node (node (node (lf 352271) (lf 141296773791758) (lf 352271) (lf 352271)) (node (lf 12416622761) (lf 9224110704167666089996) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 7453223280784909303834) (lf 14832804045) (lf 14832804045)) (node (lf 3408249) (lf 945866980341727306) (lf 3408249) (lf 3408249))) (node (node (lf 1237015) (lf 945846092506480676) (lf 1237015) (lf 1237015)) (node (lf 2105529) (lf 7231799294908138962958) (lf 2105529) (lf 2105529)) (node (lf 62129856700463) (lf 945846087204519972) (lf 62129856700463) (lf 62129856700463)) (lf 9297870667660967264284)) (node (node (lf 52228882915343) (lf 137449758998646) (lf 52228882915343) (lf 52228882915343)) (node (lf 43435743043599) (lf 84664945688596) (lf 43435743043599) (lf 43435743043599)) (node (lf 1056893) (lf 7248166950) (lf 1056893) (lf 1056893)) (lf 9371765739143089799212)) (node (node (lf 61026049777679) (lf 909801896486158344) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 738672805079711766) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326259) (lf 7919730730) (lf 3326259) (lf 3326259)) (lf 8855419042361449857082))) (node (node (node (lf 112711552868493) (lf 141297310679060) (lf 112711552868493) (lf 112711552868493)) (node (lf 1126004373065261210) (lf 1098955282677317644) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038111) (lf 1125984577425555482) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 819742003801809042) (lf 10804936746) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 116561655931012) (lf 738668412133474318) (lf 116561655931012) (lf 116561655931012)) (node (lf 136905641074869) (lf 882795691481907236) (lf 136905641074869) (lf 136905641074869)) (lf 8043699236229295472668)) (node (node (lf 270361) (lf 6051171642093026263048) (lf 270361) (lf 270361)) (node (lf 7583965257) (lf 107756703236116) (lf 7583965257) (lf 7583965257)) (node (lf 3211529) (lf 945866977925742630) (lf 3211529) (lf 3211529)) (lf 9371864819434403758126)) (node (node (lf 11879686313) (lf 639588115719241740) (lf 11879686313) (lf 11879686313)) (node (lf 8120901657) (lf 82470620151830) (lf 8120901657) (lf 8120901657)) (node (lf 3227975) (lf 945866977925742642) (lf 3227975) (lf 3227975)) (lf 9372081013107238862932)))) (node (node (node (node (lf 13221601413) (lf 909801896485855240) (lf 13221601413) (lf 13221601413)) (node (lf 134153036538020) (lf 7453160222693544607756) (lf 134153036538020) (lf 134153036538020)) (node (lf 121510733439179) (lf 9002893895968383074326) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391829) (lf 909834884116725828) (lf 3391829) (lf 3391829))) (node (node (lf 95668115996815) (lf 882794047717539862) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091037) (lf 909804095509413900) (lf 16980091037) (lf 16980091037)) (node (lf 1777873) (lf 7748515301152875118618) (lf 1777873) (lf 1777873)) (lf 6715317487938654404632)) (node (node (lf 3959676955) (lf 141303619682354) (lf 3959676955) (lf 3959676955)) (node (lf 6107553867) (lf 78072573739022) (lf 6107553867) (lf 6107553867)) (node (lf 69827377979483) (lf 909817291930681380) (lf 69827377979483) (lf 69827377979483)) (lf 7379535385880762466334)) (node (node (lf 22542605918217) (lf 738665113598590984) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 7919255572) (lf 120410953375891) (lf 120410953375891)) (node (lf 3391773) (lf 137447141163050) (lf 3391773) (lf 3391773)) (lf 7600896327959819272246))) (node (node (node (lf 110512261177481) (lf 88520081686540) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465954168982) (lf 9224065668171392303116) (lf 104465954168982) (lf 104465954168982)) (node (lf 9224371956933029609626) (lf 9224317875248083648534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408241) (lf 945866977925742662) (lf 3408241) (lf 3408241))) (node (node (lf 7674638256168252850312) (lf 1157540563290570778) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96718788214909369626001440) (lf 76973733675020) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16712081577) (lf 945840591525789722) (lf 16712081577) (lf 16712081577)) (lf 7822320290746845429784)) (node (node (lf 51129237069845) (lf 141300801126474) (lf 51129237069845) (lf 51129237069845)) (node (lf 112713566560397) (lf 945833994321805326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153060609606975708) (lf 107756703268902) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 9150566932148176764958)) (node (node (lf 97318390243469) (lf 74774038790152) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206611) (lf 115455969345556) (lf 134705007206611) (lf 134705007206611)) (node (lf 3506473) (lf 945866977925742634) (lf 3506473) (lf 3506473)) (lf 9371909859828724056118))) (node (node (node (lf 614443) (lf 141296774037518) (lf 614443) (lf 614443)) (node (lf 1531963) (lf 909804095509151756) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 9002749782979330211866) (lf 16980353181) (lf 16980353181)) (node (lf 3506553) (lf 1098989367672602698) (lf 3506553) (lf 3506553))) (node (node (lf 47832447049751) (lf 17247387686) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 693632410759413774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 13577380161132323012656) (lf 90167872634916) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8043555121041219354652)) (node (node (lf 87421577519247) (lf 5682227753418909384712) (lf 87421577519247) (lf 87421577519247)) (node (lf 100949364644900102929465358) (lf 84669777526804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105597) (lf 945863679390810150) (lf 2105597) (lf 2105597)) (lf 9372080991117006307372)) (node (node (lf 104465417232526) (lf 9002920909869565952008) (lf 104465417232526) (lf 104465417232526)) (node (lf 999917878962176150) (lf 7453223278585886048278) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3506491) (lf 137447141720106) (lf 3506491) (lf 3506491)) (lf 9372026955618059157562))) (node (node (node (lf 112711552966797) (lf 141298250317844) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 76970511974412) (lf 4094124061) (lf 4094124061)) (node (lf 9371950412022486253726) (lf 909811792090578970) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8043483056850111528976)) (node (node (lf 1253401) (lf 17247551530) (lf 1253401) (lf 1253401)) (node (lf 179226167328839) (lf 78070023503886) (lf 179226167328839) (lf 179226167328839)) (node (lf 136355885252788) (lf 90167201644580) (lf 136355885252788) (lf 136355885252788)) (lf 9371927859933582409756)) (node (node (lf 1319065) (lf 74769609424904) (lf 1319065) (lf 1319065)) (node (lf 14027448521) (lf 7248068628) (lf 14027448521) (lf 14027448521)) (node (lf 3408145) (lf 115455969345574) (lf 3408145) (lf 3408145)) (lf 9371873826633658515502)) (node (node (lf 32439284441139) (lf 7453124193896525578252) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384921) (lf 82468070047766) (lf 14564384921) (lf 14564384921)) (node (lf 3375433) (lf 111058593857586) (lf 3375433) (lf 3375433)) (lf 9372081016405773746266)))) (node (node (node (node (lf 22541666230281) (lf 1157559253780561928) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772698647) (lf 675616917838544908) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 82470620413974) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 9224281871739832057924) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1157559254720086038) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 76973733363724) (lf 4228309039) (lf 4228309039)) (node (lf 1712289) (lf 882790197279359002) (lf 1712289) (lf 1712289)) (lf 6641539518842936737816)) (node (node (lf 87421711769747) (lf 909834887673495620) (lf 87421711769747) (lf 87421711769747)) (node (lf 119860593524939) (lf 7748515294555805351950) (lf 119860593524939) (lf 119860593524939)) (node (lf 1702429936701104186) (lf 945846088949710884) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 8855274911780210950174)) (node (node (lf 10920724719606218129416) (lf 74771488620552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119860996235410) (lf 107759387836436) (lf 119860996235410) (lf 119860996235410)) (node (lf 3440927) (lf 107759387836458) (lf 3440927) (lf 3440927)) (lf 9297996782744185028662))) (node (node (node (lf 900812294115631236) (lf 909815644810723340) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639543) (lf 7231862344203410636812) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1125982378402873366) (lf 6241820701) (lf 6241820701)) (node (lf 3506545) (lf 115455969345606) (lf 3506545) (lf 3506545))) (node (node (lf 14161240211) (lf 1157562553523453978) (lf 14161240211) (lf 14161240211)) (node (lf 1564833) (lf 9224470992137856385036) (lf 1564833) (lf 1564833)) (node (lf 8389533805) (lf 1125984577426128922) (lf 8389533805) (lf 8389533805)) (lf 8855401009271242670104)) (node (node (lf 85837127663781805736280084) (lf 10805428332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 990906280989769924) (lf 78073245302798) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69827243729007) (lf 7248101414) (lf 69827243729007) (lf 69827243729007)) (lf 9372080983420424912926)) (node (node (lf 103365905588364) (lf 909801896485994504) (lf 103365905588364) (lf 103365905588364)) (node (lf 990910679573217476) (lf 693636808537489430) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3391789) (lf 1126010965704917034) (lf 3391789) (lf 3391789)) (lf 9372062982216054931510))) (node (node (node (lf 5167521805) (lf 909815644944941070) (lf 5167521805) (lf 5167521805)) (node (lf 67623924949019) (lf 76973733101580) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376087583) (lf 84665751093274) (lf 6376087583) (lf 6376087583)) (node (lf 3244411) (lf 115456640647250) (lf 3244411) (lf 3244411))) (node (node (lf 1252047979033116695) (lf 111061479538726) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5704851525) (lf 693632415859687438) (lf 5704851525) (lf 5704851525)) (node (lf 8389599349) (lf 90164651442212) (lf 8389599349) (lf 8389599349)) (lf 6863008536317934354460)) (node (node (lf 105014031999119) (lf 7231754255613330292744) (lf 105014031999119) (lf 105014031999119)) (node (lf 999913480378728590) (lf 882795691481792532) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 3350935) (lf 107760058925094) (lf 3350935) (lf 3350935)) (lf 9150404811357684154414)) (node (node (lf 3288703017) (lf 1098953083654602760) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 9002749780780306956310) (lf 1777753) (lf 1777753)) (node (lf 3440961) (lf 107759387836466) (lf 3440961) (lf 3440961)) (lf 9372026965513663807564))) (node (node (node (lf 918828892453732493) (lf 10805100564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094009373) (lf 76973196328972) (lf 4094009373) (lf 4094009373)) (node (lf 1056861) (lf 84670314528794) (lf 1056861) (lf 1056861)) (lf 7822176171160722800656)) (node (node (lf 84628054252200188107210760) (lf 141301337702442) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120453641) (lf 78073244729358) (lf 44535120453641) (lf 44535120453641)) (node (lf 69827109511223) (lf 7453367401470543560740) (lf 69827109511223) (lf 69827109511223)) (lf 7379454321087469649950)) (node (node (lf 99517413531813) (lf 7231799291609604079624) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399313) (lf 3355787284) (lf 14027399313) (lf 14027399313)) (node (lf 3522833) (lf 134148204101670) (lf 3522833) (lf 3522833)) (lf 9371909855430677545006)) (node (node (lf 1482805) (lf 76968364245004) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1098960780235456534) (lf 16711885001) (lf 16711885001)) (node (lf 3260747) (lf 7382859826) (lf 3260747) (lf 3260747)) (lf 725156514947497992)))) (node (node (node (node (lf 1188989885655154697) (lf 141296639574028) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 65424633258007) (lf 693631311247785996) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610245001371) (lf 1125982378402562070) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490145) (lf 107759522381892) (lf 3490145) (lf 3490145))) (node (node (lf 82209907429036952849072140) (lf 141297579245594) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 9002920912068589207564) (lf 12819325111) (lf 12819325111)) (node (lf 892965) (lf 84669777887258) (lf 892965) (lf 892965)) (lf 7379454317788934766616)) (node (node (lf 837756402579759250) (lf 111061479538758) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1679437) (lf 882783600209592334) (lf 1679437) (lf 1679437)) (node (lf 1144052860663316666) (lf 90167336337444) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7896107270340352737310)) (node (node (lf 11342749833) (lf 1098953083654029320) (lf 11342749833) (lf 11342749833)) (node (lf 46734814781461) (lf 111055641034772) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162407) (lf 1126007667169984554) (lf 3162407) (lf 3162407)) (lf 9371864823832450269238))) (node (node (node (lf 221197) (lf 141296640294924) (lf 221197) (lf 221197)) (node (lf 3825541145) (lf 738667311950757900) (lf 3825541145) (lf 3825541145)) (node (lf 105181121517887267174711324) (lf 738675004102967322) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3277175) (lf 137447141638214) (lf 3277175) (lf 3277175))) (node (node (lf 46732801155093) (lf 141298250367012) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548449) (lf 78068681179150) (lf 1548449) (lf 1548449)) (node (lf 68726792233005) (lf 90163309232164) (lf 68726792233005) (lf 68726792233005)) (lf 6346391615862070296604)) (node (node (lf 990895282853224588) (lf 137449758998636) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 44535523139655) (lf 82470754238484) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153061709118423230) (lf 107756703334438) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 8043618178033072422952)) (node (node (lf 61026184060967) (lf 7748515291257270468616) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003847) (lf 693636813235109910) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195187) (lf 115456640434218) (lf 3195187) (lf 3195187)) (lf 8043708259921224646714))) (node (node (node (lf 42334217805837) (lf 141296774529038) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 76970511908876) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070935) (lf 945840589646381082) (lf 14967070935) (lf 14967070935)) (node (lf 3441021) (lf 1126034055449444460) (lf 3441021) (lf 3441021))) (node (node (lf 118208171548823) (lf 141303619682342) (lf 118208171548823) (lf 118208171548823)) (node (lf 117111478853765) (lf 738668408912248846) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528305913909) (lf 90167335796772) (lf 66528305913909) (lf 66528305913909)) (lf 9297996768450533867548)) (node (node (lf 8191210140627843072142) (lf 630578721870413832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7583965263) (lf 90167201529876) (lf 7583965263) (lf 7583965263)) (node (lf 3514795) (lf 7248330790) (lf 3514795) (lf 3514795)) (lf 8855274920576303972398)) (node (node (lf 7583703081) (lf 5534662810227242549260) (lf 7583703081) (lf 7583703081)) (node (lf 8120901717) (lf 882787994900414486) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 1126007667169984562) (lf 3547567) (lf 3547567)) (lf 9298239990318203011150))) (node (node (node (lf 43433863553039) (lf 141303619682324) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107373) (lf 882782497476739084) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 909811792090644506) (lf 1827033) (lf 1827033)) (lf 8043618164838932889616)) (node (node (lf 972878685320454294) (lf 141303619682346) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 114912455598217) (lf 909805195020812302) (lf 114912455598217) (lf 114912455598217)) (node (lf 1684412239320891446) (lf 9224254832549881741348) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6862972508620426952734)) (node (node (lf 94569275629700) (lf 7453178234893030866952) (lf 94569275629700) (lf 94569275629700)) (node (lf 1522266157846528083) (lf 115454224187412) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3277079) (lf 107756703334442) (lf 3277079) (lf 3277079)) (lf 9372080992216517935150)) (node (node (lf 64324987412501) (lf 76973061865484) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978131) (lf 909809593067388950) (lf 67626206978131) (lf 67626206978131)) (node (lf 3359055) (lf 909834881834991684) (lf 3359055) (lf 3359055)) (lf 725162012505718792))))) (node (node (node (node (node (lf 11074084997) (lf 1157532865501102088) (lf 11074084997) (lf 11074084997)) (node (lf 103366442524836) (lf 675616912738271244) (lf 103366442524836) (lf 103366442524836)) (node (lf 67626072629275) (lf 7748515298953851863062) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277139) (lf 107760058941508) (lf 3277139) (lf 3277139))) (node (node (lf 96217938927759) (lf 88520752709654) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091061) (lf 9002893890470824935436) (lf 16980091061) (lf 16980091061)) (node (lf 1810641) (lf 1125984577425653786) (lf 1810641) (lf 1810641)) (lf 9372026932528314974224)) (node (node (lf 32437673631771) (lf 111061479538738) (lf 32437673631771) (lf 32437673631771)) (node (lf 972891882211803272) (lf 882783596854001678) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712114393) (lf 90167872897060) (lf 16712114393) (lf 16712114393)) (lf 7379517371482252951582)) (node (node (lf 161631833489447) (lf 7453223270889304653832) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410953392339) (lf 107756703334420) (lf 120410953392339) (lf 120410953392339)) (node (lf 3490073) (lf 7382384682) (lf 3490073) (lf 3490073)) (lf 9298122882434240004148))) (node (node (node (lf 110511187370117) (lf 1157515273583230988) (lf 110511187370117) (lf 110511187370117)) (node (lf 12752191671) (lf 693631315811188748) (lf 12752191671) (lf 12752191671)) (node (lf 9224371956933029675210) (lf 945838392368316438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244399) (lf 1098986069137719364) (lf 3244399) (lf 3244399))) (node (node (lf 114908697059469) (lf 141297579507738) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325151) (lf 945832895481266188) (lf 17114325151) (lf 17114325151)) (node (lf 2039977) (lf 9002920919765170602010) (lf 2039977) (lf 2039977)) (lf 7896026202248525037592)) (node (node (lf 1286173) (lf 141304022384710) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 1125977980356050958) (lf 114912724082885) (lf 114912724082885)) (node (lf 114852675792889672658288700) (lf 9224471005331995918372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8855401012569777553438)) (node (node (lf 59926403964941) (lf 74771488653320) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530437) (lf 1098989367538040852) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326247) (lf 134148203790378) (lf 3326247) (lf 3326247)) (lf 7896161326730020814902))) (node (node (node (lf 614415) (lf 141296773939214) (lf 614415) (lf 614415)) (node (lf 12416622745) (lf 76968632827916) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 7748371185964799000602) (lf 14832803997) (lf 14832803997)) (node (lf 3424633) (lf 1098989367538319434) (lf 3424633) (lf 3424633))) (node (node (lf 30238650343447) (lf 90170758889508) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450145) (lf 675618016679084046) (lf 1450145) (lf 1450145)) (node (lf 69826438094895) (lf 90167201546276) (lf 69826438094895) (lf 69826438094895)) (lf 9371657643955939688476)) (node (node (lf 52231030431771) (lf 141304022384758) (lf 52231030431771) (lf 52231030431771)) (node (lf 61028197556239) (lf 84665214124052) (lf 61028197556239) (lf 61028197556239)) (node (lf 1056889) (lf 137447141163046) (lf 1056889) (lf 1056889)) (lf 8043618180232095678508)) (node (node (lf 91277957943850287122169870) (lf 74774039019528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976631447) (lf 738672805616582678) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391797) (lf 137447141638186) (lf 3391797) (lf 3391797)) (lf 9150566947541339553850))) (node (node (node (lf 95118293049477) (lf 141297579147284) (lf 95118293049477) (lf 95118293049477)) (node (lf 137451571470490) (lf 76973733134348) (lf 137451571470490) (lf 137451571470490)) (node (lf 17114587343) (lf 84665751126042) (lf 17114587343) (lf 17114587343)) (lf 7379382255796850196496)) (node (node (lf 963857191877664914) (lf 17247387690) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 116561924366468) (lf 78068144455694) (lf 116561924366468) (lf 116561924366468)) (node (lf 139104664330421) (lf 90164651507748) (lf 139104664330421) (lf 139104664330421)) (lf 8855419025868775440412)) (node (node (lf 270353) (lf 7231763262812585050120) (lf 270353) (lf 270353)) (node (lf 5436416017) (lf 4697931796) (lf 5436416017) (lf 5436416017)) (node (lf 3293449) (lf 111057922768934) (lf 3293449) (lf 3293449)) (lf 7896134300734210031662)) (node (node (lf 11879686289) (lf 639588116256112652) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 82471291240470) (lf 14564384981) (lf 14564384981)) (node (lf 3260743) (lf 111057922768946) (lf 3260743) (lf 3260743)) (lf 9372026971011221946454)))) (node (node (node (node (lf 13221798021) (lf 1157540562082611208) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675520925860) (lf 7748308127873434304524) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003542139091) (lf 882787998256103446) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424597) (lf 909834884250943556) (lf 3424597) (lf 3424597))) (node (node (lf 113260302041231) (lf 909815645481811990) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341807) (lf 76973062275084) (lf 4228341807) (lf 4228341807)) (node (lf 2105561) (lf 882790196608270362) (lf 2105561) (lf 2105561)) (lf 6862891440528599253016)) (node (node (lf 6107160603) (lf 17247944754) (lf 6107160603) (lf 6107160603)) (node (lf 1486237360290627659) (lf 78073244827662) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69827377979451) (lf 909817292064899108) (lf 69827377979451) (lf 69827377979451)) (lf 7527109338470707314718)) (node (node (lf 26940786663433) (lf 9224110701968642834440) (lf 26940786663433) (lf 26940786663433)) (node (lf 119861130461395) (lf 107756837699604) (lf 119861130461395) (lf 119861130461395)) (node (lf 3490077) (lf 107756837699626) (lf 3490077) (lf 3490077)) (lf 7896044233139708969014))) (node (node (node (lf 110512261243017) (lf 882794047046451212) (lf 110512261243017) (lf 110512261243017)) (node (lf 12752183446) (lf 738667307253137420) (lf 12752183446) (lf 12752183446)) (node (lf 6241869909) (lf 82470754942998) (lf 6241869909) (lf 6241869909)) (node (lf 3441009) (lf 111057922768966) (lf 3441009) (lf 3441009))) (node (node (lf 7674638256168252833928) (lf 88521021685786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564861) (lf 1125976880844734476) (lf 1564861) (lf 1564861)) (node (lf 16174882985) (lf 9224317877447106904090) (lf 16174882985) (lf 16174882985)) (lf 7896107267041817853976)) (node (node (lf 33537051025421) (lf 1157562556744679498) (lf 33537051025421) (lf 33537051025421)) (node (lf 121509793849485) (lf 945833994456023054) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153060609606779068) (lf 4697964582) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9298140884738121613342)) (node (node (lf 103915460010125) (lf 74774173007880) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319301) (lf 134148204101652) (lf 134704470319301) (lf 134704470319301)) (node (lf 3195179) (lf 111057922768938) (lf 3195179) (lf 3195179)) (lf 9371927874227233570870))) (node (node (node (lf 9814001136677396004876) (lf 882794047180668942) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 67624193450035) (lf 945832893064986636) (lf 67624193450035) (lf 67624193450035)) (node (lf 6376087639) (lf 738675009203240986) (lf 6376087639) (lf 6376087639)) (node (lf 3539321) (lf 1126010965705277514) (lf 3539321) (lf 3539321))) (node (node (lf 1252030385236410391) (lf 107762944606246) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1613893) (lf 693632412638461966) (lf 1613893) (lf 1613893)) (node (lf 13577380161132188794928) (lf 1125990074983694372) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7896017197248293535772)) (node (node (lf 105014032031887) (lf 630578717172793352) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912858300559) (lf 90162503909396) (lf 114912858300559) (lf 114912858300559)) (node (lf 2105593) (lf 107759387836454) (lf 2105593) (lf 2105593)) (lf 6863008546213539004462)) (node (node (lf 104465417232526) (lf 909801899438981128) (lf 104465417232526) (lf 104465417232526)) (node (lf 118761685926038) (lf 7748371183765775745046) (lf 118761685926038) (lf 118761685926038)) (node (lf 3350935) (lf 107756837699634) (lf 3350935) (lf 3350935)) (lf 9372080998813587701818))) (node (node (node (lf 774704907479523460) (lf 8657387540) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8389107771) (lf 909804095509250060) (lf 8389107771) (lf 8389107771)) (node (lf 778329) (lf 945840589646413850) (lf 778329) (lf 778329)) (lf 6862900443329807499280)) (node (node (lf 13745439023113) (lf 111061479538730) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 909805195020779534) (lf 1646665) (lf 1646665)) (node (lf 138554908508340) (lf 1098968476816916516) (lf 138554908508340) (lf 138554908508340)) (lf 9372026939125384740892)) (node (node (lf 1319057) (lf 1125974681820758024) (lf 1319057) (lf 1319057)) (node (lf 14027432137) (lf 7382286356) (lf 14027432137) (lf 14027432137)) (node (lf 3440913) (lf 115456103563302) (lf 3440913) (lf 3440913)) (lf 8855401021365870575662)) (node (node (lf 168228903354419) (lf 7748272099076415275020) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564368585) (lf 909809593067323414) (lf 14564368585) (lf 14564368585)) (node (lf 3424585) (lf 1126010965704917042) (lf 3424585) (lf 3424585)) (lf 9372063014101892137072)))) (node (node (node (node (lf 40133852274697) (lf 1125988426656464904) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680279) (lf 9224047653772882788364) (lf 34638307680279) (lf 34638307680279)) (node (lf 138003676356819) (lf 82470754631702) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408225) (lf 945863681135755332) (lf 3408225) (lf 3408225))) (node (node (lf 9346855575561) (lf 88520753332246) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309023) (lf 1125976880844423180) (lf 4228309023) (lf 4228309023)) (node (lf 9445732885817342951584) (lf 9224254827052323602458) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6862900447727854010392)) (node (node (lf 102814874558611) (lf 945863684692525124) (lf 102814874558611) (lf 102814874558611)) (node (lf 13826097355) (lf 882783599538503694) (lf 13826097355) (lf 13826097355)) (node (lf 1702429936633724986) (lf 945846089083928612) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9150422816960100646942)) (node (node (lf 11879653541) (lf 909801896485896200) (lf 11879653541) (lf 11879653541)) (node (lf 119861130453138) (lf 107759522054164) (lf 119861130453138) (lf 119861130453138)) (node (lf 3473695) (lf 107759522054186) (lf 3473695) (lf 3473695)) (lf 9371783759039157452854))) (node (node (node (lf 900812294652502148) (lf 945844441829752844) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639465) (lf 738667309400621068) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 82471291830294) (lf 8389369933) (lf 8389369933)) (node (lf 3539313) (lf 115456103563334) (lf 3539313) (lf 3539313))) (node (node (lf 115459056910483) (lf 90162772344865) (lf 115459056910483) (lf 115459056910483)) (node (lf 2105535) (lf 693632409685622798) (lf 2105535) (lf 2105535)) (node (lf 68727060930637) (lf 84670315085850) (lf 68727060930637) (lf 68727060930637)) (lf 9371909843336049639448)) (node (node (lf 85837127663781805736280076) (lf 17247879276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 990906280989769868) (lf 1125977980356362254) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69827243728991) (lf 134148203560998) (lf 69827243728991) (lf 69827243728991)) (lf 7379508369780556333096)) (node (node (lf 846773498580074636) (lf 74774038855688) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269854716114) (lf 693636809342795798) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3506477) (lf 115455969345578) (lf 3506477) (lf 3506477)) (lf 9372080996614564446262))) (node (node (node (lf 5167620109) (lf 1157536164438687758) (lf 5167620109) (lf 5167620109)) (node (lf 67623924883483) (lf 1125976880844161036) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376054815) (lf 882790193923670042) (lf 6376054815) (lf 6376054815)) (node (lf 3375485) (lf 1126015363751706706) (lf 3375485) (lf 3375485))) (node (node (lf 87421443301523) (lf 141300800765990) (lf 87421443301523) (lf 87421443301523)) (node (lf 1459212463857270853) (lf 738668406764765198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727597867093) (lf 909817289648717860) (lf 68727597867093) (lf 68727597867093)) (lf 9371765730346996776988)) (node (node (lf 122608365592719) (lf 630578719320277000) (lf 122608365592719) (lf 122608365592719)) (node (lf 999913480378728590) (lf 90164651393044) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 3416479) (lf 1126007667169984550) (lf 3416479) (lf 3416479)) (lf 7527109347266800336942)) (node (node (lf 3288702993) (lf 1125974681821478920) (lf 3288702993) (lf 3288702993)) (node (lf 8120901719) (lf 738672810179985430) (lf 8120901719) (lf 8120901719)) (node (lf 3473729) (lf 107759522054194) (lf 3473729) (lf 3473729)) (lf 9372081008709192351820))) (node (node (node (lf 918828892453707908) (lf 17247551508) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107757) (lf 1098955282677383180) (lf 8389107757) (lf 8389107757)) (node (lf 1056857) (lf 1125984577425588250) (lf 1056857) (lf 1056857)) (lf 7379508356586416799760)) (node (node (lf 84628054252200188107194376) (lf 10805411882) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964745) (lf 78068681359374) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528440148023) (lf 7748515306650433257508) (lf 66528440148023) (lf 66528440148023)) (lf 8043537107742221467678)) (node (node (lf 95119098552453) (lf 6051225685288554807304) (lf 95119098552453) (lf 95119098552453)) (node (lf 16174948497) (lf 107756703268884) (lf 16174948497) (lf 16174948497)) (node (lf 3178773) (lf 7919730726) (lf 3178773) (lf 3178773)) (lf 9371927869829187059758)) (node (node (lf 33538661834773) (lf 76968632680460) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564270233) (lf 82471291273238) (lf 14564270233) (lf 14564270233)) (node (lf 3391821) (lf 134148204101682) (lf 3391821) (lf 3391821)) (lf 1157502079175065608)))) (node (node (node (node (lf 1188989886728962057) (lf 725162012774154252) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 34638307581975) (lf 693631311784656908) (lf 34638307581975) (lf 34638307581975)) (node (lf 138003407855819) (lf 7748542320551616135190) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 107760059252804) (lf 3514795) (lf 3514795))) (node (node (lf 82209907429036952849072136) (lf 88521021145114) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 909804098462236684) (lf 12819325103) (lf 12819325103)) (node (lf 958533) (lf 84670314758170) (lf 958533) (lf 958533)) (lf 7822176175558769311768)) (node (node (lf 981871590655615122) (lf 141300800766022) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 44535388872717) (lf 9224254820455253835790) (lf 44535388872717) (lf 44535388872717)) (node (lf 138555311210682) (lf 90167873208356) (lf 138555311210682) (lf 138555311210682)) (lf 8043681222930297585694)) (node (node (lf 828759099802157192) (lf 74774709846024) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 64327135158293) (lf 7248330772) (lf 64327135158293) (lf 64327135158293)) (node (lf 3211559) (lf 111055641034794) (lf 3211559) (lf 3211559)) (lf 7896134305132256542774))) (node (node (node (lf 352269) (lf 1157559254048997388) (lf 352269) (lf 352269)) (node (lf 8120639529) (lf 738667312084975628) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 738675004639838234) (lf 14832853205) (lf 14832853205)) (node (lf 3309943) (lf 137447141720134) (lf 3309943) (lf 3309943))) (node (node (lf 46732801187861) (lf 882795697723179044) (lf 46732801187861) (lf 46732801187861)) (node (lf 2105533) (lf 5682272792713718054926) (lf 2105533) (lf 2105533)) (node (lf 13429788193594314162220) (lf 882795691481808932) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 6862900449926877265948)) (node (node (lf 1302559) (lf 141303619682414) (lf 1302559) (lf 1302559)) (node (lf 61028331806791) (lf 82471291109396) (lf 61028331806791) (lf 61028331806791)) (node (lf 140754602934462) (lf 4698030118) (lf 140754602934462) (lf 140754602934462)) (lf 7822320299542938452008)) (node (node (lf 25841409253391) (lf 882780301137838088) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 693636813369327638) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227955) (lf 1126015363751493674) (lf 3227955) (lf 3227955)) (lf 9298086856935755857978))) (node (node (node (lf 86321394720901) (lf 88520216461326) (lf 86321394720901) (lf 86321394720901)) (node (lf 104466222637210) (lf 909804095509184524) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070927) (lf 84669643407386) (lf 14967070927) (lf 14967070927)) (node (lf 3473789) (lf 137447141720172) (lf 3473789) (lf 3473789))) (node (node (lf 118209782161559) (lf 17247944742) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747289221) (lf 7453223274187839537166) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852433461) (lf 1098968476816850980) (lf 7852433461) (lf 7852433461)) (lf 9371783744745506291740)) (node (node (lf 1318945) (lf 630578722004631560) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 1098968476816801812) (lf 5436465169) (lf 5436465169)) (node (lf 3547567) (lf 7382548518) (lf 3547567) (lf 3547567)) (lf 9150422825756193669166)) (node (node (lf 7583703057) (lf 5682236762817187397644) (lf 7583703057) (lf 7583703057)) (node (lf 5973385241) (lf 82468070014998) (lf 5973385241) (lf 5973385241)) (node (lf 3178821) (lf 111055641034802) (lf 3178821) (lf 3178821)) (lf 9372026966613175435342))) (node (node (node (lf 3154370575) (lf 1157509776696098838) (lf 3154370575) (lf 3154370575)) (node (lf 12685107357) (lf 7453367388276404027404) (lf 12685107357) (lf 12685107357)) (node (lf 1827025) (lf 945840589646479386) (lf 1827025) (lf 1827025)) (lf 7527172381168909221904)) (node (node (lf 7969822190145161576584) (lf 10805493802) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14564270277) (lf 945833992576647182) (lf 14564270277) (lf 14564270277)) (node (lf 1684415537855774774) (lf 909817289648947236) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043564129339985739806)) (node (node (lf 98967322140804) (lf 693629116787933192) (lf 98967322140804) (lf 98967322140804)) (node (lf 1522266157846528083) (lf 7248101396) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3293463) (lf 4698030122) (lf 3293463) (lf 3293463)) (lf 9371765743541136310324)) (node (node (lf 64324987297813) (lf 76973732954124) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232909905995) (lf 82470620250134) (lf 52232909905995) (lf 52232909905995)) (node (lf 3539279) (lf 945863679390826564) (lf 3539279) (lf 3539279)) (lf 738678858701897736))))))
set_option maxRecDepth 524288 in
private def p22525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f221bc54b0aa21ecc2a787b505561e6c1f083650a9a1edc2a0848909a613ac385874503b212e413b84cf0c5a18bc2ab85590cb2191c2958505087610c421b82410dae1ebc3ce86a91d9a3bc2385c54f0a9a154415584eb09660b1415f8175040d17e6028854b0aa21ecc2a787b505561e6c1f083650a82090428286470ab217e40b2856f0dae018433d81df014117e6028854b0aa21ecc2a787b505561e6c1f0854d0f6e1504772870b096e19ec032879c85a3152c2a787b5055615343db87a909ae0b44172800d1dd220fa168c54d0a961edc2a787b50f52135c2a887b305561e6c2498489058a0afc168879d06720144774893909721d14032806d0cf61b5c76f823f0476204439d42d1896e0b4448c43258a9e153416282bf09e20b9c007820685573bb4167854b0aa21ecc73b879d06c215343db84b7086e153c3da8541058a0afc3d28051064a17dc2fc85570ab618b432f84cf055607640ee852b0e8a1cec26984d910231dfc0ba820e8f4b152c73b879d0f4a004c24982cb059202bc408867a9ddb1e940098ee1891e124c1834e778f4a004c2548ee105b239da770c54b0aa21ecc254873b0f4a004c2a687b7091e0b2c1628eed09723b843a24eed8a9a152c3db854f0f6a1ea426b89391dd3153c2a684e88e1715342a587b704f210ec2a887b306d2077c0b3854f0f6a1504165870a9dbf15342a587b704f210ec2a887b306d2077c0b3854f0f6a150416584d707ba1c2e28286450c8e155c2ac858d0ade186409b809d08f2040c0a2807902b61c2a408c54b0aa21ecc2a687b7096e20f402d8edd0dad1e962a5854f0f6a15443d9854d0f6e124c24784890f4a12e425b87450f3a3b7c7748eef06720144032806d0cf61b5c0b381df087609e4408856d0aae163409b81391dda0ed41eb83e50f5a1aa41c48ef19d463bc276fc54b0a9e1ed424782cb058a090477c8ede9dd3152c2a787b50f5215343db84d71dd213a440a4ee98a96153c3da87a907ba15343db84d70a82141432385590ade15443d987a5096e1e7425c874509261224779881106060ce2408c05100ca19ec0b38ee88f4b152c2a787b50aa21ecc2a687b70a8220441818ef30f4a18bc2ac86471df23bdc3d484d707ba141277bc54b0a9e1ed44088ef9060615443d98ef30f4a18bc2ac85a912323bdc1f286a9005e1cec25181949df308fc120873b005e1aa277bc8110606152c2a887b31de61e9431785590c8e153c3da8541091e122477ac50509a60ee23d2c54b0aa21ecc2a0849309121204267836106ba0da43ce87a50cf60ce405183589de707740ef873b005a19ea778c48f05960b140804eef8a9615443d9854d0f6e0b643ce84b706062042776c1030a96153c3da85510f6615343db85410926123c24482cb057e0ee409d84d30dae141477281290c8e12e425b85590e8a1e742b7833900ca19ec775c1df1dd30da40504ee783be0da4267427384e614aa772c2790876141429586451dc7196c32c4ee191fa19ec00a8edf82021aa247ec49305960b2403280ae907f20fc01f88fc9dbb122416582bf027923e647c89370382236276dc9270686250a76cc14d023d16762ce85638ca2158a74dc54d0a9614642118e848b4f169c74d82ea9daf02d40014ed588060e0a769c54b08ce125a768c1e502ea067a0adc2b70902056a08bc11700053b3e0b5813a9d8311e476083a49d9b0a140b5811902750a760b5827f053a0b320f0c1e1036921b61f783b686ab0db422f886d06aa125c18883ef05cd20c64178831059921b621f844105cd21a6436886905993b2e2e982ac9d930f04353435586da0d52763c21d0d4d3b1612981f29cfb157c310457b9cfa15ea761c5590c8d3b0630b861d8cb618322fdc55d0c3a11e22dbc437097a06ac19285b70c3e17ea75fc6530af5171e32d85c69d7b080415685c70cb6174a413c2551af920964138825059906c60ba81b09d7705b407f848f059903ee0b680fa9b13361424c8d889d73239c47282cc9d6f126469a48c99192232c1664eb589323482759cb7f09322e0a758c3851d233a442bd4eaf8932343207fc16d01fd167e748859e9d5b12645394e93877e3a4c17545cb8cca172a755c65b0b191956302862b8c7619522fec62b0cca17f2754c5a30afb18a42be47dd8aa215342a587e109861f72753c1c1038a212a752c48909020b2c15b811b085602cc0ac4ea38926122400180091d43001419c45e985920afc007800d036d16ce30a85e88aab15542d94e9f8aaa169a74ec5a705da3a6e2aa85ea8aa7154c0c44e99843639d47474e978bc60bb274ac2ed1d270e142f1c5e31d23194c3014e8f843607ca746c00d065a0b9a2efc5df0c0115de32885768f43131c26187a09d17086c1de8e829d1307c474083828f63185430446078c52181a3d1c5510a9e152c3da87b109821e8a743c18b030d3a162a6854b057e0adc12f851a9d070e140f98e818c1218542e14e7f838a062273ec6530b79248e4a08343124539ee00680029cf3061c2a9c59f0aa616f40f94e778aa2153c249848f060e12ca73ac1891ce7399c2de4e7183de16f42a9859f030d39be10c88988ef7081c27545c18c52170227cc4f90ef5177e32885de9cdb0adc15f825e9cd7194c2f145b18c7616c2734c5af1ccf194c2cf4e6586860bb2731c89303822222730c1c10311) (ReplayFast.packedGroup 6 0xce416c87d101bb152c2a8849305920b2c07080af0d0e123c16281010ff6005c35c40998a96154424982c90596038405786870c1a16342a687f10876058c2a787ef0912135c1ee80d702720e9402d82cf0131035e2a8854b091e0b2c16280bb01ad03662a5855109260b2416580e1015e1a1c24782c50fee005c06bc1010d71026e2a5855109260b2416580e1015e1a1c01785570bee16342a687f104f210ec0b1848909023b8416782d90d52016c1b181370646040c7428309108610b447e409986721aa2017c54d0a9615443f8827902c603842a787ef0a82124c247848905960b242c1864501321e2401786b907ca090407a80f3002602ec05787e30d0e005400b87410fa2026c0b881750e96016477a81d7059e0b6435483630b6d026e2a082c5057e0362017c48f05960b1407e80e10a96153c2a8849305960b240178687015e00a401584b2805f152c2a785510fde026c3f380d7047e00bc3a040d78a96154404c878901361f9c2a585510a8219142a787ef07ae123c16582c5057e040406b800701b3083c269850481af0b142a5854f0aa21fbc1eb8541057e000c06c820909a61402017c2cb058a123c080854b0a9e15443f783d70c2e15343f8843b02c6150401780250fa20d9c23c84570e66035c001409b8a9615442e9854d0fe209e40b1854f0fde150406e80db01be1ccc0d58235052e0ab42a585510a9e123c16582c50202026c07f8687005212ca07fc5510a96076c3a080250005026e2a8854b005600bc34381db0e8102662e985930b0615342a585510fe209e40b180e10a9e1fbc2a0849305960b2411d88d30d72192c23783d707c21f9c3e8881101ba037c39981ab052e0ab40a5807901561a1c04d85510a96123c16282a903b602643a0814b005e1ccc06e80fe8137152c2a8854f0fde192c1f087d107ae1f9c237858311a61ae411d85d30b2615343f8827902c603842a0882101ba037c39981ab052e0ab40a581db01361d0401787f68c97152c2a8854f0fde08ec2a687f109b2192a48cc5410a0903662a5854f0aa21fbc06d80d90fce13dc0d548d38476058c1f280b901e522ce0638229035518ce0b2843b017204e22d5c6330b551ebe0b287ae8b0b153c2a683af09d115c60588002885719242c242d18baa0ab2131c48905960afc08a813a81c7098c3e640e18aa2152c2a787ef127215c400180b105a21ccc07080e303561f9c27b88b3121e3a14736894704aa1f32168c54b0aa215c449c800311a61ae416884d30a9e1fbc12083e50a8210ac318c5570c6110ae2a6854b0aa21fc415f85711272000c0588489059604ec37782790876234c35c82d109a602cc0b280510a8212042c68659026e149c084850b08561faa168c54d0a9615443f8854f0fde123c24482cb058a0afc05980b104120edc09d87890fc60b4426c887c8ae324e42a5855111a61ae416282bf1232000c2b882090aa2153c2a6854b091e120416282b7044a13a40d580cb0fce0e241e545718aa2153c2a6854b0f1213ac2a6854b0aa21fc42a787ef09b215c2731c2c5057e083a49cc493091e0b24162800b000a00340cf83070e89246648c82b70592072a48cc8850a9615447318778921b059407b80a10b0a19242b748fd880e1faa469c81111a620fe2a8854b0a9e1fbc06b883f01b6036405887330dde1f9c0d584f71166041c73687cc91a7234c00148dd8386236a469c48f05960b140028100907f122416582bf102202c409d481185960b1424780fc8fab19343dac61f0b0d1b4e46988ed0382248209cc279027109ce26c82728ae3243446e82c5056e225411286d28ab7156c2b847b38cca164226dc54d0a9624e42a787f309b61f923d7c0f70be204e23d4c4ff0b7a18e632986388f4b0e0474081ee8f3b168c2e081ee8eff06740bf44bd8aa215342a584bd0efe1fc2316c90912760b1415b862c8f37153c2a6854b0fe613dc3f4477f89761d3225ec5510a9612f23b2c90f1cde237a3a2c5510a9e12ca25ec4b7097a1d2a385c30305c51b4e10c81aa8d53152c2a687d70aa21f5416482b703961d9425a88f88cf7153c2a684ea8c971504318c6450a0918be24982cb059200b4057462d91b217e6113821b035517c62c6865b0b0517be2ad86308bd30b1415f84d3041d05ee16482bf000605ec2dac005036d133e28282f90c9610de31985f085a302f405d86d28557002c0014277800a000a043c0870ef906ae2a8854f0a9a152c2a0848f09121edc3d987b505561e6c1b283e105a210dc2fc874503b212e4267862f0ab217bc0d5870b05f106ae0d580510a9617a435482ab0f36124c16582c90026005c057867a8357152c2a887b305561e6c1b2854f0f6a15343db85f90e8a12e42a081d9099e18b42ab85b5086e24e426c877f04ee0b1415f81ab02e2083a2fcc54b086e153c3da82ab0a9a1edc16282bf0bf213643bf820f0aa2153c0ba84b28e170b3c1dc45f98a96153c3da85e90d52090421b85510f660aac3cd83e106ca15343db85410926122449c8505096e192c3ce855b0be21c2c17c85f9059e0ce2385c54b0bd21aa4155879b0026005c47e867a8bd310dc38582d1091e122416582c507720edc07e85e90e7702cc001470b886e0b442a585510f66153c3da854d0f6e123c24482cb058a0afc3a284b9127213643bf83b9041e040400486d7833a)) (q (ReplayFast.packedGroup 6 0x38c24482bf0fca0b9c05d86f1027602c407f413985b60b741924135810e15342a582cb058a123c08086bb09260c1c2c2813881c315342a58134810f15342a5854f0fe6134c16582c5091e040435d82410a820f94282864d0c3e161c32386490baa154424082c9056e1f4c25984eb033e3b440bc874d044e18b43db84bd0fae021c1e880e0810f15342a587b7005e07642a787f30d760f9412081650a820b2c249848f09020b2406280f5002e1a2405780ad00c6000c37880b304ea0f240d3808701d1052e1b283e1099d049e1148126827315342a5848f09020f2c09ac139024f03843db408b81161aa207fc54f0a9a0b1415f800305be003c10384f081c315342a5879b01c21fa2071c16504820f9407987d50a090386065889880bb017437686df02221b1a02ec05d0e3604243e540df8946209206ec2d90671026604c80dd04aa095c47340dd9206094448840d98abe166a04cc8a1116a094c451405d8216041c398402f8aa2152c24482cb057e0384017813d0ddd00be070854b0aa2124c16582c9058a0afc15b802f018a01740578ebb0d0e1ae406f86a900b61fdc077881c811712f441e408985920afc0d8405d81120384249848901ba058c2a6854b0aa21fc421d82790026022c3f180d9013204dc07082c9057e01740da874a81bf122404480e109260cda06ec3370d5102662a6854b0aa21fc421d82790026022c3f180d902961ae42a787ef07ca090404c80dd09a602e43c482c5057e082206ec58d0aae19142a5855102961ae42a787ef07ca090448c409982c6026206cc02f018a15442a5848f09020b2c16282b702060564399810901fe1faa045c089005e03142a6854b0aa21fc413c843b0a9e1fbc2a0848f0912120416582c5056e135c1ee808b0206056439981090fd610b4214850b06f2149c32e85590c1e0e8c05d80de8117152c2a785510fde15343f8802f018a09e421d848f05960b1406e4089805e03142a6854b0aa21fc413c843b0a9e1fbc24782cb058a0364081808b002602243f180dd81be0f740b182410176026607b85f10269022604580d90aa2152c04487eb084200bc247848901320ed404dc0090005026621280c50aa2152c24782cb058a0adc75280fd0e6622cc35c408b81b215442a580890fd6109401780c505920b1415f82b71d761ae40458ea511661cca045c5510a96026404587e28133152c2a785510fde0b2415b82bf058a00bc0628ebb0d7209041f2854d0fe2150426b86310131022e001854b0aa20b2415b82bf058a00bc0628ebb0d72124c16580e1015e1a1c06c80890fd6108404587d10e8a005c3fb805900b61d2c35481770136200425188068117123c24482dd076902262a8854b01ba113c3f3802f018a123c24084510fbe0adc16584550e6605741e583790a9a1fc421d80d902060c24238807901121a1c045877903a6038c2b086110816142c1fd80b5024e048c15f826081c700bc062854d0a9615443f882790876058c16482c5057e0adc2b5858b013e04d400980ef1d761ae206ec54d0a9615443f880dd0f9a144407140dd81ba0afc15b8260834f08d414a82ac82730b1415b822481c7036408183090a9a152c2a887f104f210ec2a787ef0a820b1415f84090c22158432b852709a61364104878881bb0fec2a6854b0a31036601780c50aa215342a5848105960adc0ac873301b21fac08480dd0a3222d206ec54d0a9615443f882bf056e142c28880e281b300bc062854b0aa2123c16582c501be152c2a880d901ba1f8c05d886681b3152c2a882b7090200bc06282cb02b21ccc15f8143020e1f3409c87e302961ae405d80d90a1609920a5c02f018a204209cc54b0aa200bc06282cb091e0b1407fc0dd01bf03f435c40dd8a96154415b8481005e031416581590e66123c06487e7070e0f3206cc54d0a9615443f882790876058c070854f0fde150424982cb0592135c1ee85270cb2197433085570ab215742c186170c1e163c23c83a502720c7c35483110fbe0d7c1ad86870fa202bc317802b00261d0435c823f01ed035e1c383b4813715442a5800905b60b7c3e887e301ae0372017c0df005e155c07085510a96124c244833901fe026c751809901b21f8c16c87d0813715342a585510fe200bc2ab858d01c2208404d82c5057e20fc35c82070c661e2207fc0ff0a96154407082bf0592026c0db874b034e06a445e40ff8a96154404d802f0aae19642a687f104f210ec2a787ef0a8209cc29585e90f11037e04d80e10aa2152c16482bf0d5206dc3a584bd00ba20f204dc0df013600bc2ab860d0a9a152c2a887f1087603842a787ef092612240a58339059e0b643f184d707ba0e9405d86b901fe3a8a0a5c09b000e00bc2ab848f0912052c154836300060ed405980b510ca04a443f4363855200bc2ab809b0296001c070848f09122084190c73b07690aa604d830301bd052e35480070cb215342a585510fe209e421d854f0fde15043f184d707ba14ac0a5860d0b1a10ec0b1813906420e920a5c5510a9602ec35c800301ff0b2c162848f107e03f206fc09b033a1d1204dc5510a9600bc2ab80990fc6163406f809b0a96154416582c5091e040435c80b90f12124c16480e1015e1a1c3e8874501b205d402c874a81bf152c2a8849305920b2c07080af0d0e15343f8843b02c6122409c805b0d52) (q (ReplayFast.packedGroup 6 0x235a0a5c00d05c504f62a6854b0f7a1f0428687be8277152c01087770a221d8a09cc49309020d5a09ac7470a1e1d22093c4c7098a00ba08cc8b104ae250a08bc34310a503fe753884681eb058c05d823d01ed038e3aa84f90ee1038610d8253031202ae73481a2813f0dbc2208496812f1524266408b8a9a09242718508810f05ac09e407d83ce06d2033c2790a51018e004870a805711ec23f833680530fa4230836d092d00961f680fc804301f4033802500f215342a5802f0596122415f80210026028c001868900c6059c0ef8369013e1bc42b5813b022e098c08c866502061f3c39a87ed0b220a4422a81488043008416282bf0a961534247802b09120ee43f2854f0fe600a42a5854d05960b1424781010d760084015848907721f9403382bf102a21f405d80ef0de222542b8813a80cf00ac002800b00cd01f62a6854b1dba1bc4031c02b004215342a5848f09120b1415f83b90fca01f405f806280fb15342a58021091e00ac24483b90fca153c3f982c5057e00a443e402b805600842a6854b0a9e1fcc1658493091e122416482c5057e0024006800f027a02bc10781010de21a243c586bb017221f43fd84dd002e1f9416e87d2805700ac00140618b4e061a015c02b004215342a5854f0fe60b2c24782c5057e01f443e830302021aec0438060805715342a582cb091e0b1403e830302021aec04387e5017600ac37840878042123c24483b7071202cc070407d804215342a582cb091e122416282e5076e0e2405980e101fa1aea033c0210a9a152c165848f09120b1415f820f0202022c1dc878b0d7621f405e87e480c31f94014c4dd00c50096010854d0a960b2c249848f09120b2416282bf004a02b43448029020204f435d86f100c202e4031c2090f15018640e87fb012e2112016c32d00e100a62a6854b005a1bc4028849305920b2c01280ad0d12153c3f9802f091e0b1408086bb00c20b3c03187d3005200542548742805300943fc880b0052204a031c3e506d2077c0b3801701420be42ba85dd0be501862a5854d05960b1424781010d7600842498489060e0ee43e987e5002e02ec3fd402d804215342a5848f091200b4001800d00d2019c1dc80ff0e9900b62a6854b005a1f4c24982c9059600940568689000200842a6854b0596123c2448481058a0afc080813b0d7615c405a8119002e0edc1e587ed101e1f941bd87e8805b00942478493060e0034015884510ee00a443d402b804215342a582cb091e122416282bf020204ec35d8003016a21b410487e5017a1e2a012c54b0a9a01f4012830301c6004c010854d0a96153c3f982cb09260b24055802d005601443a186bb047e05941f28063010e1f9407f874d00c21bc405d80f501ee09c42c3878b0c3e398c2d68171032903fe2a5854d0fae008401784bb09b5021e010848f09120ee2031c54d0a96153c3f983e500a20084247848900ca018c3a686f104ea021c07ac0bb086a1eba071c02f0a9a152c0ee81df0e8600b434440298a9a152c249848106960d643f040258a96153401286bb0a9e1544259802900fb1a24249848105920adc03e4025804a03142a6854b0a9e1fcc3e983e1005e0d9400985510a82059412080f50b0e162430f85dd0c9a17cc28282f9059e12cc0ce808b804215342a5854f0fe6123c24482c5057e083c1dc878b09ba1f92044c421079100962a5854d10221aec3e980130aa2153c259819d004a15342a5854f0fe60904010802f0a82123c24482c5057e083c3c58089029621f416780bd010d00962a5854d10221aec24082b70596057439a8025110502262a6854b09020adc165815d0e6a07fc43280258a9a152c24784810049021e1dc87e480fb0d640e7854d0a961f84017877d098a15342a587e10efa01f442e40598c6a009e30f85728047077c1b4809c8043134c2a6854b0a9e1fcc2a082cb091e122424082c5057e0adc0438013004e04f4378816300421aec12083e50a0a193430f858701ea03141e881268043153424482cb010e008c18180210a9e123c1628058804f021c0118303004215342a5854f0596123c24482c5004e1aec02cc0fd064213a2013c051010e004c269854d0a96153c3f9802f0a82059412083e50a0a191c324856f004e3bac34440278a9a152c2a787f307ca0904043801302ca134c2a085050c9a187c2c380f5018a0b2c2478481056e028c0ae8735004b03241e887e880470afc16280870aa2153c259819d0a9a1dea010c0870026134c2a6854b0a9e1fcc01785510a820b2c24482bf0002001433d813d0de2058c01187d309660d941f0802500421aec344824103be141432386490ade028402c817b0e99008e2a6854b057e12241658005027a1bc40b180070026134c2a787f3005e1504164802700461aec344824107ca077c1b485050c8e19242b780a100b206dc3a640878926123c04383070a9a152c2a787f305960b1424781010d760f9412084d30a821414326861f0b0e059409a80c501ea021c32386490c32191432d85f70926122416482bf059e161409c80e305b21f5c07f813d015e1bc434488d3002a016c3c587430112022a07fc02f06c215342a585410596122424082bf00a215c409d86f1087211e4191830908521fb41ff84011159038e2a6854b010e04e42a084d305960b1424781010d76153c3f98135018a) (ReplayFast.packedGroup 6 0xab21b2c13b06c911c61ae85cc88df1264665444f801a0b9417183e7088a125a21ec49d198110e61c0840b85de10261cc82e4880f028c01a4401831605f21ffc2e305ce0bbc1cc83ed85d60ee62f1838084b7096c1dc43d783de02f41c043b984ba0b32199c33305cd0e8e1de83c117950e261cf81fd0f4909f613e81b4870f003c173437d801e06021bdc1ef0af6034a1b2c4ff070a14cc1fd852081eb0f7c07a40678a8a019a139c54704e50d8e2a3850482cf151c281413782c604da050c167014102760b3809c81ef059407b40f382ca03ca1b0c5450a4d0d7630f859886af173c2e243478b9e1602192c6150afd0c8e30a8578864318542b3431f8c921722027c65b009d0b7631d862285b7194c2b242bf8ca20afa165c62108f10b2630d8478858b185c23c42bf8c2610f2156c5d905590ade2eb82ac809f15a4027414982c20522016c00d005900960b680248553003c172402382ce008a14ac5491dcd02be0b780ae815b05bc056415982d20562132c55109a104060b6810081fb05b407e423f8a9a14c211ac54b0a7d08b62a78508841f152c29e41d98a9a14ba0e6c54d0a59072632485a8838f0ab423c8e7d0bb506ee24e8e40835717441564177855a17742ed415d829a023a0adc0a300e504e617782ea823339ac2de40e387860bb204cc405070900860108e9b01c50086010815d0902124c03c835905920adc0e480e30a9a152c16282bf04c202640d381390eda1dac3ac850f128e089c0bb4099857e0adc130802102ba1204249807906b20b240e480990eb2008408c89270696250a08cc1bb057e0adc13282cb00f2056c0d5811904ae0d2c45341bb91da0d2c47d41ab82ba0b2415b80790392020437e41a788420c6a0bbc7510a9e152c3b684f50ed104f617684fd0bce04ee314863c827304ec09c892081c7038c01080451201038e24784810792008403c82c9056e07240ae80e3008a04f2071c0e304221204249802100f20d642a8854f0a9a152c3b3876f0eea1dcc3b884c111b624844998189068a16944958615063618241fd837d0732135c274893e82bb05740df81c511f5057646e88ca827b23d41de88ec82770d1c1a5891e82730d144954117822e0bb2093c63b0c4d045e2f280ff8a6a18ec31384ca81d7071c2cc861f0b71008601080eb1096152c2a68e850a32109411640eb804203ac2a5854d0a3614641fd811705920adc0e585510926120416282bf044e097c2128353036203fc0d587a1041e1d44491892c822f093416282b711b625047428e9b1266089c485821b1d060eec1e0802f112503fe11f88850eca087446640eb8a961534010851907f6146c12682c9058a0adc0e4884710c23a1474d842510b6215c09c8227109a217410d8e830382045c27987a28043008447d8903120214d411a40898a2e19541c2402f81620534075402181fe00bc15f82b704c20b240e58177027a0b1411380210112243c129815d0529022624784810a6a038c044813a80430adc16282270592072c15f8261005e03fc18481a7038214d442388cd004206ac129821d024e2214188817b81620534092417790c607642478481058a0adc113894701c60f242108176827b21744a182c5056e089c0e68941091e12041e8817a805f0b2415b81cb057e099407f8309013204f4093815d0376012444e4021805e008435484b711f1057615b82c5044e15442a6854b0ec61d843ae874f0a1a1d6c1888757096e05720ddc2b7058a089c2a8854d034e0704485821b0f2a1e4c25a8936824f0adc16282270a960a540d381bb11b614d409387c0852b15442a7854b0eb21d8c3af875d0e9e13d4260894083770adc16282270aa215040d381c10376242c10d81ab0f261e3429b835d099a17f41a6413d91c6076409e42638c2a18241c2423f8eca086c110888a827b251c74c891081ff04f407f822d109508d648082c9056e0b1415f88c90bf23ae2116c90105920adc0e582c5057e232447d88f10926123c24088ed06a60d0c0d8888907a208b411083c30f3d07360a681cd011903fe09e80ff10ae24ac46b81c105920adc0e5892d041f124c2478481058a0adc1a981b107a208b407141d99286070447141cf8a6a132a0e6c0b109120afc001811d00be021a071c54f0a96038a0bdc1cd124103fe09e80ff0a9e152c249848f09020b2416282b7039605ec1a981b107a208b40e781d901c7038c10784f509e61d4a107c54b0a9e038c0d584f70ee9076616282b7036208b449187650ea1073e16282b70592072c0d8822d0902123c1e881a70da6152c15f82b704c207340e081270a6a233412987c0839b236c48588930436094c1e1878e8363053404941a98ca618920d3c9410382237a0bdc54f0a96124c240894311c6251c0e08353124e3b6c3b4876d09ea13cc0bcce9d031103fe16482b710c604e442e8861039a14d407f81178a96045c3b64177891e120405a8397024a05341e8415d91b224ec10d8908827b122424082bf056e0994216815d02ee240c47888a1080e23ec478854d0a96124c24088ed06a60d0c09e87db0a1e1f620bbc489090210b415f82b704ca0134497892b05920adc0e5892d0a6a04ea0aec489090210b415f82b704ca057448188f11142101c47d812702f205dc3de4179892612041a94177824e152c3ee850f0fb50576026892b0382)))) (q (q (ReplayFast.packedGroup 6 0xad4114418380ae0de4248848302d205b40c183c901d1177615e82b504c1176e288885f008a23fa2ecc16f02d2023c2ccc5991032011441545d7877a0efc44b453d8922120c24a848b0a7a01144744599807e00ec4244389877e08641c4451182de05a4047405582de05ac02a867f00a61b8202bc59902de05ac2eb8049007e144401685d900ae22aa2ecc0490842229424d88ae8a230b0c15e82c7056a144421088228baf16644798421113e00f4415816f02d600b4474849b11ed17562ea804d008e21222eac8ef008a21522e9c071001600342e9804d0ba916660b4816b057a0ad42ce85d7009a166447945d782d205ac15e82b51252166605a85750b3115a6179801e81bf15a406f45d5922a128c46145d391d2128c45c459d8b3a23bc02488a88b3b012c026889e8ad3013401f883481bf20ac02088ee80f70bcc401405785860af416382b5007e1084288816f02d600b448b849b1261007e0b7816902d605b40008569003e002c02b866b0cce19c406f80bb0d02174c03d811f0d0a04242ce88a48ba705bc0b4867102da199c073868301922204251888c8ba310ac16845cf88b60a6c0a440df803e002c2b48871057a0b0c16382b501bd015e00f800b0ad20b0c15e82c7056a015c43880df894621a205fc27906c1015e00f800b0ad20004248848302d205ac0b680570d221a6408285cf01be229405f888d11d2013448a8421122e244c1e583bf0d5d173e0b6816900ae1a640b586910ad2007c082800b0002128c44d811f0ba21ab41ce85cf118917460b4816b023e124424583b50b9f1084461804d11711676251889a844f128c24d88c6840f128c44040bf82da05ac34882c302d20af4073807b0d5a02fc10386a081bf05b40b4869902d61a4408f86b10212229202bc0df003e001402b40df803e002c00284a3058605ac16387ff002a173c3ff801505860b1c05c85d105860af410340d78676023a03dc4910916035a00fc01f02de05b401c87f5105201ec06f818385860ad411340df82de05b439c86a5002a19e203dc00102d205b403d401f905200040b4816d1036007c03dc21101ca207c10c882c803f062c0b7816902da174c3338699003e06e403d808d1031007e2b4882f05860af416382b5003e1fd400380de803f007c2ce81828ba7062c2b4882f00020b0c0b482bd058e0ad40b684a3104a001c3fa80ef103e039c1dd8061106515a6161816f02d60b1c0b6800f001200343fa85690cd61a4400a85cf833e1b222b4c009001a1fd42e7818b0ad1173e004800d1036003c16182bd058e173c05c82070ba3067c39b45cf801a003c2e84569801a003c2b485cf0ba3206c15a82c705860af4412816d040e20b40fc86a08b9f206c161816f057a02e400a82070ced15a640d82c3057a05b42b44057858605ac15e82c7056a05b402b800f001a20940cf881b0fea20a40c686c90ad31a7405c82070e6d015e0008491058605a40b582bd09160b1c15a816d1062233c402800b117e067c438818d0d921bd434e810501de02ec452888d0e7e047c06b80e680ab05bc0b5805500ae19aa1e9c2f30ad10f3e0ef8369012d06be1e9847d079d052e196814a835b06b40d7820c8b9b0efc1c045418a820c5a2e4c45d04ce0fa41f382a88b8b00a423082a907ce099a2a0c00f05ce0c642a083ef08be10fc1b68266813f117404f454d8a9a0d82225c44b010d09160c0824502f916e60be828302fd16de20183848b5b14cc29045a981de007a2cfc41f072d027e1f4809e8b370efc74a459984c204722c8c0d505da163e1a385ea892f0f9c230826682b7028c002815b00e2113e1448ece85170a2c0ec440f883e0c621aac441088a0e5203bc07700e2079c05640218042113a166c021081d096e010825a813f008404f4029804200a214ec02106a909a6010829c84cf008424b420d80420b32105c267055e09a206dc20d0572082a012c0db0049163603280348b170fec19d831a8b13159c397458782121b72200c401034516163b087630a1a1d6a2c0c34d029203642ff45558aaa068a2bfc32d00c515e63728721020e1eea2bac0b50846047a2b9c6bd0df6042c37c456f814600ca2b5c00f02f915a61e1822100c1159e3e481070dd5056e002815a8acb04fc0dc80928ac314d4044455f88420c622aec32d062d156606c82ca8aaf14d427d4551843605e22a7c33b02f113e60c584f88a9b3b8c1624059852a0164011454b823a017c0464541801e0b8a29fc289036914f64278851092d14c621180b5072914be049808f0a5b078c057452b823207ba294c423016a0e5a293c21d03e510060d284008a370cec176451783ca06d2288c839106e0b32284c21b03dd141624c8a868a07091c280c3f301f907a60f4826489f307d40bf413b8276168a27bcec306c513d61e0822101a913ce1de82ea89e3126470c419b8336080e101817e89d70ebc26244db8686038a247c303091d0a062908519050208fa121c24304590ac624d8cf6845f0e541c78001077604e609c82e4845708bc158822a89af12645ea44d1875e0b9221bc3af05cd0b2617c84370591133e17782e2898b13141ca440f881e105c24b44cd8726131600082e6897b39ac732437186e2099225dc49915c512a61cf83808927126c67c448f80120b92244c59f03111206110818888f33afc06a435d86ba) (q (ReplayFast.packedGroup 6 0x1b640b4871302be134c27284e30f86159c21a83df0a9903d60458495058e1524033c2650f89005e045829b0486041c0b686ab02d61b640b7867d02d21c4c09a815f057a122c16382ad1d960b4401387b5002e3b8c0e487b903ae1cf400a80f50f8604a411f8567095610ec03381950f8a05c41b484b901421d1c02881b683af022c14d8243020e075a14dc1690e2605ac14d83ce848705ac04586d902d21c4c15e848b04e209e43c082430acd075e0b686ab02d61b640b7867d02be0ab400b84b10f71005e3da802707c6005a094c4d309c2159c21d8360820f05bc33e81db03be1cf425687c4811704d40b7816902be13540eb810704da19cc045847708e60f7c1f183e50e461c7c3968129085612dc0bb81db03be1bdc257872a896f05a411e84b10ded10ae24882c302d2198c11684d309c215e2094c16902d60a4c1e7408b82d2075c083816b01161bdc09483cf841e0172094c4d5047a05bc0b481070ce6076c00a826d02be12541638543052612dc1568129004e02841b48572811705a40eb810709aa04d42a3842b0466090411c87090e5a1c0c256808b0e55090e271823e811705a40b58107041e01740b7867306d209b4248815f0116090c2c2872f0a3a134c4a283610cbe19842f785fb0a720f3a215c1d7020e05a4215828f0b921bfa25ac4b5127910ae0eb810702de05a43398495058e10ac0ef857384ca1caa215c1d7020e151c0b781690ce609b426a815f05a20ab42158027002e1c7c2b984b10e5915e61b0872e8ae7075c083816909aa05bc339815f0a8e09b4168842b055a009c00b871f095e1cac0bb86630c9e0af42458573047e134c1b1457383ae09b4083813502d205ac15e82c70b0a1cbc033836109b212e43818573036705d40d94017802e0d9c07b81290141151e0b485490a8e1cac256872c896f00540ed85d101ed075e0b581d70dd6122c15e81d9041e14820ebc16902d61b04148816f0cda135424a826f096e1ba42bc81d703be1b340f486e68af30f94120854502d60b0c0af82bd02ee193c1b184d309b208243684523892a0b1c13244b78a461354107851d026a24f40b5816f0cda05a42ed86e7096e12e42bc86cd0b6a205c00b80150dc612c436545b582de1254245816d0b6a12c41818ea1006116d60b782bd058e05b401c8033033a16d22edc16b02de19b40b684ad09561b2c01c8015102d083e24182b5046904d624182b50a16083c09a45d982de05a433781df0e29175e0b4816b0e2e042436d458982d205ac0b6868f02121a5a2c3c023025203ca2c2c10708761cba26ac16902d605b434d81070d2504d624582bd0a1607640b7816902d6125402e85890b0e19f42c284d503ae077c09a81e90f8913560b586d909160af428581d90f9210ec13c81690e26116c14d816d0d5605bc33e854302be175c0bb864f0bb21f1426a87c709561ee41b383e3038d135624582bd0a1607643e4816d0d560f9426a83628bb3057c0bb863702de0f3c33e45d782d21c4c22d816d0d5605bc33e854302be08f4120873d0f8e12b43e283690962025c3dc863507c617ea2c2c48b057a142c0ec816902d601742c48587092a0b1c13287c5098616142e4c2c7056a072a2c4c16902d6144c28785888b0f05a40b5850d0b0e1c62221c443089d125e0b28161077e0342238c3f3020101b6036844a83cf079c057442987620ecc13343cd8282033a1dac31906d60c6a1bfc441066d0cce0008ed8863b1104154836f0b910c460068332861f0cb418a418386d60d541cb8497072901ee1d382e480af0e741c14055852209642388148803f0fec245848300ae0de400f842900aa037c03d816b02de0034038831d02d215c40c1804d110e023c19d830f0bea181c1c283bf11d5060e006816f0ae2223c0b4808f0676166c48e407b82de05ac15e849509160b1c19a80750bb206ca02ac5d5003f015c1bc849109160fec0c1833b0622007c02a839900f60e0c3018e6b076a133c174407b87f6015c0c1801f00aa0e6419d8001079a175c1bf4055830601540b7816b005a007c19d805707f601ec00085db079b05a40b683cd01cd01ee0c1831105ce015600f81830622015c1fd807b00aa01442f885e88be7072c04645f187f6015c0c18311003e01ec02a85f1067600040b4816d1d2a0eec1df80e7040d17c601f88e880ab0cec161816f02d60af416382b51d2a0eec1df805500e22094251882e80ab12440b4849502da0004073881f111a001418387fd05e601521bfc2ed0bc60dfa03dc01f03060c4419d805707f6176403d85e91d2a0ef442045e9807a00fc2f48571113d17a600f81830676015c1fd85db9d2a0efc114407b8bb2124424a8007060e01542ed803f00f623a22edc82f05e61fd22ecc16f02d6002c03843cd87763a521e4c49b1075067e24d88a4803f060c1888057079223441bc8491058605bc0b5849509160b1c0b68051005a01c4489800b000a067c4608875076a2024183818d073a007c33a80170d3d0f26475803f1065015602a801e8453207c01f88868307015c1bc8491090605bc0b582b507f6176401685db03060f34114823507920f041c286031cd617a42f880e30f3e088446845f1892a0b1c13283c10be2130448d849b126917c60b4816d0f561c9c06386b48bd305a40b687ad0e52031c35b43c9911a126c44842298586) (ReplayFast.packedGroup 6 0x16cc3d881df05aa1732331c0490cc6126c6e34667893638f2331c0490cc6191a332c49b19d915861de85608cc7012430680490ca6101412a8e8b0cc3126c6e2465f89362dfa32dc49f0936370a32cc49b1ae9194608183790ca1195e24d8de28cab126c5cf4653893601246d1464f8936193a328c0c5016d193e24f8df68c9b04ec033464b89362e2a324c04d0c8f126c6c2463d893601241f1463b893639522e7c0491a650d760fa818b1ce107de61280b1195103c610c83c10702180c3058ebf1cce18e41ab84f501a612040c384ff0a12149c0b0829101e201fc0e885430b9e07dc1ae463797ee02c463a4635878218d2153c2a7046918d619287b109ea043c1c2463389363482318c21d07821e92317c49b1a3d18b624d8b5c8c53126c251804919b5189e2518625978602c461d4623843639fa310c03b140d187e0c481a103e51876743817e8c3732d40588c348c33126c0248b7e8c2f2fcc0588c708c2b03bc0694613996602c4619461189363432307c03f13d9183624d8d34874b128c66d40c381de07bc1d280c28c1309546e344b78432094c25b45fd89362ec22fdc49b055917e65f280b118bd17de24f8e528beb127c59945ef893617ba2f8c04d16fd17be24f8cb08bd330840268bf28bc7126c62f45db89362f922ecc3570a11160e10e85828baf2df405a8b468ba3313c0588bd68b932f640588c528b770f040e385268b6b01340238ae68b5730f40588bc48b1709540f94589830e13e40f745878442061a2c2c4490671160e5e0821918c515e60e08c3c8ae7094412a8ce28adf346405a8c4e8acf159c05880b31959159e5df80b5185109ee13d82088a9b07f40f7454789aa328a1d0c3a116f914e607780c28a47012c0248d808a3b012c0248db089c7012c0248dae89c311940474129825200d226ac04b009a31c2269c4250631130e1778240897300fc53744b78382154a25ac21d00cd12be5fe80b118f912b65fd80b118f112ae6f280b518f9121e24380b501662eca243cc4701622f3a23cccf701662f2223bcbc901623102239c0b50162301a22dcbeb0166364a229cc8d01662ee2168c2d103e5113e5d080b5169110d605a8b5a87c70f8c05a80b3177910c66db80b518e110ae68a80b317a10f9601f8049143d0f8e61380b119550566234815887b30bbc01b43cf990202c45ff43b983be178c2e643a58aee16ea1b4c39d07362e0a1b3c41f06350d861e1821d0b210d4e212831a865f367464b82511bb90b4623c85bc858b02c45a142b78bd6182c0a34295852a30fa156cb4b01622cea14dc0ed01850a560588bc685272f4c0588c4a85170bcc17442898c063a0c75f810d01a909d610e87a884df07f40614243831e06aa120c0a3000204b4088c111006908fe23d848706a508f607e803084670efc176422d969a01245c0420f877e3a5c2e641df877e0baa07ec0fb01fa0fdc01a41d782d605bc03741c79d020e0209ac329026906de17982ea8367113c03940cd819a1c0406386a2819b03340658694833f173c06c864e82ef0884033415f887e111418c414785da162c1c24145883e103c0a1c183063505060c68968826b0cbc133413184aa1014744410b86d6042a097c0050ae104b6002856e80f70bfc03d406d851201b2095c449051504a600180330162044612580fc82170db41714107875e0e4c07bc00105c903d61a581c502f103ce1e182ea81c3049c2d040dd848e082205fc32705c602ee1b68316814303dc1d2861d0b05025e15b85ab0329022e1de83fe80cf14d427f405d8382038200ac16902d604842ce816902d6048400a88af113e017401f882280bb05bc0b5802d033d016e01f889e804f0ee41764023877a154200bc1b90119005624182b5046a009c269802302d6005c00a811102de05a408586690a461b0c1b481df0a9205b4345813502be0af4245805d0a420a4c0ec86c5086209bc1b086610cc617ec0bb88e1124a0f641f1823d04660182013c483056a08d400b8015022205a40b5810b09160af411f86c50a461b0c09a851d0969008e00b816b02d2016a00ac16f02d2125416380230cde00541b482650e29005624a82c704ca005c2c480150bae0f940af816902d6008c35f8433004e083c02e84530bf618d4326824102de19bc38a836309320a5200ac02702d2008c00b816b01160054033805b88a60f3a013c16902d6150c1e7401582d2008c0b580170b120f7c1f187110e1a083c02e805b095617640b48715011605bc33782c7056a12c437980150142009c31a80970986072c37e405b82d205bc337816b0d7e1254245805100b60374387408b82d205bc337836906ce1c54255870c80cf005c0b4816b00461afc219815f0bf60b14330861d002e05a40b580230d7e10cc2c4813509220b0c03384d30459019e0b4816b0d7e0af424580bf0e3208fc270871101760e9424d88788047043c00bc08b092a0b1c033816d01161aac00b87c707ca090407a816b0db205bc33e81690e26057c15e82c703be0da414d802304e209d4095812f0f021d1c486801503661cf2011c10706d2077c0e382ad025a04c401387b500460504079410783be051c0a28143055a009c3da8586802f03d4045816d0d5605ac0b7867d02d21c4c09a84910586090c00b823d04721cf43c084ad041e1f1402e836908b608b40b686ab02d6))) (q (ReplayFast.packedGroup 6 0x5ac15e82b50c32097a183c491092a0c1a0ebc16f02d6075c2fd8070860f0c1c2b442df82d205ac08f42c785be0e52161c8a50347012447440cb803e0052064c0cb0f32032438340cb8196031c38e40178baa005c161816f02d205ac15e82c7056a007c2ce804d0bba047c46488eb0aea02c447288f3011a023c4438219077e06e42a740178baa05bc0b4801711aa186c44788ef034616bc73381890432241a0d1c1a5003e005412681a28c3705a40b5801f0b3a1866058811e80d701ac0014613892a122c19a45fd894a13a22fdc06b02d205ac15e82b50bf6007c00a85dd0aea097a2eec5dd002917ee2f9800300ae216402288f28be705bc0b482c7056a17ca2fcc04d110d0ede22283b68b8f163c17545bb84ae094c61f44f789ee197229fc1e50a7d16c61e08380881310242e64559883e1482142c285010d0eb61d683948a970a640a44547838206122a1c00f02fd0566220842c812302340ac8090888f111c767453783de16f473580f28a270ebc1c9414382860c6221fc43f07ce1174133447388e60b9227ec49d1a6913d61da8ed30635122604f832b00520c6a239c2e7013e0e521eec32d05c50e866cb81c51a590e6e1cd83a08393126c5474195893626b2078c49b12b902e61ee80f108e60efc0b8821901720adc1a38e9f06ae058406980d5030e06240f781f304720a440e8807f0912083c1f6845905e605240ca81c90b2912261ce839b043207bc0f9826b030e05c42c4800712da21bc0c840f18172122407886548913126c71d43dd89120f72263c03b146103c61ce80f089130e94239c2190cd216942e1861e88a700042a5440789c6151a1c3c47308a50c7618e838686bb001420342d18936011457041918322063c75e41ed95ba011466a411383020d740be410f89362622086c49b1c7102e624d810d0172012469a410d83da04340248d2e81730efc10c80b90226043c168410d878218d42e18527021a044c75841ed809236a2086c10d09e9071e0ce800702fd015e0e384c700ae07b20e3c489038e13f41ce84c700ae000424d8513080217e2289c057098e126c3094489898e015c24b41c7838e131c02b8626838f13f41ce84c700ae0f7428984a30ba2086c1de81c7070206842444513898e015c25185aa89fb131c02b85fa898f126c02484c68997012c6c044c79b0a126c02486530c5218641ce80011a6a10046e243a589360e921eec4a305e3126c68142d585aa13ca127c33b004d08062f385eb0b8206a674f819f8a1206a4747417784a2059202bc19f073a132c0bb85cd0c0639ac02b849b041e18e47338d45077e0804732804d1b0d08066f68481044213fc2638de880af132c0cf839d018a015c1bc820f06760d4c05b419f8c9605de26583bf0ca2031402b8379093e08041ce80b7041e0ee42e6833b05e2180c30587b102ee128c24d83531d7e18e41ab819f1ad60134127419f843a13fc27e81ef01aa08ec040819f06c5080626583bf093e144c251866916e6170c31f821d0a4e13f40f7823b04d608042e3864506c60f841ee83b88a27132c0008219094619a42d285c3031216240f981a116a1132e265849b1b46013471744cb8cae015c06283790caa0e7405b8425093638ec1e0821d0b760e0412686030c7216b427f42898936368a05cc3bf05120e1202bc66300ae02e424d861a88030ef40e383810c06182c73383570352142205cc05701720f3e24d8dfa817302e41e7839d07720bcc1778177077e015c1bc84a3093e03140008ccf1af226840ce81af1af608ac1018037043a14043d343cf80ae17f205cc66700af198c05c805703db126c1e7416583820b4a0b1c16302c906a60fa81ed0c3905960b280c080af015c28982530cda0e7433184a3093606a405884011876000463183bd0702180c3058e6b06ae06dc0f881f502fe06744bc440184a6071c65941a98cda02e4289825300ae126c1ce8663035210040008be7077a0e04301860b1cd60d5c0db81f10a6e25c2200c2530c26071e1de81c71d1d0b4e05581f503e216f42df8e670b6210040c240ab82fe06040c581a5015606120d4c4a30ba20ef41c0860b06ae3a3c31240578a2602e43318057009a143a02bc663017219b42898253035202c464f805718b106a61298c1b17be015e74785bd0b8606a43d8805707f60c6c19d82d30a6a0704265453783ea1dfa289c0b90cc6126c30b450f982602c464c4497893630540588c9a85a7305c0588c9c857f126c66d4177873a173430583570c06399c75f8e6b077e000410c82eb0312061c06981ef01aa083c17782f30372020c0c580ed03ea07e409f833b006e05fc049896482c305840b280ce817302e40bb849b1a8905de15f866d073a17343018639077e02e424d8df502ee37e215fc657017319b41ce86630002128c24d8671077e1734334820f0772180c30085c30c7e0d6c16982f105e63afc24b80b9049e094c0f981f1043207d4337424f8ce635da05cc21d0b7613fc0f780d301aa093c2a185370a26143c05c808102920afc2ac46738676170c2d280010432061c0c481ef01aa062c0dc808303ea04fc0bf809315b119c624d8d5d093619b41ce866301e238ea337cccd0efe267a336c66309360ab424d8b8b0caa19a42e1865f04a6149c0f9821916e515162a185450a2919ae20183430b35162610c85888cd3) (q (ReplayFast.packedGroup 6 0x23c1ee83270a5904ce00086031cd6077c17782e507320bdc1df803f007a04cc5a88b7503c7182c1ab86031cce00042c44133807e180c30085771d7e0b6c07780c10a72034c0688053026607d410f801b0292062c06c8543059502be00082e5073218042bb860305b602bc55c862915ae03bc060853900a613e400d40af80020b8c30085770c060b6c0098093011e078c1b9802d015e0f745b4852f198518a60008aef07ba278a313c49d1601187e24e8af08c3b0704598461b9632070457c4619873a096a309c04d12b1124e2498d1c85770aec76745fb831a2572209c4130bf635841df8d708bf70f041e18d5a8bf3070461b45f3976a086c5e045dd99a2175624e8d848ba7126c5ff40c9803203222e2c30105520fcc0194313883e0c4a281c063091e0c0c13081c7033a019428180388b5f092c07d45a7883a0c3a1cdc21b030d0dde1e1822101e90da624d8a7283d70e6c1b48dba813f0ddc0f582648043027c22e80208b3b06544d24541864e01ba1b6c55d07ba3a341b685408b370d2c1074599875e0e52221c499136101c6038844300e50f7e24e89ac81430f7c050437586da0dd4047458b869e0c5a06fc3af05c2037c172427f866605ec13f80868813077c17784088af71114037452b831a0f8226ec3bd070104f61de813d05da009c26e852a859722ec45b82ca8aab126c24f89d48a9f262424c898a8a93086c07a453d893e3962271cdb7093236ea261c45f06d601ba1b3cd3506ce36dc27184c3077e368a261c4e3098608646c244c386ce36dc1cc83810c063afc27180d301da180c73383671b6e015c6ca84e30002061c0c58b7f01de26b41e6c303006d0d9e1b38dc309c60e6424f8d95074e34d424f8d9516fe36140fe8379086208642a680c30b7a26b475f8e67007a061c531818b06060de421880c50002090401b8b0101da0f321b3c4e30a9236dc21883af0752365469a8da30a9e36145bf80b5018a00041b3833b098616942e1853c898716cc01e828b05d2298c26189ac86cf08642aa85a30b82101c1b3858b1b8d155610c81890372024c09f8dc5078603542bd853c8a93138c000839916fe36146d185cd0c06182c73383571a6a14f610c858903de07e466d44e38c2e138c5f980b31b6e015c6ca8617000215240af886d0a7915265f980b31b6e015c6ca86170002152405f81e708360c6c1a8854f80862c022a4cbf3016636dc02b8d951b0a2dfc30b83991b8e04c40fc8cdb007a1134531454183ce0b6420d83188a7b0f7401e8a628a5f003c1be817d03ea062c29c85a908d30e642d3411981c6046429341a788420cb4193832b074e01bc2258469034d112e092811f04fe112a280c0370a020aa2288c33b06a510ee20f839484f310ec13c813689ef07e40fe8c4c877328741dc8a2c898b0eac26244f59886127464d44d9893a328a24ac49d1961124624e8a248917063410d83e089130fa4037436385fe0b9211dc23b06c5120e70482531b1d0cce1998570805b0dcc0164473874e01ba106ce8d041a0c3a0b4c16906311136196816e887f08841e180d284eb09d4293443986da01ba214c21904362cfa209cbdf17ce0ef45f141dd8a9207740d543e183f239c21ebc41306310e6e1cd8d93073e2dda1b4c3691b310f2e0228b0c84e70f8411d827309b213da18ec31d19b50f261dc8a7b04a228b21dcc25704a6287a18ec49b19a50c1e24d8a248583128c706420985760b0410440e7829a039a16fc1891d520352166c5bd0c060f5a163c3bd000216f42e18e6b0f6210e2127ce8d0aba0e64127428d889a0a3476742c385f60b8a15ec4a3093a323a15ac3af002900861988020853b328c24e8c4484cf126c68a425f995e094c63f425b85e60ee200ac015072508a674e8184802b00542394227802a13d20a1c0150285083600a843e840f00542444145802a051209ac0150269079e00a8428835b00540d6409f802a027a0ebc0150639060e00a8182834700542e2416f802a1502010c015004105b600a82cc82d7005412d4029802a00a20b4c015053901be00a826680b70054106402d80ca079a00fc1510a5d005e19d8232802b016c0b4816b003e047c000801502de05b4037802d002d05b62f9859880b700540b7816b0b3a00b40b6805b104505b6024803d1055037e00082c6818f00041c582e680eb0e641dc401580ea005424a848b044e0ce200ac0c707f60054126820702de05a40b580df0346229408f82df0002245c474853d007e02344178913037201bc1df81a50aaa0ada06fc61300e9031e03a8613018e245c16f82c28197086408940c7803e00541268379040e097c248848302d205b448983cb077e1acc39280c71d06241203ac07503ae213c06580df09a6010c45241d780ea037c06582070a220c64207891306760fec2cd891681bf01d448a80df008220ba06fc16f02d6174a03ac0df019601d4269805b007a037e065807501be134c41180491055037e2d781d70a9e128c114407581be05bc0b5801700ea0f2206fc05101bd098600386d684531ffc18388c0844f16bc11340cb857a0ad413080ca840f097c1038228887310e4279420784be1754447816f02d600b444685af040d175612f85f88b5f002c0eb42df816a108416f45a785de0aa22bac3bf056d15a62d381888a9f05bc0b5800500e1097e00f801502d2) (ReplayFast.packedGroup 6 0xc4c21c82e28277070409d434189d6081c06f433f801a0db219ec32b0a810cbe6ee85351bad02ee05d82e08113095c04441438842050a18fc49b18910bde24e8c7085af0e0c2ef82d685eb302424e8bc885bb0e14748861485b7011456242cb992612646474089880a0222153c49b1cb90a5e24d85f6852b126c6b642938936309a0e9c41503a50a3e197828f04ae094c63c428f904e31a209dc221090204ec27f42799b2609c624d8db680b7081402d424f85ca0edc171402f877600ba11bc0ed01c9088e05a814483bb0ef415b41a1877e0352071c4250249020e58082531619020659b8e3d068a392a03fc07f05be020c2c8407f80fe17ac04082ec80ff3a7c03f818880ab038c02a8223000202fc0d0814b065a157407a816883a30ef41f641a180aa057e01e8049146103d6746814b0aba02f60af83ef012f0d44037405581c6000402a848701ea02d4625856f187630fc6218c411686088404b85a50b4616cc2e080f303de0bbc26884f680ab038c0008055188631046258c4f18760ef415b83471d3e025c5a98295044210fc2c3861501da062c1e68976812f086c2bc818880ab02c4071800100aa341c6668cfb17ae2d8467883bf04320adc1a38e9f01a618540c380ed012e263202ac0b101c600041d1805519ca339c5e38b53197a088415b83471d3e10fc30a818701da261404bc18b0799015605883a300aa34146608b571796086c66a81c10312069c73382cc80ab02c41d180e3012e32fc3128cc9169e087415b82c7049e0d1c0f981ef145e0774069826b059a02f431c80270b3600fc25a834900a9025e05883a304360adc74f8189012e0a4c0e08bc4812f0d5c747821b03de09ac74f839b046e0a3c0e8834702c206845a888bb0c2a025a07ac4871a02311c68b856f04e23312071c05701ea121c2b780e31a02345c6628c4704e30f0c1108ceb19b212dc0e08d1b0a2205e2071c0570ade121c05a8c43189630ec07185a50af21202071c0b500ae121c625856f18760ddc56483c3000216cc19280e301e606dc21f833b05de25dc076831b006e00cc1c6838b081a105425380a907f201ba07ac62f01ea015c13340f58cca02cc07a812d89362f4207ac271043a03d466083c300862b5c09685c30c7e07cc03384ff049a0a5c667412d878616cc192803d01e606dc0698a2f05de04b44c040f5843a012417883c301ea2b6410e83c304f2170c31f8e8f09fe09342b982978a66156213cc3c30b660c9401e80f3036e10fc51882ef025a260a138c04919b904b6076812c848702d41118c408477099c67b4231808a2b6a116c2cd01a5088e0248cd2843f30f40268c44842b2b2c0258aee83ff323c0588c0883c7303c0588c9483bb0f0410e80d48183086406041db873e030a0eac05707c5070e0e1861b15d5070e1d081bf038635420e9c40d00dd06f6220802b085906ae1e483b914b2095453441a781a63aa40c44193801214020c8c1910be5007e23f801e832303142c14185801217120b1c0b5034d039e05880e68293110426140d988d60a9a068c18d032102be73580d905d5013e1f5806e802f180c1df8ebf009e04fc06a80d101de005c0578149007e058a0a4c9f5043227e2099c49d174502be02b8603077e3afc027813f01aa034405780ef00020524099416396c608645ba414981de0efc7338e6b1cca077c177801907ba2da42a38b7a815f03bc0578b64826704cc116813982360c3a00bc6031cd6005a099cb81009a2e92082c49d162d013e02786031cd60efc02b810505d6036410c82211bb5041630183bf1d7e015c5b280ef01a6041469e409d813a315a082c057018308746aa40af84322e1a04ec0491a59013e3018e6b04660efc3018ebf05b60cec0278041009a012c1858047067a0d040578b6301de034c06882970292164c2cb87b31d56156c06082ef0b5200740ed809c818303bc300857700020b941718399018214e40b1823104e209e409b8475035604140478ae6820b03bc30085770c0a0b7430182db00260254016801b0a5e07540c981dd097e331a057c6031cd6000417582ef01b20b9410c8215043e0e645ba86010aee180c7338ebf05b603bc060853902c6034413881490b261ecc755813708ea06ac0c7818503a6006a027c04f06760efc30085770c063afc7358001015e0bac17782f505ca0e6406c821f027204cc07780c101a2116408285808273399c75f80810106034400c81848267180c1df8e6b05d6036410c82ef002613e206cce671d7e034c00c8186815f0efc5b786031d7e0b6c07780d301a2116404080af069a0bd41af801c815f0a5c30085770c0639ac00085ff01b2052408280c1073204e2027c33b0c0639ac1df86010aee18e475f8013000239941a58349067e077c17782f705ca0e64057804f026603bc060853901a6034411881f903fe0a5c0828d4102921654761831f0476088c2ab8d47093a0d4c62f413380020b8c5b482cb1571013e3018e67031a151c0c281b9037a024c55d86010aee180c75f82db01de0304068801b020a014c04e804f0ad902be00086031cd6077c17782e507320efc73286010aee399c75f80af0266078c07780c10a72058c06980d1046209c410f81050292164c3d98eab009e04dc2a384750485078e00081e316b20f744f941e38026078c27cc00105c62af45c482cb8126))))) (q (q (q (ReplayFast.packedGroup 6 0x514207831b076a0d4415f8287094602cc000836b00f600fc51042bf840e03d415f840e850f081c0af8145083e0c6c1a883b5081e03d4251800118d20a1c199c3630679081e07a80c907f1060e064818306a6134c21281051b06128c6e9832d007e29c20c1c15f01ea060c20f8145081e0c6c1da8351094631e41438206830703d40648c7e82bf03d40af8183028a103c05a82bf865a0af20c1c0c901ea057c0c184d3065a0f5a0c1c4a302d232320afc0c902be0d4c2698425020a11fc064815f008a10941a984d3020a14ba0afc0f502be1504022815f81ea2b3407a803b1439041605a8182819303240af835309a6109419d832d020a0ccc15f80690922334c6728cf90ada2f22248c4910cc90afe19981050192057c269832d06a60cec15f8cd315b633940df802319f5124605c812c86670414064815f09a60cb4212833300d233cc67380b917950cce064815f020a134c1968cf3057f041416882bf020b03240af84d3065a0d4c19d84250666041403484a309f2134424e8c090ada3872082c4d3065a128c08284f8866703240af84d3065a1222034c57100d20cca082c04502090aee25184f882bf03240af82bb094e12442628c40894f03240b482bb02be3104248c15f05760c7a1eec39d16850aee06482bb017b003405e42bb82be0af2064c2bb094e124406484c706a6134c2128569065609fc19d83dd007e28fc2b68a028ad3131c26984250671131e0af82bb01920ade01f8a188193124425382bb06f2131c1a984d3084a0cec1a88cd10ad20cac19e827f178a0efc10c820f056e0e7c2c88399068e04fc24782ff01a608ac0d780c9130515a615d8491098e3344269842519a6015c05c8569178915be1dd80e6898f0aec0af8c3c89230aec24884c7057600fc24844a7894e0aec280c03f146d131e02289e0894f0aec66a4491898e2b6215dc49106a6129c15d833b007e140424e8aad1556070401142bb894e12746c28dc505762dfa253c55b007e129a2adc49d1b4512460af855b007e12422b6c1c10ab915a60a6844a8abb08641df81788ab7057c17b45578aae011401f89e88ab30114588455795f200ec52d4547808a2c1a2a0c03f13bd057e2a38541098a057a2a3c04901ea0c72178c2f119e512ee25d8ae0828f1ec42d983bd028d057e07a815e8a8303d4021804915b10f7601f8a3287af128c2a0431781460f7209ac3d7062e0c6c20d813487af0d4404b813507ad150624e8e168a73128c24e8c088a6f128c268c49d1ba90aee0fc85d903b9042e03b82bb015903d629b8539001a157408580f509a214da29cc4a3009213e229bc049007a12745314533893a2dfa297c49d1b6d102e26e840b09e5144e24e8b0c8a0312745394227864e111420f822689f312746ca44f7893a2eb2270c463050113661cc848e89ab12846cc44d182d2128c0218104898b0cb42c580f48987011458444bf8942127471c44b5807a129e24e8a8e86cb0f041b240bd817a05a60a5800d065a05a42ae40bd82963a342ae810b017912262518488892b12746f14489893a380223fc49d165911ee24e8e3486830d0413d4339876a044419c851f0a3211ec23ac2a1046911ce1448d8e840f03dc103838e86d70dac1e8828288d712746f84365844212042d1860706c911a60598e7a839f07140e744598082013450e44398936326a20ace6b05150b8e19882e281f30c0c07c415983f207ba06fc3af01be041c170845d02b10fb624c8c48843f087c1f68014881b128424a43f9893a32aa1f6c49d09a904ee29a813a87c7127462f43d9843608845db40ff81fe16821a4c3c106030d2403341b7877a06da030c3bf0432018214ec3bf04321e9207cc009006e03e41274015802a32a462d8301053a31f464c8201801e0804007840108d213ca18cc3c1044218547548586802b316c6548c9907b22eec63e80150632087400381c7033a07d40eb81ef05de16f401b8ebf01da10fa18ccc5b002a0c04007897d18fa32a464c821b07b22eec1e180af0b7a16242d2832506310f6600a8301001e1cec6504025878603cc2c78614802b311463e8ca9004a322c1f18015193232842898107169202cc17781f91776075e10e8536804b128c622401598b6005465384991945005664c8ca11952009464583af091e2d244be84d9188a003c0eb83ed002900966548ca519320eec2518c4518fa086c1fc897d000e071c0ce819b03ea07bc2de80031cd600941ec82ea87f30bcc2b481c118d90fb611780b30bce2eec2be83eb81de10fa180c30119150f8e2508ca6863318545a443018936328a17ec30105f9044618c83b50b0900ce088803287bb0fcc1f78032844f0ce419b83af074e089c140436b86d615ea1e6c2531cf10f2610d82191849013e22e804e8773117424443a3963a01146cd43a18936095a1cfc219071b3a740c3425784ae0e343048c70871b094c1288cb484af36146fd82571901072e14f81ca87170ec4746438385f60b8204bc34f012d0df67478e7307350db620684c4850f1114239428382da0e3a13ec4ed04fa13a20ecc3a703a504ae09581d9050e0df213ec28703b1082610481b5850606d213dc3af071d09161be824504f507960f2827c828702d40a1435f88c213821a6c06f06230eac18843498c7e0d16192861485fb0bf40374087810e0482189c33d0756) (ReplayFast.packedGroup 6 0xef40e2806715b218fc32086390b660c9474f82cd05da062421f833b037206c45e2467b875e3a34518867b0d1f02d421085988d171a2c66d44d789ae2f42345c49919bd01d60a58e8d05de01d2344c68703a219e2343c049188d026665d8c3d19c2336404383bd19c602643018e6b007a13cc51882ef02951a161a885a68d07074468d4681807e28fa1a5c3c3027507161a581c5022d19fe670803f1cf6290a0e7c34b039d0ade02482b68cfb00fc4f0467b807a30f233cc049189d14b6296815c8cef058c18a46759a3a12646914315812e0c52237c46f198d19ce006804114ad0d2610e83488ce3010402689f68cdf182c2db466d808201344a84011802215c2334c49d1ad9199e13b8663807e28e232ec0411461196e0fc85088cb3012466b41a986ae06a232ac49d1985161e0208a6486330c642c380148ca719440268041148d1946526803f1a61193e3008a7f007e3642300c04d0c010c0611083008c9701345e64635809a343a120c241197918be24c8aac8a0b1414541462d893a275a314c04d0671189e24d8d3c8b03012c63841fb83f607e42c0461b809a185e02480148973013425c46099b2218060208a5a8a5314a41dd8614863b012415dc2bb06390afe32d82be8bff126c59842758a6a09d22fbc03b008a291a2fac5f5093e126c72345f59c1a126470845f39c26126c72445df9c9a126472445d9820a167a2ebc4991bcd16560248c408b270124628458f809232422c0c1fd199507ee5a781fb16e106fe0df82d28af306fc12982d28887110c4d6456996be12645ae453f8436044a29ec53d162e126458d453d893617d227cc0470ad113665f9849917e9111632784448957389c24c8e1e88b3388c24c8e1c889f126c29e444982fe14fc0c044459bb212646ea44118c5a2d521efc6611b350ede24d8e5a81ff071407f8622869f0edc251834e876f2f5424f8bc8875b02d42c9436d8082011c02689e486d7011c0268af88627126c57541ff874e0c4a05dc327017504ae224812a83ab07540ff43198096116218bc32b06d902a60b880a8861b19646a942c18c1a34b215fcd990932365214dc4a3093a353a13fc0b508220eb2131c0110005090624e8d44846b000411a422d8bce39ac2be822c846f0e6414d4227842208da0c1ca9b093629fa00dc0ef003505a60a78124815305a405485790306021c27c82270096087c05a80b1009a012c2eb8bf104320f840c5818d13560c0c1ae804114c1089e27c822702d202a42bc804d048208641df8263031a05cc18683de8483012c24e8616846b0c5c1204227815201342ad41f7875e123a0ddc30306b905a6054804d0ba902a60b480a90af2021c11a821f016a089a0b4c0a90af200040c1808706f20dac0fb821f016206ec0b441f7809209fa0ddc063091e11141db848d062e0cda099cde70253126c6e840a9826615e404380a9037602d40fb821e815304cc0548579010e086c0948235043e113c05a83e1031a2722094c0a90b020afc09985790002060c043848f06060b041d783b1043e36b4094803f01462a62160c58f0166012410d8b7b17de07e41f081d7031600f426c42bf810e16420fbc0491b6504ce2bc80a9057e04cc0438db3139e063402481f7093a08641f08ba28267021c2bc80a90b220b0425381f902650afe043857901521644160848f06060e641d882bf0002060c0438db3007e2a7c02480a30252087a15fc4a7043613740fc860316f62e947338e60815315e404380a90a4612aa054c579010e02a42ca8103095e2e244da818d063237b2054c2bf0af200040c1808700c6123c1818445076216540588129048202a419b42bf810e15e402b8dd0856312742518b9482d305a42ec82bf031a0f8410c82b08bb312845d345c589422fd22c2c03f153915e627c8579093a0134043803f0b0915e627c8e7b0af212740208a628b5301344d245a1809a35f22cdc173030d165e1a181c102f113e62c084a3009a13e22cac087043e012c11ac0490469164e025821e8b231274717458f809236b22c3c049007a297a2c2ce7b1535160e24e84a31c39135625184d48b03021c160c49d058115ee1de83bf181d15e6043823489b30bbc1ae8a5e861b13643d24263830e0e342d2830d04c515de1d785308ae7128c5bb4541893a15022b6c49b1af915062508df6830715040c14569809a2c0424d8af88a83011c026862689a312742508dc28307021c0c18087008a08d2263c49d173d129e163850889232cac24c8b2888ff126c563447b89362c021b5c4a1094638421b0c49b1be90d3e2508c0c8673191c6be42bf89422732158c4a118450a860268d7e850f126c7284281893a379a13fc4a11b6108d624e8dae844f12847214207893a12845994183893a2ca20b4c4a11bd5032624d8aa0810f021c02a81450191041620f8001081e0c6c113832b071e00a417240f588c20d62064c10501ea04d404380c904760bfc0a540f5810e032407a8105820a0324043815f807e28ea082c0870192336207acd1502d20ac2043c0c901ea021c21284d3065a0d4c08283d6810f081c07a842506a6134c082815f069e0d440c180c908f60ce4195833d05fe09fc07b81e70502036411a82af0542021a13fc32b04fe0cec225813f007e283c1b08aa6840f03d41a9842509a60414064852e81eb057c07a8207083e)) (q (ReplayFast.packedGroup 6 0x15c5c743ad865a157a1bac04d0c1d0cbe01d8a5e865300ec530431f8082360218ec49b14d50bc673282eb135e0bcc6cb42df89362aba16ec04d0cb90b4605a861a859b01ec1a642c38ce22dea15ec00919a90a060258280855b01345bc428b8ab63352140c59119fd09d624d8e5684e70cbc6ed4269839e3422133c48919e5098e026828084b712741564243863a0af211dc04918f504e6342814b1d1a0fbc1d981e7012e04e41ba4231877a0efc50a4227893a371a108c0091a010816251800880f308fc03c41ed809a00fc4fd41cf893a38f2002c0a3000a08f20e5c0a3000a00c20afc04d007e283209dc0ef0d4d04b61df82dc824f298c01e8c70824b171c30a411d893a025208bc20509dd043e0928269023d039e326818881cb013433140e1808228ba06bc3c1027502960a284c50209025602f800919aa00241788009012a13142804095809a33fa03cc45f084d017e00481ec80b314b40d840558652162a008c33105850026008800900b202d461e80550096335a02cc049016a015410f40098022002403c800900220164672805719d50166004801100be016402b8055083501660048cf70022017c02c846f19f6025410e859516aa08b41198e6506760d4c67a40958012004402f804908ed0166008800900b2090c15d8049016a0c7a02cc0110012016403cccf900ae345a02cc0090022016402fccd300ae336202cc05900ae346c67580571a32094c02f8049090d017e1e1827480b333dc6728cfd08de33ec12982750a6a022423b401180120044249402f8c4603840e74027804e0252008c02f009a004200ec1c10aa1004602c861100b201e4008814500b218cc3328011003a0164129805f17ae12dc666405f88420e5c1dd82750259007600e866700bd007602f8277003a017c13b8011056e0256210814d0896157a02fc05900be184203cc049063d017e02c80110012017c0a286650c66094c0228ad715ca01a60e08e9880bf0514131802709ae164c2dd80491876070474c8c4e80b300440048cf500b233d45e4814519ca33f41298049188210841cb83bb04ea33ea02cc0090022012401f8231188228d4013c42100d2157a008c059001208ec00482bb004e0044004804d00be1994022803f00f20efc04a8cc315be28e40e0821905be028c2ae813f01ad025605c8277145d01e613b8a0280bf2f246728cbf077e086425b859719fa021c67a4027804e3364008827702bd009e013800900f2334c5a8839d19c20ef402f4079809a009a02fc381097a180a013c02f004e004413b82b6804f009c008805f19d2344c022803f15be28e40a680a3011e023419d81b90046330a02fc66504ee011401f89e113e6290c0a6839d077a017c1c08a450936180c302860b04a614d473586390c560d5c2b081f10a2a13ec27983fd04e5017e26984250895009e004801104ee009a008c01100b300242494011802200be00482ba8023013400880090d0e1654017804912ed00be01783bd0cf100be17982eb0bce012430383dd07010046004801119ea342c02c898705e600ba02cc3bd1a2500be17585e70c0e0e041ce8b5880230024008802f04ce043c096825b073a1042028c25304e900be0178087197d00be5e48ce519fa12dc65f4027807e28d2008c01105a20024118401d808a19f2008c0090022017c0088635003a33ac68d8cc504a6070474c8d18803b0cec0088635014a00744c2896b13020eb41ce81c10aa6009c108802e803b15c4179828b0bc217942f385eb1cd6158c09385c11d3e126c6768051029a01e404a81b90992016400e80ed01ce03941dd82111cc20b345a74095829a02342298095049a007411381f2814b0cec65f8cfd0382045a02fc571029a024c0ae805f014a072c08e463589a61094034411788de045c67d446f99ee0ef467d43ad849a094c0bd8425131d02661b9814902b900260048cdd013218d2004c009075a3342180c3c306010eb60268009013233a20d3ceaf1a21002604c81a719ae00241d681a70132335c0208e7b1461069e0268009013211bc76b861a8013002466c80990835002604c800919ae32ec32081a7178919061a183bf043208cc1168b50834f026466b804b187a02642b88cd7001a1972004c04d0132330c0e08009179a0efc10c81a71cc2399c1668b588013190404c80090ae2196400a4641809a02646618987038219045e68219077e069c0778b588c8311bc2e8c5710c3511be00686628837013468543ff812e0c6a1d8c3b10766079c1f6c09708360c6a00fc097003d019e1de8066813302641f683ff0d020cb4006814b1d1a10dc17783991a2e074469243ff87da0264237803f145e0cb40068437198a0ffc1de8ccc88df0fb404c846f010e00fc522832d001a052c746843705de0e643418d2888df02641f6846f0ba20adc196800d02963a3421b82ef07321a222e8c099096e094c0e081030aa6086c2e8867e88df11bc26bc049187d11be3478ceb007e28cc0a58e8d05de0e640e88cf087db19d423780990c82021c33d8eb5096e135c1f680b1093200fc73d8a3c8cf7021c69384b709ae19ec0248c4c8cf702c401f8e7b14811906677849919d90fb602483ec838b1264663409999b6126466f867b0132334465d8cdd010e2d446718cdb0932337c33d8cd9038a33820efc21903be0efc11641c58436) (q (ReplayFast.packedGroup 6 0x89419085c10036153424c8b7e80372e0c53280ef0036014c3464127825a13642b88499024d04b60968a64819f36646c78d9d14b62ddc01d803d18d215c4067418f801e36646c78d9d14b62ddc2ab803b007a31a40b780cf97d6033c1808d9a82df36645bb81fd004e07ac6c9816f0b860c8c3d8826f070203b42b7416f8a12366a075c02d01920c64304800f1dae0482067c2190a9a03bc2de8ebf1cce18540678189030e115c14c818f01d6152a096cbf50ae200f463940d981b2126424940d99606011c6d8402d804600b4007803f025a094c06c412d85a6070455884991555036655a8499155d02fe24c89fc805b008c064803f0a09008e011800f005a036407881d314b200ec01e816f017e2bdc0968c6683a70364011802d001e03c4022803f07ca05bc05f89e7025b0cac0e940f1897203c206cc02d0046003c06c8d8d16ea29646bf803d18ce15c45f48d8b0602361a078c31f14b103660168023001e00fc1f28a7b13f229b42b88a0914f20c0453a402d8046003c016802b01b204b40b780bf0656075c07881b483af0ca401d841b040229720e9c35307620d8c04b41b58b0a2bea096c0d9001e00ac090c319079615c4338804114ba29841a28a0681b3003c06c802b875e0ad421b82e501660414015836f06fe0cdc13d848507a103660078111008a012401f816f017e0cac06c89df01e30ec41f6833281b3003c212812d043614fc03680d9049a0b4c0f981c10b7a03c454883c3015d036629080d9024104b61a9833b025a031410c89ff154e2a541188410825b15c450a40f18ae22842016c023025a013c016802301e206ae52e8a610402299a078c1ab007a31ac637820101e106ae01e800f035606d4100847716f211f41a48da4836b003c0da8da903a6114a0dac00f0ae22fda0d5cb7d1b4204f62b88bf108a603bc192843f1b7904b6011800f025a0ad405a8318825b00b4011800f06320f2c2b88671008229a452e8a61140e100c08bc219025902466d78bf30ae21602016c023001e04f41d782b5086e0b9405a80b302560bbc277811709d207d4258856b005a06d40f08049056602440228ad5157e075c567413d8046003c024803f027a102428d8571035605945134409801e114c2d987b108122aa425b8aa28a37285c2438a1088eb27c410089ee867b0cf40f38362827b00fc54b825305a607045484111801e013401f861b151a27ec54c8571141a019e10c83bf045a04f4229402380ce0324073802302210d4601e8c688223296c3048557007a31a41a9842506a2044428c84750a3d008e0118563044606c601f80491441008e2b18595007e2a040248a2106a62a1419d81c100462a22033c0c900ce039e535803f1af9019e064806701ce296c300803d1b22050c63440e7809200fc2ab856314422a2c0138a0b096e2a12033c0c90b2e296c6c98d9d16ee00f46348d8f0aae365c6cd821b077a0d2403380e717d618fc0dc85b30a3606c22cbc0c9007e165c54545bb82ca2a122cbc253150a070474c8a888b2b00fc53e4593987215c465c4583801e0ad21e5cdad0632367c5bd857117de0d1610c83bf068a114a0e4cc2d0ae232ba0c1c03f0391032606481c9007e0324144415d8b66114a064c0c902ba0f2c167804d03050f2e2c1815d807e032424d815c860f009c4a584b712bd03261e580c90b26050c1834593807e0f2e2c181950192191c1bc83cb093600f421843cb89360bcc01d803d16fe2c04638802708422fcc1cb8219077604921b9c49b079505760208dae81e300f463a40c981e203242c9405980b20dcc0ae458b807e184a078c5930b1600fc078458b85e6162c1ce81d1093600fc556459384e2126c4d6865f073a164617981d11b89097e128825e860f012418340c9807e03221b4c03f06d1162e01f849b13f91626530803d18dd161e503804117dd161657f8af70a5a2c122c1c49b14c500c60be85b900fa00c22b1c04d007e29fa2b0c04d0b090a8e15180e88abb38a424c8e208ab7086473c455580ae000a153c49f054d15462c38db08a9335f46cb8af90a92366a23dc04708f5153e2a78045007e27722a7c62115850dd60d6817c865f0dd41974515893638d20dbc1a90bd606dc2aa410d8a2a043229ac5151c090ede24f83b68a5b06a40ee44f189e2385a28ac49f0932380223ecc6b0ae22fb222fc45f1b450fb623e83ec8a03390c24c8e4089f7372424c8dc489c3080463744d796720804597446d9b5a08046d942e985d60ba41dd833b08d9134e6d884991b5d12f625e8da288df11bc71744c995a6126456844c58bae37aa25ec045164112ee5f4866b1b0d124e6d7804716010db616981bf0c390cbe1b6832f15f907960c0854308920794091448784a605920c9c19d0606064a07cc19d01f111de6e68dab040236fa237c4991c61117e24c8da688a716942e185888897126461142cd801a0b32122c00f048906ce0d9854e8133123404c4207840e12ea213c58309250dd60228374804f02c401343f5801234121a0c21b1cea14220e9c5b3027b1ec420440bb843604f2027c3af068202ec18b81d304fa0fd402781068837011401d8a66875712742508bae83ff0eac20f85d909c207fa194c0450651102e2f5860b08151046116823287fb011426841b389420ff2085c10b036601da1fec49d13a90fbe1d78e8c87bb) (ReplayFast.packedGroup 6 0x236046804d009636844d38da51b520d2423e408d809a36aa002c00509f202ec0538079801603e2002c01d014e002c05d809101460434130819d035a00141ae8155011a0c0c182808f053e08fc03c833502f6056a05dc0dd01b202ec0268121059e126c13c839d1b8e0bcc2018ed505ae180c18584148243036405380dd009a002c0908dbf1b3a019c0258bf90ae231da090c0d9014e0374026800b0242364c6cd83bd035219ba090c0a701ba036405d804d0096048410080670c6e39ea090c00b027a31ba05dc04d135602ec2ce40d981ba029c06c812101e6049c026849b17e60bcc10c80250cc1049e0268194824303cc00585a9009a2fac08bc453064a0fac6cd410d801602440ce810a81bb0374150410b81e6001206ec6490b42037405340f980c609840ce83030b19037606c800b0a4601346338d8d1b0615c425d40d980160074067c437075e04ac2fe82e4814f001c05340bf9c8202f61ce8400814f029c05f8132814f001c05f8041063a29ca04fc4e50965019e0078066812306641014039833a071c18180f90492091c259809f007101f624d8b90804702d421081630721007603e82bf003a008c05e800680fb024403e82cf021901f600e80a701220b3c01180070016011429e807d076e06dc02481d7044617ba053c0910046001c00582a704a6059422740918046001c00e8091089a14d2048c01d0046001c0058091089a075c29684aa8123007401180070122088c22681b48123008c003801d008a029c29e80490121029e005803300e206ac25b845881230eb4264407180161cec0198c0b090e3042019c0331d19008e2228023089a0072029c01100c6042a019c3a7075a0c5c1968097061e07640538070804702fc222401d80a60afc02984d3003a014c06c401d80a63acc011803300fa0072019c05308bd0076029802301ba007400580330ae2033a019c0530046002c2718443068a136200ec0dd0122008c005831108d2045c0518ed7030a00cc0ad801d05fa0b641af838e822f045c02984d900a6008c005845304320c9429480ce822f014c221409180a6008c00580dd0242117c03e84430122372c6dd8403009631cc2b8811717e9024624c8091071236da090c02300a6002c234845f09b201ac229832508860fac27d40dd80a6362203ec00b033a071c2dc80dd0395014e029807c81e702cc15540538046014c079814c80a703cc0ed804d0046002c029850108de17440938345024103ce026812d03b601340118469024e11bc0058011062201ec037821908a6044c02485b3002a02d420c81510bbe047c079806d099d076e02684c480d7140c1308063016601aa0ebc29709e1074e005837480630674002803081f303e40c941bf873a126c2c889ac836b01242f782ca83570a9c2ae418f80922ada0b7c0451629053607c8502825b0114248412788963082090c9cd0932272a029c053174d044624c8c1481fb0bcc01240cf880e126428e8c7280fb01342fa401d8622105c0b682fd05c5001e00d8035019e007400d81110036001c39d8031800e067413081c70b7200c403e824701f9044600380eb0006015c2c440eb86a2296a067c0bf003a006c0038571057e0674130819b0b7201f411e40c9811a053411e401d803a02fe00d8035800e067413083030b7201f401a401d803a006c0e381f5007e2a140e083411511007601f8183017e006c00380490192033c111841f028a289c18d80b314560cec50083c3003903260e381f50092001c00180c900ae0864551879d1cc103260018057144615c450740c380ae159a05fc01b000e00fc061803f017e032416f40cf9dae0c62064c01b000e094c0b280491dae289a05fc01b000e00fc05f80c39516094c2dd40bf807e006c003849b0aaa2a82016c2d50801008e00d82610412071a00dc01b0046268c01f89528047006c0648023005a269400780bf0056044433689a8817f26ac4d380bb840226ca016c0230036032401680bb001e00ac088858a817700fc4aa40238036032401180bb12a202fc336803d135225ec34780b5019d02fe00d80bb12a2032401189ab12da003c4d3803d12f615c403389728177032400d8023005a003c01f896304a606fc4a4866d00922564183894c805b006c0648023007e255c4ad820112c1008e4aa803f1349006e011801b005a362200dc02300360324075800f018602ec08880bf035600ec0da4111820a07fc21d40bf808a00fc23a89ea81770324011801b01d6030c05280bf035600f405d8b7d16f208045c240bb814a0444007812102460d4c2b8833b01760e2427140bb97e202ec5fb412389c231d2090c1fd08fa368410c81da8223369c6e482011b7502fe052803f022218bc10d80bf0a9a12642e18a8f028e2a82088ca93154a080455940c38192008c00d80eb001e044418c82c3024215c429885510186161a088c1ed0632003c2b8804d007e044454e8a0d0a62030e0fe82190732030a075c64f0aae03ac6c78a5b06a22ddc6cc81fd044607ac6c9829d02de2faa075c1b104460d4c19d80eb007e29f454080bb151103ae01f8a86819f0c5c007842103ca082414282450245014e24c8ba28037008c00d8d890036008c016c03f1d5a29da00dc023019200b4075818f019e049c01180c50432044c10485430892062c2d78517030e0abc15c85a50b46)))) (q (q (ReplayFast.packedGroup 6 0x1ce003800b059e0d840248073055615c400d407380e2174c1a583ce80e337cc5c689b90c323002036c01d000e016c159800b000a03cc0a1806d026a107c20784850a0e0ea418d8371071e13b419d8029077612cc0c5817500e214fc04f8229073e17e2038c07904760e3402483d880db001400a814300e601b4024843880db01b4003800b07420592036c01d000a001c005819b01e600c402d806d00e2126c617406d80da01240c88cb7177e2d3407e897e80e7005432b801d000e002c0cd80f3006201cc0be818b093626dc6fc83d317fd01ce00e8005000e03cc02d806d00f201246418bb70696321a036c27f0842053c05a811f072a01b41d4831480e3001c00580ca80cb001c71b805d80ae0aaa00ac06500e2005402e8559000a001c00580730a5a05ba039c0451639017600e800700b60acc002800b067e0cb4008857f015a01cc0d2807b01060114591805d164d020e003800b1c7e15e4592407b800e002c00e8005065a3a341d9805300b6004408181e70b4e119c20e815302960bbc19f82e90bce17ac2d985c11d3e114c02284d702ca067c1298592802b01c400e800700b6001403e801500f6381c6ff8e0303820124644863504ba0d94601407b800a0074038800700fa002c032807b018a0aac041852d00920e1a041c007001638940bb81e280f70074002800700fa002c0cd822b035e00c407d807b0a5a2e4c4de80bb180d01ee70d89c11732303c2bd821902750056038801d000a001c03e8065002a381c701848300d10056003800b002a15c414781650b1d0056003800b003a066c018801500f6020c0d2853e8107020c608805d1815020e10d80070016114c1e18325015e18542de8ec5173501ee03d8c0e80fb002c0cd805b1d1a0e2c00883b30afe11c40f380970d0a055c106807d0546024a03ec0b7055501c60038005003a0fbc0388049191202d41554071803a001400383ef00ca016c0058071038601f420f83b5063603d41ac838f0a76148428c824d09ce02aa03ec00700160b4c1298045163d01c600e8005000e0fbc02d82b300e2088c20f840f026a0c6c1b8850707520cec1c783bb07d20bb425985eb0092062c74f839b192901c600e8005000e002c0cd80f300620fbc00a807108a60c9403d83eb172e0d2c5cd407b9c5612dc712406580ca01ec2618547000e0014746814b07320bbc0228b0f03a22c2a03dc01d000e002c002807b1b9e3a341c58011076601bc024868518f501ee003800500f611346eb8dd31bb607040ee8e9f0092120463c863517f501ee003807b1ba6375c6ee8ddb04e60ef406b8089095a0aaa03dc0070016001400e8e8d02960e2c00883b307320bbc037868500f207440248c7e80f301246424065803a0014003800b07de3b5c032406b966e020c1b640679baa015c6f84065809231e200ac9c312ea26fc25b89a4800f001c00a402d864e0cf200dcc7f00ae31e200ac01b006a039c323801b006a0da40734005800a00545d1807d000a00545ce8b89005a2e841008ba8805b00540028b7b0122029a00ac0050be20054002804d09362dda00ac015000a00b41568065040201345c24065809a2df2016c02d003a002c21b82b5000a004403d80b3002a10a40898065069a02d41d78047019e0a0c2308465011e063c55d402d800e0056002804d16e9001600280151c5e019c0358005002a367c6ef8e330436029c005801d033601e40628049005901e67168e33182606bc115850301f60f0409d89c480d700540028d9f1c5e0234033c49b1bf9005600e80a70016066c002807900d6028c033821b0092005402280c9017e2c4c2b881af045600c407d80d8817f019c03c806b000a029c005849b017d0366705857b180a04ec4dd40c9800a01e403580a300ce029c0058049002a08042b88503183e272405dc3eb064a114a033c00500d6391403c80a30be6019c61280a700161742051c005014e002c6d68db308da10041ce8d9080d701e400280a7001600740518daf1b66086c24d8d91056a0ebc03580b305ca26a45f782ef0049028e05380050016012476b80148123002c00e82b5016a185a03cc005014e002c6f38d811bda02446f2849b1ba2102c05180791369028e1a38005014e0fac02484af055502460028de702520236053800b003a0b4415a402d8a1e39ea002c04d011a11cc053800b000a007402d804d011a066c04880c9033a071c0fa8047009602ec1ef821b03de16f47358e67031206e4051802d04e1028e025836b014631a205dc0bb021611ea064c0a70016001400e805b009a02340cd8091008e012c0648279037e366c1de81a90bd60bc2064c3790176126c21882aa81770acc57c8c69084602d40b58168811b00740538005009a002c0cd80910022023405d89a71b52086c0258c6b08fa15dc2b880ef1b4203ec0d7822b1d9102ee05d804b024615c406482011b722fc40ae84da819336f40338bf6817700741d7857700f605b411785e70bd6170474f804b033e31d2051c0a30191016e005819b035a074c0c0819700b5027e0248c9e81230a8405380050c5200740058011011a01344d18d870686148c633857117d215dc6c182330bce15f41f58d8a811b09840ce81c7091e0c0c0f4809e800b0014046804d008e2bea046c08d000a0134239408d800a0374053800b003a033c046819d0375) (q (ReplayFast.packedGroup 6 0x8640488cd70a5626a2048c21905ba14ac336405980da013c035801b0a160162040c06d009e01ac00d850b0102016605983c7078a16641aa8149085a01641974081809e006c1298081007e194c0268a0d12b206342ad4081809e0392036c06b075e0b842758437001a013c17d83b904fe0c62027c01b0a16013a035c27b0036142c1d784cd0882041c252827c8057131c5ab401b803600ac03580310d1e0fbc632803d14ad01ae00d802b0ce6006c01582b5016a012c632402b803607dc03580310056011c048406b875e10ec1f78104805700ac1d7800d05ca10dc1b78469014a14c401882ff05060eec0358d2f00923162035c2e505de012c020cc55176a06445a2812512f100ae01580a5075e14c400780b9043d006e002801b0152025200dc00504d20ebc00d804f00d6013c00d8005075e123c0258041043e01c44b1406b891e274200dc029000a013c00d800d1dae087c0258bab1c9e122c6f7401b875e01ac2f5822f009e01b41c983bb05d60bbc170837f091a013c1d7806b0bd608bc00d806d816a06f4063401b875e01ac2f5822f009e0e4c1dd82eb05da0bbc17080df06aa006c24e808080d70d5c0fb806d01ae00a474f818d073601aa06bc00512de276c32d898e80db01b4012800519c5033e0128d3e8197126403940c99d6e01ca061c43d1ab9008e011855e817f127c039c073061a02ee69b80bf0062113405d40bf809a34da05ec04d006102ee01f8a528173012c018407380e635d2057cd37007e294c1d6804918c101ce24e8cca80631944018800b9a62359c32a80731ab2002c30d40319ad212646b3400b801600c476b8d6480630de4005819b16d215c45f0803101f60efc4cb80ef17c235046b5822b015b06bc76340ab852a3532051c49b1ab902660048cc0812f0f040514079812e026405589e3089a01e2055c03f15cd029e1e1821d0249028e10e837a813f081c0028af28133187c02f409181222bb404c80b315822ba404f841f076a0c6c19d835908ce1484126811915e9027e04c80b50122085204cc091028a025e2da8aee81230014054805e811f094412a8db4811b34cc02b8d2c811300fc6294087848e092c0bf4083800a021a03dcd6f00ae354203cc31315e101de002821900be166c0f740738b6a34c40228aee80e302d473d406f800a0022036c025044d01ae24e8e5e80cf3184032c49918bd01764cc84991339016e250849d1ae9015624e8d5c805f2bd401d8a548053001404a4025808a0014012851300bd0096014802f004a14da017c263005300140048ce6804b127401f804914e6052c746854119020bec00ec68503cd006e22e806f07a202641c14015801a00ca003c31708420e541d38676800b00540028289000e009400a802f000a002c0338055000b00bc00a801d000a001c012801b00b60abc005819b00520cfc1968e8d029600441d9857f08ee01dc238844705de079c2d384670676068c02e8da91b4a03fc57d405d800a107400e800700b6054c08182b30016066c17485e70bd616cc2e08e9f08a6067c5fb8637021e03a2017c015004a36146bf8d830ada00140038e8d02960e6417781d11b15009600d8005002a01740128145083e0ed418d80f5071e126c1b340258036017400a8289002a006c02e802500ca126c5808dc7005e3702032c01b00aa017600e8005000e00941f78379002a363c6cd854915f2365c1bb802f0776116c2cf8d9c804b0074002800707de005419c401b802a007400280070036009403e802900ca01746d04065804a019400d801d000a001c03e8029002a002c033c49b1b6e02f45bf40658036009400e8005000e01f402a8029800a001c00a800b1b26363c2968d9a804b005400e8005000e006c6c2807d0ad9006e00a801d000e016c159800b033600141f780f30062006c0128065026a107c20784850a0e0ea418d838f06e213b401484b302ea14fc3304065802a015424d89ad17e6371c6e08b7f0602368a02ac0150cc1009600d8015000e002c5bb8d8f17d6045c4d2401b802a2dd46be8d7f17d2268c1798d8b0442009200ac05500ca006c00a8067008a0014003800b09362cb42968b3480cb006c00a801d000e016c002800b00ca107c1da831b01ea0d641c7853b0a42146412684e7008a02ac0e085fe80cb015400d80650029019e24d84bc80cb0114003800b093601aa02ac01b06e6005200dc015000e01b400d805500f6001405c851480ab001c00a8055018a0aac02b863c80ab00540368005003a019400d80710382001c005805b05660154132822b035e01240b2824d00ce01cc296829280e72f04615814f00ae038a033c01d000e016c00280b900ce18ea038c00700e6020c155401b802a195c003806d000a019400a82cf06c201c415586350092006a038c1c1000e002c002801d00b60acc02a8265002a066c11581af006201c42e9806784420f0c3a981790f560a9426087ac80cb01b400a800700ce01e403280c500f70aac024849680cb0054003806d00ce01e403281c100160b4c129807b183901e6003800b00f20314155857100ae020c12f8164810701240614079800e002c03c81650092094c03d8c39168202f40e4407b800a02e413a4079800e002c0398c37167a02f46144073800a02e41434067800e01b400a806700ba3782033c007059e01cc13b849b00cd) (ReplayFast.packedGroup 6 0xde402780c500aa004c02b819b01ae007c5b380ef0456104c0568d60803f00cc1bc804f018a00a402a8001016e004c029801900b20efc00b85cd0b6e0e64018807501ee0b9c1b1832b005a0bbc00f8079005e00ec05389f480af00dc00c809880ab00dc00c8099000200a400c804f018a066c0c98055006201344c84055809e00640008029018a066c0c989950056253c01f899080a700646b18053006200ac52b803f1a75014e00c804d1a7500de01b801909f9014600c8054806f006402a803f00320134018802b093a2942015c029006601d40274029803200cc1bc808d0052015c02783bf00f601646aa80c100a2355c0268d4b0aea051c1ab80490c7e149c62b84ff049a10942d64029803200cc02b8d48803300a4015801907ba00ca00cc059009e0864002803300ae014c0c481870032170c0f7817316a900660c581b9009e00cc1df80590432015c00085b3064a0bac11981a101a60bbc19d813f010a03b400c8093006e259a029c04f00660efc02c821900ae16942d185b3064a1ec42e082eb046605840d085cd070a07bc1ed835b08aa10bc26f808e80570014015809500b200cc02781df04320efc11682ed06b60de406280b700d60f6c03f810300ae056402985bd0b860be475f8e670f6217b40d08189070a1ecc22a854a8057001401484890055014e02c804f043214aa015c03300ae33ca014c059006601dc027802b03be0864014815903f212741f085c3031606341918053138d00ae03b8033009e016410c800500ae00ac1df806b00c20bac74985e7085e15f42e081610342034c0f781f3052208e426f817304d6028443580d0805700140154077809e016410c800505de03dc1cc806b00ee02540ac84c680ef0014177803301ee0e642e187b1012a013c2d8806b093a38ea035c059009e086401983bf0b9a083c301860b06763afc733835701aa06242b2807680cf01640fc809480b30164032c005004a177202cc24100b2013c0628065006a264a032cd2b00b2033c019804f007e005c52485cd07323a3405e40598066015c1bc8d7d004a0162019c033000a02540588033000a01ac158801b0121012e4ec801b1381010e00d8b82807b12644cc40358a0600d2019c06b016a027400d8073007a01940008043009601e40198030807b006c0398067007a12645284067803602d4033409d80d602ac04e40b389362942055c0ab016a178a055c0490c19027603580b5013901f60208d4880d701f4035804f018a02dc27b843480fb02cc0358b6b00fa3312035c005015635b405d804f018a02dc05c8d3301b204e403540d99a6600fc52740b9817a34ca059c005012a02c603e80b10166016c00d804f04320f840c6818b03f205c40f785c30646014c0d940b3816a05c412140b180fa022e29b801b0a8101f6235866907ae013c10c83e1031a062c0fc81ef0b86127419189d300a70004181848f046e00da027c053009e02c4059807d0172022c02780b300a602c41fc40b981160124029804f016614ba045c005009e02cc029821080fb173c62e406b808a01e2029c07d00a60374018405380fa01ac029808b007a291a045c0b900fa014c02b8d2d00020cb40458d3881af11c408083f701ed023e4398ec080fb01ac02980d70996014c05c80d700de02a4035805701ba364404780d900f90376025806a81af02e40028009010602e4035805300ae013c05880d701ba12746c2825701b103766be8d9d051e101474540d780a601f624e8dc480d7014c02780b100d6001417b85aa80d71724029c0b9009e02c406b805300920f8a029c0b901ae037402980490c49014e05c80d700ae013c05880b30002012462b8c5f00d63a34196849918c20ecc03e805280d7013c05880b901ae01aa06ec04f0162186a06bc04901ad03661638e8e81af001402780d704b60b1206bc0050012035c012804f03f2127425380b11965035e0028057009e02c40248c41093a075205cc0b90092013c05880d68173013c05880b901af316400284f48173015c05c8d4900ae001413340b98172031e0028d2e8173335402a8cd5092a02e40638083039d031e05c84c703f204c41cc8e8d096902e614080050171013e063800501b2035c06c80c7000a013c24e864a81b3013c2f440d7893a2f12063c04f17c201345ec40a582be161a027c0a501b2013c0638499014a036402780c701ae01ca063cc310942031c04a40d9814a000406c800517c62f7c5f3808b065a281401f8bd881b30364052811d17a22f946198c27167607e42538c1481b32ffc5ed80d7800a047205dc4990175032e00284a31795029605280cb17ba001429c847881970294251849b0856031e0028be4814b015c5ee800505e902461d585688113012462b4081807e292a02dc01b00b501c6024804518b22bb42108d5f004e2f7c1118d63016a34fc1cb8d6107760142036c4991ab901ae0448a1a80b3350c02b8d3c8083006c065402189322db200dc04f003600840028031009a34aa010c01b009e0084291821e8043006c027807101e1006e1d7848f009e01ac1dd83af003600142c182a9016602d417780310096010462c401b80da013c035801b0a1601640068ed71cf60cc4010820b043e02cc166825508c61194115804b00620f243c887050f2e042428686d5051a1e5202cc04f0102016432982c30b0e))) (q (ReplayFast.packedGroup 6 0x127425080491c3e32cc0068e5a8033000c00a8013093a00fc5568009002a000c0028011093a00fc10d85fb002d004e0018015093a00fc012801315050046001849d00222ec40018011093a128c00d80191cbd006e00a8011007e009401940198012000c0028011091618b200bc009002a0f340024011800a02a4001400980ca00160088003801e00140018008800b005c04a8005004200da00bc09500420054002849b0069005600b83a50029005e002860d002b005400b8d2d000a334a00bc017002a000c65d4017801e01bc00ac1710576127401280110a6617544d6848b1b890046008800b0535004624e8a51093a00fc69a400f801e030c0638003002200842ca40118042060a006ce8d001a0072007c005001e025401f849d151e128c0058e00801f00141454007877a16cc3d884f305da13741c283db06b6114421782c88003001c000800f01160022007c005000e00046a28627000e000400280411a89001e00780070051003e00f8007800a003c04a400180220154008860d000200540038008802b128c008c0150012005c008803900021284039801b009a00c401380888023004400a80090046006400d84d08047000400b80150012008c00d800b0092128401f8a29004e1582011c015001202a40008017004601240268c97004e3852011c015002e004400482530942008c4df80690095008e024825300020634026837d192a009c7094017802a002400b80a9004600b401581c3163e094c74c8b1c805b2be4015c01b040d008e00a80090022005c022801900360ff200cc9a516ee122c6cd4017802a0024017807880230054004801100b60044696803f0026292a008c011002a002405480250386005c147855304360e8a00bc011004a000409785568023004c00080250c9e009c0084015800a005401d8d2c802b00140008007808a00fc024804d00f2005c01080271435000601e8007005600040078083000a3354684801907e900060158007007a0864002802d0036005401180090776128403f8001013d005600d8005002a13443454015803601140248207081a005415b402d8056001c041803d043200140168143051e154c15d81c1084d00b602a802b805600b401dc01b019100b6160802b805a00ec01f802a807700b4003801b015e126401ac03f14a100be0228038805b0084016807900be002c25180451a5900b6016800905360054003402d9a5e01c4003c02d000e357424d807c805b00bc0038005009a00b2017c0071a5e001466a84a10076369a003c02f006a010c00380131321010e3298035800e00bc01a801b00de128c4d280130c9d00d6268806e805f001c05e8035000a0024250803f009a00bc4e64035800a002400d803d0946013401a4007807a011c003804d0036010c10c806f031a0f842b9404380360b02003c047007a001c00280731d6e01340234007800e01bc10c818d09420f84026804309a9011e01e80170062086402381a7031a12841f08ba6808f00f400d8009094600d66c880350032383a01ec03d008e005c5e684a1094601446114047809e014c23f8045008d014e023804f05b6013c005854e808f013c5ec8005008e017a027c04f00a60b3c05f8005069d014e0298bd917ba00fc00a8a0480a7014c0028009008e013c250803f181a0054509404f80a6006c02b8bdd000a013a02bc0530bb60156002820480a72f7c0888c190036032c60140478946011a028c01b1809013e29c8008807b00f41848021014900f602682bd007a011e5f5801b0b8900f6102804d17d900ee251801b1b1d00e6251805b1a5900de0408d2c806b33d40548e148053006c014403380262a2a017c013153900b667f84a1094638c400d8dfc801f12fc00d84888007003c001402b8166292a014c0a31a91001e03984a1038900060008006804b000404d402180020aaa001c001000500460d880ea801b00340084019896e009200bc0050061004e0008276801739ec000c013009e00640058001132a2d9c077803300b20de4062822b082635840d7821d012e1a9c033808701f5004e019804f06f2031405b8017003200c402680290066016402780130b9a0e6407b82ef001626445b180a71a71005e01480010066013c1bc80c5016e004c2e6839906c60b9c1df838507f60064015832b07fe17dc03c4013809e00cc1df800b0026006430180171cd6266c73282330a2200c2005c013005200640198379009e03142478399004200b41df85cd0c0639ac0178099016e08cc27e849d067600fc5288d7306a63994005402f8066013c02c8029091e0e6401685cd0c160d5c1df80210606004c285801906f2031400080b7049e07ec06d810307aa0fc41f983e70c621e940f88785019a084c10b8167022a046c32186450d9e1e0c2e58eab086609b409b803f04b100b6010801900a23302010c029009e031401a4013805200640198379006e004c010802d198200e44ca402d8032004c0398053006e00a402c803306f2013c00083bf005a00c401780630606123c01c832b049e331c0fd80db039a0f9c2928786805f0064010801300b900b60108019002601cc0238079007a004c01b8029003200cc1bc804f018a0c0c2478039046a0382010c019002601cc019804f005a0efc00b84a9004100b600c8013003f01b40394013800200a400c80590066) (q (ReplayFast.packedGroup 2 0x140008013093a01140a040018012000c00280010026004424e800b0436005c0c689d300120054002801104a6002c003800f1d1e0d5c0ee4007800600540048001000a0044129800b1d1e16fc31585450b86086c00b818d002601344e4880d000e003a005c01500320134006800b1c25003600180150032) (ReplayFast.packedGroup 1 0x6128c0018015000a0024008849d008a0004003801704362cd2003c0150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22525 : (runProg 6 (evenMask 217) (s22525,get4 s22525 0) p22525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h85 h89 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s22525 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1333,Z6917,Z1333,Z1333⟩,⟨Z2310,(R (R Z7351 u89 89) u123 123),Z2310,Z2310⟩,⟨Z3697,(R (R Z7736 u99 99) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u5 Z315 5),Z6238,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1549 96),Z6994,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2475 112),(R (R Z7439 u89 89) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4861⟩,⟨⟨(R Z617 u74 74),(R (R Z6488 u85 85) u123 123),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1859,(R (R Z7113 u85 85) u118 118),Z1859,Z1859⟩,⟨Z3075,(R Z7532 u99 99),Z3075,Z3075⟩,Z5241⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6793 u83 83),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7234 u74 74) u85 85) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3430,(R (R Z7635 u85 85) u89 89),Z3430,Z3430⟩,Z5603⟩⟩,⟨⟨⟨Z179,Z6040,Z179,Z179⟩,⟨Z1380,Z6936,Z1380,Z1380⟩,⟨Z2339,(R Z7372 u118 118),Z2339,Z2339⟩,⟨Z3764,(R Z7762 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z379,(R Z6304 u85 85),Z379,Z379⟩,⟨(R u96 Z1602 96),(R Z7017 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7461,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4981⟩,⟨⟨(R Z668 u69 69),(R (R Z6588 u99 99) u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1943,(R (R Z7140 u99 99) u118 118),Z1943,Z1943⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7560 u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5280⟩,⟨⟨(R u5 Z1056 5),(R Z6817 u83 83),(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2156,(R Z7265 u74 74),Z2156,Z2156⟩,⟨Z3501,(R (R Z7653 u85 85) u99 99),Z3501,Z3501⟩,Z5683⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z6094 u123 123),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1432 32),Z6956,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2376 112),Z7401,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3857,(R Z7798 u118 118),Z3857,Z3857⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6366 u99 99),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1652 96),(R Z7055 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2795,(R (R Z7492 u83 83) u99 99),Z2795,Z2795⟩,Z5068⟩,⟨⟨Z735,(R (R Z6696 u119 119) u123 123),Z735,Z735⟩,⟨Z1988,(R Z7187 u74 74),Z1988,Z1988⟩,⟨Z3264,(R (R Z7580 u83 83) u89 89),Z3264,Z3264⟩,Z5414⟩,⟨⟨Z1161,(R Z6846 u123 123),Z1161,Z1161⟩,⟨Z2205,(R Z7305 u123 123),Z2205,Z2205⟩,⟨Z3559,(R (R (R Z7678 u85 85) u118 118) u119 119),Z3559,Z3559⟩,Z5731⟩⟩,⟨⟨⟨Z287,(R Z6164 u123 123),Z287,Z287⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6975 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R Z7420 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3878⟩,⟨⟨Z550,(R Z6446 u83 83),Z550,Z550⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7090 u118 118),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2984,(R (R Z7510 u85 85) u123 123),Z2984,Z2984⟩,Z5148⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6729 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2044 48),(R (R Z7213 u74 74) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3341,(R (R (R Z7603 u83 83) u99 99) u123 123),Z3341,Z3341⟩,Z5540⟩,⟨⟨(R u96 Z1229 96),Z6887,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2259 48),(R Z7324 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3642,(R (R Z7698 u89 89) u99 99),Z3642,Z3642⟩,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5994 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6921 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2319,(R Z7357 u118 118),Z2319,Z2319⟩,⟨Z3704,(R Z7740 u99 99),Z3704,Z3704⟩⟩,⟨⟨Z335,(R Z6248 u85 85),Z335,Z335⟩,⟨(R u96 Z1559 96),(R Z6999 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2479 112),(R Z7444 u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4903⟩,⟨⟨Z622,(R (R Z6516 u89 89) u118 118),Z622,Z622⟩,⟨Z1871,(R (R Z7119 u89 89) u99 99),Z1871,Z1871⟩,⟨(R Z3101 u123 123),(R Z7538 u99 99),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z5253⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6801 u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2113,(R (R Z7240 u74 74) u89 89),Z2113,Z2113⟩,⟨Z3439,(R (R Z7640 u85 85) u89 89),Z3439,Z3439⟩,Z5649⟩⟩,⟨⟨⟨Z184,(R Z6050 u83 83),Z184,Z184⟩,⟨(R (R Z1409 u89 89) u123 123),Z6943,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2343,(R Z7379 u119 119),Z2343,Z2343⟩,⟨Z3823,Z7767,Z3823,Z3823⟩⟩,⟨⟨Z386,Z6318,Z386,Z386⟩,⟨(R u32 Z1629 32),Z7021,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u115 Z2664 115) 116),(R Z7466 u123 123),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩,Z5001⟩,⟨⟨Z676,Z6602,Z676,Z676⟩,⟨Z1954,(R Z7147 u118 118),Z1954,Z1954⟩,⟨Z3182,(R Z7566 u123 123),Z3182,Z3182⟩,Z5302⟩,⟨⟨Z1114,(R Z6821 u85 85),Z1114,Z1114⟩,⟨Z2165,(R (R Z7270 u74 74) u123 123),Z2165,Z2165⟩,⟨Z3510,(R (R (R Z7658 u85 85) u99 99) u123 123),Z3510,Z3510⟩,Z5692⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z6122 u85 85),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1452 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R Z7406 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3861,(R (R Z7810 u118 118) u123 123),Z3861,Z3861⟩⟩,⟨⟨Z519,(R (R Z6402 u83 83) u85 85),Z519,Z519⟩,⟨(R u96 Z1656 96),Z7068,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7497 u83 83) u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z5078⟩,⟨⟨Z748,Z6713,Z748,Z748⟩,⟨Z1994,(R Z7194 u74 74),Z1994,Z1994⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7588 u83 83) u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5501⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6856,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2236 u99 99) u123 123),Z7310,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3575,(R (R Z7685 u85 85) u123 123),Z3575,Z3575⟩,Z5745⟩⟩,⟨⟨⟨Z291,(R Z6178 u74 74),Z291,Z291⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6981 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2436 112),(R Z7424 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4751⟩,⟨⟨(R Z563 u67 67),(R Z6454 u85 85),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7096 u83 83) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7514 u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5184⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6743 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2050 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3363,(R Z7609 u83 83),Z3363,Z3363⟩,Z5563⟩,⟨⟨(R u96 Z1242 96),Z6891,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2273 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3649,(R (R Z7708 u89 89) u119 119),Z3649,Z3649⟩,Z5862⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6012 u118 118),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1360,(R Z6928 u119 119),Z1360,Z1360⟩,⟨Z2328,Z7361,Z2328,Z2328⟩,⟨Z3733,Z7745,Z3733,Z3733⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z6274 u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),(R (R Z7005 u99 99) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),(R Z7449 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4911⟩,⟨⟨Z634,(R Z6532 u89 89),Z634,Z634⟩,⟨Z1899,(R Z7128 u99 99),Z1899,Z1899⟩,⟨Z3115,Z7543,Z3115,Z3115⟩,Z5261⟩,⟨⟨Z997,(R (R Z6806 u83 83) u85 85),Z997,Z997⟩,⟨(R Z2131 u97 97),(R Z7249 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3460,(R Z7644 u85 85),Z3460,Z3460⟩,Z5658⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6064,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1414 32),(R Z6947 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2351 48),(R Z7389 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3829,(R Z7773 u99 99),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z443 65),(R Z6336 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1644 96),(R Z7031 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2674 116),(R Z7480 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z5016⟩,⟨⟨Z680,(R Z6634 u118 118),Z680,Z680⟩,⟨Z1963,(R (R Z7163 u118 118) u119 119),Z1963,Z1963⟩,⟨(R Z3210 u118 118),(R (R Z7570 u83 83) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5306⟩,⟨⟨(R Z1142 u85 85),(R Z6826 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2176,(R (R Z7286 u74 74) u118 118),Z2176,Z2176⟩,⟨Z3521,(R Z7664 u85 85),Z3521,Z3521⟩,Z5702⟩⟩,⟨⟨⟨Z247,Z6132,Z247,Z247⟩,⟨Z1483,(R (R Z6966 u83 83) u118 118),Z1483,Z1483⟩,⟨(R u48 Z2403 48),Z7410,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3866,(R (R Z7823 u118 118) u119 119),Z3866,Z3866⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6414 u83 83) u99 99),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1723,(R Z7077 u118 118),Z1723,Z1723⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7501 u85 85) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5122⟩,⟨⟨Z765,(R Z6719 u85 85),Z765,Z765⟩,⟨Z2018,(R (R Z7203 u74 74) u85 85),Z2018,Z2018⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7593 u83 83) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5524⟩,⟨⟨(R u32 Z1206 32),Z6862,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7315 u118 118),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3614,(R Z7689 u89 89),Z3614,Z3614⟩,Z5785⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6194 u74 74),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1531 32),(R Z6985 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2458 48),(R (R Z7429 u85 85) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4774⟩,⟨⟨Z568,(R Z6464 u85 85),Z568,Z568⟩,⟨Z1820,(R (R Z7102 u83 83) u118 118),Z1820,Z1820⟩,⟨(R Z2998 u114 114),(R (R Z7520 u89 89) u123 123),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5192⟩,⟨⟨Z883,(R Z6766 u83 83),Z883,Z883⟩,⟨(R u112 Z2070 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3395,(R (R Z7616 u83 83) u123 123),Z3395,Z3395⟩,Z5574⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6899 u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),(R Z7336 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3656,(R (R Z7713 u89 89) u118 118),Z3656,Z3656⟩,Z5871⟩⟩⟩,⟨⟨⟨⟨Z161,Z6030,Z161,Z161⟩,⟨Z1374,Z6932,Z1374,Z1374⟩,⟨Z2334,(R Z7367 u99 99),Z2334,Z2334⟩,⟨Z3760,Z7751,Z3760,Z3760⟩⟩,⟨⟨Z356,(R Z6288 u123 123),Z356,Z356⟩,⟨(R u32 Z1580 32),Z7009,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7453 u99 99),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4927⟩,⟨⟨Z651,(R Z6552 u118 118),Z651,Z651⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7133 u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7550 u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5266⟩,⟨⟨Z1029,(R (R Z6813 u83 83) u118 118),Z1029,Z1029⟩,⟨Z2136,(R (R Z7255 u74 74) u123 123),Z2136,Z2136⟩,⟨Z3465,(R Z7649 u85 85),Z3465,Z3465⟩,Z5666⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6076,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1425 32),Z6951,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2363 48),(R Z7397 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3852,(R (R Z7788 u99 99) u118 118),Z3852,Z3852⟩⟩,⟨⟨Z471,(R Z6354 u85 85),Z471,Z471⟩,⟨(R u96 Z1648 96),(R (R Z7040 u74 74) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2749,(R Z7488 u123 123),Z2749,Z2749⟩,Z5053⟩,⟨⟨Z697,(R Z6680 u118 118),Z697,Z697⟩,⟨(R Z1976 u118 118),(R (R Z7168 u119 119) u123 123),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3228,(R (R (R Z7576 u83 83) u85 85) u123 123),Z3228,Z3228⟩,Z5353⟩,⟨⟨Z1148,(R (R Z6837 u89 89) u123 123),Z1148,Z1148⟩,⟨(R Z2188 u74 74),Z7297,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3542,(R (R Z7669 u85 85) u119 119),Z3542,Z3542⟩,Z5712⟩⟩,⟨⟨⟨Z261,Z6142,Z261,Z261⟩,⟨Z1490,(R (R Z6971 u85 85) u89 89),Z1490,Z1490⟩,⟨(R u48 Z2410 48),(R (R Z7414 u83 83) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3874,(R (R Z7843 u118 118) u119 119),Z3874,Z3874⟩⟩,⟨⟨Z541,(R (R Z6432 u83 83) u118 118),Z541,Z541⟩,⟨Z1749,(R Z7083 u85 85),Z1749,Z1749⟩,⟨Z2959,(R Z7505 u85 85),Z2959,Z2959⟩,Z5143⟩,⟨⟨Z773,Z6723,Z773,Z773⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7207 u74 74),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3333,(R (R Z7597 u83 83) u99 99),Z3333,Z3333⟩,Z5534⟩,⟨⟨(R u32 Z1216 32),(R Z6881 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2249 48),(R (R Z7320 u83 83) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3618,(R Z7694 u89 89),Z3618,Z3618⟩,Z5830⟩⟩,⟨⟨⟨Z300,(R (R Z6214 u74 74) u118 118),Z300,Z300⟩,⟨(R u32 Z1535 32),(R (R Z6990 u89 89) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),(R Z7434 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4839⟩,⟨⟨Z600,(R (R Z6476 u85 85) u118 118),Z600,Z600⟩,⟨(R Z1844 u52 52),(R Z7108 u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3018,(R Z7527 u119 119),Z3018,Z3018⟩,Z5211⟩,⟨⟨Z923,(R Z6780 u83 83),Z923,Z923⟩,⟨Z2083,(R (R (R Z7229 u74 74) u85 85) u99 99),Z2083,Z2083⟩,⟨Z3418,(R Z7631 u83 83),Z3418,Z3418⟩,Z5583⟩,⟨⟨Z1315,(R (R Z6906 u74 74) u89 89),Z1315,Z1315⟩,⟨Z2292,(R Z7342 u85 85),Z2292,Z2292⟩,⟨Z3675,(R (R (R Z7725 u89 89) u118 118) u123 123),Z3675,Z3675⟩,Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R Z5982 u85 85),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1348,Z6918,Z1348,Z1348⟩,⟨Z2312,(R Z7353 u99 99),Z2312,Z2312⟩,⟨Z3699,(R (R Z7737 u99 99) u119 119),Z3699,Z3699⟩⟩,⟨⟨(R u5 Z316 5),Z6240,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1556 96),(R Z6996 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2476 112),(R (R Z7440 u89 89) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4862⟩,⟨⟨Z618,(R Z6492 u85 85),Z618,Z618⟩,⟨(R u116 Z1860 116),(R Z7115 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z3077 u52 52),(R (R Z7534 u99 99) u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5242⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6794 u85 85),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7235 u74 74) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3433,(R (R Z7636 u85 85) u89 89),Z3433,Z3433⟩,Z5638⟩⟩,⟨⟨⟨Z180,Z6042,Z180,Z180⟩,⟨Z1382,Z6939,Z1382,Z1382⟩,⟨Z2340,Z7374,Z2340,Z2340⟩,⟨Z3813,(R Z7763 u119 119),Z3813,Z3813⟩⟩,⟨⟨Z380,(R Z6308 u89 89),Z380,Z380⟩,⟨(R u96 Z1603 96),(R Z7018 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7463 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z4985⟩,⟨⟨(R Z669 u69 69),(R (R Z6596 u99 99) u123 123),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1946,(R (R Z7141 u99 99) u119 119),Z1946,Z1946⟩,⟨Z3158,(R Z7561 u119 119),Z3158,Z3158⟩,Z5293⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6818 u85 85) u89 89),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2159,(R (R Z7267 u74 74) u118 118),Z2159,Z2159⟩,⟨Z3503,(R (R (R Z7655 u85 85) u99 99) u118 118),Z3503,Z3503⟩,Z5684⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z6100,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1446 96),(R Z6957 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),(R Z7402 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3858,Z7800,Z3858,Z3858⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6370,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1653 96),(R Z7056 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2796,(R Z7493 u83 83),Z2796,Z2796⟩,Z5069⟩,⟨⟨Z737,(R Z6700 u119 119),Z737,Z737⟩,⟨Z1989,(R Z7188 u74 74),Z1989,Z1989⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7581 u83 83) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5417⟩,⟨⟨Z1164,Z6847,Z1164,Z1164⟩,⟨Z2209,(R Z7307 u83 83),Z2209,Z2209⟩,⟨Z3560,(R (R Z7679 u85 85) u118 118),Z3560,Z3560⟩,Z5733⟩⟩,⟨⟨⟨Z288,Z6168,Z288,Z288⟩,⟨(R Z1515 u89 89),(R (R Z6977 u85 85) u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2433 112),(R (R Z7421 u83 83) u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3879⟩,⟨⟨Z551,(R Z6448 u83 83),Z551,Z551⟩,⟨(R (R Z1761 u97 97) u114 114),Z7092,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2985,(R Z7511 u85 85),Z2985,Z2985⟩,Z5152⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6730,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2045 48),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3351,(R (R Z7604 u83 83) u99 99),Z3351,Z3351⟩,Z5541⟩,⟨⟨(R u96 Z1235 96),(R Z6888 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2260 48),(R Z7325 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3644,(R (R (R Z7700 u89 89) u99 99) u118 118),Z3644,Z3644⟩,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5996 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6922,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2320,(R Z7358 u119 119),Z2320,Z2320⟩,⟨Z3706,Z7741,Z3706,Z3706⟩⟩,⟨⟨Z346,(R Z6252 u89 89),Z346,Z346⟩,⟨(R u96 Z1560 96),Z7000,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2480 112),Z7445,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4904⟩,⟨⟨Z628,(R (R Z6520 u89 89) u119 119),Z628,Z628⟩,⟨(R u5 Z1875 5),(R Z7121 u89 89),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z3105,Z7539,Z3105,Z3105⟩,Z5257⟩,⟨⟨Z989,Z6803,Z989,Z989⟩,⟨Z2116,(R (R (R Z7243 u74 74) u89 89) u118 118),Z2116,Z2116⟩,⟨Z3451,(R (R (R Z7641 u85 85) u89 89) u123 123),Z3451,Z3451⟩,Z5652⟩⟩,⟨⟨⟨Z185,(R Z6054 u85 85),Z185,Z185⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6944 u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2344,(R Z7381 u123 123),Z2344,Z2344⟩,⟨Z3826,(R Z7768 u123 123),Z3826,Z3826⟩⟩,⟨⟨Z403,Z6322,Z403,Z403⟩,⟨(R u32 Z1633 32),(R (R Z7027 u118 118) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 Z2671 116),(R Z7469 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z5007⟩,⟨⟨Z677,(R Z6616 u119 119),Z677,Z677⟩,⟨Z1955,Z7149,Z1955,Z1955⟩,⟨Z3184,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3184,Z3184⟩,Z5303⟩,⟨⟨Z1121,(R Z6822 u85 85),Z1121,Z1121⟩,⟨Z2167,(R Z7271 u74 74),Z2167,Z2167⟩,⟨Z3512,(R (R Z7659 u85 85) u99 99),Z3512,Z3512⟩,Z5694⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z6124 u85 85),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1456 96),(R Z6961 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R Z7407 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3862,(R Z7811 u118 118),Z3862,Z3862⟩⟩,⟨⟨Z522,(R (R Z6404 u83 83) u85 85),Z522,Z522⟩,⟨(R u96 Z1657 96),(R Z7069 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7498 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z5083⟩,⟨⟨Z749,Z6715,Z749,Z749⟩,⟨Z1996,(R (R Z7197 u74 74) u118 118),Z1996,Z1996⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7589 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5505⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z6858 u118 118),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R Z2237 u99 99),(R Z7311 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3589,(R Z7686 u85 85),Z3589,Z3589⟩,Z5746⟩⟩,⟨⟨⟨Z292,(R Z6179 u74 74),Z292,Z292⟩,⟨(R u32 Z1520 32),(R Z6982 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2437 112),(R (R Z7425 u85 85) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4758⟩,⟨⟨(R Z564 u67 67),(R (R Z6458 u85 85) u99 99),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7097 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7515 u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5185⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6750 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2058 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3392,(R (R Z7610 u83 83) u123 123),Z3392,Z3392⟩,Z5564⟩,⟨⟨(R u96 Z1247 96),(R Z6892 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2274 112),(R Z7333 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3651,(R Z7709 u89 89),Z3651,Z3651⟩,Z5865⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6016 u119 119),Z141,Z141⟩,⟨Z1363,Z6929,Z1363,Z1363⟩,⟨Z2329,(R Z7362 u99 99),Z2329,Z2329⟩,⟨Z3742,(R Z7746 u123 123),Z3742,Z3742⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6280 u119 119),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z7006 u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2484 112),Z7450,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4916⟩,⟨⟨(R u5 Z638 5),(R Z6534 u99 99),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7129,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3121,(R Z7544 u123 123),Z3121,Z3121⟩,Z5263⟩,⟨⟨Z1001,(R (R Z6807 u83 83) u89 89),Z1001,Z1001⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7250 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3462,(R Z7645 u85 85),Z3462,Z3462⟩,Z5659⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6066 u99 99),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1419 32),(R Z6948 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),(R (R Z7390 u118 118) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3830,(R (R Z7774 u99 99) u123 123),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z447 65),(R Z6344 u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1645 96),(R Z7034 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7481 u118 118) u123 123),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z5042⟩,⟨⟨Z689,(R Z6640 u119 119),Z689,Z689⟩,⟨Z1968,(R Z7164 u118 118),Z1968,Z1968⟩,⟨Z3211,(R (R Z7571 u83 83) u85 85),Z3211,Z3211⟩,Z5309⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6827 u85 85) u123 123),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2179,Z7293,Z2179,Z2179⟩,⟨Z3525,(R (R Z7665 u85 85) u123 123),Z3525,Z3525⟩,Z5704⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z6136 u99 99),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1484,(R Z6968 u83 83),Z1484,Z1484⟩,⟨(R u48 Z2404 48),(R (R Z7411 u83 83) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3868,(R Z7824 u118 118),Z3868,Z3868⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6416 u83 83) u99 99),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u50 Z1724 50),Z7079,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2946,(R Z7502 u85 85),Z2946,Z2946⟩,Z5126⟩,⟨⟨Z766,(R Z6720 u89 89),Z766,Z766⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z7204 u74 74) u89 89),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3320,(R Z7594 u83 83),Z3320,Z3320⟩,Z5526⟩,⟨⟨(R u32 Z1209 32),(R Z6864 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z7316 u119 119),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3615,(R Z7690 u89 89),Z3615,Z3615⟩,Z5788⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6195 u74 74),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z6987 u89 89) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2461 48),(R Z7431 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4779⟩,⟨⟨Z588,(R Z6466 u85 85),Z588,Z588⟩,⟨Z1822,(R Z7104 u83 83),Z1822,Z1822⟩,⟨Z3005,(R Z7522 u99 99),Z3005,Z3005⟩,Z5197⟩,⟨⟨(R u50 Z898 50),(R Z6767 u85 85),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u112 Z2071 112),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3397,(R (R (R Z7623 u83 83) u118 118) u119 119),Z3397,Z3397⟩,Z5575⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6903 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2281 112),(R (R Z7338 u85 85) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3660,(R (R Z7716 u89 89) u123 123),Z3660,Z3660⟩,Z5872⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6034 u74 74),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1375,(R Z6933 u83 83),Z1375,Z1375⟩,⟨Z2335,(R (R Z7368 u99 99) u123 123),Z2335,Z2335⟩,⟨Z3761,(R Z7752 u123 123),Z3761,Z3761⟩⟩,⟨⟨Z359,Z6294,Z359,Z359⟩,⟨(R u32 Z1582 32),(R Z7011 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7456 u99 99) u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z4932⟩,⟨⟨Z657,(R Z6554 u119 119),Z657,Z657⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7134,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7551,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5267⟩,⟨⟨(R u116 Z1030 116),(R (R Z6814 u83 83) u119 119),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2144,(R Z7256 u74 74),Z2144,Z2144⟩,⟨Z3467,(R (R Z7650 u85 85) u123 123),Z3467,Z3467⟩,Z5671⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6082 u118 118),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1426 32),Z6952,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2364 48),(R Z7398 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3854,(R (R (R Z7789 u99 99) u118 118) u123 123),Z3854,Z3854⟩⟩,⟨⟨Z472,(R Z6355 u85 85),Z472,Z472⟩,⟨(R u96 Z1649 96),(R (R Z7041 u74 74) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2750,(R (R Z7489 u83 83) u85 85),Z2750,Z2750⟩,Z5056⟩,⟨⟨(R Z720 u74 74),(R (R Z6684 u118 118) u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1977,(R (R Z7183 u74 74) u118 118),Z1977,Z1977⟩,⟨Z3253,(R (R Z7577 u83 83) u85 85),Z3253,Z3253⟩,Z5362⟩,⟨⟨Z1149,Z6840,Z1149,Z1149⟩,⟨Z2189,Z7299,Z2189,Z2189⟩,⟨Z3553,(R Z7670 u85 85),Z3553,Z3553⟩,Z5720⟩⟩,⟨⟨⟨Z262,Z6144,Z262,Z262⟩,⟨Z1502,(R Z6972 u85 85),Z1502,Z1502⟩,⟨(R u48 Z2411 48),(R Z7415 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3875,(R (R Z7846 u118 118) u123 123),Z3875,Z3875⟩⟩,⟨⟨Z542,(R (R Z6436 u83 83) u119 119),Z542,Z542⟩,⟨Z1751,Z7085,Z1751,Z1751⟩,⟨(R u50 Z2960 50),(R (R Z7507 u85 85) u118 118),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z5145⟩,⟨⟨Z774,Z6724,Z774,Z774⟩,⟨(R u48 Z2035 48),(R Z7208 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3335,(R (R Z7598 u83 83) u99 99),Z3335,Z3335⟩,Z5537⟩,⟨⟨(R u32 Z1218 32),(R Z6883 u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2253 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3619,(R (R Z7695 u89 89) u123 123),Z3619,Z3619⟩,Z5831⟩⟩,⟨⟨⟨Z308,(R (R Z6220 u74 74) u119 119),Z308,Z308⟩,⟨(R u96 Z1546 96),(R Z6991 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2472 112),(R (R Z7435 u89 89) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4848⟩,⟨⟨(R Z612 u74 74),(R (R Z6480 u85 85) u119 119),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u116 Z1856 116),(R (R Z7109 u85 85) u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7529 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5217⟩,⟨⟨Z926,(R Z6781 u85 85),Z926,Z926⟩,⟨Z2084,(R (R Z7230 u74 74) u85 85),Z2084,Z2084⟩,⟨Z3424,(R (R Z7632 u83 83) u123 123),Z3424,Z3424⟩,Z5585⟩,⟨⟨Z1316,(R Z6909 u74 74),Z1316,Z1316⟩,⟨Z2295,(R Z7343 u89 89),Z2295,Z2295⟩,⟨Z3677,(R (R Z7726 u89 89) u118 118),Z3677,Z3677⟩,(R Z5964 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1351,(R Z6919 u83 83),Z1351,Z1351⟩,⟨Z2314,Z7354,Z2314,Z2314⟩,⟨Z3701,(R Z7738 u99 99),Z3701,Z3701⟩⟩,⟨⟨Z320,(R Z6244 u83 83),Z320,Z320⟩,⟨(R u96 Z1557 96),(R Z6997 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2477 112),(R (R Z7442 u89 89) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4863⟩,⟨⟨(R u5 Z620 5),(R Z6494 u89 89),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u116 Z1863 116),(R (R Z7116 u85 85) u123 123),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z3078 u52 52),(R (R Z7535 u99 99) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5247⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6795 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7236 u74 74) u85 85) u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3434,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3434,Z3434⟩,Z5640⟩⟩,⟨⟨⟨Z181,Z6046,Z181,Z181⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6941 u118 118),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2341,(R Z7375 u123 123),Z2341,Z2341⟩,⟨Z3820,(R (R Z7764 u119 119) u123 123),Z3820,Z3820⟩⟩,⟨⟨Z382,Z6310,Z382,Z382⟩,⟨(R u96 Z1607 96),Z7019,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R u115 Z2662 115) 116),(R Z7464 u119 119),(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩,Z4992⟩,⟨⟨(R Z670 u69 69),(R Z6598 u99 99),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1950,(R (R Z7143 u99 99) u123 123),Z1950,Z1950⟩,⟨Z3163,(R (R Z7562 u119 119) u123 123),Z3163,Z3163⟩,Z5298⟩,⟨⟨Z1095,(R Z6819 u85 85),Z1095,Z1095⟩,⟨Z2162,(R (R Z7268 u74 74) u119 119),Z2162,Z2162⟩,⟨Z3505,(R (R (R Z7656 u85 85) u99 99) u119 119),Z3505,Z3505⟩,Z5686⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z6104 u74 74),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1450 96),Z6958,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2385 112),Z7403,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3859,(R Z7801 u123 123),Z3859,Z3859⟩⟩,⟨⟨Z512,Z6374,Z512,Z512⟩,⟨(R u96 Z1654 96),Z7058,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2797,(R Z7494 u83 83),Z2797,Z2797⟩,Z5071⟩,⟨⟨Z739,(R Z6710 u123 123),Z739,Z739⟩,⟨Z1990,(R (R Z7189 u74 74) u83 83),Z1990,Z1990⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5453⟩,⟨⟨Z1167,(R Z6848 u99 99),Z1167,Z1167⟩,⟨Z2219,(R Z7308 u85 85),Z2219,Z2219⟩,⟨Z3561,(R (R (R Z7680 u85 85) u118 118) u123 123),Z3561,Z3561⟩,Z5743⟩⟩,⟨⟨⟨Z289,(R Z6172 u74 74),Z289,Z289⟩,⟨(R Z1516 u85 85),(R Z6979 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2434 112),(R Z7422 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3881⟩,⟨⟨(R Z559 u67 67),(R (R Z6450 u85 85) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7093 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2988,(R Z7512 u89 89),Z2988,Z2988⟩,Z5160⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2047 48),(R (R Z7217 u74 74) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3352,(R Z7605 u83 83),Z3352,Z3352⟩,Z5558⟩,⟨⟨(R u96 Z1238 96),(R Z6889 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2261 48),(R (R Z7327 u83 83) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3645,(R Z7705 u89 89),Z3645,Z3645⟩,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5997,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6924,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2326,Z7359,Z2326,Z2326⟩,⟨Z3708,(R Z7743 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z6254,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),(R Z7001 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2481 112),Z7446,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4909⟩,⟨⟨(R u5 Z632 5),(R Z6524 u89 89),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u5 Z1886 5),(R (R Z7123 u89 89) u118 118),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z3108,(R Z7541 u118 118),Z3108,Z3108⟩,Z5258⟩,⟨⟨Z992,(R Z6804 u123 123),Z992,Z992⟩,⟨Z2122,(R (R (R Z7246 u74 74) u89 89) u123 123),Z2122,Z2122⟩,⟨Z3452,(R (R Z7642 u85 85) u89 89),Z3452,Z3452⟩,Z5655⟩⟩,⟨⟨⟨Z186,(R Z6058 u89 89),Z186,Z186⟩,⟨(R (R Z1411 u83 83) u123 123),Z6945,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2345,Z7382,Z2345,Z2345⟩,⟨Z3827,(R Z7769 u99 99),Z3827,Z3827⟩⟩,⟨⟨Z404,Z6324,Z404,Z404⟩,⟨(R u32 Z1642 32),(R (R Z7029 u118 118) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2672 116),(R Z7470 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z5014⟩,⟨⟨Z678,(R Z6624 u123 123),Z678,Z678⟩,⟨Z1957,(R Z7153 u118 118),Z1957,Z1957⟩,⟨(R Z3205 u118 118),(R (R Z7568 u83 83) u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z5304⟩,⟨⟨Z1133,(R (R Z6824 u85 85) u118 118),Z1133,Z1133⟩,⟨Z2168,(R (R Z7273 u74 74) u118 118),Z2168,Z2168⟩,⟨Z3514,(R Z7660 u85 85),Z3514,Z3514⟩,Z5697⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6128 u89 89),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1466,(R Z6963 u83 83),Z1466,Z1466⟩,⟨(R u112 Z2390 112),Z7408,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3863,(R Z7815 u123 123),Z3863,Z3863⟩⟩,⟨⟨Z531,(R (R Z6408 u83 83) u89 89),Z531,Z531⟩,⟨(R u96 Z1658 96),(R Z7070 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2865 u52 52),(R (R Z7499 u83 83) u123 123),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z5097⟩,⟨⟨Z761,Z6716,Z761,Z761⟩,⟨Z2001,(R (R Z7198 u74 74) u119 119),Z2001,Z2001⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7590 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5508⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6860,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2238 u123 123),Z7312,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3595,(R (R Z7687 u85 85) u123 123),Z3595,Z3595⟩,Z5749⟩⟩,⟨⟨⟨Z293,(R Z6180 u74 74),Z293,Z293⟩,⟨(R u32 Z1522 32),(R (R Z6983 u89 89) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2453,(R Z7426 u85 85),Z2453,Z2453⟩,Z4763⟩,⟨⟨Z565,(R (R Z6460 u85 85) u99 99),Z565,Z565⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7098 u83 83) u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7517 u89 89) u118 118),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5186⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6752 u74 74) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2061 112),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3393,(R (R Z7613 u83 83) u118 118),Z3393,Z3393⟩,Z5565⟩,⟨⟨Z1255,Z6893,Z1255,Z1255⟩,⟨(R u112 Z2275 112),(R (R Z7334 u85 85) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3652,(R (R Z7710 u89 89) u123 123),Z3652,Z3652⟩,Z5868⟩⟩⟩,⟨⟨⟨⟨Z158,Z6020,Z158,Z158⟩,⟨Z1368,(R Z6930 u123 123),Z1368,Z1368⟩,⟨Z2332,(R (R Z7365 u99 99) u118 118),Z2332,Z2332⟩,⟨Z3756,Z7747,Z3756,Z3756⟩⟩,⟨⟨Z353,Z6284,Z353,Z353⟩,⟨(R u32 Z1577 32),(R (R Z7007 u99 99) u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2485 112),(R Z7451 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4924⟩,⟨⟨Z645,Z6538,Z645,Z645⟩,⟨(R (R Z1919 u69 69) u97 97),Z7130,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7547 u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5264⟩,⟨⟨(R Z1015 u52 52),(R (R Z6809 u83 83) u99 99),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7252 u74 74) u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3463,(R (R Z7647 u85 85) u118 118),Z3463,Z3463⟩,Z5661⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6070,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1420 32),Z6949,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R Z7391 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3831,(R (R Z7777 u99 99) u118 118),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z450 65),Z6348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1646 96),Z7035,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2745 50),(R Z7482 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z5043⟩,⟨⟨Z694,(R (R Z6674 u118 118) u119 119),Z694,Z694⟩,⟨(R Z1971 u118 118),(R (R Z7165 u118 118) u123 123),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3222,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3222,Z3222⟩,Z5312⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6831 u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2184 u74 74),(R Z7294 u83 83),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3528,(R Z7666 u85 85),Z3528,Z3528⟩,Z5706⟩⟩,⟨⟨⟨(R u5 Z251 5),Z6138,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1485,(R (R Z6969 u83 83) u123 123),Z1485,Z1485⟩,⟨(R u48 Z2405 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3869,(R (R Z7825 u118 118) u123 123),Z3869,Z3869⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6418 u83 83),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u50 Z1726 50),(R Z7080 u123 123),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 Z2957 50),(R (R Z7503 u85 85) u99 99),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z5127⟩,⟨⟨Z767,Z6721,Z767,Z767⟩,⟨(R Z2025 u99 99),(R Z7205 u74 74),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3328,(R (R Z7595 u83 83) u123 123),Z3328,Z3328⟩,Z5529⟩,⟨⟨(R u32 Z1212 32),(R Z6875 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2242,Z7317,Z2242,Z2242⟩,⟨Z3616,(R (R Z7692 u89 89) u118 118),Z3616,Z3616⟩,Z5813⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6198 u74 74) u99 99),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1533 32),(R (R Z6988 u89 89) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2463 48),(R (R Z7432 u85 85) u123 123),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4792⟩,⟨⟨Z590,(R Z6468 u85 85),Z590,Z590⟩,⟨Z1825,(R (R Z7105 u83 83) u123 123),Z1825,Z1825⟩,⟨Z3006,Z7523,Z3006,Z3006⟩,Z5198⟩,⟨⟨Z920,Z6769,Z920,Z920⟩,⟨(R u112 Z2074 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3399,(R (R Z7624 u83 83) u118 118),Z3399,Z3399⟩,Z5576⟩,⟨⟨Z1307,(R (R Z6904 u74 74) u83 83),Z1307,Z1307⟩,⟨(R u112 Z2285 112),(R Z7340 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3666,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3666,Z3666⟩,Z5954⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6036 u74 74),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1376,(R Z6934 u85 85),Z1376,Z1376⟩,⟨Z2336,(R Z7369 u99 99),Z2336,Z2336⟩,⟨Z3762,(R (R Z7759 u118 118) u119 119),Z3762,Z3762⟩⟩,⟨⟨Z377,(R Z6300 u83 83),Z377,Z377⟩,⟨(R u96 Z1599 96),Z7013,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7457 u99 99) u119 119),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4942⟩,⟨⟨(R Z665 u69 69),(R Z6570 u99 99),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1924,(R Z7135 u123 123),Z1924,Z1924⟩,⟨(R Z3155 u117 117),(R (R Z7557 u118 118) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5271⟩,⟨⟨(R u116 Z1031 116),(R Z6815 u83 83),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2145,(R (R Z7257 u74 74) u99 99),Z2145,Z2145⟩,⟨Z3498,(R Z7651 u85 85),Z3498,Z3498⟩,Z5679⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z6084 u118 118),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1430 32),(R Z6954 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2373,(R Z7399 u85 85),Z2373,Z2373⟩,⟨Z3855,(R (R Z7790 u99 99) u118 118),Z3855,Z3855⟩⟩,⟨⟨Z475,(R Z6356 u85 85),Z475,Z475⟩,⟨(R u96 Z1650 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2754,(R (R Z7490 u83 83) u89 89),Z2754,Z2754⟩,Z5058⟩,⟨⟨(R Z723 u74 74),(R Z6686 u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1978,(R (R Z7184 u74 74) u119 119),Z1978,Z1978⟩,⟨(R Z3260 u123 123),(R (R Z7578 u83 83) u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩,Z5368⟩,⟨⟨Z1155,Z6841,Z1155,Z1155⟩,⟨Z2203,(R Z7302 u118 118),Z2203,Z2203⟩,⟨Z3555,(R (R Z7671 u85 85) u123 123),Z3555,Z3555⟩,Z5727⟩⟩,⟨⟨⟨Z267,(R Z6156 u119 119),Z267,Z267⟩,⟨Z1508,(R (R Z6973 u85 85) u99 99),Z1508,Z1508⟩,⟨(R u112 Z2428 112),(R Z7416 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3876,(R Z7847 u118 118),Z3876,Z3876⟩⟩,⟨⟨Z545,(R Z6440 u83 83),Z545,Z545⟩,⟨Z1753,(R Z7086 u99 99),Z1753,Z1753⟩,⟨Z2962,(R (R Z7508 u85 85) u119 119),Z2962,Z2962⟩,Z5146⟩,⟨⟨Z775,(R Z6726 u118 118),Z775,Z775⟩,⟨(R u48 Z2038 48),(R (R Z7210 u74 74) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3337,(R (R (R Z7600 u83 83) u99 99) u118 118),Z3337,Z3337⟩,Z5538⟩,⟨⟨(R u32 Z1219 32),Z6885,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2254 48),(R Z7322 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3620,(R Z7696 u89 89),Z3620,Z3620⟩,Z5833⟩⟩,⟨⟨⟨Z310,(R Z6224 u74 74),Z310,Z310⟩,⟨(R u96 Z1547 96),(R Z6992 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2473 112),(R Z7436 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4854⟩,⟨⟨(R Z614 u74 74),(R Z6484 u85 85),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1857,(R Z7110 u85 85),Z1857,Z1857⟩,⟨(R (R Z3023 u51 51) u57 57),Z7530,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5224⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6785,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7231 u74 74) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3427,(R (R Z7633 u85 85) u89 89),Z3427,Z3427⟩,Z5586⟩,⟨⟨Z1317,(R (R Z6912 u74 74) u118 118),Z1317,Z1317⟩,⟨Z2301,(R Z7345 u89 89),Z2301,Z2301⟩,⟨Z3680,(R Z7733 u99 99),Z3680,Z3680⟩,Z5966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z5992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6920 u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2315,Z7355,Z2315,Z2315⟩,⟨Z3703,(R (R Z7739 u99 99) u123 123),Z3703,Z3703⟩⟩,⟨⟨Z334,(R Z6246 u85 85),Z334,Z334⟩,⟨(R u96 Z1558 96),Z6998,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2478 112),(R Z7443 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4900⟩,⟨⟨Z621,(R Z6502 u89 89),Z621,Z621⟩,⟨(R Z1866 u99 99),(R Z7118 u89 89),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z3092 116),(R (R Z7537 u99 99) u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5248⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6798,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2110,(R (R Z7238 u74 74) u89 89),Z2110,Z2110⟩,⟨Z3437,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3437,Z3437⟩,Z5641⟩⟩,⟨⟨⟨Z182,Z6048,Z182,Z182⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6942 u119 119),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2342,(R Z7378 u118 118),Z2342,Z2342⟩,⟨Z3821,(R Z7766 u123 123),Z3821,Z3821⟩⟩,⟨⟨Z383,(R Z6316 u99 99),Z383,Z383⟩,⟨(R u96 Z1608 96),(R Z7020 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R u115 Z2663 115) 116),Z7465,(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩,Z4996⟩,⟨⟨Z671,(R Z6600 u99 99),Z671,Z671⟩,⟨Z1951,(R Z7144 u99 99),Z1951,Z1951⟩,⟨Z3181,Z7565,Z3181,Z3181⟩,Z5299⟩,⟨⟨Z1105,(R (R Z6820 u85 85) u99 99),Z1105,Z1105⟩,⟨Z2164,(R Z7269 u74 74),Z2164,Z2164⟩,⟨Z3506,(R (R Z7657 u85 85) u99 99),Z3506,Z3506⟩,Z5687⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6120 u83 83),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1451 96),(R (R Z6959 u83 83) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),Z7404,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3860,(R Z7809 u118 118),Z3860,Z3860⟩⟩,⟨⟨Z518,(R Z6382 u118 118),Z518,Z518⟩,⟨(R u96 Z1655 96),(R Z7063 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2807,(R (R Z7496 u83 83) u118 118),Z2807,Z2807⟩,Z5072⟩,⟨⟨Z740,(R Z6712 u123 123),Z740,Z740⟩,⟨Z1993,(R (R Z7190 u74 74) u85 85),Z1993,Z1993⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7587 u83 83) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5459⟩,⟨⟨Z1172,(R (R Z6851 u99 99) u118 118),Z1172,Z1172⟩,⟨Z2228,(R Z7309 u89 89),Z2228,Z2228⟩,⟨Z3564,(R (R Z7681 u85 85) u118 118),Z3564,Z3564⟩,Z5744⟩⟩,⟨⟨⟨Z290,(R Z6176 u74 74),Z290,Z290⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6980 u85 85) u123 123),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2435 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4741⟩,⟨⟨(R Z560 u67 67),(R (R Z6452 u85 85) u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7095 u83 83) u85 85),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2991,(R (R Z7513 u89 89) u99 99),Z2991,Z2991⟩,Z5183⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6738,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2048 48),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3357,(R (R Z7607 u83 83) u118 118),Z3357,Z3357⟩,Z5560⟩,⟨⟨(R u96 Z1241 96),(R Z6890 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2269 112),(R (R Z7330 u83 83) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3647,(R (R Z7707 u89 89) u118 118),Z3647,Z3647⟩,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1359 u74 74),Z6925,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2327,(R Z7360 u123 123),Z2327,Z2327⟩,⟨Z3710,(R Z7744 u119 119),Z3710,Z3710⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z6262,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R (R Z7004 u99 99) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2482 112),(R Z7448 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4910⟩,⟨⟨(R u5 Z633 5),(R (R Z6528 u89 89) u123 123),(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7126 u89 89) u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3109,(R Z7542 u119 119),Z3109,Z3109⟩,Z5259⟩,⟨⟨Z995,Z6805,Z995,Z995⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7248 u74 74) u99 99),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3456,(R (R Z7643 u85 85) u99 99),Z3456,Z3456⟩,Z5657⟩⟩,⟨⟨⟨Z187,Z6062,Z187,Z187⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z6946 u83 83),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2349 48),(R (R Z7388 u118 118) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3828,(R (R Z7771 u99 99) u118 118),Z3828,Z3828⟩⟩,⟨⟨Z405,(R Z6330 u118 118),Z405,Z405⟩,⟨(R u96 Z1643 96),(R Z7030 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2673 116),Z7473,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z5015⟩,⟨⟨Z679,Z6628,Z679,Z679⟩,⟨Z1959,(R Z7154 u119 119),Z1959,Z1959⟩,⟨(R Z3208 u118 118),(R (R (R Z7569 u83 83) u85 85) u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5305⟩,⟨⟨Z1138,(R (R Z6825 u85 85) u119 119),Z1138,Z1138⟩,⟨Z2170,(R (R Z7284 u74 74) u118 118),Z2170,Z2170⟩,⟨Z3519,(R (R Z7662 u85 85) u118 118),Z3519,Z3519⟩,Z5701⟩⟩,⟨⟨⟨(R u5 Z218 5),Z6130,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨Z1479,(R Z6964 u83 83),Z1479,Z1479⟩,⟨(R u48 Z2402 48),(R Z7409 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3864,(R Z7817 u123 123),Z3864,Z3864⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6410 u83 83),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1712,(R Z7073 u99 99),Z1712,Z1712⟩,⟨(R Z2866 u52 52),(R Z7500 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z5121⟩,⟨⟨Z764,(R Z6718 u83 83),Z764,Z764⟩,⟨Z2007,(R (R Z7202 u74 74) u83 83),Z2007,Z2007⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7592 u83 83) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5521⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z6861 u123 123),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R Z2239 u99 99) u123 123),Z7313,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3613,(R (R Z7688 u89 89) u99 99),Z3613,Z3613⟩,Z5752⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6187 u74 74) u85 85),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1523 32),(R Z6984 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2457 48),(R Z7427 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4773⟩,⟨⟨Z567,(R Z6462 u85 85),Z567,Z567⟩,⟨Z1818,(R Z7099 u83 83),Z1818,Z1818⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7519 u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5189⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6763 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2067 112),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3394,(R (R Z7614 u83 83) u119 119),Z3394,Z3394⟩,Z5573⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6894,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),(R Z7335 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3654,(R Z7711 u89 89),Z3654,Z3654⟩,Z5870⟩⟩⟩,⟨⟨⟨⟨Z159,Z6026,Z159,Z159⟩,⟨Z1372,Z6931,Z1372,Z1372⟩,⟨Z2333,(R (R Z7366 u99 99) u119 119),Z2333,Z2333⟩,⟨Z3759,(R Z7749 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z354,(R Z6286 u123 123),Z354,Z354⟩,⟨(R u32 Z1578 32),(R Z7008 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2487 112),Z7452,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4926⟩,⟨⟨Z650,Z6542,Z650,Z650⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7132 u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7548 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5265⟩,⟨⟨(R u116 Z1028 116),(R Z6810 u83 83),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7253 u74 74) u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3464,(R (R Z7648 u85 85) u119 119),Z3464,Z3464⟩,Z5662⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6074,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1424 32),(R Z6950 u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2362 48),(R (R Z7393 u119 119) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3832,(R (R Z7778 u99 99) u119 119),Z3832,Z3832⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6353 u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1647 96),(R Z7038 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2748,(R (R Z7484 u119 119) u123 123),Z2748,Z2748⟩,Z5046⟩,⟨⟨Z695,(R (R Z6676 u118 118) u119 119),Z695,Z695⟩,⟨(R Z1974 u118 118),(R Z7166 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3223,(R (R Z7575 u83 83) u85 85),Z3223,Z3223⟩,Z5342⟩,⟨⟨(R Z1147 u118 118),(R (R Z6834 u89 89) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2185 u74 74),(R Z7296 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3533,(R (R Z7668 u85 85) u118 118),Z3533,Z3533⟩,Z5707⟩⟩,⟨⟨⟨(R u5 Z256 5),Z6140,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1486,(R Z6970 u83 83),Z1486,Z1486⟩,⟨(R u48 Z2408 48),(R Z7413 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3873,(R Z7826 u118 118),Z3873,Z3873⟩⟩,⟨⟨Z539,(R Z6420 u83 83),Z539,Z539⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7082 u83 83),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2958,(R Z7504 u85 85),Z2958,Z2958⟩,Z5137⟩,⟨⟨Z770,(R Z6722 u99 99),Z770,Z770⟩,⟨(R Z2027 u119 119),(R (R Z7206 u74 74) u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3331,(R Z7596 u83 83),Z3331,Z3331⟩,Z5533⟩,⟨⟨(R u32 Z1215 32),(R Z6877 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2248 48),(R Z7318 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3617,(R (R Z7693 u89 89) u119 119),Z3617,Z3617⟩,Z5816⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6200 u74 74) u99 99),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1534 32),(R Z6989 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2466 48),(R Z7433 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4828⟩,⟨⟨Z591,(R (R Z6474 u85 85) u118 118),Z591,Z591⟩,⟨Z1827,(R (R Z7107 u85 85) u89 89),Z1827,Z1827⟩,⟨Z3009,Z7524,Z3009,Z3009⟩,Z5203⟩,⟨⟨Z921,Z6779,Z921,Z921⟩,⟨(R u112 Z2076 112),(R (R Z7228 u74 74) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3412,(R (R (R Z7625 u83 83) u118 118) u123 123),Z3412,Z3412⟩,Z5580⟩,⟨⟨Z1313,(R (R Z6905 u74 74) u85 85),Z1313,Z1313⟩,⟨(R u112 Z2286 112),(R (R Z7341 u85 85) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3672,(R (R Z7724 u89 89) u118 118),Z3672,Z3672⟩,Z5956⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6038,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1377,(R Z6935 u89 89),Z1377,Z1377⟩,⟨Z2338,Z7370,Z2338,Z2338⟩,⟨Z3763,(R (R Z7761 u118 118) u123 123),Z3763,Z3763⟩⟩,⟨⟨Z378,(R Z6302 u85 85),Z378,Z378⟩,⟨(R u96 Z1600 96),(R Z7014 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7459 u99 99) u123 123),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z4945⟩,⟨⟨(R Z666 u69 69),(R Z6572 u99 99),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1937,Z7136,Z1937,Z1937⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7559 u118 118) u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5272⟩,⟨⟨(R Z1036 u83 83),(R (R Z6816 u83 83) u123 123),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2146,(R (R (R Z7260 u74 74) u99 99) u118 118),Z2146,Z2146⟩,⟨Z3500,(R (R Z7652 u85 85) u99 99),Z3500,Z3500⟩,Z5681⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z6092,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1431 32),(R Z6955 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2375 112),(R Z7400 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3856,(R (R Z7796 u99 99) u123 123),Z3856,Z3856⟩⟩,⟨⟨Z478,Z6362,Z478,Z478⟩,⟨(R u96 Z1651 96),Z7053,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2758 u53 53),(R Z7491 u83 83),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z5062⟩,⟨⟨Z724,(R Z6692 u119 119),Z724,Z724⟩,⟨Z1983,(R (R Z7186 u74 74) u123 123),Z1983,Z1983⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R (R Z7579 u83 83) u89 89) u99 99),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩,Z5375⟩,⟨⟨Z1160,(R Z6844 u119 119),Z1160,Z1160⟩,⟨Z2204,(R Z7303 u119 119),Z2204,Z2204⟩,⟨Z3557,(R Z7672 u85 85),Z3557,Z3557⟩,Z5730⟩⟩,⟨⟨⟨Z284,(R Z6162 u123 123),Z284,Z284⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6974 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2429 112),(R (R Z7418 u83 83) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3877,(R (R Z7848 u118 118) u123 123),Z3877,Z3877⟩⟩,⟨⟨Z548,(R (R Z6444 u83 83) u123 123),Z548,Z548⟩,⟨Z1756,Z7087,Z1756,Z1756⟩,⟨(R u50 Z2966 50),(R Z7509 u85 85),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z5147⟩,⟨⟨Z777,(R Z6727 u119 119),Z777,Z777⟩,⟨(R u48 Z2039 48),(R Z7212 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3339,(R (R (R Z7601 u83 83) u99 99) u119 119),Z3339,Z3339⟩,Z5539⟩,⟨⟨(R u32 Z1221 32),Z6886,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2255 48),(R (R Z7323 u83 83) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3632,(R (R Z7697 u89 89) u99 99),Z3632,Z3632⟩,Z5834⟩⟩,⟨⟨⟨(R u5 Z314 5),Z6236,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1548 96),Z6993,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2474 112),(R Z7437 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4859⟩,⟨⟨Z616,(R (R Z6486 u85 85) u123 123),Z616,Z616⟩,⟨(R u116 Z1858 116),(R Z7111 u85 85),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7531 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5230⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6789 u119 119),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7233 u74 74) u85 85) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3428,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3428,Z3428⟩,Z5597⟩,⟨⟨Z1327,(R (R Z6915 u74 74) u123 123),Z1327,Z1327⟩,⟨Z2306,(R (R Z7348 u89 89) u118 118),Z2306,Z2306⟩,⟨Z3688,(R Z7734 u99 99),Z3688,Z3688⟩,Z5974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22525 ok22525)
