import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s39617 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3424537) (lf 7748398204264028389396) (lf 1138821)) (node (lf 1342104577880981547) (lf 9150296715071022415900) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1753288) (lf 9372026966613175435342) (lf 1753288) (lf 1753288)) (node (lf 2105565) (lf 909805195020582920) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3539273) (lf 8781695098869074690074) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 9297942726354516951070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 135250735710216) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 1071967769371164680) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14362787998) (lf 3187075) (lf 9002920926362240368678) (lf 14362787998)) (node (lf 12819292327) (lf 9298113868637915480104) (lf 12819292327) (lf 12819292327)) (node (lf 134704470204565) (lf 1044923634168954900) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9224137725765430362124) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 9371783738148436525072) (lf 9224480033421971603530) (lf 12819095707)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 909820594022334506) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 8560054940210190172174) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4899151881) (lf 3473695) (lf 9224317874148572020756) (lf 4899151881)) (node (lf 33538124898341) (lf 6862972507520915324956) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874766045380) (lf 9372026973210245202010) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1876165) (lf 1098959680723648520) (lf 1876165) (lf 1876165))) (node (node (lf 1187857) (lf 3277139) (lf 9002758795676143108132) (lf 1187857)) (node (lf 16174686381) (lf 9297996769550045495326) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 909815644810723340) (lf 5436448785) (lf 5436448785)) (node (lf 139654017433774) (lf 5682236762817187397644) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1270064574955225115) (lf 3473791) (lf 7748515309948968140842) (lf 1270064574955225115)) (node (lf 12416622745) (lf 7527172396562072010796) (lf 12416622745) (lf 12416622745)) (node (lf 16577650899) (lf 1044923634571608090) (lf 16577650899) (lf 16577650899)) (node (lf 140204310421719) (lf 9224317869750525509644) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 160531650773029) (lf 9372062961325334003728) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819292335) (lf 9371846811632964010042) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1157560357318737988) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 9076707889463073259534) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 7453250302387237781643) (lf 3244331) (lf 7748380193164053757978) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 119860593516682) (lf 141303753916449) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803241) (lf 909817289648668680) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936845490254913676) (lf 3162467) (lf 7748542328248197529636) (lf 936845490254913676)) (node (lf 11363716799950966136852) (lf 9372080983420424912926) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1522266157846528083) (lf 747686058359308302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007283) (lf 6125012663782550487052) (lf 2007283) (lf 2007283))) (node (node (lf 981886983952621706) (lf 8043483056850111528976) (lf 9224317886243199926314) (lf 981886983952621706)) (node (lf 16845873339) (lf 9297996778346138517550) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1157532867380150308) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 6051225688587089690638) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154452519) (lf 7379508360984463310872) (lf 3154452519) (lf 3154452519)) (node (lf 1564857) (lf 9298239979323086733370) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 1157555961688080488) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 9224480000436622770190) (lf 1056881) (lf 1056881)))) (node (node (node (lf 86321394720901) (lf 3375425) (lf 8560172040397571784730) (lf 86321394720901)) (node (lf 131403519221927) (lf 9298140883638609985564) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432133) (lf 93469293232136) (lf 14027432133) (lf 14027432133)) (node (lf 16175112365) (lf 909820588183601160) (lf 16175112365) (lf 16175112365))) (node (node (lf 117108525670533) (lf 3482023) (lf 7453250308979743342630) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 9150404808059149271080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 1098966829294845966) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 9224110704167666089996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506572230797) (lf 7379472327789397770256) (lf 9076743947946906239044) (lf 121506572230797)) (node (lf 4094124077) (lf 8855419035764380090414) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 909818394999078950) (lf 67626341195803) (lf 67626341195803)) (node (lf 13946306041455445884986) (lf 8781388847497343172622) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 97318121824421) (lf 9371927857734559154200) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463857270853) (lf 9298239987019668127816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 747674506507681800) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 7748371182666264117268) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 13221601413) (lf 3277083) (lf 9224137730163476873236) (lf 13221601413)) (node (lf 1342130966965370923) (lf 6641584557038233780252) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57730333745221) (lf 9150566961834990714964) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 1098956382188716040) (lf 1777825) (lf 1777825))) (node (node (lf 5301985295) (lf 3260747) (lf 9003083049351756234778) (lf 5301985295)) (node (lf 3288719377) (lf 7822230222052832739358) (lf 3288719377) (lf 3288719377)) (node (lf 16040714443) (lf 725157614727577612) (lf 16040714443) (lf 16040714443)) (node (lf 69826438094895) (lf 1044950569250865160) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028833030774804) (lf 3309947) (lf 8781596026274342125606) (lf 10330573028833030774804)) (node (lf 8120639543) (lf 9371927866530652176424) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 1157560354097512468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975031351) (lf 8781532961585907662860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104910) (lf 9150485859658302554128) (lf 9224471030620763357266) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371900852629469298742) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1157555957527330858) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 9224137726864941989902) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 6272631660065350516762) (lf 40134926016521)) (node (lf 97318390292645) (lf 8043564128240474112028) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328519692063703115) (lf 9298276037806919712880) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15369543845) (lf 765696601867108360) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 3424597) (lf 7453250307880231714852) (lf 26939175854089)) (node (lf 12550856885) (lf 7600977379558972555294) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 1157555955514064908) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323012656) (lf 7748272099076415275020) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 102815008792731) (lf 6346364587667236257808) (lf 9076680883258471776298) (lf 102815008792731)) (node (lf 16711622809) (lf 8855364991469339918380) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1098966830100152346) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822294) (lf 9224443970540092112908) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 95119098552453) (lf 6346382606463792283672) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 8043708259921224646714) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1044946175029739594) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711701987074490430) (lf 9002956941965119864846) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217707533) (lf 3391789) (lf 9076545766473557393434) (lf 42334217707533)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 76974471086088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621449384) (lf 1107975676205760520) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 46732801155093) (lf 3309923) (lf 9224281854147646013476) (lf 46732801155093)) (node (lf 16443187381) (lf 7600842277067709333544) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 882794047180668942) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 7748326142271943819276) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237069845) (lf 6862900443329807499280) (lf 9076897056040585953322) (lf 51129237069845)) (node (lf 12819325099) (lf 7822347324439237607470) (lf 12819325099) (lf 12819325099)) (node (lf 14564368537) (lf 1044925284308811812) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 7453178238191565750286) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100067236446375) (lf 7379535382582227583000) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 9372080998813587701818) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1157562558757945448) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 7231817312605183361044) (lf 2105585) (lf 2105585)))) (node (node (node (lf 95118293049477) (lf 3506497) (lf 9224254827052323602458) (lf 95118293049477)) (node (lf 131403384971431) (lf 9372080982320913285148) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738445) (lf 141300398063624) (lf 14832738445) (lf 14832738445)) (node (lf 16980418765) (lf 1098971775351734280) (lf 16980418765) (lf 16980418765))) (node (node (lf 954848893111279748) (lf 3277173) (lf 9002776811174164250662) (lf 954848893111279748)) (node (lf 1396149973103861798) (lf 8855274917277769089064) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 64327672045637) (lf 1157562552718147598) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 7748380185467472363532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6936696433977169445004) (lf 7379481334988652527632) (lf 9224471022924181962820) (lf 6936696433977169445004)) (node (lf 4094074909) (lf 9298239972726016966702) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 945847189870624806) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140443) (lf 6272640660667535507470) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 128105521160359) (lf 6346391615862070296604) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 9372081006510169096264) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 945832893064773640) (lf 761937) (lf 761937)) (node (lf 3375377) (lf 9224110708565712601108) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 882795696851353733) (lf 3391773) (lf 7748542319452104507412) (lf 882795696851353733)) (node (lf 102816082649227) (lf 8043537106642709839900) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485861384) (lf 9372026969911710318676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2900074) (lf 738671705165299720) (lf 2900074) (lf 2900074))) (node (node (lf 113810124955787) (lf 3457357) (lf 9224470999834437779482) (lf 113810124955787)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 14966972559) (lf 725164211797442572) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735759) (lf 1126015363751493640) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14563877013) (lf 3416479) (lf 8781695105466144456742) (lf 14563877013)) (node (lf 3825541145) (lf 9298275998224501112872) (lf 3825541145) (lf 3825541145)) (node (lf 1540282755513507922) (lf 1157516374034399258) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 13798732086666477617206) (lf 8560199054298754662412) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 270361) (lf 7822338300747308433424) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1157562554597195818) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 8781532962685419290638) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11476770955) (lf 3162407) (lf 8560027925209495666714) (lf 11476770955)) (node (lf 95119232770189) (lf 7379508363183486566428) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486246157188972619) (lf 10805583880) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129453998121) (lf 1044919782924828680) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82208726765350394861289480) (lf 3318163) (lf 9002776810074652622884) (lf 82208726765350394861289480)) (node (lf 12483739828) (lf 8043735266125826129950) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 1125988426924900364) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 6124985642184786214924) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008776331) (lf 5829873768000938803216) (lf 8781559999676346351658) (lf 102815008776331)) (node (lf 34638576050203) (lf 9372080991117006307372) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 1125988427864424474) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 6272559595874242691086) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229502117) (lf 6862900447727854010392) (lf 125906229502117) (lf 125906229502117)) (node (lf 516145) (lf 8043735281518988918842) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1157560357721391178) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 9003056021156922195982) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1207006484530069517) (lf 3359023) (lf 7748398207562563272730) (lf 1207006484530069517)) (node (lf 61026049810447) (lf 8043681221830785957916) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432139) (lf 81366075211784) (lf 14027432139) (lf 14027432139)) (node (lf 8255299691) (lf 909818389160312840) (lf 8255299691) (lf 8255299691))) (node (node (lf 1243039680132513813) (lf 3309929) (lf 9076743930354720194596) (lf 1243039680132513813)) (node (lf 12148056213) (lf 8855220874082240544808) (lf 12148056213) (lf 12148056213)) (node (lf 119861130461395) (lf 945833992576573454) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 9224065668171392303116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127537679366701088780) (lf 6346436645261274316816) (lf 8560199085085080240196) (lf 85837127537679366701088780)) (node (lf 138001528610987) (lf 9298086850338686091310) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 1107975676944629796) (lf 1794139) (lf 1794139)) (node (lf 69827377979499) (lf 9002704740385986658318) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1384489) (lf 7600959361861928157208) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 9150512912042392404040) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1157560360539963508) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 8781343814799604269076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 6346382602072256233604) (lf 3195205) (lf 9002920919765170602010) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 8043537107742221467678) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330891) (lf 115459526115336) (lf 61029271330891) (lf 61029271330891)) (node (lf 138554573095116) (lf 945863679390810120) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12282224793) (lf 3252619) (lf 7748515307749944885286) (lf 12282224793)) (node (lf 16577405111) (lf 9371846801737359360040) (lf 16577405111) (lf 16577405111)) (node (lf 119311307530389) (lf 765700457271476244) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461493) (lf 9076545758776975998988) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 9371729694952907980816) (lf 9076743951245441122378) (lf 1302559)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 1071947978161569825) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578857179) (lf 8560036925811680657422) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8560118009301034123428) (lf 6862900449926877265948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840311429) (lf 9371900864724097204300) (lf 125907840311429) (lf 125907840311429)) (node (lf 106390194915959185433296928) (lf 1107962482066030600) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1677860873) (lf 3522845) (lf 9076707892761608142868) (lf 1677860873)) (node (lf 102266125508746) (lf 7379472334386467536924) (lf 102266125508746) (lf 102266125508746)) (node (lf 15638077641) (lf 9372026971011221946454) (lf 15638077641) (lf 15638077641)) (node (lf 16443580645) (lf 909808493555515400) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764490) (lf 3457359) (lf 7453232293481722200100) (lf 927828394321764490)) (node (lf 11879702673) (lf 7896044219945569435678) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 747686058225090572) (lf 7583965263) (lf 7583965263)) (node (lf 139654084813006) (lf 1099009158747635720) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 50029859676187) (lf 3539325) (lf 9224443984833743274022) (lf 50029859676187)) (node (lf 12416639145) (lf 7600842279266732589100) (lf 12416639145) (lf 12416639145)) (node (lf 1777879) (lf 1157532866709061658) (lf 1777879) (lf 1777879)) (node (lf 136905775538359) (lf 8560235083095773691916) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1319065) (lf 9371900831738748370960) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 8043681238323460374586) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1157552660737228868) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 7748542316153569624078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624270987) (lf 3506473) (lf 9224110711864247484442) (lf 13624270987)) (node (lf 97318390243469) (lf 9371765730346996776988) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 88521021857818) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621357445551554600) (lf 1125984577425457160) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015053) (lf 3473761) (lf 8560172045895129923620) (lf 97316511015053)) (node (lf 1482805) (lf 9298140884738121613342) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 725164211931660302) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 8559955859918876213260) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 837756402579759242) (lf 6862891436130552741904) (lf 8560235099588448108586) (lf 837756402579759242)) (node (lf 11585104751533025091610) (lf 7600896323561772761134) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 1157516374705487908) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 8781316789903305113614) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1026919682362613892) (lf 7379454317788934766616) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1056825) (lf 9150566947541339553850) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 1157559258746617938) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9076870019049658892302) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112709673787531) (lf 3424567) (lf 9076563780872066908186) (lf 112709673787531)) (node (lf 97318524510375) (lf 8043708243428550230044) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 88521021014024) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266859) (lf 1098969576328445960) (lf 8255266859) (lf 8255266859))) (node (node (lf 99516071190661) (lf 3309935) (lf 9076897052742051069988) (lf 99516071190661)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 1044923633766301710) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 7748371178268217606156) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 86322065875085) (lf 8043537100045640073232) (lf 9224281871739832057924) (lf 86322065875085)) (node (lf 16845856923) (lf 9298113871936450363438) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905995) (lf 765703206922960934) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 7231862345302922264590) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57728185999397) (lf 9298059816646293913624) (lf 57728185999397) (lf 57728185999397)) (node (lf 2105521) (lf 8855419050058031251528) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 639588113840177160) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7527046286980775231620) (lf 3342661) (lf 8781596019677272358938) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 8043555122140730982430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423588720623630) (lf 130852689133576) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138553767592108) (lf 1107993268392067080) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 12215107736) (lf 3408249) (lf 9224254833649393369126) (lf 12215107736)) (node (lf 16577454263) (lf 9150512894450206359592) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771141) (lf 909815645347594260) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618382004) (lf 8560054939110678544396) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613844549658) (lf 9371765723749927010320) (lf 9003083075740035301450) (lf 10551960982613844549658)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1157560355305472038) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663316666) (lf 9224119712466432475150) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1044936280432255140) (lf 7822131141761518780444) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1026937276964839556) (lf 9298140911126400680014) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105567) (lf 738668406630367240) (lf 2105567) (lf 2105567)) (node (lf 3293461) (lf 9076545763175022510100) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1130628) (lf 3490073) (lf 8560054943508725055508) (lf 1130628)) (node (lf 10994736881380318609451) (lf 9297870667660967264284) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1753294) (lf 9372062995410194464846) (lf 1753294) (lf 1753294)) (node (lf 1810593) (lf 945833992576417800) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3162443) (lf 9003056027753991962650) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 9371729702649489375262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448463) (lf 141303753916424) (lf 14027448463) (lf 14027448463)) (node (lf 69826572574767) (lf 1098989367538040840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 3219847) (lf 9076707902657212792870) (lf 1253401)) (node (lf 16577388711) (lf 9371900844932887904296) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 1157552657516003348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 7453367388276404027404) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14966579355) (lf 7527172381168909221904) (lf 9224416987425234813010) (lf 14966579355)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1157536166317735978) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084797) (lf 8781415869095107444750) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4899282953) (lf 3490079) (lf 9224443974938138624020) (lf 4899282953)) (node (lf 24741897609229) (lf 7379481341585722294300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 1125981278890524680) (lf 1876133) (lf 1876133))) (node (node (lf 9346855575561) (lf 3293523) (lf 9076545771971115532324) (lf 9346855575561)) (node (lf 11879653521) (lf 9371783745845017919518) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 945844441829752844) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834273307) (lf 3506559) (lf 8560172049193664806954) (lf 1270064576834273307)) (node (lf 16711622837) (lf 7822338316140471222316) (lf 16711622837) (lf 16711622837)) (node (lf 16577716439) (lf 1157552657918656538) (lf 16577716439) (lf 16577716439)) (node (lf 140204310421687) (lf 8781695091172493295628) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 160532187643941) (lf 9372080975723843518480) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819292319) (lf 7822338323837052616762) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1157562556342026308) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227967) (lf 9224281842053018107918) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1155085) (lf 3260715) (lf 8560036932408750424090) (lf 1155085)) (node (lf 11611185293) (lf 8043618171436002656284) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 137449759055994) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 945846087204503560) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3195235) (lf 8781559996377811468324) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 7527046293573482151976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 1157516373229092878) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 6272586616372495335436) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 9371648630159615164432) (lf 9224416965435002257450) (lf 1286173)) (node (lf 103916399583387) (lf 9371783754641110941742) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 909817295487451172) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 6125012664882062114830) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691323431) (lf 7822230218754297856024) (lf 3691323431) (lf 3691323431)) (node (lf 1564849) (lf 9372026955618059157562) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1099005863232700520) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 6051225691885624573972) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95117487743109) (lf 3408193) (lf 8781532969282489057306) (lf 95117487743109)) (node (lf 131403519221903) (lf 9371927859933582409756) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432077) (lf 141298653020168) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 945849385739436040) (lf 16980517069) (lf 16980517069))) (node (node (lf 117110136348821) (lf 3506545) (lf 7748398214159633039398) (lf 117110136348821)) (node (lf 1499191) (lf 9371765736944066543656) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1157559254183215118) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 6272640659568023879692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719730843) (lf 7600833256674315042832) (lf 9224317900536851087428) (lf 121508719730843)) (node (lf 4094124061) (lf 9298140893534214635566) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1157536166049300518) (lf 67626072694859) (lf 67626072694859)) (node (lf 13946297033705294348346) (lf 9002749776382260445198) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 101716168335525) (lf 9372026936926361485336) (lf 101716168335525) (lf 101716168335525)) (node (lf 178125984563269) (lf 9372026963314640552008) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 765688905285599240) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 8781388850795878055956) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 11074183301) (lf 3293467) (lf 7453367392674450538516) (lf 11074183301)) (node (lf 102816082665643) (lf 6862945485923151052828) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 9371927890719907987540) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 1107963581577674760) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3293515) (lf 9076870025646728658970) (lf 43433863667727)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 1157503178955145228) (lf 13893197967) (lf 13893197967)) (node (lf 13503584177088541573166) (lf 1071972167417741320) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10330573028833030774792) (lf 3342715) (lf 9002956955159259398182) (lf 10330573028833030774792)) (node (lf 3825639465) (lf 9150666016837537234984) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 1125988427461771284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537923154006) (lf 9076680866765797359628) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1318945) (lf 9298059812248247402512) (lf 9224480037820018114642) (lf 1318945)) (node (lf 4228341791) (lf 9298140897932261146678) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 1098971778372239402) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227422780) (lf 7453367389375915655182) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 7231862351899992031258) (lf 40134926082057)) (node (lf 97318390292621) (lf 8855220867485170778140) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486237360290627659) (lf 9372063014101892137072) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1908841) (lf 882790193923571720) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3473749) (lf 7748398213060121411620) (lf 44531361898505)) (node (lf 16308953269) (lf 7822338308443889827870) (lf 16308953269) (lf 16308953269)) (node (lf 14027448521) (lf 1098966829160628236) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 8559928838321111941132) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194837147) (lf 6420151563962208682000) (lf 9224254835848416624682) (lf 120407194837147)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1157559254988521498) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371822262) (lf 9224470992137856385036) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125905692598437) (lf 6862891440528599253016) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8855364999165921312826) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1157552661139882058) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889967) (lf 9076743918260092289038) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217805837) (lf 3457325) (lf 9224119719063502241818) (lf 42334217805837)) (node (lf 34637770743847) (lf 9371783744745506291740) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458444) (lf 141296639508488) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992018976014504) (lf 1125990074983677960) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801187861) (lf 3342691) (lf 8560235096289913225252) (lf 46732801187861)) (node (lf 12685058213) (lf 7822203205952626606120) (lf 12685058213) (lf 12685058213)) (node (lf 133605092925651) (lf 1157532865903755278) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056435) (lf 8781343810401557757964) (lf 2056435) (lf 2056435))) (node (node (lf 33537051025421) (lf 7379409277394614468624) (lf 9224471008630530801706) (lf 33537051025421)) (node (lf 12819325083) (lf 8043708253324154880046) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 1157552658589745188) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 7748326143371455447054) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11678318759) (lf 8043618169236979400728) (lf 11678318759) (lf 11678318759)) (node (lf 1548465) (lf 7822338331533634011208) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157559260625666158) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479093893) (lf 3522881) (lf 7748542322750639390746) (lf 112710479093893)) (node (lf 105015105904783) (lf 6346436652957855711262) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 111061479538696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418733) (lf 1107978974740693000) (lf 16980418733) (lf 16980418733))) (node (node (lf 954862087519273109) (lf 3309941) (lf 9076563787469136674854) (lf 954862087519273109)) (node (lf 11437512784544570728486) (lf 9150422822457658785832) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135043605) (lf 725164212334313492) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 8560036924712169029644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939732) (lf 7527055287578597376016) (lf 8560235117180634153034) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 9372026949020989390894) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 1157540564095877158) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067229403) (lf 7231871352502177021966) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128104984289445) (lf 6420178592157042720796) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 8043708269816829296716) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 1044912086343319560) (lf 729169) (lf 729169)) (node (lf 3408145) (lf 6272640663966070390804) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 122889) (lf 3440925) (lf 8560199058696801173524) (lf 122889)) (node (lf 837765199746654346) (lf 9150341751067296202780) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027399365) (lf 9298276022413756923988) (lf 14027399365) (lf 14027399365)) (node (lf 1990885) (lf 747678904554258440) (lf 1990885) (lf 1990885))) (node (node (lf 113811198697611) (lf 3490125) (lf 9224480007033692536858) (lf 113811198697611)) (node (lf 7583703057) (lf 7527109338470707314718) (lf 7583703057) (lf 7583703057)) (node (lf 16040714383) (lf 738678858970333196) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735727) (lf 1071984262045827080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972878685320454292) (lf 3441021) (lf 9003056034351061729318) (lf 972878685320454292)) (node (lf 8120639529) (lf 9372062974519473537064) (lf 8120639529) (lf 8120639529)) (node (lf 1540295950055702615) (lf 765700457674129434) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1684415537855774774) (lf 8781559983183671934988) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270353) (lf 9150503874056812068880) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 9372062982216054931510) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 909834887673495620) (lf 6241869909) (lf 6241869909)) (node (lf 16980549821) (lf 9002893891570336563214) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13624254603) (lf 3211559) (lf 8781388854094412939290) (lf 13624254603)) (node (lf 11611234469) (lf 8043591149838238384156) (lf 11611234469) (lf 11611234469)) (node (lf 120410416455883) (lf 88520082333708) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1071941381091704840) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3375457) (lf 9224137738959569895460) (lf 82209907429036952849072140)) (node (lf 16241836212) (lf 8043744273325080887326) (lf 16241836212) (lf 16241836212)) (node (lf 16174948557) (lf 1157562552583929868) (lf 16174948557) (lf 16174948557)) (node (lf 16175194289) (lf 6272559594774731063308) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194820747) (lf 6198808649475800924176) (lf 9002920928561263624234) (lf 120407194820747)) (node (lf 67624193450027) (lf 7379508373079091216430) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901717) (lf 1125984577896005658) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 7453151216593801478158) (lf 2039929) (lf 2039929))) (node (node (lf 810742502202318980) (lf 7379409281792660979736) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 499769) (lf 9150539925943575281722) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 1157562556744679498) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 9076842997451894620174) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1207006484530167821) (lf 3391797) (lf 8560054946807259938842) (lf 1207006484530167821)) (node (lf 34637770711055) (lf 7822338307344378200092) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 88520618311688) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 945847186716147720) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321931657349) (lf 3211631) (lf 9224317882944665042980) (lf 86321931657349)) (node (lf 16443154597) (lf 9150368779262130241576) (lf 16443154597) (lf 16443154597)) (node (lf 133055269994707) (lf 945844441963970574) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867061) (lf 6125057699778824273932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280084) (lf 6420223621556246741008) (lf 8781560013969997512772) (lf 85837127663781805736280084)) (node (lf 138001528610971) (lf 9371873826633658515502) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 1157560355171254308) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979483) (lf 9076491716680959082510) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 22542605918217) (lf 7822320290746845429784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515681) (lf 8043735289215570313288) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157562559563251828) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 9002704743684521541652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7526974222789667537028) (lf 3227973) (lf 9076707896060143026202) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 9150341752166807830558) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534031) (lf 141301337702408) (lf 52232104534031) (lf 52232104534031)) (node (lf 138554573095084) (lf 1044942872669356040) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14429708441) (lf 3277175) (lf 8560172046994641551398) (lf 14429708441)) (node (lf 12416639143) (lf 9150503887250951602216) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 1157518572655034388) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 9224119711366920847372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696870927) (lf 7379508356586416799760) (lf 9224317903835385970762) (lf 34636696870927)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139035) (lf 1071947979437228070) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578660539) (lf 8781397854696597929998) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1044931881915957412) (lf 7379409283991684235292) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1026937276964864197) (lf 9372026965513663807564) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827037) (lf 1125976880843948040) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 8560036929110215540756) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 2751602697) (lf 3359007) (lf 9224281845351552991252) (lf 2751602697)) (node (lf 102266259726474) (lf 7822194192156302082076) (lf 102266259726474) (lf 102266259726474)) (node (lf 15638143177) (lf 9372081014206750490710) (lf 15638143177) (lf 15638143177)) (node (lf 15638241477) (lf 945837291111350280) (lf 15638241477) (lf 15638241477))) (node (node (lf 927837190414786698) (lf 3162451) (lf 7748380198661611896868) (lf 927837190414786698)) (node (lf 16174686383) (lf 8043618172535514284062) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 747674512614801420) (lf 5436465169) (lf 5436465169)) (node (lf 139654084812974) (lf 1126030756914511880) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 50031738724379) (lf 3359103) (lf 9076897053841562697766) (lf 50031738724379)) (node (lf 12416639129) (lf 8855220876281263800364) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 909815645750247450) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672215) (lf 8781596011980690964492) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319057) (lf 9298140877041540218896) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 8855337977568157040698) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1157555959272161348) (lf 6241820749) (lf 6241820749)) (node (lf 69827243729007) (lf 8560199055398266290190) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11476885643) (lf 3522857) (lf 6272640667264605274138) (lf 11476885643)) (node (lf 11879686309) (lf 7379535384781250838556) (lf 11879686309) (lf 11879686309)) (node (lf 981897982156300426) (lf 93469293944874) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1621361843598065704) (lf 747687700647411720) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 936836693155233932) (lf 3490145) (lf 9002893903664964468772) (lf 936836693155233932)) (node (lf 33538661720085) (lf 9371927861033094037534) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948497) (lf 1157509776159227918) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691))) (node (node (lf 981871590655615114) (lf 7379400270195359711248) (lf 8781596028473365381162) (lf 981871590655615114)) (node (lf 94905178124558541550600218) (lf 8043618181331607306286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 765702107411333156) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 9002677718788222386190) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1026919682631049348) (lf 6862972505321892069400) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1056817) (lf 9298140900131284402234) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1157560358258262098) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 9224443971639603740686) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95118293049483) (lf 3391803) (lf 9224137733462011756570) (lf 95118293049483)) (node (lf 97318524510351) (lf 8043735265026314502172) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738507) (lf 90170758299656) (lf 14832738507) (lf 14832738507)) (node (lf 7181262891) (lf 1107976775717404680) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235077) (lf 3408241) (lf 9224471005331995918372) (lf 117108257235077)) (node (lf 103915996881045) (lf 7822230227550390878248) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 1157552657113350158) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768820) (lf 8560027917512914272268) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 103914386186389) (lf 9150341744470226436112) (lf 8560235113882099269700) (lf 103914386186389)) (node (lf 138001260044443) (lf 9371900848231422787630) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909905947) (lf 1157518573862993958) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243630651) (lf 7453223274187839537166) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 57727112224777) (lf 9371846792941266337816) (lf 57727112224777) (lf 57727112224777)) (node (lf 2105505) (lf 9150566955237920948296) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 666609712007053320) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 6272631656766815633428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7527046286980976582788) (lf 3424585) (lf 9002956948562189631514) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 6862972508620426952734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407095822) (lf 141303216979976) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1957999) (lf 1126007667169984520) (lf 1957999) (lf 1957999))) (node (node (lf 14362591384) (lf 3424633) (lf 7748542329347709157414) (lf 14362591384)) (node (lf 1499303) (lf 8043735271623384268840) (lf 1499303) (lf 1499303)) (node (lf 119311307415701) (lf 1157536164841340948) (lf 119311307415701) (lf 119311307415701)) (node (lf 9150688575524852891828) (lf 8781415867995595816972) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572614550798350) (lf 7379535378184181071888) (lf 9224444004624952574026) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 9150539922645040398388) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1157562554328760358) (lf 122610245001371) (lf 122610245001371)) (node (lf 1135045111048782010) (lf 7231889366900686536718) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1400875) (lf 7895918118056491204636) (lf 1400875) (lf 1400875)) (node (lf 14430101705) (lf 9371927887421373104206) (lf 14430101705) (lf 14430101705)) (node (lf 1826977) (lf 747675606019325960) (lf 1826977) (lf 1826977)) (node (lf 3326229) (lf 9224119715764967358484) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 10000375941) (lf 3522841) (lf 9002776801278559600660) (lf 10000375941)) (node (lf 1342130966160048171) (lf 9371657643955939688476) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 1044913185854963720) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3195211) (lf 9076843004048964386842) (lf 43433863553039)) (node (lf 3288719405) (lf 6862999530218191224862) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 137449758998536) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 1107996566926999560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 3244411) (lf 9224281855247157641254) (lf 31337759285257)) (node (lf 3825655861) (lf 8855419032465845207080) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 1157555956050935828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827109511223) (lf 7748515293456293724172) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122606218076303) (lf 7822320286348798918672) (lf 9076870056433054236754) (lf 122606218076303)) (node (lf 16980091037) (lf 9150485880549023481910) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 1157540564364312618) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 9002776797980024717326) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 9224470996535902896148) (lf 22541666230281)) (node (lf 11068316686594672508940) (lf 7527055294175667142684) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033081294923) (lf 9372063002007264231514) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 738675003700232200) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3342675) (lf 9224119724561060380708) (lf 26939175854093)) (node (lf 16174686377) (lf 7822320294045380313118) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157540562351046668) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913489) (lf 6124958620587021942796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270064576834289691) (lf 3539327) (lf 8781532978078582079530) (lf 1270064576834289691)) (node (lf 12416524441) (lf 9150503889449974857772) (lf 12416524441) (lf 12416524441)) (node (lf 1827031) (lf 1071945232335880218) (lf 1827031) (lf 1827031)) (node (lf 135805995245751) (lf 9003083041655174840332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 160532187676709) (lf 5829873772398985314328) (lf 160532187676709) (lf 160532187676709)) (node (lf 17114325175) (lf 8043699252721969889338) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 945866983227408458) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 8560235084195285319694) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 24740957921293) (lf 3309867) (lf 8781397861293667696666) (lf 24740957921293)) (node (lf 12684992653) (lf 8855274910680699322396) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921925) (lf 76968028635144) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 1071946878649925640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3228003) (lf 9002920925262728740900) (lf 29139004497941)) (node (lf 12416622757) (lf 8043555127638289121320) (lf 12416622757) (lf 12416622757)) (node (lf 185823505580115) (lf 765700456868823054) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 7231817308207136849932) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944730714125) (lf 6198817656675055681552) (lf 9003083058147849257002) (lf 15944730714125)) (node (lf 138001394393259) (lf 8855337970971087274030) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 1157536165915082788) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 6272586617472006963214) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1324087980348211239) (lf 7379517368183718068248) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564833) (lf 9298276008120105762874) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1157559260223012968) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 6125012668180596998164) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112709673787525) (lf 3440961) (lf 9002893898167406329882) (lf 112709673787525)) (node (lf 105015105904807) (lf 9298239962830412316700) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738501) (lf 107756703195144) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 1044928579017981960) (lf 16980517037) (lf 16980517037))) (node (node (lf 117110136283269) (lf 3539313) (lf 8560054953404329705510) (lf 117110136283269)) (node (lf 65424767508519) (lf 7379535391378320605224) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 1157560353694859278) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 7231871351402665394188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572181645) (lf 7822194185559232315408) (lf 9076870048736472842308) (lf 121506572181645)) (node (lf 8389107771) (lf 9371927869829187059758) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 945847186716147745) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946306040904549089338) (lf 9076536752677232869390) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 128104447402149) (lf 9372080980121890029592) (lf 128104447402149) (lf 128104447402149)) (node (lf 178126521434181) (lf 9298276015816687157320) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 882782497342062600) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 9002749779680795328532) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13221666949) (lf 3326235) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 96218878664843) (lf 7379454319987958022172) (lf 96218878664843) (lf 96218878664843)) (node (lf 12101532535098593321028) (lf 9150666041026793046100) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1712289) (lf 1125977980355592200) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3342667) (lf 9224443978236673507354) (lf 113811198713999)) (node (lf 3288702993) (lf 6863008537417445982238) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 725160913262510092) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666798638) (lf 1098993765584617480) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 9076743931454231822374) (lf 84628054252200188107194376)) (node (lf 3825639449) (lf 9298239969427482083368) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 738678859909857306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684415537923153974) (lf 9224254819355742208012) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 270367) (lf 9371846788543219826704) (lf 9224471046013926146158) (lf 270367)) (node (lf 8523341883) (lf 9371927874227233570870) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 1157559256062263338) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025498824769596) (lf 7748515294555805351950) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 9597722763) (lf 3309861) (lf 7453223280784909303834) (lf 9597722763)) (node (lf 11879686315) (lf 9371729701549977747484) (lf 11879686315) (lf 11879686315)) (node (lf 1486246156383649867) (lf 9372081028500401651824) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642313) (lf 909811792090447880) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 3539285) (lf 8560054952304818077732) (lf 26939175837705)) (node (lf 16308986037) (lf 8043699237328807100446) (lf 16308986037) (lf 16308986037)) (node (lf 16174948559) (lf 1157559254048997388) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 9002650696090946486284) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102814874558603) (lf 7379382255796850196496) (lf 7748542331546732412970) (lf 102814874558603)) (node (lf 67624059232299) (lf 8043735273822407524396) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901719) (lf 1107974029354909722) (lf 8120901719) (lf 8120901719)) (node (lf 1117028513516011702) (lf 6051198666989325418510) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 99517145063557) (lf 7379400274593406222360) (lf 99517145063557) (lf 99517145063557)) (node (lf 516157) (lf 9298086856935755857978) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157555959674814538) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824415) (lf 9224317870850037137422) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1206988891270283277) (lf 3506477) (lf 7231889373497756303386) (lf 1206988891270283277)) (node (lf 25841409253391) (lf 7527172387765978988572) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493409292) (lf 88520215609352) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117020815994978472) (lf 765703198936973320) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1243039678521868309) (lf 3178857) (lf 8781596025174830497828) (lf 1243039678521868309)) (node (lf 12685058197) (lf 7895990182247599030312) (lf 12685058197) (lf 12685058197)) (node (lf 133605361377491) (lf 909815644944941070) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990867) (lf 9002704739286475030540) (lf 1990867) (lf 1990867))) (node (node (lf 51129237069837) (lf 7526983229984559317008) (lf 9224480015829785559082) (lf 51129237069837)) (node (lf 16845889723) (lf 8855364992568851546158) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 1157555957124677668) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 8559982882616152113166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12215189671) (lf 9297996766251510611992) (lf 12215189671) (lf 12215189671)) (node (lf 1548449) (lf 9150503904843137646664) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 1157560360137310318) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 7748326146669990330388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552835717) (lf 3547567) (lf 8560199061995336056858) (lf 112711552835717)) (node (lf 131404458746027) (lf 6862945487022662680606) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 111059332055048) (lf 1695823) (lf 1695823)) (node (lf 15369609389) (lf 1125993373518610440) (lf 15369609389) (lf 15369609389))) (node (node (lf 954862087250813060) (lf 3342709) (lf 9224137740059081523238) (lf 954862087250813060)) (node (lf 12416639143) (lf 7600959370658021179432) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 747686058761961492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 8781397853597086302220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 8855220860888101011472) (lf 8781596046065551425610) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9298276001523035996206) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 1044926383820439590) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067229371) (lf 7453232281387094294542) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 128105521160357) (lf 6641539521041959993372) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 8043735291414593568844) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056857) (lf 1071933684510195720) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 7231871355800711905300) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 319497) (lf 3473693) (lf 8781559987581718446100) (lf 319497)) (node (lf 102266259734699) (lf 6420241642551826022428) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564270277) (lf 9372062998708729348180) (lf 14564270277) (lf 14564270277)) (node (lf 1982692) (lf 765693303332175880) (lf 1982692) (lf 1982692))) (node (node (lf 113811198828687) (lf 3539277) (lf 6272640672762163413028) (lf 113811198828687)) (node (lf 11879702701) (lf 7600896314765679738910) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 1157515273583230988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 1099005860212703240) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269787) (lf 3473789) (lf 9224416963235979001894) (lf 1269787)) (node (lf 8120639513) (lf 9372080988917983051816) (lf 8120639513) (lf 8120639513)) (node (lf 14564384979) (lf 1157518573057687578) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672243) (lf 9002920912068589207564) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1319071) (lf 8043708236831480463376) (lf 1319071) (lf 1319071)) (node (lf 8523341871) (lf 9372080996614564446262) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1157536168062566468) (lf 6241869901) (lf 6241869901)) (node (lf 16980353213) (lf 9076680867865308987406) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10403045515) (lf 3227943) (lf 9002749782979330211866) (lf 10403045515)) (node (lf 12684992683) (lf 6863008536317934354460) (lf 12684992683) (lf 12684992683)) (node (lf 113813212455051) (lf 141296773898254) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361844068098120) (lf 1098962979258581000) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 7453367401470543560740) (lf 82209907429036952849072136)) (node (lf 16241868980) (lf 8855419026968287068190) (lf 16241868980) (lf 16241868980)) (node (lf 14027432081) (lf 725160913396727822) (lf 14027432081) (lf 14027432081)) (node (lf 16175145169) (lf 7453151215494289850380) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073901723) (lf 6346382602065745772560) (lf 9076707904856236048426) (lf 120409073901723)) (node (lf 67624193450011) (lf 7822230230848925761582) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 1157562553523453978) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 7748299121773691174926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682631073957) (lf 8043492068447412797464) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 499761) (lf 9298113878533520130106) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 1157552661676752978) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 9224416950041839468558) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 86321394720907) (lf 3424565) (lf 8781415875692177211418) (lf 86321394720907)) (node (lf 61026049777679) (lf 8043699236229295472668) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849541) (lf 81372517662728) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960491) (lf 1044926379994693640) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339658901) (lf 3244399) (lf 9003083054849314373668) (lf 99516339658901)) (node (lf 16443154581) (lf 9297942731852075089960) (lf 16443154581) (lf 16443154581)) (node (lf 133055538430163) (lf 945833995731091470) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528305913909) (lf 6272631652368769122316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 7379454313390888255504) (lf 9002920942854914785348) (lf 85837127663781805736280076)) (node (lf 12550758555) (lf 8855392014166615818286) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978131) (lf 1125990077601628196) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827377979451) (lf 6125057700878335901710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112241189) (lf 8043681219631762702360) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105529) (lf 8855392028460266979400) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 9076491719979493965844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7527046280383705464964) (lf 3260741) (lf 9224281848650087874586) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 127554154201096) (lf 61028197556239) (lf 61028197556239)) (node (lf 131956697825452) (lf 1071964470836232200) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14429905049) (lf 3309943) (lf 8781532975879558823974) (lf 14429905049)) (node (lf 12819292327) (lf 9371864816135868874792) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 882794047583322132) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 7453250294686092181516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52228882915343) (lf 7822230214356251344912) (lf 8781695125257353756746) (lf 52228882915343)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1157555957258895398) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663513306) (lf 9002758783581515202574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1044936279962468516) (lf 7526983236581629083676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026932878649892996) (lf 9372062994310682837068) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827033) (lf 666610811518697480) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 8781397857995132813332) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 4899086345) (lf 3408159) (lf 8781596016378737475604) (lf 4899086345)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9150666044325327929434) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1044916484389896200) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837191354318991) (lf 3195219) (lf 8560036937906308562980) (lf 927837191354318991)) (node (lf 11879686313) (lf 8855274911780210950174) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1157516373094875148) (lf 5436448841) (lf 5436448841)) (node (lf 131957436039342) (lf 1108019656671526920) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 50031738740763) (lf 3383707) (lf 9224471006431507546150) (lf 50031738740763)) (node (lf 16711622839) (lf 9371729710346070769708) (lf 16711622839) (lf 16711622839)) (node (lf 16577650899) (lf 945844442769276954) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672183) (lf 9002956940865608237068) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 9371927853336512643088) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9150485882748046737466) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1098986072023400516) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 8781559984283183562766) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13624369291) (lf 3162411) (lf 7231871359099246788634) (lf 13624369291)) (node (lf 11879686285) (lf 7527109337371195686940) (lf 11879686285) (lf 11879686285)) (node (lf 113263389532298) (lf 141302814277665) (lf 113263389532298) (lf 113263389532298)) (node (lf 128108474212521) (lf 765702099425329160) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 9076680879959936892964) (lf 7674638256168252850316)) (node (lf 64324987297813) (lf 9298239963929923944478) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 738678859104550926) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 9224038646573628030988) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 7600761199080276983824) (lf 9002956957358282653738) (lf 981886983952629915)) (node (lf 12685107371) (lf 8855274920576303972398) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 1157518573728776228) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 9076464695083194810382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 9371927876426256826426) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1126015366369067090) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 9076897040647423164430) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112710479093899) (lf 3506491) (lf 7453367395972985421850) (lf 112710479093899)) (node (lf 131403519221931) (lf 8855419025868775440412) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793849485) (lf 91270269943816) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517093) (lf 1125991174495322120) (lf 16980517093) (lf 16980517093))) (node (node (lf 117110136316053) (lf 3441009) (lf 9224480012531250675748) (lf 117110136316053)) (node (lf 134702859460773) (lf 7379517376979811090472) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369429) (lf 1071945231530573838) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675405039931916340) (lf 9002749775282748817420) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 121506572230805) (lf 9371702673355143708688) (lf 8781596042767016542276) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 8855401021365870575662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626341195851) (lf 882796797234806822) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827243499579) (lf 7748371179367729233934) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89464347826477860678582280) (lf 7822338305145354944536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445588753034933305504) (lf 9298140907827865796680) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 693631310173929480) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171471) (lf 3457353) (lf 9076743924857162055706) (lf 1171471)) (node (lf 8781442908838841073806) (lf 8043564129339985739806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448523) (lf 134151224066056) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 945866977925742600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14362787992) (lf 3449251) (lf 8560199068592405823526) (lf 14362787992)) (node (lf 16577388711) (lf 8855392010868080934952) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 945844442366623764) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 9002776796880513089548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613844549646) (lf 8043618164838932889616) (lf 9076897073632771997770) (lf 10551960982613844549646)) (node (lf 12685058205) (lf 9372026952319524274228) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 882798996258062378) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052310303523002) (lf 7453250295785603809294) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 32438747504683) (lf 8043492070646436053020) (lf 32438747504683) (lf 32438747504683)) (node (lf 14362984648) (lf 9150666037728258162766) (lf 14362984648) (lf 14362984648)) (node (lf 1810649) (lf 765690004797243400) (lf 1810649) (lf 1810649)) (node (lf 3375385) (lf 7231889370199221420052) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 11074117765) (lf 3244315) (lf 9076563777573532024852) (lf 11074117765)) (node (lf 1342130966965354539) (lf 6346436651858344083484) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729796874309) (lf 8855419056655101018196) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105561) (lf 1071934784021839880) (lf 2105561) (lf 2105561))) (node (node (lf 3154370575) (lf 3244363) (lf 9224416956638909235226) (lf 3154370575)) (node (lf 3288719401) (lf 7379508364282998194206) (lf 3288719401) (lf 3288719401)) (node (lf 14966972619) (lf 141304022384648) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324271) (lf 1126010965704917000) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330428900450345582600) (lf 3277179) (lf 8560235097389424853030) (lf 10330428900450345582600)) (node (lf 3825655833) (lf 9150566937645734903848) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 1157559254585868308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440148023) (lf 8560172032700990390284) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579343) (lf 8043681215233716191248) (lf 9224444009022999085138) (lf 14966579343)) (node (lf 4228341815) (lf 9371846809433940754486) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 1157552658992398378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619388) (lf 9076563774274997141518) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 6125057707475405668378) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 7600842270470639566876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829979623499) (lf 9372081016405773746266) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443547813) (lf 747682203089190920) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3391829) (lf 7231889378995314442276) (lf 44531361898509)) (node (lf 16174686353) (lf 8043681222930297585694) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 1157552656979132428) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913457) (lf 7453124193896525578252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421711769739) (lf 6198790635077291409424) (lf 9002893906963499352106) (lf 87421711769739)) (node (lf 16711622825) (lf 8043708252224643252268) (lf 16711622825) (lf 16711622825)) (node (lf 2023639) (lf 1157555956453589018) (lf 2023639) (lf 2023639)) (node (lf 140204310192311) (lf 9076870017950147264524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 6198808653873847435288) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9298077849736501100602) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1157540566511796298) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186097745982) (lf 8781596013080202592270) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42333143965709) (lf 3326251) (lf 9002758790178584969242) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 9150422815860589019164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 88520081375240) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 1098968476816801800) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46731190542357) (lf 3260771) (lf 9076707901557701165092) (lf 46731190542357)) (node (lf 12416622741) (lf 7379481348182792060968) (lf 12416622741) (lf 12416622741)) (node (lf 185823505596499) (lf 1157518572252381198) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023667) (lf 7453178237092054122508) (lf 2023667) (lf 2023667))) (node (node (lf 33537051025429) (lf 6346391609265000529936) (lf 9224443987032766529578) (lf 33537051025429)) (node (lf 138001394393243) (lf 9150485876150976970798) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 1157540563961659428) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360888) (lf 7231817309306648477710) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100617059377319) (lf 9371765728147973521432) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 9372062984415078187066) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 1157560359734657128) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 6272586620770541846548) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 9076680874462378754074) (lf 112711552868493)) (node (lf 96218744414351) (lf 9372026939125384740892) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758931085) (lf 107762944606216) (lf 13758931085) (lf 13758931085)) (node (lf 16174915757) (lf 1071950177184858120) (lf 16174915757) (lf 16174915757))) (node (node (lf 810733705035423876) (lf 3178869) (lf 8781415882289246978086) (lf 810733705035423876)) (node (lf 65425170161703) (lf 8043618178033072422952) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 1125988427059118094) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 7453232280287582666764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121508719730837) (lf 6862972500923845558288) (lf 9224444001326417690692) (lf 121508719730837)) (node (lf 4094074925) (lf 9150666020136072118318) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 945847192018108454) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140467) (lf 9224110705267177717774) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 128104984289447) (lf 6198817663272125448220) (lf 128104984289447) (lf 128104984289447)) (node (lf 178126521466949) (lf 9372062992111659581512) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 909804095508938760) (lf 761945) (lf 761945)) (node (lf 3326221) (lf 9076536755975767752724) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 13221798021) (lf 3375389) (lf 9224254823753788719124) (lf 13221798021)) (node (lf 102815948431499) (lf 7822176177757792567324) (lf 102815948431499) (lf 102815948431499)) (node (lf 12101532535098593320968) (lf 9298239993616737894484) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445732885817342951584) (lf 693635708220506120) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938911371) (lf 3391821) (lf 9076897047244492931098) (lf 96217938911371)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 16040845519) (lf 1157506477490077708) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 1108000964973576200) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416393365) (lf 3391869) (lf 9224317884044176670758) (lf 12416393365)) (node (lf 8120639541) (lf 9372026945722454507560) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 1684412239320891446) (lf 7748542315054057996300) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 270365) (lf 7600977371862391160848) (lf 9224480053213180903534) (lf 270365)) (node (lf 4228309023) (lf 9150666024534118629430) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 1157560355573907498) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 8560172033800502018062) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10403029131) (lf 3326245) (lf 7748371185964799000602) (lf 10403029131)) (node (lf 103915460059301) (lf 6862999529118679597084) (lf 103915460059301) (lf 103915460059301)) (node (lf 1486246157188956235) (lf 9372081032898448162936) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528037642281) (lf 945840589646282760) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3359063) (lf 8781415881189735350308) (lf 44531361882121)) (node (lf 16308986039) (lf 8043708244528061857822) (lf 16308986039) (lf 16308986039)) (node (lf 14027448465) (lf 1157560353560641548) (lf 14027448465) (lf 14027448465)) (node (lf 16175194345) (lf 9224011624975863758860) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073885339) (lf 8043465042451602014224) (lf 8560199070791429079082) (lf 120409073885339)) (node (lf 67624059232283) (lf 9372026947921477763116) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 1125984577425514522) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371592886) (lf 6124985643284297842702) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 99517413499013) (lf 8043483061248158040088) (lf 99517413499013) (lf 99517413499013)) (node (lf 516153) (lf 9371873833230728282170) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 1157559258209747018) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 8781695092272004923406) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1207006483456327693) (lf 3522861) (lf 7453250302382673575962) (lf 1207006483456327693)) (node (lf 61026049810471) (lf 7822320292945868685340) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 141296773742600) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621220008) (lf 882796790993436680) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1243039680132481045) (lf 3211625) (lf 9002956954059747770404) (lf 1243039680132481045)) (node (lf 16443220149) (lf 8043564134837543878696) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970954121427) (lf 1157536164438687758) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 9076491715581447454732) (lf 2007157) (lf 2007157))) (node (node (lf 85835946946058649289785356) (lf 8043492064049366286352) (lf 7748542345840383574084) (lf 85835946946058649289785356)) (node (lf 105015911211163) (lf 9150512897748741242926) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1157559255659610148) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 8781343811501069385742) (lf 2056315) (lf 2056315))) (node (node (lf 12215238823) (lf 9371783742546483036184) (lf 12215238823) (lf 12215238823)) (node (lf 2105533) (lf 8855365006862502707272) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157562559160598638) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 8559982885914686996500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 8781559990880253329434) (lf 112711552966797)) (node (lf 131403384971407) (lf 7379454321087469649950) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806795) (lf 141300800765960) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980222125) (lf 909834881834975240) (lf 16980222125) (lf 16980222125))) (node (node (lf 954862087519248516) (lf 3211639) (lf 7453367402570055188518) (lf 954862087519248516)) (node (lf 1515703) (lf 9150485872852442087464) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632852) (lf 1157516373631746068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 9002758782482003574796) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615890572) (lf 9297942718657935556624) (lf 9002956974950468698186) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 9372062977818008420398) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 1157552658723962918) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067032763) (lf 7748380186566983991310) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 828759099802173604) (lf 6715326497336932417564) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125908377247941) (lf 9150539935839179931724) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056849) (lf 1098955282677071880) (lf 1056849) (lf 1056849)) (node (lf 3457297) (lf 7453232284685629177876) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 319503) (lf 3490077) (lf 9002920916466635718676) (lf 319503)) (node (lf 95669055742090) (lf 6862963500321660567580) (lf 95669055742090) (lf 95669055742090)) (node (lf 15638012101) (lf 9372081013107238862932) (lf 15638012101) (lf 15638012101)) (node (lf 1908965) (lf 882786895388639240) (lf 1908965) (lf 1908965))) (node (node (lf 783713206245908618) (lf 3359055) (lf 7231871364596804927524) (lf 783713206245908618)) (node (lf 11879702697) (lf 7822257243650597011486) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 747674506507853836) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 1126027458379579400) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437673631771) (lf 3506557) (lf 9003083055948826001446) (lf 32437673631771)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 882794047985975322) (lf 16577667287) (lf 16577667287)) (node (lf 136905775538391) (lf 9224281840953506480140) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1319069) (lf 8043735258429244735504) (lf 1319069) (lf 1319069)) (node (lf 8523341855) (lf 7822320309438543102010) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1044942876494856260) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 9224254820455253835790) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11476787339) (lf 3326247) (lf 9076536759274302636058) (lf 11476787339)) (node (lf 11611234445) (lf 8043600157037493141532) (lf 11611234445) (lf 11611234445)) (node (lf 120410282221707) (lf 88520619204628) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098088) (lf 1107970178647539720) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849055752) (lf 3440993) (lf 7748515306650433257508) (lf 82209907429036952849055752)) (node (lf 16241868982) (lf 9150566932148176764958) (lf 16241868982) (lf 16241868982)) (node (lf 16174948553) (lf 1157506477624295438) (lf 16174948553) (lf 16174948553)) (node (lf 16175145137) (lf 7748299120674179547148) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073868939) (lf 6420169578360718196752) (lf 9224281857446180896810) (lf 120409073868939)) (node (lf 67623924883483) (lf 9371756733043346669614) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 747687708901818404) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 8559955861018387841038) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1026915284316102788) (lf 6641584554839210524696) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 466993) (lf 8855419042361449857082) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1157555960211685458) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 9003083042754686468110) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 95117487743115) (lf 3359031) (lf 9002776804577094483994) (lf 95117487743115)) (node (lf 91277957943850287122137102) (lf 9150503880653881835548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 141297176444936) (lf 13758980293) (lf 13758980293)) (node (lf 8255266891) (lf 1071947978161569800) (lf 8255266891) (lf 8255266891))) (node (node (lf 117108525703317) (lf 3285391) (lf 9224443983734231646244) (lf 117108525703317)) (node (lf 101716973625493) (lf 9371729708147047514152) (lf 101716973625493) (lf 101716973625493)) (node (lf 133055538446547) (lf 1157540562485264398) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727329169461) (lf 7231862344203410636812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736230924) (lf 7527028265980833103888) (lf 9076707919149887209540) (lf 85837127663781805736230924)) (node (lf 16845856939) (lf 9150539919346505515054) (lf 16845856939) (lf 16845856939)) (node (lf 67626206978123) (lf 1157562554194542628) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732002875) (lf 6272631653468280750094) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1450145) (lf 9150539933640156676168) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 9224065672569438814228) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7527046286980976582794) (lf 3293509) (lf 8560235090792355086362) (lf 7527046286980976582794)) (node (lf 131404458745999) (lf 6862963501421172195358) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330831) (lf 141302814277640) (lf 61029271330831) (lf 61029271330831)) (node (lf 138554572898476) (lf 1098986069003108360) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14429905055) (lf 3375481) (lf 9002893904764476096550) (lf 14429905055)) (node (lf 1564855) (lf 8855364989270316662824) (lf 1564855) (lf 1564855)) (node (lf 117112149942421) (lf 1157532866306408468) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513076) (lf 7748398199865981878284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 52231030431771) (lf 9371756716550672252944) (lf 9224416983027188301898) (lf 52231030431771)) (node (lf 12685107357) (lf 8043681235024925491252) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 1157559255793827878) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663513274) (lf 9076545759876487626766) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1044936280432255142) (lf 7600770212876601507868) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1026937276696404100) (lf 9372081008709192351820) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827025) (lf 693632409685573640) (lf 1827025) (lf 1827025)) (node (lf 3277077) (lf 9002758786880050085908) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 2751668233) (lf 3440927) (lf 9076743921558627172372) (lf 2751668233)) (node (lf 26941055131685) (lf 9297933718055750565916) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 9298239996915272777818) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007269) (lf 1071938082556772360) (lf 2007269) (lf 2007269))) (node (node (lf 927837191354310794) (lf 3227987) (lf 8781397866791225835556) (lf 927837191354310794)) (node (lf 11879686289) (lf 9150422816960100646942) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 765700456734605324) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788145326) (lf 1126034055449444360) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1270046982769180699) (lf 3408255) (lf 7453367404769078444074) (lf 1270046982769180699)) (node (lf 12416622761) (lf 8043618180232095678508) (lf 12416622761) (lf 12416622761)) (node (lf 1761491) (lf 1157540563290570778) (lf 1761491) (lf 1761491)) (node (lf 136905775308983) (lf 9076743917160580661260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1315079681447624741) (lf 9372026932528314974224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 17114325179) (lf 9298059835337991585850) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1157559257807093828) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 9002920913168100835342) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13624500363) (lf 3195179) (lf 7453232287984164061210) (lf 13624500363)) (node (lf 103915460010125) (lf 7600896313666168111132) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860459298954) (lf 134151224172660) (lf 119860459298954) (lf 119860459298954)) (node (lf 136905372803273) (lf 882795691481792520) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936845490254913678) (lf 3539297) (lf 9224254832549881741348) (lf 936845490254913678)) (node (lf 11363716799950966136868) (lf 9372026940224896368670) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 1157515273717448718) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 6051225687487578062860) (lf 16443662547) (lf 16443662547))) (node (node (lf 981886983818403978) (lf 7822122127965194256400) (lf 9076743933653255077930) (lf 981886983818403978)) (node (lf 12685107355) (lf 9150422825756193669166) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 882795697723179044) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 9224038647673139658766) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 9371729699350954491928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564861) (lf 9150666026733141884986) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1157562557281550418) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 9224470993237368012814) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112711552835723) (lf 3350935) (lf 7748515301152875118618) (lf 112711552835723)) (node (lf 97318524477583) (lf 9150566931048665137180) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980237) (lf 141298384551944) (lf 13758980237) (lf 13758980237)) (node (lf 16175112397) (lf 882798990016725000) (lf 16175112397) (lf 16175112397))) (node (node (lf 99516339626117) (lf 3457393) (lf 7231889380094826070054) (lf 99516339626117)) (node (lf 134702322458773) (lf 8855256902879259574312) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995625029) (lf 1157555955648282638) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 9076536751577721241612) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 103914386186381) (lf 6420241635954756255760) (lf 9002956971651933814852) (lf 103914386186381)) (node (lf 4094124085) (lf 9150548926545760272430) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 1157532867514368038) (lf 52232909840411) (lf 52232909840411)) (node (lf 13946306041455445885018) (lf 8560027918612425900046) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 89464347826477860678565896) (lf 9298140881439586730008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1613893) (lf 9371927884122838220872) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 738667307118723080) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 7453223277486374420500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2080514063) (lf 3490121) (lf 9224317877447106904090) (lf 2080514063)) (node (lf 8781505959783715651726) (lf 8855220868584682405918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 141303619682312) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856929839) (lf 1044946171204288520) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117659959279768) (lf 3539321) (lf 8781559997477323096102) (lf 117659959279768)) (node (lf 2023607) (lf 9150539916047970631720) (lf 2023607) (lf 2023607)) (node (lf 121510330671253) (lf 1157540562887917588) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040562678857908) (lf 9076563773175485513740) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671579279) (lf 9297996761853464100880) (lf 9224471026222716846154) (lf 10671579279)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 1157532867782803498) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 7748398200965493506062) (lf 2072701) (lf 2072701))) (node (node (lf 58827026571307) (lf 8855148809891132719132) (lf 58827026571307) (lf 58827026571307)) (node (lf 1687752) (lf 9298239990318203011150) (lf 1687752) (lf 1687752)) (node (lf 1810641) (lf 882783596853706760) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 7453250299084138692628) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p39617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aea960c7c30f8e2e4c3e28b950c0e180436786d10a0e2e2295fc3710b4a1d0c3c688f9257b244448752bb8226271a95cc60b07b60f6403380c0a56f1b44299859d0e8613bc45388f8a5634ac41f352b58f8e1f24324520b8c22482c46052b387c24ac643c882f03494abe4168877916221da571c6cd0c290afe3e187c917221f1c5c9862d170e18bc571862b0f8a2e543dc83d907aa4ac43398671255e0fa45c486d10b3a07e40ce81a716e60dac18782bf0f1a215447e8912a5631f0c3e48b910f8e2e4c3168b870c56182c3038621084120163ee8804a557182c95552af8f861f1c5c987c9172218b45c392ad8c1618ac955c60708414aa66e48dab0ac636d2684cd090e6a340a953c11b0eb234d2952c42103f22e1c0158ae2a5470b440dd52a187c621be308886f253f2404460529d86aa0ac294dc8170fb6245c3c6528f8d924a3a94cc6cb06b20ada8e1c6270d82470a94bc03502814a561ac8138a52705fc09d51bb888e46ea948c60b0c0e0024210528f8f8a1f0c3ba85810f994a3628f8402a51700d40015289857a0692943c21d23414a163e487c50ce10e761ce813103114a0e320874c943f16642dd928086df0dbc1b28361143d0dbe50b836f14914a069318156a4ff0f1c2fc8188825b04b4001527d805e01d293dc19706ee0e641ee52798c3a06e293bc02f000549d61f485af08d549ce2d385a907f149c643183bca4df19548d0c61123420812268c4d109a61b242c5526d839e07ba92ed25d077949ae0d381f8a4d31b1c15a52678fba22fa932c7d711f5498e2f88811122222d2424c9111091229e48888a691771f6c45d85f0a4c30dbc92fc5a1044e11344268893917a224a92ec8611237247448d525ba1a6159486452599222214a92bc54b0e9549560929253913e201e4788806a4a3350469f83dca49f186c1fb524d869a0bd4925c6cb056d4926322874c992b0a741bd81a71927325464983dca48f0a741bd81a7048d35566aa8d5707b949160ab82c3102623f442a52438c2e1852920c37b053a0f7291fc3e9084148f66ac8d5b07b948ee16b81e3037133ce6788cf307b9473e21691cf040d48e6443889ea46f202c91ac8b1121148be1b8922ea4671eac398523186ae086a3d4c7bb0f5148be3de85a5077a055c431922d92222042915c7c10d5648a61de88df11c2219a913c4f709a9489644f922391e22412910c6270c29487e3638614a43b24744574897923a225a90dc2df0375230e4618610a4331f243e287c3180a1a0c5ff5217849e09546634ae98f921f1c5758ae50c5a2ba290ac7c70c0e1804367850d09d62f5a5e6c4471799484e23691bea41f05c409247d38fa6211a3e6c7cd0f8a1f0c365877706ae06f43e483d9078e1a6434d849304f1465e32d91958862473c10448378fa620da8c8c51f02012e3e005800296071f243e386310c662e3a462c7c90f861a62443c8f1110d1f363e287c30f9a1b2c3ba47d1841619ca3e6c7c50f8615443e6920f2422184c3bb83570fa22312420c84103421f3c41448c789c247ea462cdb71b3606f43e387c50c0e18041ec83d50c3e188c30b85031b9635340f88dc109c207545808aff098a1b4c45281a3105f1f4c41747d1837a0cac3e88d852322228632a91ae8fa30cac30086070c3e140c31181bd078e0f6413d85510f860f5430b81f1114236346bf919509c21f4458186871595228632a87d08407468c10147d18c22231446387cf0fa221044509197098a36342708d7ea4231b2c30a520f8c0217e43e68587241b18843e487c51769482e3e58825034948268ef883ca40f1384902c4c524070f9c900d1b9113547d63e487c523e91fd648087f4a3ff051409151fd8a1e131a451c8b1114547e68fc8610a3f7184426291f9918e47de46b88a0a3eb08cc33951f3882e191a8f8c01518f547be3e888a1098d47b60068002976b115c3384bb38f8e1f145d986d3176947ae0ea81a28f9b1f143e186c90afa1ddc1ab87cca3d3002400151e78192341a8f2c00b01dd478e0a280d0a3c3231c30851df920220928eec9010fc1476e8cf8886a3b3468c10351d7805a026a8eac443238d474e32986551b0547463178daaa3871f1c3e282d30ded46fe8df84308f9b0cac30a87cd238546ee21791bb07c5473e42291cd9162222a8e5cd4503aa36aa8e4cd4103aa36628e3d1bf085d471600491b28f9b06f41e383d904f6187c31086230c2e46dc3e69195234b19548d248339a9e07546e247cd87aa0f640de81f116161f346d091c51b3d1f361ea83d9037a07c458587c90f8a1f346c78dd11b8e1954127919715a22b5441e862d0da21f2c43783e48f9b2c2c3e191c51b1a1954127919715ae20fc38287cd106607128e2c7351b56361c32991a496171f243e387c316262c2c3418ad2a38718542a887c90f8a36246d6865b0c46185c6a68dc103aa184446088c50f961f3c4128887034210bc8e0c21d088619da8dfd1ab110d46f621783e72377220c8dcc90110dd46de3e387c30a421ca28dac7c90f862d845b28681086146ce0168002a363210410351af8c22468410451ad91e221028d5c7cf2353231430851a78a3e135a8d2d197234718448d0c841233f23c4462519d920620ca8cdc7c90f8609a434d5199849e19541045197849e08228cacd8703aa34f28c9c50f098146466db824f1ad5) (ReplayFast.packedGroup 6 0x1f143e183db07b20f1c018802d005e4cb413c927f16d62afc040899f00b2015c33b532f8f861f243ed89e30f8a30b43e38c2b0c0e18041ec83d5079e001c002800903de4b5494886490c32479e28682e11822479c5be532d8f8a1f0c3e48c2d0c0217e41e783c7006200b4017803319861f341ae858b19d22f0c995c75918414ca630d8646a64f1f243e1869aa64b064408680b72647200447e87eca64330440718b7ca63f15a4610481b8c3a191a3edc04326261f243e187c5185a1ee4001881b2622030c533818f0b4a0dc498388170fb6245c3c6931d8f8a1f0c3e48c2d0f8e30ac36886d3182203745be481ba626010c3e487c30c0217e41ed83d907aa0f3c1e38003006200b40178033262249fc5338abf262a4c6403780f51832171c40d81191842162c3e682fb04f2330c91e8b6b0d364c6e1288d7490371f143e187c9185a0dc42d2818f0f720f3c1e38155101e205c3ef87db1036245c0bc878907161d3c1ae8bc2a6331f143e187c9185a0dc42d2818f0f7218042fc838f2632055440788170fbe1f6c40d891702f21e242e0874f0b16308298cc38f0f861f1c3e48c2b06121f1461683710b4a1ee430085f9023230842c5874f0f9a1e24174890d123a215a98bc7c50f861f2461683710b4a0f6c93f8abf0f8e30ac3dc86010bf234ac671811902e630842c5874f0f9a1e246bb890d05f61f7c037885706120ba298ac7c30f920f6c93f8abf0f8a30b43e38c2b0c0e18042fc86cf0da21b4c6088b7d0a0e1b3428f810109ae0bec154858b17861f3408b8d10a627181c1ed83d5000a044a988c7c50f92017402d8676a4c7063c08c85c124c60552600c7c90f86182c30083db07b20f3c2358437007200f421a8c21017a05b493f8c01133e299c55f8083023232ea987c8bd10054c366bf8d9b049e357a985c03900054b6e31892daa6131f243e182750d354c1e1b88156a5831b4c96053058f921f1496fc61f0ce52bc63e487c315e218b496f4af18f921f0c5788be2a6070f641ea926aa56318bc95853018f921f1c5c952ff8be205ec97ed2f911654bee2f887ef900223f445b47d98fb21fba97cc91d10351f8609980028f97220c3e587e100a54bde01f8002a5eb1884979c00d07f14bc628f84d2a5df0434962815691df240c47752ed87b6073c07c808f25d902461ed840301f60244976c12724fd4bae3e5882503414ba63e387c325c54b9e17d82b2a5cb00bc93f52e38a4e1ca2970c0c1133d4b7e3198b0ea5bb189c0dc4af18c5e2bc296dc02918ed4b663e287c30f8e30bc3e48c2d0c16181c2108be90c5a009c63b52d78f8e1f143e18c2f0e0e306a96ac7c90f8e193c3e18c2b13c62c3c5f18633005631da8f3c6d323cd214e369836b05821d0c429891111f14b4e6d785631ba54b4630c8648a59f4abc1f152cb87ce4abe95781a28fbb1f743f952b383a635ba958c02518ed46c61ec83d503f11f3e3e791b0a48b1f1c3e286070c021bdc37c86bf0a09476e0c7924497eb49dc0b54bf38c160f6c1ec80c097e318743e487c703ca19225bcc86f07cd2306460861095eb18448ed842c83634aec5bc82b90f8a1f2433b821d0f861f1c5fa8bf717e6181c3008af50da22fc40d892850c26185c310850325621cd431691b71b424acc6a952b19a964ac46cc41b196f21f243e28677036219c257acb790f8a1f2433b87c30f8e2fd45f992cb034e06c457a862f0c9237125bcc7c50f921f0c3e38bf517ee2fcc5bc92bb0da64b2c966c6230ce14b2e3e287c90cee08746a792850c2e18846e28d9f0c5a18bc964c3e3258f4abc0d052bb8f921f1495d52c5902224443ff52bb8c3e19c2952c7c50f924a9295cc7d911bd4a9630b86708dff1f1c3e1872a8df31bfc30986f89727185c3234b91800e000a5c6c03100052e26061850c90771f7441d4b878a3e03f25b9c3fb020128e60028002938f00cc0014739807a000a15fc7d71002042a06bc05f000501be3e187c717261f145ca87c90f72182c3038601079e0f1c15f806f0c26188430b861f0e5630f46e38dc50e721b44369873717122dcc28680e501c6030c06e8a39056e271c2d2837101ae04343ff87d51022243c0ab81530f16010c08a874f06ba000c107803f12f311ac33b40d78f861f145ca87c7172601bc30b82bf0c3e37143688b890da62dcc31086070c02143406e89c70c46182c1ec83d5254901be15f87c30f8e2e4c3e48b910f8a2e543dc86070c0219cc3388ae300de179c2f585330a6e14ec5c48b87138e0fa428185050d9e035c51c83710f1a243c3ea92b911b625e414986ac80df2b8c3e487c50ce21f0c3e38b93172a1ee430386010bf201bc06192bb0d9e1b443698b8916e6140c06e80e308ae271c51c81910b4a0dc496287d51022243c0a9878b022a161c5c685670ad2369a962c7c30f8e2e4c18a81910ffe042295dc06f01860afc3e187c717261f245c887c5172a1ee430583db07b24aec51c818f0b4a0dc495f878d076e243c48b87d50fb6236c40b86ad02ae129c02180c112f14aee03787c90f8a19c433982bf0f861f1c5c98b910f724aec3a188fb0fae237495c897925870a4c25386aca5830dac3c652bb862a0c3c4e380d516e501be57187c90f8a19c433987c30c020f6c1e792c1257628e4037816ea5770afc3e187c717261f145ca87b90c0e0f6c1ea92bf062a)) (q (ReplayFast.packedGroup 6 0x1f1461685a5031e01643ea88110b8e1b3c0529307008e06c41848c110c0e01bc91f40a58f921f0c1848c110c160f641ed80550182267c44788110f8a30b42d286070c02030c052850d07be0fa40d88047094211322e3c7c90f8601643ea890f0f8a30b41b885a50f721e32052c7c30f920f6c1ea86070186044c4f180c516fa182c1ec80550182267c5f192d5014a069c0228b2e88931f0c3e4860b07b20f6c02a80c1133e181c1ea811318ae009c4f143098f861f2448787c5185a0dc42d287c718561ee4368878c814b1f0c3e4860b07b20f6c02a80c1133e1f1461683710b4a063c30383d502ae312c06180270226278a037cbf10f861f2430583d907b60154060899f00b21f5444788110f8a30b41b885a5031e18042fc806f07be0fa40d880470942055464e8449022a1f342118cb30b164c7a037c61d0f861f2430583d907b60154060899f00b21f5448788110f8a30b41b885a50f8e30ac3dc864900de011459781a725822df2037c18f0c0e18040ab80c32386143202cc7c50f861f246168371031e01543e38c2b0f72182c303860107b60f643ff88f900b22df403789e30a760c5408581090186031c0608c11133e00940138b0f17c60c240ce81a7165e01142e38421014a14322e3c28d07be0fa40d884a124bd0c263dc83d907aa0f3c17081f9014b1b3c315874280df01543e187c90c160f6c1ec92e10f861f1c3e48c2b0fb6306429688b5103a1f1461685a5031e01543dc80a5075e0c2403780f1157e171c2f8817d0156029c62540a591f21f0c3e4805916fa1f1c61587db183214b43eb88630f8a30b41b8818f0f720ef4052931d0e7e1c1c03780f1157e0e2c1548bc28faf1f243e1860707b60f541db828f051a2c3c59781130f861f1c3e48c2b0f724c743eb87428fb71f0c3e4805916fa23e443187c5185a0dc40c780550f8e30ac3dc860b07b60f6407980f5157e01bc184838f077a029498e80dd018230444cf8533051e0a343a18b0f165e1f5e3159302814b181c1ed83d502250166431881d0ffe1f143e187c9185a0dc40c780550f8e30ac3dc860b07b60f6418787db13c601642f1852d183203cc07a8abf00de0e3c1de817d00fa02f44cf80a50fad0b0e28082c2814b1f243e183b1014a05f40798abe8faf1f0c3e487c7185601642968c190bc61ffc3ed89e3061e218c40e87c5185a0dc40c780550f7203cc07a8abf00de0e3c1de817d0152312a02cc7c30f921f1c61587ff0fb6278c30383db07aa0164061811280b31f0c3e387c918560c3c3e28c2d0da61ee447c87430ffe1f6c4f188b50c0e0f6c1ea811300b21f7a161cc010005016631587c30f8e1f24615830f0f8a30b436982b906e216940c7814300aa1ee430586010bf20f6c1ec83d50182267c02381b1170e2f8c57884a503f217c40ce800b23ca000c1618c0110aa13dc3eb88131226054c3c481150ac201625c3c60b0c0e108400683e901dd1f7e31587c30f8e1f24615830f0f8a30b436983710b4a01541ec83d523b6067462581f903b62c3a3edc30f031e14ec062810880ab1f143e187c9185a1f1c61580430fb6278c0c8853b062a01545be932f0fbe4c44001405783221694062930680ab1f0c3e483cf00aa18041ed87df00ae34ac001802f02d6299c01986cf170e2afc021931905f601ba695c0550fbe34ac00187c30f9218041ed83cf005a00bc019816b262e299a695c0550fbe1f0c3e487c5185a1f1c61586070c020f6c1e786d11822143400191c5005e00cc0b5931514cd34266848d068e571f1c3e1805d85fa1b1c39540559a561f7c3e187c70f9230ac3ed89e3062a14ec0c880430f8a30b406182d1248a000c01692b7021a1ffc40087d50fae20443f6930714ce016c02a805d165e267c0d8828d094202da95bc7c90f86182c1ed83d907aa07e405f8b0f004a267a695c7df00ae1f0c3e387c918561f6c4f1831507aa0f3c3158bf125a20b840618003005e00cc69592ef182134ae3e287c30f9230b43e38c2b0f7218042fc86d1256e34ac6d784bd0aca161c61052ef8f8e1f2402b87c317e24b441ea83cf05c249140618c2b0fb6278c18a853b0322010c3e28c2d01c64cb453352d18d9e0b5431587df0f861f1c3e48c2b0fb6278c18a853b0f8a30b43dc860107b60f3c001802f02d64afc533527f83224bba922c7c50f861f2461685a50b3a299c0718c10a3cf1f1c3e284f50d7e1bd2432c3bd0216219447bc8fd10011f7e3e187c70f9230ac3ed89e3000e001400491e70d9e0c5429d87b907b20f5496881f90c561d0c47d87d710ca23dc3ef88570c3249145c38abf00ae06f4999806f071e0ba28f3c7c50f861f2461687c71856181c30083d5079e479a5c3d27f0006001493f87c30f92000c00480070fb6278c3e28c2d0f8e30ac303860107aa0f3c8f393310d82470c36787c30f8e1f2461587db13c60c5429d87c50f72181c30083d907aa002496881f90c5618643a186f511f614143eb8865170e4cce02b87c30f8e1f2461587db13c60c540c887c5185a1ee415481c717862dac1b28389077a0a24142899f00c62cba968c7db0f921f1c96a92d125214cc636091c324fe1f6c3e387c507b20f5437b861900064a440fc92d4a65f299c2d280c5265b4c1c9628108a5cb21941de527f87b600b49724057a65e015c00140598e9e162461040578f92) (q (ReplayFast.packedGroup 6 0x1fcc00580bf13460174001805f17d2206c3168cdb0146329c5979277006630046da405f80ba017c048801519850246009805c80bf02443e287c30fe6002c001805d00aa182c1ec83db017e268c2538193018621543e38c2f0f72181c2fc83c717e2108467783fb183614b402f8189024e04c4078813314d22f243978c2706c61a7c0518a1e80bf18a45f880910f8a1f0c3f9800b0006017430583d907b602fc4d188550f8e30bc02a8ac102020c0c34f80a301022dc40e38b15037206dc31780dd194e017c1fc4cef97e202443e187c50c160f641ed80bf134621543e38c2f180a100c07985271582020c34fcce319b61cd467240918f8a1f0c3f9800b0006017430583d907b602fc4d189e5004e00945f48b1519de079496c809107f61a7c0e392ed1a1102460488d0981d2039c67bc3e9260601ba677c7c30f8a182c1ec83db017e268c0c987f301861f1c617853b062a042440188bd11c601740128b1500aa129c14987b907aa07dc31586ac80bb313c02e8bf1002e317a65bcc6910aa31fc3e287c30c0e18046398c958a06138460b405d90aa31fc3e287c30f8e30bc02a83d907aa31dc3178735162a320c02e81f698af188c8fa4c4b808e2fda597c51f0801206e3e487c710351fce3e287c307b6182c1ec87f3110302fc4d147f390aa1f143e183db0c0e18042fc83d5022627944408043000e1fcc5f48b2f18ae341c0128b1518322fc420b8cef0a1a33dc60b84e119fe1b3400184d5005e00cc3e6858a983321543e287c30f8e30bc1ec83d51a121cac0fb4bf58d8a46da597c7c50f86010c3f98be907b60f54303811313ca028442a87c7185e01543008bf514d2031c60b850d082e48fc60c47f38f861f141ed83d50c0e044c4f288550f8e30bc02a80270fe631fc8ed8c5691031f0c3e283db07aa181c08989e5033a215402a8601079e05bc4408a69018e031460b8b7f0a1a18a46258045008e2cc45fb81a707d22c5495a8b2e98970f7c3e287c30f8e30bc02a83d5078e312c3f9802517d22c541f48c9500dd323e10686729103323c62b80a3196d1fce29d84a70526064c3168027016e10443f9886d11012fd61ed8601079e030c5fa523f818621543e287c307aa0f3c53480c7018a305c5bf83e905c2069c03d5229818e167c93f521b9a060b8415e8b7ea3b721543e287c30c0e18041ef84eb23b5479e42a87c50f861f1c61786070c020f541e782e10a1a2dfc36a8c16a3b7143460b469f8f8a1f0c602805516e21a143e287c3180a1f245b8869f010a337a8e1c8e30fe322f43f84d2b8526129c0594c2b8a3e141260cd2b1162930460228b30980336ac2c38d230aca309a5f1cd031b32138c6da4bc38b0a10dc00140d981b2000a5bec6190c292cbe96d8be8961f189c90d4abf8c5e07e458a4a67831e0dc4525c5a525364c1a516c02f1471281628f80fa93c718948f3490f922e205e45e881691f31aec30a48638d82185242ac6c10fb5204635e87da8fbf189430a42c38586298c525811d14090b0e1618aa302322ef23edc61f0c291f5e35f86148fab329c69181451a051cfe24584408e0f1f143e187788b8f1f143e186010bf2162c2c386c90eed0c4e317831307df48a435642c38236045c55d412b8f8604ac516420f866e081a095c7c50f862dc45b292a71685016608d8d3480ab171c02a8059025632b202cc20f00aa1f0c3e4805914ce0f3c30083db02de1f143e383ef0e0e0b0c37c47078f861f2402c8a67079e015430083db02de0fbc0b683d905be000c01d824726090fbe3e387c501be038437c412b841e1f0c3e4860b07b20f6c02a80c1133e171c30083cf00b2299c0b6816f18fe028c671803507de0034235848b088204ac04c43ef8f861f241ed80550c020f3c02c8a67251605b2107c7c30f92182c1ec83db00aa03044cf85c70c020f3c02c8a6702da05bc95d8c7f195a028c671820f006a2c3c01289e301a6000a107c0550f861f2495d85c7195a083c1f78be28b8f0f3c02a860107b61f0c3e4805914ce05bc3e28c2d0f8e30ac36886d326410fbe3e187c90c160f641ed80550182267c30083cf00b2299c0b6816f18fe009c05189e319c6034c945420f8f861f2430583d907b60154060899f00de0f3c300805914ce05bc95d816d0f8a30b43e38c2b0c0e0fbc5be86d318fe32b40518ce3006a000c006820f08410fbe981820f8c7a4a12072c2470ce50296264850480df1f243e2867680b31f143e187c9185a0dc42d2818f00aa1f1c61587b907b20f541e780590faa2044487806f25821e343c58b7d0d9e1b441708c11018603940a98115014a2cbc12380030e9e1f143e187c9185a18042fc803f041e171a052c7c50f861f2461685a500b21f541ea806f0f721f1c615890f25822df41e783710f1a1b3c17086d1182203943838055043a000c05283ef18011c1e0d8806f00b21f5448788110f8a1f0c3e48c2d06e216940c780550f8e30ac3dc860b07b60f641ea83cf257619dc960878d048e2df436882e11822030c0729307008e267c22480bc8b8f2f0c2c5932a889300dc00143098c520fda052c7c50f9219ca037c0590faa20443e287c30f9230b42d2818f00aa1f1c615860b07b60f64060899f061230442e386cf0da62df40529307008a2cbc0d3806f17c64b5406e844880df01543e187c90c160f641ed80c1133e) (ReplayFast.packedGroup 6 0x2d4c5a887550ea64652576caf715f218b45764b138f8e1f0c5788b1297ef1e6c3474be982fe027a469c90311a52f8619591ae9197232c3084baf98522c343198be0975b1d743ac8028974f2e1c5fd875517f12e5619b91ae97274a1c3394b878f8a1f0c5d48baf0ea62eb25bfc65b15e92dae32d899e966307545624b1b8f8a06c45d3875317492c6632d91ce94ff1f0c0148b650eb22d0a4b6c68112da020c53f4abf96361a0458c4a2b8d022d8250fc24d2341267e2218af480b301644c7c6890d0a015202cc7c902561a0459e8a2b0eba01624bccd270ad2373a4b8cd27066e373a4a6c96b131e022c4a648fb8106021453e48af85a24792455c5691103195c8e346ef804e0a3402293248dc71b8c377861490fb17443db48578d1618bc386481b89760a9c05f4803896216a430746ab8f821aaa400c6f30b621e5a3fec7c506461bac3a4416f832e05ba3f9c3dd058a091a3f7c6c709ad1f561b8878a8d3f4be4486464f8c420fd229bc62107f114ce29f85d50956183a276c5f125fa05f215fc18f06c6046c0a9428b8cde4bd2098c13112e20a2c4cf413185260a245b540f3801649e2072c193008e168c0ab4091831e0db4022815680df1ef42ce86d70f19017618a853b0be21fbc084402980ba21543e287c30f8e30bc1ed860b0c0e18041ec83cf01ca03044d181930052279418a853b09da23f44008109018614340b780908053182c303805d01e6108431580290f861f141ec83db01ca03044d1806f006e1f1c61780550f720f5408980d916fe000c18780db182e14cc36a874311f623f409840f380521f0c3e2860b07b20f6c07280c100de00dc42a87c7185e01543e4860707aa2fa431682bf13ca044c06c8b7f0006002c06d8c170daa371401b864f03de099c20080f3012d0afe3e287c30f8e30bc29b860b07b20f6c07280c11346064c18a84ed004e0afa276c7c30f8a182c1ec83db01ca03044d1805d25b218ac02a87b902632374961406f80de039607291b30051039602e8007000a04c2037c7c50f920f641e780e500de4b3412340e58c160f641ed80c100ba00a43e287c90c0e18041e783c708d600e4245809b118a09ec1ff84210c2e2fc4072405d81c20172206c00f0005017e31083f680bb0f7c01487c50f861f1c61780550f720f6c30085f9079e017c5f484a30c5a14dc2068c3d10f621f447e88e1116e22ac02e91c50006329c01a80391a4605b46d58a690faa05340a285f10abe309c2c384bd09ee13b460b405d801e01720a7c267043504a62e387068123305c0638a6880bf0f543e187c50f8e30bc02a805f0c5e2c54014805d0c52003c1ed86070c020f3c8e28003006a05b45348091022630644f280c7018a305c67b8b7e81231f243e282d1170e19c202fc02900ba003c3e287c307b6182c30083d907aa0f3c02f8b1503ee024416891c5000603046538035134605b45348b871895024601483db0c0e0f5408982fb000603e4047c08f039d017e02e8629001e00a43e287c30f8e30bc02a83db0c160f640e881b900be279495889a3238a030202fc3db0c0e0f54168811280bb00a43e287c30f8e30bc02a83d907aa0f3c0fc8b150c5e352c048800d0006471401b8ca7048e361c1118b3080531f143e187c7185e01541ec83d500ba00a402f80e1157e336a070c7c90f8e105c994405f805221543e287c30f8e30bc1ed860b07b204a45fa869f110200a461a80550f7218ac0a780e100be010c69591c32585038626c805d005232fc665885519c6479c3e287c3000a036c0708c4f191627945348027004a0114296d2c707c9053e09486cd25e104a60148ccb10aa338c3e287c30c0e180464a8cd680bf1f143e1805f1582000c0148c8b00ba1f143e183db0c1618041e7812902da32ec5348119008e309c5fb843708d504a63e487c50c1618041ec83cf007600f4093c24712f1017e014805d0f8a1f0c1ed85f907b20f3c1e3818924ee000c6458127007629a41238c10805301743e287c30f8e0f6c30585f907b20f1c014805f082e02fc4d181310252053c0c480f301e22e5439792d71906028c5168cae829f017402f83d507b2053c288c1ef02650ba60028b8c829f1f143e18ac10052182c1ec83db00be02fc4d18083180a0fec080808116e2071c099c617256904a602e83d507b200a402f87c30f8a279430583db017e268c20b8133196e009458a81ef037a028c3e38c2f0a760c5409880c3032617e41e382fb02122e5407c87fd1002062448e88fd022a215c40982e9075a0e1c0a78bc9025229a2099c7c50f861f1c61789e50a760c5402e802900be105c09880c300aa182c1ec83db017e268c2538293032618ac3dc85f9078e12f428f928d0212306c07d87fd1006062448e88bd115e238c28886ab0b7619ec613857f092904c642a87c50f860f6c303860107aa0f3c170811323ce14345bf89e51a0e032460b405f8f8a1f0c3e38c2f00aa017c3178b1500ba46c202fc05d0f8a1f0c1ec83d51a9631dc0fc805f25662c5202fc05d07b20f5417d81f9039900a63e187c500aa1f1c6178be90c5a00a402f8c76812321546e28d4b0f8a1f0c1ea83cf2435017e3e387c90c8e186c200851f196d00a63e287c317d201743e387c907b6182c1ec83d5017e268c0148b15172607e202ec7c50f861f1c617805507b6182c30085f907b2)))) (q (q (ReplayFast.packedGroup 6 0xb6c0dd522b894e48aa98cc7670c294c5e2dc838502dd1eb63d68698a62b0cac103531384c24c460f081caa60f028c028530385aa4902922d24507fd4bf60ed81a0a5df46a48d6820504924bb646091df039607440d052e3978610c4924c50f24914b862b283ff080211b428792db886248e45e152d98aca2f0c96bd23923b54b5610381a525a30cac8da52c7914620b2961c27503954b0624983fea57f073c0e6824903a24ac295bc405256711b41ff52b190820812953c4e324694a7e17d81cea5371b2c65b529785f64a62943c1a1040a4a0e0e88249039547a601791e88fbf1af43ef52818e6a230c477870ea4f313842615275880a0ffa933c62907f1498e1958208a4bf1c2c31a87990d461a6292bc629001e0fe2924c46d08054916236842ca4831b2c1ac82b4a47f228c261523b801e06ea91ad2030985488635e9220a45f001c93b52298d960ad290ac565086146d615c82b4978715942634a4b8d524ae445b496d853202fa488c5010c4a4bca189c5a9178501662a8805885230a4418947f386f61fca481c18f2501240632991b48ddf129437748fd8d1225b202ec19100b923c60c78a4a90a71ef442948e98f7a4afa473c59924c52386061921491af14d491448cf831e48ba3eac7bd0fa922f63df92c09163063c983487f8f8e4a0a436c31f24811e9e3e392488e871efc3a147418f7e1d020aac18f02a9054e0c7815282a3063c0a84157831e055a3d2c7bb0f49064e3dd87a68163064c05847878f7a1e1a05bc193016d02ce0c980b28d5b1f04356410d83220432084c1910211041e0c881068217064408547898f7a1e223c6c7bd0f191e163de87848f171ef43c546a98f821aa2427c86d109d2066436881890bf22f443f4823917a208a406c85f10191fee42f87fa8fcf217c3f3480b9162202a3fcc8b10ff11f9645887e49133238444c489191c22242425c8e1109522a647e88a890f723f443d485991fa2162447c911111d216e488885a919b235c474480991ae20223fbc8d70fed1f8e47887e29193240c46748bf9202239a45cc9011199184646486108be322fc2f848b7917217c245ac8b70be122ce45a85f090d322cc2f843bd90d20ef2433c867077905e60c6817882f706340bd40b5832602d20bec18d02f921f63e1887c90031f14400436b8f8e495a184c00f061101be1b5806e961f002c5874d2b832634aa15fc599057d486e3e092c2873b06541ce5219896249d28fac00b2475479e4c792188183066c06040bb833602ea05fc19b017d05ae0cb816a817b066c05e4169832e05a20b6c19702d91ae63e486b8a3b7196c21741138332044a3a6c7c70e991ede3e187b68e971f1c3a547498f8e1d223a3c7c70e8d1d163e38744831306540c447b58f861ed23d9c7c30f651ec63e187b08f5f1f0c3d747978f8a1e5a66bc03119ad206e0cd881aa39f00fc220486b877a17c4933886a90c321841de51c3877a21b443551b7802a390a8d5c17f0131467e2498402a32b08140e081a097d300d45f44d5b8ac610c446ad239098d0a0e308919f11a909f613e83c30505342630386010bf20f541e7850d05c2135460082b497ef19445fb491d94720b82428c91d10a133de2878ae091bf129c2f888b911c2237c9614c839906086a677c8250341053e01b814e91171d9491a888a99af08dc10c4c9585f6325265bc2fb056d325613381ce99070d542c44c4b98961f32574c63115d1307606f82e0974f194432b8dac8e4b03e439280fa970f2e1c5d68ba697ff1f1c3e18c1c975701543e487c517552e9e3e287c3174d2eae5d5875517fd313e0bf929698971f143e1835b15a61de260ec6c725c52ff63e287c30d96307257bcdb11bae2bdc6c74bd18f8e1f145f2875317b50f6e1ed860b07b202fa5e7c7350e1d2b363e48acd17a218cc3178bce97a31f243e38bfd0c622f4261ec6d116b523ce46b88f2920f235c4834c358f921f1c5648b4f0c5e2d3260cc7c70f8635bc6bc8d7b0f3601545b7862f15ad2c0e00b8d6e95db35bc6bc8d6b1ac635ec2b1879b18312b4e2c187cc958f1f1c5634acd8f921f1c57647058e0a375a563cacd16062b4c3168ac6985330a412682551b1130a698d8d5a835f0ad40d78002983b0d5c3bb4c1b81f62ebe5d78096904b184494f882498331f1c3e18055184a18bc5844c178f921f1402a8c1f0eaa2eda582c73518112996578868314ca2c12586caf1161a2b7255ecaf115ba1a0c5868b051ad6159c6884a658f921f14341875316262af453281191a45304647888d4980b19443cd890498071e6c3b24c0186aa162a5eccd231b562efe32b8569086124163b291ab12092ebe9898bf2960b1f243e38bd9183a18cc5824acd8f921f1c5664b9b83aa06825c2cc03169e1a0c5fe4b838446081a5afc2fb02012d7612491ae968f2bc43e487c716261d545748bbf0c662e6a589c7c90f8e1f145d74b0d8f921f140df8683161a1d4c5824af18f8e1f0c02a8af1162618c45f34b458eca489426348478f921f1c4234b038c5e18c45a34ad58f8a1f0c56b8ad50ea62b3a566cb6715a218cc5a2490b82fe0402423cb5f159a18bc5ae475b908e1d9442f890a8eaf1d5c3ad802895c347e42634add8f921f1c56e8b03170618bc5c24adf8cb246ba56ec7c90f8e2b7c570862d15b92be659e875516d12bde32d87c50f86) (q (ReplayFast.packedGroup 6 0x19c422b899f0f921f143098673043a360c11988c123964bac6a2499f8c261f143e4867123e20ab44c7899e92031b0430987c50f9219c402c8d9f08ae36bc8f882ad131e110c9ff42ada53e016430987c50f9219c43e387c30c0e1804480802916de1b2c1568bf50d7630f43e186010bf2115c070858516ca4aa407087c70f862dbc02a83d907aa485a156c7c70f8624045b7805500b20f641ea82ad1b42038490b8dc6855b1b2c48080590c261f143e486711a0e115c07082aca42f18bc0fb8ad6855b1f0c30085f90d821b342c28b65055a4b4c6dc42ad8f8e1f0c5b780290da61cd459b8dc9055a29fa683c7c70f862dbc01486070c021b043668c3d9b3e140c61e49018d96240267fc03b06b6086a480c05923e2184c3e287c90ce2110c36386c11202368c6eb8dd308ae03846d98dc90ca61cd45b38af4920347c436386cd15aa016430987c50f9219c430085f90ca21e6c6d084571b6216142b18611239a240260ccb3b17e71d545b14be3886616125eac60b0c0e0f641ea8ce3046607bc099842115fa35bc12a8cda95fb1f243e38af10d06303457e863317a92dce6da84e11b892d665ac8db909c6341a5acc4e109d633fa5a4c7c90f862d6c5aa868116912af6293840294cb149c2004435a5562cba036c03909162fcc04d40598c261f143e4867100da117c36091f10ce618041e786c70d961b3402c8433086a122c5f182330436035c15782ad02da073c60c813316b22dcc1e385f903122af412a8d6f14ca35ea55ecce9157a336a5b9c3c70bf206245b94c1987b20f549364b598c020f7c30385030f8e1f140998c19242e20cc56a84e1166b2d5c5ac86d316692b566dd879b1b7d20ce6e9883315a9485e3e18029166e2b5c5ad86d710652f8e03680590916184c3e287c90ce210d430083df0c0e1b0436685030d961b1c22f91f10ce61f0c30583d9079e091c5c78003035204cc0e5842119c62b1c6e48dc717c61e6c5ad4ce387b20f541e783c7242e4fcc91e4a2b9b1a0944671412b9b221e6c6c740598c020f7c30386c10d9a140c36586130f8a1f24338806d08be47c41e783c7280600f401c803f086e05b41ae8059170e36fc6c88dd319d213841288b4880b31f244c78059145604aaa01c6cd0bf2181c1ff86cb0c261f143e4867108be19cc305860107b20f3c22080030b12035c1239401835204cc21040d786aa086a036c3df0f921f1430986730ce2182c300846b00da035a9ffc65315e94ff621083fea7f719f430853f9826637028f8d29f264e47c46ba53f79186232431d53f581ee02729f9c251049e330a55fc7c90f862afa9f8c21d04094fbe12791a092434ae449053ed8f8a2d443e18b53079e0f1c3aa875316722d2c1ae813700054fae3a991be97271f243e28b9296cf263c3e487c70f862d9c3408b6ea7d31f243e28443088e19dc1218ca8a7cf1f243e281a127cb08743394b2b945a162a093c7c90f8a182c30083d9079e049a594c2470ced2c760ea81d1039635d255fcb29157e2c72594c98f0f921f0c594868316554f8e019845f08792b36563898f159933be1118cee98bf4f8c63b81d518bd4f8e0e981db1add31fe6e281db18fd4f863e487c50cee0f641e388c5087a083413f53df8d2e1eda9eec31d0e954f6e2d3858aa7b302549e953b58d964ed29ebc00f07e94f5613e827f052e07329e9c3a703114f46192811299973324665860ea79f1b242c084d48c6f1cd431b53cd813e4f2e04c829901814f2600a8e70a78f40f49e2c0151c554f0e2028400a78303e49dfc54302254ef600a8dd8a7774af493853b985c607329dbc1e503994ed616882b4899f136426753b3802a37929d8c0151bd5347e1bd829507b9329675b84eb1e39328e6528ca307b9347668f8d1d07b94ebe39a863aa75b1af4379877aa757138436f46db8e6a1b6a9d4c4e11fed4cb636582cb26594e9e1ac8c4ea74b087410352a3843a4a8a9d1c4ad07fd4e860f281caa73f0c7c0fb539d85a60aca9cdc5652352184444388a325c54e662878402a72f0054703539585ae06e29c9c14300a54e4600391b2a71f143c261538d89864e2e202850f08014d6e9ad888ca713143c38952b3882e4aca9c3c2e305654e169598430a707110c217407b80f6000403b538189024d5a43ec77b0eee0e9443e537f863a1d229bec48126f710641ff47cf8f9e20a29bcc2e30e194dde00a8e44a4bf186c20b83f4a48b1cd492f4577880a49122b6c56d0aee183a9bac00907e94dce27a84d2a6e31b2426b536fa3720f8a96bd2d7098d07a60f4936d85e607320afc15f02714dae2189369a47213129b3c26103ce072a9b2d06509ca3f220b0c13b032e0584307536389ca130a9b0c6bd16f94c568d69314a5b7159496d535fa47210c29aec0151c7d4d6e3e98204a6b30c54435535788260ffa9aac41707fd4d4e0e981a0a6a30944102534f90460ef2173c2e705ca21aa9a6c0151bfd4d2e20b8400a693110c26c83f8a68f192c3238327268b15043a453438026393a9a0c61b0c294cfe20284d907ed4cbe9978308a67b0b8c0e881cca6770ae499cc7350db94cde0cc819501f54cd691f8610a66700d4998c17f012d4cbe26c84c2a65b0d0415a4353868e0d4a995c2d903c64b72994c46d15e948ee314923aa64309248d0531f896a02fa1a9c35307b94c762a780eca637) (ReplayFast.packedGroup 6 0x2d346cc8dc50cfa1b449544131826207546b18475198504c66d5847519b501be3e487c315ae2b443408ac880cb0164993860b0c0e18042fc83d907aa47c409883db084a127c0f781330842185430f850300ca12546718acd16922dcc6cc406587b647c43e187c500b201943bb87750c0217e424f8587026a049c017809700de49da24fc4250f861f1403280590eea154409891d307b20f541e783c7251e358c91e82ad2351109602c83db07b20f540e586150c2e07e2032c3db0262474c03283d907aa355c2128617256a127c0f7442587b601946ab8d91026201643e487c70f860f641ea8dc9084a35ec0f8824f03aa2b1c5688b0b15ae1a0461a83fb0e52211c3818dd6884b04c403291f11b460f6c6ab8db31b22474c3e487c503960744288861f1ba6184446092ef10ee477c10e81a3084a19da288c3db00ca355c09891d3093f072c0e888c123be4f9a212c44315ea0f9c36a8b6687b701640d842ad8f921f148d688870862476c4c7830e8263019402c93270f8a1f0c6d68d891b9e1ddc3ba832b0aa204c46a681b18c461852098c65b093204c410e81af9082081a098c7c90f8a475433b4065a3e24c9c5d380651b5a36246cd813108da06bc0d88d4d07b61264156821d084a28b468242ad834220b4156882889334c9c0e88b1d27f110963e487c50cee110c216888323720f9c27593051b950f6e9938065026211b46d68d89174e1d3c3e287c3079e0f1c4b8897906ba171c5de93eb177506c630593270bf204c424a9391035f182c99385f90262125423691f100ca366c6c48dad0e9e01643e487c50c0232a42358127088e19dc10e8b19065625c401a81ae82634a7c8f8932700ca366c6d6860b0c0e0f641ea83ff02624fa428884208263019499381311852337c3a786010bf206c45f4858a836347c403293271b1204c46148cdf03620ffc3a783cf078e0f6c1ae80351a222a0c00143db88061d3c02c932716360adc3dc89708363182c300846b23ae00b40d8800282634c9c0328d89264e36b45d381310f921f1430888cb239a1f4c8ed830fa3820812098cbad235d0196187813100ca4a7c671406580ca182c99385f9061e04c424a842507b61e6c3a787c90f8a180424c868116d21d4c5b08585026a2fd447e8ce48933182c99385f9061e04c424a83ff00ca1e6c3a791f100b24fb457b8a830dfe0bf468844258f361d3c30085f9084a12643408b8715ee2fd42c244998f921f1457c4425931e1a0c5d5430f80ca1d3c3e487c5079e0f1c1ae85c7061e2eb43a98bc10d062d02187c7c5182e1a0c5f98b3a826300d4001933100df182c1ec830e80cb1d3c993860b07b20f3c1e386a506ba0194037928b02620c3e06081b18f921f1460d41318e9e0f1c1e786a506ba4c9c032933300df182c2fc8495251901963a783c7079e1a941ae8425055218042fc8585005201548f887c90f8e1f143e18607093201f401a8003137e10045418043145a4a44282862b0df206c4032806b026201bc356921b0bd626644bb89a11286032c187885280df238c46d87f1257a34ac4cc806f12ed06c6021802900aa1f243e287c30cee06c403185a1093e04c435688e30fe2224c695844d16b22662541c7c90f8a182c303860108d6049ca008676937f00d400186010bf2161430583d901ee025c09d806101811ee630583d907fe4fd468880c089334c9c30585f9092a100c5c2802900aa1f0c3dc82fb01ea03dc67189bf15062d9459b8b53032214ec2e48597117a126453fd2bd11651096300874f0bf216141e383cf0d4a0d7402a91f100b24c9c3e1860b039e0acc5d7849519c62d3c1ff8b6516a634442358a7f036204cc56b842523a12ebe0bf803525162ebc07c4d1187b20f5401780032522001c28846a580b20adc17d86a49837018c032867694ff1f243e2860b0c0211ac92386768d4b1a943a793270c1618042fc8d11049e29fc2c58585251a147c24a803502fe306c9454d118d4a4c9c5d38d63242e358c3a787c30c0217e42c28d6b14fe158c6718bbd189e0cdc68846a5a64e2e9c02c87c70f86360c3528bf50e523614605c50f0e751a9602c82b71b1e47c46bf8055264e2e9c02c87c90f8e1f1417186a51b1a187c37a84d923c2184447988770e1a0f94202862d0c8e361a352c2e31b1e47c46c19327174e1d3c02c87c90f8e1a946c386170c8e1014969926d1b0a158c605526da4da134a969cd7f09b24aa643783e4a4db143c480871298171b3c6bf87c30c0e18042fc85851b0a140c2708c0a97e71a0c5f95217a51a11b48e551f180b2341e310861498834e2c31d4b8596ce1f243e387c317092d3e5b387c70c1617e424a8ce3169d1cf62b184c68e77158c57046a58f921f146838c411b1e232c3e991cb131e2d9c23882090e7a1cec19986a50eaa1a045b446a58f72015401486a70d4a1e043c1886aa39718448e688cb0fa61f243e28af50862110c5d693a50ced341e39a879b133f1c34480c8f323c10ab68e691ad08622eb41034059a53e0ab402c91f10f921f1430986730ce24c9c30586070c0217e4480930d1abe08dc12a846b199600fc2459402920324048f886130f8a1f2433893270f8e1f0c30085f908ae038436386cb0d9a161461e899f1af235bc6b18d7b1ad61cd43cd8563184930f63298ba71b65267e07091f1055a093c30987c50f92))) (q (ReplayFast.packedGroup 6 0x19403781b1108e185c036861f1b96363432a812b1ba246a48d68c110d06122c24c8a2b10a6374a341c06d00de211c30f8d8d00b201940d88d4f264e372c1ec83cf27c6091c4a18cac893311b42458a2b17ed04ae6c68bf51b721f0c3e387290a1e19543e283d907aa47848fb84c70aa21dd43958d7703e2093c419406d80de01949068059264e1f1c3e186ff025607fc0368d891b9a12645fa87291b6e143c27084c31136477c8dc8683034101b6095806f00ca01643e287c307b20f541e783c700da1ee432a86511b1e36443ba8ad30e5648f2036c05900ca04ac90688470c2e07fc36787c90f8e1f0c30386011b8e01b45fa87290a0636d45b9850f16b62d5491f93fa8f730164032812b241a01bc0ff87c70f8618443dc88a31b1e2fd43948d850a1e49e23dcc6ff00b20194906812b03fe23048ef91b90d06482c0d082b903a207543dc81cb1af11ee636786070c022fd4281868709c21ee41f2840515f91a1e3958d6a8d071bfc02c8065241a04ac0ff87c90f8a0f641ea83cf078e087411186770886117c1f38caf09c22fd465141ffa5d23682095c8470c2e01bc032920d00b24c9c3e387c50f86182c30386010bf204ac6cd8d7f1b32195439a8b850916332c1288b6f0f36232c6d187d310a504ae37f88470c2e01bc032920d00b24c9c3e487c5025636246e084990e6a07fc465882f03420874111867708be32a20ffc6cf0f8e1f143e186070c0219646e787750afa15446db850309c22d5c2e381ff105a0682095c6cf108e185c0378065241a01643e387c50f86181c300812b0caa19446c88d870eea15f439a85031b0a138460a868716ad04ae03780651182478445c88f3025601b439a8b850916338c0e781cb05c6074438686830c6d01b6423861700de01946c3825119b6122c9f1806c8257211c37f91a91822232c3e9861700b201940d8806f07b20f3c0958d8711fa4f8c1238ca71287088c55f48fd8f8a1f0c2368bf71b92214e931877682571bfc8d48c1111961f4c380806f00ca1f243e387c50f861cd45b38b8516de2fdc429812b040a0874111867708be32ca429c7c50f8e2db437f86cf00ca483402c87c90f86181c30087750afa10cc281867716ae087436b920a8dff211c30b805900ca06c403793270f8a1f0c1ec83d5079e0f1c6a68d3d0caa1bfc6a988cb23521f4c6088d4b0e6a2d9c5c2848b197e09441048bf706561ddc6aa484780b2185237fd32700b201940d88d4d00de34f432a83d5079e48341ec83c724a21f1c3e18bf50e52351c287867f89c24cd2037c06500b218042fc8c57007e185410b866d087e01bc33f88471aa62fd437f8c82908f154401f821b06561bfc6028d568dff00fc918467f80de019401f80590c2a085c336843f0aa2086c19587db0f8e1f0c33f86ff0e52374460292311ba51bfe01f851f043618042fc8357190519fe3058065007e016430a82170cda10f4245821d0c2e315c90686070c0217e433f8d991996211c0d08827119223bc00b86ff1abe10040e7850f05c62f3c17e8da0908f07448e481cb1abd1bfe3e387c3080a0fec31d87290e6a368233fc0590cfe2104303805900ca185430b920d0c1610841ea83d918ae07e401f82170cda10fc0e5840118be132437f484189b24bc233fc06f00ca00fc02c8615042e19b421f86170fb6483430386010a0619fa37fc3d918ae0f540f7806f00ca00fc02c8615042e19b421e848b241a2f54565467f8aa2085c10e86ff09c2171c41681a505721ee430886870cfe01523dcc7c70f8a2cd237fcdb5042e087437f81a103a207540e58d6a8b8f228c43b85c68e0b4e2c1f246ff905e48c46df865111951a9627084c080df019401f80590c2a085c336843f0aa2087430b87db18ae48349938d9b1a9a37046e584990342209c41688c910ee228c0378db70b8f1384288c3e527161302037cbf51b9a1cd4288863a80cb016499387c90f8a182c300806518ae185430b862107b611ac33b821d00de32a46d68d9b1a9a37042238499034220b443b83e30a23102c63d406f80b2019430a83db0c2e315c03783d507b2127e0fc81ca87b708dc018821680df01bc4c7806518ae016430a86170c3e188499387c90f8a182c30386010bf211ac33b821d07b612545c291e7084a127c12a87cd19d2333c6658cbb1916162c2b4844717d5127e6b18d391aee194c369920a884b00ec06b43db931e00dc1ed80d7084a100420285110f9a357c6b18d6f0ca6127c46045118f861f1c39486010bf230f42c584d70c0217e42c5842507b20f540f88aed118218448ef91cd034207545ec8dc887b700dc4c783d907aa07c43e287c30c1618042fc92ab0182025c288852701ee147c212858718be1dd45858c3d15da0f6c5868af10e0a2b72288c03707b2182c060933087b736ac69192e11b6901be02c80650c2a187c310861718ae4c9c30583d900de00dc10b821d046e0f6c23680c101350f6e1ec83d503e214446d58d9907b6329a288c7c70f862b1c61a840507f61ca421285111b62358c6d7873503aa2c2a288c51123be127c5cd8d5e8a23194c460449fa3be46e40d083e303aa111c64e442587b20f541e783c724a2351464983db8ca604c62238af480df0f641ea81f10c1617e424a83ff080a01bc6a28cbf1a9611d461a406f80de2e143e487c50f8604c461a8b5316a2) (q (ReplayFast.packedGroup 6 0x184c36c84cf1b0904de39a83d907aa0f3c1e391e1118623cc464870d0c760b8c0e881cd038648f2099c3d9078e073413d406f826601bc01480590f921f1c3e287c3026e080c6ca8db11b061cd45f28be70eaa1d445ce8611041621dc3418676840704dc099806f0c561f1c3e18657040635fc6d08c570e6a2f9c461879b1192366c31d919b2392357a101c137026601bc3a780290f8e1f0c30085f907b20f541e783c70406363c093873517ce23845e88b2b19e5080e32b806f0e9e00a43e387c50f8618042fc81ff0e6a2f945f3875517a230045ce41ff8f921f14308887707c6110c2238677046e32ba09bc1fb0cb20ffc23691cb026d049e01487c90f8a182c300846b259a049a09bc13300de1d3c01487c70f8a1f0c30085f91b2a36c439a8be517ce23843aa8bd119f62e742c58137145a2e3c093413380de1d3c014805904921f243e2862102660ffc200846d03fe1964339821d08522eb410144298852119c31086cf00521f1c3e286070c0217e41ec83cf048e185418484cb0a0e16145ed8bdd05a21b4c5bb44298c421f243e283d9079e19dc9eb864f0012091a0ffc74f0f8e1f143e186010bf2360c6c786570e6a46a45f28be7110e2f443a984290b0a132422183f28267188402c87c90f8a04cc339820b03fd04ce310874f005201643e487c50c0217e430a867304161bfc2c284cd080101be315802910aa36bc32b806f0d0e363446591a9118220bc44391b902661f446cf862127064a123e8c7c90f8a0f8c2218c7f106619da099c0291b5e01643e487c50aa207fc2b1820b1b7219dc33984430c26188426a81331b3d1d5e945827e83ff2eb43e287c303fd1cae30f874f005201643e287c30c0217e4982861504161afc2c286ff175a07fa37fc7c50f862e645ef875517b91a1e6a78c571b1907fe5d08753173d01be32c8611119647343e9806e826713641f0406f8cb2016412487c90f8a0814104821d175a4e0c33b406592421aa2014d20d00b209243e487c50dfe00a46cd80650c46315c3398d7f043a49ba032d20d00521bfc6cd806f1b4619446a087c90f8a232c41780650c2619cc10e81a103a204cc6cc92fd18d1019690686ff0052366c0378da30ca2019402c82490c2a185c343879b03fd1a1e6cc88c311de234c37f8d9b0d1e11b4201850f03fe10d639a870a80df00a421a920d00b209243e287c311961f4c34386130eee0cac104806e8d0f1f243e283d9079e19c4339845f17fa091a21ad20d00521bfc6cd865500df2ff46bf40298dfe01943e8803f086a00a41ff8403087a473c202850f088615441f1887510ee47dc352861117fa25c2014c601241a181c03286cf086a140c03786230fa200fc30b80590dfe09241ec83c708da122c14081bd0e560874336820b093210fc2a880290d0e25c427085c7105a1d5c6a686511aad1a1e30885c70d0d00a63e387c311b218442e38db71a8e36d46dd8ad50e6a482c01486d7182923664b884e10b8e20b446c89430eaf06945d9875711f91cae1ec83c70dfe016424582810c02483430380650d9e10d4281806f0fa200fc30b87c90f8e1f1433b8219088610cc095872b06aa25e4437897109c225dc6e08dcd1b9e349c39a8567181125de328897692f31b3c1f183e709c22dcc2058c7292ef1f243e387c31b7e37246eb84e10e6a0f9c60a8c0d10ee4fea4b8cdb70ca236fa21ac06f0c2e483421a49439a9a354c5fb8d56908f194430847d180de188c03280590dfe09241ec83c704fe00e424593e307fe100c21e8441080a143c221855107c621cc43a91ad23ee1a9494683d907aa0f3c1e38db71a8e328c6c282230caa0812037c0590dfe4834305860707b20f1c0378c5704fe09ec2458bf127f901be0328ae300de1f243e28673043a19c422f844307b20f3c12386150fa2211c1f183e7080a13841ff8dbf086604aa423c84700ca1f143e48671088619cc10e806f15c60f3c22f83d9048e18543e88879105e06840e8813317fa23f66e492fd190d211e03287c50f9219c42218673043a01bc57183cf08be0f6412386150fa20f541e38d471aaa138409583e7086621d420191f7271d1f463a786510d8e1f446a384e116f11f463e387c50f861844460887723be0f9c0d284e10daa1b5c56a8c2e80df2b8c37f87c50f9219c422180651b6e13841f3887523ee01ba3dcc659040901be37f8db70986143c201848b00dd1c1e24593e28dff1f243e1870680cb019442a80590f7212246e5865108da09248d48c1117ee374437f840514c91bfe032885500b20f641e387b90912122c13f8c571a9e372c32888c123be184443b87c90f8a1bfc33b8671043a185c63f81a08f73019442a88c51b9619449068d9f00b21f443dc93e0906708740d047d180ca21544628dcb0ca248346cf8039087a1ee622183ff080a4a823adc75b04111ca6483884280df337c0098c7a80cb21546e987c90f8601bc6c680651b961c1e24486988dff48346cf868388860f8a037c12b093210cc1ff840500dd126602c87c90f8a1f0c33b86710416184c3bb412b80b21f243e287c30eea1c1c30987d080df312c6bb805904ce48346cf93e1239e100c22185510afa143c1f18db923de21d2032c67b00b20f641e381fb0caa019413f406da7e219da032c0390916110420185510afa143c5708db880b31f143e1932700b2) (ReplayFast.packedGroup 6 0xa42fc849500b20fac133842b0ca6195c6e78d75251e1d42215c3eb0c16067c01485f9092a0164133846d0856132c8d48d191abe221c3e684310ad2368a215c3eb00de101462b80e107b20f54305819f005217e424a805904ce07c42158af1022a023404a807d08da09243e384cb2352232c6cd8d5f182220dc8e4868d038a128c31686a707220054539895b0b9605ec05a87d91041132e02c83eb0c16067c01485f9092a099c070842b00de315c1ec83d503e20f1c2028af108da1f243e291a9110e10b42188443088e1d4c33b8499046e32ca215c19f08da03846cc87570fa22bd21f5c19f08da0384470806f033e11b41568d7f0816318a1e3c4050f8e1f1458986310c5a2c420cfd27500dd03860378405260101be1f580e100dd04ae15e81a280df00a40378dab033e361c32d83eb0256278c6da862100b209243e487c5260a19c43ef821d088637241028563108a47348ed419f80de0fac09589e31b6a00a46d5862118ae4a1498287df1a96110c233821d1b92329c39586570ac6132c2178c770572220c8ee91df00a2006c0cf412b87d6188403780590f921f146e2812b191e01bc6e280291b560fac3108d870cb60f1c462928508da110c490842c878f01bc0148dab1b0e04ac02c83d9078e09fc01a80931a46100c287842b25b24a346da442b87d618843e487c5088619c2095c3eb02560ffc2668002825701bc4298c571a960fac31092850f921f14339821d088611b4095888323be4a248f68d02825700a46d5842d0856195c2a8812b1b91214e429846d00de2362490c02900de36ac32d83eb0c42016412487c90f8a22343e993e5040923f6111928890a70fac3e487c507b20f3c1ff8003001e4a441f68b2887d7182c30383eb10a611b49fe48e1855a361a429c06f07d6214c46ccd8700520ab46d543eba54a110c42983eb17e2185c3e487c70c92074401487c511c219cc10e88fd11b24b2432d8d4491fb365432d8d7e91c34a9422187c70f92185c324805910a60fac0e38bf10f8a4a846bf8d4127ca4afa46cd2c91a79214e01487c90f8a182c30088530c2e19cc338823708d5214e0378d990fa20f8c8dc875711811f460148dab0f921f1422184470cee08dc6534757805236ac32986571b8237248cd8751251e35ba0ffc621243d049e62b91b080df2ffc01487c50f8618042fc8127097a01bc0ff86bd0fa1134601d80590c020f3c266800d07fe05bc04a813883ff01bc5fe84d1024e01bc0ff87570ca63624419c8c50926331c0098c628eaf363402c87c90f8a0f641e783c7106619cc338844310a6119c123800f15ea471c2368565118a1d5c68a48539b1a35fc270886f07c120ce3108d7f099f1384954430f8cb6133a099c30f00b101be09988c508da01bc2688059055a3644187d19b04de35ec00b8ce8855b016412487c90f8a196c4658af50fa60c3a099c12700de180401484bd0bf21614268805904920f641e38dcf187a0ab46c8813304fd0ab60378dd7055a374c39a80291b9e30f462b8d571186232431d81d103aa35ec3bac2fb03990ab6014806f1b9e30f4268860b0c02187c1568d9118ae4c149428d57043a08dc221846b15ea482c23682b909960ffa156c06f024e134402c83d9078e07ec13f80291b9e30f430084bd0bf216141248133919646a43e982ad041215941958c4f1a69049e03781271b7e04cc6e986878d7e1f6a099c06f024e375c268805904921f243e287350d0e364432d91a9118646b446488ef040a18ec31a821d03a219dc2218af508da23146e781330d024de2343c06f024e375c39a86cf1b7e1344315802918ae1b3430a86211a124aac1748da30f8e182c3008cb308d62f32093c4d1024e07fc5fe8d8483ff016412487c50f86196c5c991a90c2646b4429412789a2016412487c50f861b2494787db0eee1dd4195855103fe049c6bb86871b1a12648cd84431b96194c8e341278f861f14364877706560164124873517fa1a1c36487c30f8a0f3c1e387750b02185431081270aa24a3c2fc83d907aa48f44198d892612062417d9190906718ac01480590f8e1f0c1ec83c70cf6474c13f91a9118600b444388c9000610c431a92910d022f9a0ffc4d100b209246bc86150c4236843438d8f233607fc3298dcc8d0f196c8d744d180521a1c6ca806f1b6636c402c82490f921f143e186010bf220cc6d386c90eee1dd40d8832b0b02351430a861f1b5e1cd446c887707c60f9422184d90cee1264268821d1b06143c100883f107a23bc8ef870f034a0b8c15c82b291b31cd401488d10c76076c637483380521f143e186010bf212f436587d18eee1dd41ac85868ea300a430586010bf21264095846b0b0e1bfe1ad8cd68d0f01bc01481371b651a0e3658776826f1884908406f826e01bc32c862100b209245c944cfa6b610b2265c7c70f8a4aec1f486f880df4ab403743eb80b21f243e183d9078e09ec13c84930d3104de037862b00b2182c30381370996335c1f5820d00061084266c62107da4a121f5c0290f921f1430586010cee19cc1f5846a899701643e487c50c16181c10586770ce60fac210442998461d545dc413780de363c09b88551b19080e1418bf6826f00a46c186570f921f0c39a81370f36362434c846d07f600a46c186570f921f148d491e115ea221c4668443086219c42a887530ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x8e611c823f07b9322e2618c87a4020f92641c415080131fe1bf880098f721dc4684c778072122c21e453387f614cc9eb85af061131ce5d393a30d7131be1ff840318d314fc2104c6385362c0c5d383fe85170a2c37c4c5f891a10f262bc5410e89312e18081ce987b07341d08317005130d631481b8985312bc0604c1b835a072a5eec31b03990836106825904162f7260bc219043608bc1148c1384ca0f72106c1e50c3a00040db820d2741303e0f2831d03992f760f2821704324edc5158265062e2f72070c23101c1303611986230ce9302631388f881c3085c10c898f01c1301e2e887730f6530062a5854706112ffe1d0839902652ff62ed8bf5874a1eca5f9c5cd0c1e14fc29e83088a6714cc2ea83090a7a183a5f8c00f0c52499c21f93d70a8a173c2d384ab0c1d2f9e5cd91cf17cb0ffc20188038b9a200a5efc44707c52f3611986230cf12eae2ec93d281c3001c11880e117562f340dd4bdd86e60f725edc56326d52f6601d821897ab158c2624bcd86e62f325e8c19f042e0e6c5e6c29707b92ece2db816e975f06ec18f81b6975b102c1f14bab8462001c070831f03752e9e25b86b8974309d40e74b9f8b5e183a5cec52701f92bf6311822f07960efc10a8219000200dc0dd81b705020dfc0f28afc973700fc21e4b93895212525c3c5db0f692e162ed93de96ef12bc05f4b55864a03e2133c03704ce2d540a74b7387060f725b7c21b06ea085a5b6c259054a072a5b4c269042d200e29f880296cf11d42184b61863a4f743a687190fb52d4e11a8345043113362d4846a825f072c5a9821a80ef08dc66b8077099a0ddc097800502d52d6622a84150c1d2d5e01f813316ab072c5a9c21707322d4618c8b4f853a0dd41ee4b4d86320f725a4c5690ec92d1e27583e4968707943264b4189a2326259bcd0f028a33b2268c1950332134259ac195032e0d5409c4b2b833606541338096965348042624b1d832e06640744b1b8d9a134a589c00f06fe198c4009266961b19cc33a837f161716d43cb4b03895a1a5414d86b895fb19e457cc67315ef12cc35c4af184d2073a576c53d15d717543074ae98afa10fa56ec6cb056502ee06080bb053210aa56dc039087d2b5e18e937f15ab1d3438c924295a71c7c9bf4ad18a821d2a566c5210d8a134a3d3c3270f4d0c161c3830524e12b262d292bd245a21243c58155066e0892563c90f0f152afe2eb83a50e4e1eca541c457087929e600c804e9433153c194811292c32864023804b12c1286650c8049127529de29f854d01f918f631e861494e74b1408440a7904622ec053817a873b17641ce4a098a9e1d324dbc9b715b6031c5044a2b8c3a06d24f1c6c909a926fe13483da9343119c9ba498f8062085c1cd821892f31abc34e49778b5216bc26a497180f201cc14f80be92b7185c23489438d5e19d2014c0291a3d058601481608adb00a42b6435380520d4a401c029100514ce01485328fe700a43f9486d805221b2490c02924f5183e014860e87bb00a41ee48e18d720a6c46cc22d042d18063008ab8918b0464524485396822d0c3a98b3a85070a0c347483387ce21dc47548258dbe131445188ea90434b1c26247d1a55e0f923e6c4e523f51f261cb81928f8f1b2430a47c58d8618523e1ca55155a045c5d2475793d229e408d8a76861f020c040830e8ea30d6c10c472b83a218ea387c8c911de18ec99e870e8e17003c0db46a7a35218444438683914610c423691fd080518c628792130805182e19b82088c0f00d48d546019776045c53045f98ad20cdc8cb44d185f603e2266c03100e9132e8ef81a289471b4c24cc825034510ae01b821687d7159426243d989c20f9202cc90100b10f56002815901dd0f3e01c809e878f00f42bf843e855b46e41f342018ea62a8a0cfc03f043104ce01f821a8253108420041278c72232446140e18462001c0db406f8e021e92036c00d07e901663cd870a80ab22fc46040298f921f1402c802900de101407081291b5601b40998db300aa19cc105812715e20f1c5a3875515d101560948029026636cc0708dab00de1f1c3e287c30c0e1804310861f1b2a36bc0cf8da70a06138410080550c5a304c3a98c1480ab1f243e280550ea6303a100c129005218846ca861f1b5e067c6d384e10c02181c28181330bf216140708dab00de1f243e38c090c5a301a0cfc06f080a2cba099cbfd00db00a409487c50f8601b46d98683065600a4094806d1b661f243e281330c261b243388673033e087409480291b4e360c037840500b20924305860107b20f3c10082ad108a11ac12388a3265d067e9c5806e8267341c094802901c236ac0cf806e80db00a40948d830cb2016412487c90f8a46a48d6806d005204a46c186590f921f14305860102660ab423586210ce50ab601480e1025236ac0378467033f36542058c6e8267087401481291b064c8402c412982660ab441981288267067c09483d5088611b457a865717fa04ca1eac06f07d6315c07083d907aa04a48cd81f1078e101457880590f921f1c3e286770932082c0998b470eaa18c43168aea87d7067c094849301c2336c1568d8723362c0a156c19f08da0ab2094c19f07d61884942844326520fac31080590c16067c01485f9092a1f243e2865b0ca6195c3398d891b9e082c11b812909a24a2a1f5c60b033e) (ReplayFast.packedGroup 6 0x3f725a8c33d05692d3611181a0825329e40944b3386420374589c54902252bb62d6816c95cb4d843d9429f86461bb43a640c1853e030227cc4f909fa183a563c457087d2a1e137821a94f31004255840294df1aec3ed4a3187060a541234a0d8d861df2502c43f095211024edc6bd0f1e1dea4ecc4ad0d71275e1218623197e119c33a8b130cf1035e1aa803b00160b4415882b50c26035c10c81b9052a0e841178b4c93ab136407749d380024a4a4e8ca790199272627183e510ea47dc4bd49c186aa067a2efc5df0f6526f627093389373195430849b38d821bf24d6c26b04b60f724c6c2b5062e0ada4c5c39903762d4496e4989882a0fda4c2c4a90d9225dc364937115da13524bdc4e3098925ce32b856312ab1314912876292972a0c2e7843e9277105c30d864a925b09245fb48a98c0618342fd86091996010c2108c4d0816006a409c4e1190e1a92407c50f01f51e8e27192048e23182430183f307ea003428345eb8336065404c4433833606540abc48b0131054e0ca8199140902ae0a9817925f2203a052c6090bf618343018ccb09c6334a00dc609033606540cb8603033200046728955000e001400d893b125a252c05580c7018a26144b9850d0dda1bcc367898913160c5429d83710b4a4cdc052813b130e04640aa8d1718b234344098d0324ca076c3a140ab8336065400d894b033224b40cb893b12aa00146728001078a314c99b80ab014a26142cf853501f205440ab85eb02f233ac2e58139086626322f5c19b032a252c0cb893b078a045c4bd8433131a172c009817c89b723dc9724157903a207c91688f702ae0ecc08444338e4e301a0a8c3ad075e02c653981568157066c0ca894b032e24ec09d8987023233aa00dc955000a006c629801912aa00146728195032e06644d689b3015604644ea80b10b3e2554002801b19ca33d40558115033206544d98197135a046408b89c902a2275400384330bd61dbc26d89d9122e205c45845eb92aa006c0cc8197135a06544d980ab0232275408a81171392054400083cd078a0d740cd860308be01da219c3d3079a180c0cc86cf09c20b8467e89c10afa1b5c3cb89d882a306644ea8197135a17ec301858b0e9e1dbc4ec88b106e22b1a055c199032e26b44aa800500363394000819519d604ec058859f015502c60cc819513a6029407d40ab832a065c0008955000a006c675813b0156160400383d3079a180c0cc80b10d9e0b843cb89c10dae2762058c01b0332065c4d68151102a1f6440988a9101e4be405584bd032a26cc27785e30bd602c40bd83b1016502c60ca819900fe26ca055c001032e06544aa8005003633ac09c813b033226cc4d68ce519ea18242fd819b0c0633f428289d30b3e13840a88817122e136c2c280b1015602040418cf1137a2744105843300f5136e3a7876f13b20dc43c440ab803606640cb89ad19ca255400286090c0614144e9859f02a248b467e8cf509b600040ca8ceb02720cac09d8551136630dc629818b0b06342c32c80b1010202ac3ad85cb116502c60ca819700022554002801b19d604ec2c18139033226cc2fd819b078a32d404c8097091a1c443da8d048037255467280b100351c460cc819513660f14407881525f21f640bd8d2b0b96275c4ed86950ee62e1a00dc199032a26cc0cb89ad0002066c38881391392045c62c801b002a01fc4dc8d0f1972344407c4711800200140cc81951366065c4d687110276275408c87a318b1271615480f88f4700542688d0e8e2306640cb89ad032a03ec07c80a513a6032c15489c081633394058801918cd02c60008955000e27145068a31018e03141f2887110f223bc41781a506da06640ca802501f20b8c07d80010162005c2688c5c8163143c0128c31051e0c440cd81950316313405880990fda1fc447b83bd021614ec2938493190231e43d18710946300044aa8007000a28340128ce514de18240ca81970c06066407d8a87055228c40648c2b149d2a1e0ca819901f6065c4f985fb0336180c09c8a3b18b20474528807f189a026428f848b0b0d29be0ca819901f128364e283d3032e0f5c6818ce31419288e36082b2938b0f4c0cd8195032e0f5c0cc8c5b004a03e44e289f3141a07bc0e3809714de288a4e2c199032a316c07c802507a6066c1eb80c5138a2b6454381ef038e025c5998a6f810232f24e2c199032a03e41e9819707ae134415481ef02722b9453781171a1925564e28001033606540cc80f919e633ec6238013003e32244aa8d11838e025a679c9c50032311a676c025188d27160cd8195033224b44d98cfb19e633b44e289bd038e26e400d8c469a1311b404c4d05872e276a679c195033233ca681c0c7018a1f42676c0010336065467640a58c12180c0524cfb99d23262679c2e301f133b61248081012e3222674c015188d33960048b41988e00545a04ce389a207ba66fc45f006619dc3b7843e99b70c7c18b81cc999f184c1bd837f0cf1331e3fc8877019e00841f24cc388161cd41f28c7b0c7532fe0038243037532ee2b384c6996700d40bf8c4f195f04e4656c5ad02dd32a618b862303711aae14984a70d55329e18a853b02164c8c05a4ca386320a5c0e381f6993b159c2624c93839e073415982b707360a5c18f82cf07b915162a2853d0801323e2f985ff092908fe120823b07b9)) (q (ReplayFast.packedGroup 6 0x62c0cc8aa3139e2f245e385c101020e4c0bd878310a70c549a74823832a065c09e8d290c120f4c3cc875d0b7e1d4c4298aa1072a02040bd882312461ea438087491399128e0ab8195032e04f469885fb079a180c1e287b5100221543cb84a313c22c04429875d14d12c0669283d3079a0f5c1e282511972351468d8adf8ac63474362851d09ad27860ca8197027a3494696879b13c229a6429875916e127860ca8197027a34941e983cd07ae0f141288cb91a8a266e68d856302a63472251c195032e04f46928659094634b43cd8b651a8209448df8cb91a8a346a251c195032e04f46948195032e04f469286c709462d9412782b705fa343a251c195032e04f469284a304a23062251c195032e04f4692879d0f3e30e40c581990946214c54d89cb17760a24127878319e6343c17e8b80894706540cb813d1a4a1d545b1824f05d72074687415783f606540cb813d1a620f3430183d7078a128c40088550f2e2b7c0ab875d1336349413f879b00fa0baa4cdc3cd0c06128c42a879715be06540cb813d1a6220040ab875d0eaa18241e9899b18461d243a689df8d8e490a4cdc67b079a180c25188550f2e2b7c0ca8197027a34c440081570eba06643aa89df065a0ccc61c818b062a266c67e8c1e933706541e68603094621543cb8adf032e04f4698880102ae1d743aa8ab91a521a543578bf91a42020c39a82eb85d634b20abc32d066606540cb813d1a5207ec30483d3031606644cd8d2d0e92055c3ac87810402278461287350a760c546908a690cf61abc6108293245529a6124865903f630e40c583d7078a349413f820300fa172424d92fe82af06540cb813d1a5a30e41e9819b03160f341eb83c50332309c4f28a69158230bc2cc85c10e6a14ec6908b010d9a34742b18d1b161209fc01c8156961319ec357899d18592c069218d20933706540cb813d0d8e2c0440e83d307ae343c92181b11a4207c44cd8d0c96031b1c0ca8197027a0f4c1eb8759056e0bf46879243036234840f88d0d03aa2c2256fc195032e04f456f8d309493123422049cd832a065c09e8d251872062c0cc8bbb149227345e285990e6a14ec690899d0d5e2f0256fc24915bd21660518c58894707ec2fd83d7078a1ecc251881d04f1207e390872301fd20763638b14894717ec1e287b3079a180c42a87970bf60f143da8195032e04f413a8d0f1a62196430483d3079a180c1eb86c710aa1fbc6948d1d248618540d88d210e9a188468681f11a2e140c0ea84e11602128c57f42eb8e0207ec0ca8197027a34c41e6860307ae0f140cc8799100221543cb881d06661d544ef8ab90b9605ec40f882310b2248c3d4867b04f606f417e8b8b060e0baa40ec195032e04f46948a9b14862eec1cb85cb0b4a1e0c0bd881d245a05540228047163e2e9459fc66d243d2cf614986a8962b0bf415b4a4b967a2cfc29d899d8526129c525499b83aa2c524cbc53b26b11c4e3cd8712925f00cc22f843e900306540cb813d1a62066c1e68603100225fc3cb86c1056a0ae41e68603032a065c09e8d31033620044bf87971a9a1964169920b1a1920060ca8197027a34c40cd83cd0c0606644a0892f12fa26743aa899b0f2e1b0415a880105aa351c4cb4d4d843a06540cb813d1a620f4c0cd83cd0c060f5c1e2897f0f2e35346868223192201ec22f8d1b0ac6347435f82b5100213526a6c3cd0c0606540cb813d1a62066c4bf879713471b040d8497f92fe1d643a9898092ff25fc3ae89a29a8b00e40cd81951a89352e65c80370131239e2b18d1c91ab09a40e5485d91aa10ba19dc38b014e217419d47378e6e239a55dc563238d080610087590eaa2aea100c20115353506124819b032a11b46a04d47818e33aa6a0c09d1a81351612480969a83021465c4d35900a1f7469a4d2b832a0fec2448a910c5a36a2530c51d1b491f262e587c882132984253829310d60ef40a4930f021129861498a6080bb0a4c29d831506e20174530c17702ea0ef43f8930f14c101761b885a5094e0a4c29d831510d617c40b987dd1a56051402e4d3d832a2a6c0cb8397071e0b0c38e8b809a734c3c3f885391a71349e304819506220c345388a8b0dda1e9a572c60907a6065449289190f4a1c043a486cf0dd234f238dc6090bf60f4c1e2871b0e962b943a447a1832a065c1c3838d151e1e2638e82c289b70c441478025077a136c3f88d268d5706540cb81170e3a0b0c0cd894f094e0d8c30483d303161ff43a5937f19f62ae43bc862b0d9e37543c48915122e4ae445d87a10d551c7630485fb07a60f1438e874b15ca4dfa69ec789157134e601384a51a6b0434693c145016d136e012828f09b60432691c6c70fdf0adc39387ee9a3f1bb452d4d19832a065c08e811b0eb2280a68ac19b032a25241498a9c9a2306540cb8a9f0232291a462c195032e2312682c19b032a2524253849b153a1a4454a49ab832a065c0cc89ab023226c2530cd2b028a042252fc19b0316065c0cc8a4314c2297c4a089af14ba0cbc19a87bd062a33f614984a7238623943544ab794be045c55b4cfb822e169455c49b5832a065c0cc89b5022e26ba679c30719e34d3c0be4ce5832a065c3ae87550c01338e0ca81970ea623164628aa0999717ec3068037007e1252623c3ff080630de202850f191530ae6158fe509c642ea615c4e109ca) (q (ReplayFast.packedGroup 6 0x203e0ca819714ba045c55a4801832a065c05385fb078a1ecc161860907a61d2c4da819b0d5e190431f88010e2200940158986900306540cb8a11022e29c23acc8f90eb11fbe0128311016e052c8e147598c120f4c3a5819b12fa06644e586af0c822b9c39bc0250e233214640879b18f10bae2fd83c505d50cee053833b177118060538195032e1802387c3d7078a086410a80370501154e1198214867706540cb8ab6829f029c0ca819717022a3408c8a34814f06540cb813d014e32440a7833b13b6154c36181b10d8618241e983cd0c0648a41708005163a185431085028aa714849b8433b832a065c09e80a71922335c689814f125e346c32d89db1a5234b419d86c90efa1e649b8850f24863484480843486774cdc0ca8197027a029c648892f0675128e019843e8677182428783c5079a06540cb813d07a60f5c68e814f13b634b40538c9119ae344c69486031a36196c19d8d170a06128c2a984432469154e0ca8197027a053c4ed8d29014e32446968cd71a26196c19d8d170946066c03d8c370aa61c3c690840b18b11c3e1e9860913b61d242fd83c50c2e191c35786650f6e1de22a9c195032e04f40a789db1a52128c1e986090e9234b40538c391796293c5cb8aa517ae2f4c22283630e6d0cee0cd81970c42119c4d0807b080a105c1218c591a4234340abc73503b64fda053c14f014e1b2c3c140a7832a065c09e8157029e276c69483d3079a0f5c1e281990eb2184c36486c31a3a34b405387110676203c20284c3113a127c20b8d20893f1cd4387433b89b213949798cea814f0f4c304814f13b606540cb813d093e346c3ac86c30e920f141e683d70d923474694874f1872066c0c586030332345c281844709462e8c5f6899114a62aac4ee83e717de0d8c2e08553008a0e2c29d8873062a029c19d91ad077a196c14482048eb3053c3bd8195032e04f424f8d1b13b634a430483d303361d6469687492486185469086210cd61cd468b8447164a264c0228a568eb3053c3be8195032e04f424f8d1b13b634a43d58d250c2a194c3108d17088e128c5bc449f82ae053c3ac84390d961df440e849e8f53088c905449f8bf60f4c1eb83c5170a1edc0bd81b1093d1d660ca8197027a053c4ed8d290886115c68b84a307ce21d48fb87590f071dec392877c8eb30f4c0ca83cd07ae0f140cc86c91a3a203c26147258cd24c62346c77b0ef21b0c5c244a387a60f341eb83c509b213844f18d1c885319549f7417b8c2e1abc92188530ece19c20abc195032e04f4687801518b1053e0ca8197027a053c2148d0e829f06540cb813d1a62055c689814f049204cc10a8d1b043a08cc32b92ed1a19053e0ca8197027a055c689814f0bf60f140bd87b307a60f5c251826910a60854119849e894706540cb813d1972055c6898d25094606540cb813d02f634b40fe8d30894711b423a91cf1a3510a60ca8197027a055c689819b002e32e401b8d09032a065c09e81571a2600dc698817b1a5a2a1c692821b040709240fec651040505ee0ca8197027a055c689817b03fa09bc1348cb9002e343a0fec195032e04f40ab8d130bf60f1469287b503fa10a466582190946346c59f843e894706540cb813d1a4a17ec1e287b503fa10a42368d310ca205ec1248431110a4734469868f27f61a32214c195032e04f40ab8d1319ae3244698819b239e346c21484751a9510a60cd8197132a2fec5d48a590eaa01140238bf9164e19bc5f541fd878a06540cb813d1a620f4c1e683d703fa32e44cd8195032e04f40ab8d130916473a0fec195032e04f469885fb078a1ed40ab8d1319ae32440cd83cd0c0629bc3cb885912fd05ee0ca8197027a055c6898d3107a60f341eb83c50266086c68d8037197205ec6928ccb08ea2b7c0cd8195155e26540408b4a82f706540cb813d02ae344c10a819902f61a6c33087250c2905ee0ca8197027a34c40ab8d1314de04cc68d83d3079a0f5c1e287ef0ac6348c68e415790aa06540cb813d02ae05ec2518d310c1217ec1e983cd0c060f143cb8d2903fa34b43d9874910a6348439a8429184907f62518701032a065c09e8d29079a180c3cb817b1a62055c33d8c390c120f4c1eb87590fde200434d82890d5e34843a6878303fa1b1c40e81b10c2a343c0f88d0d0cc22cc23c1c1950316066454d89cb17762ef45dc83970b961e0c3d4831524b91fbe0ca8197027a34a430483d3079a180c1eb83c50d8e20743f781b1248618546878d1d1a1a34840f8862103aa345c28184e115f51d660ca8197027a0f4c1eb86c7103a06c49218d0f1a1a34840f881d5159d05ee1e6860310aa1e5c0bd42eb94de1eca0bdc195032e04f469884a302ae17ec0cd83c502f620043d982eb12ce1d644b7417b8946055c0ca8197027a34c42fd83d303360f341eb83c502f61ecc175881f1972027424688231a361b14473481f8d8e30e430483d3032a490c3a6881f0eb201fc540481f8cf606540c58197033229ec4dd8a210b82020c2cc8b390d22292a175c195032e04f440f8823197209341754823832a065c09e83d303360f341eb83c5013a123468d85630fde347240fc1950332207a0bdc67b104606540cb813d1a5230e430483d314d205ec3a688538d5e1a6a0bdc289032a062c0cc892306660cb43ac89e5158230bc2e0808110a605ea491c289032a) (ReplayFast.packedGroup 6 0x45c4a78363136a18240c581970c1a219c8e19271077a212c44892b9123248b469c8aa7018e136c058809110d633ec2d1859f0f862ac433183e9101e108431583ee8123029c02e8117032a29c4553819b129e0d8c30683d70bc20424354880f0c861ae404886010f160804348869311f62aba048c19b032a029c02e8117129e0d8c4da81970cca198c3ab8aad008a089c0488d03089904262f0807d032a029c02e81170336253c2fd81970c1a0f1433d8477155e125421183fb1566171416187b50f6e1b0c3bd8725155a011c22540b1831601741b19271018e470c48c886725721f640cd8195014e045c4a785fb032e0f1405880b30bc2011402387570f8619bc3338601101e1e2c59e874f040219ec3da40c783360654053805d022e253c1b181970942129c3e1880f0cc6199c3008757008a2b2202ec85500b902c6433886b0fb20534059405d8332272c0a8833b0a761efc0638147033625f40ca8a9b014e062c0cb83cd0c0602c45db805d0526129c0848bbb072e05cc1c9838f0f2e0b0c6538b3b029e1d9c012802715ce2e6431e8ca28163065454d80a70bf6065c30683d7078a02c41cb839305862cec34986b902971ed43db86c3248502c60cc89cb02a20cec29d87bf018e02c40a3819b12fa062c0cb860d07ae0a7c31586b90296470c1b48919163e0114655807b0cc618041dcc5a50f19052e0cc89cb02a20cec29d87bf0162051c0cd897d032a2a6c053818b032e0a341448b1f1676052c33386930c022e9416185a50f1a12842e58a7e853f1efc4748743177623fc33291c3051a2c7a0a8c0c70162051c0cd897d0332272c053860907a6062c69e8151187e1d3431583ef176e21fc573802518f905460538d3d018e02c40a3819b12fa06644e581951536062c0cb861f13b6208c16187bb02a22edc14981092386179c29a891917621e343748bba82a306540cb80a70c3e276c41187590585031e0588147033625f40cc89cb032a2a6c053818b032e0ee41838315061a053c19d8b750e3a0b0c2e581510dd61bb43008bb10b4a14d4063878d11e2245c022804711762c7c3e184a70cce2eda0a8c19913960c5419d8307029e182456b40b18332272c30486cf01620c1c18a814f15ae0cea058c3cd0c061b3c0a88bbb0f2e06644e586090162030c0638bb10a1a141c0bbc6210f8d02c60cd897d01622c7c14681470332272c053818b02ee17b42f3853b01220cec40b8d3d077905de1e686030d9e05445dd8797033625f40588b1f008a0a340cc89cb014e18240ca81970c1a1bbc5cc81770bd2168c2cf93250f862ec401283e915ce108428186c90c7905de0cd897d0332272c0588b1f14e602420a8c19b12fa02c458f8045051a06644e585a5053e0cec29d831502ee030c0a888ce82ef0a7c19d86d117621b4c5ba819913960c540bb819b12fa02c458f8045051a1b3c0a380a70c120f4c1e6860305c214340ce83e9044e2e6469c884c853f1b3c0cd897d01622c7c146829f176e1ef40a381991396029c30483d303161d3469e887f0c7e2b9c5cc83111a720ef20bbc6cf033625f40588b1f051a0a7c5db80450332272c30483d3032e2e9403d8177067621fc6768ae682ef066c4be84a101622c7c022828d0d9e051c0cc89cb032a2a6c053860907a60f3430186d30da214ec18a8b75176205dc06182e10a1a06741ef926082ef16943de88cf02ee240a058c6cf028e066c4be8199139618241e983cd029618042d28369076e0a3c1498ae7176e21fc333833b174a1b4c29d804716ea069c17080c301610da60a586010b4a066c4be8195153617ec306829f176e199c5d284a1008e0da43ec88910166112c03e80810106108c59d8ba907671a5424a4369833625f40a58601053e2edc3338ba50cc2051c0cc89cb0c12180c40a80e50186031c5d88ae30a0d0a7e2d287bd028e066c4be81991396065454d80a70c120f4c0c5819700ba129c19d874d1a7a18ac90d88e311ca4ae43f891c30fde0c1c573814f0f4e1c745cc82c30a72172c45b414b879a180c3cb866b2421051e05383b3076a0db40a58369028e0dc458f8b75177619945db88a7033625f425381991396182405b93250fe214d429d88e317620cec356862b053d229e0cd897d033200644e5488f8f1a128453f43ef8526129c1f74859832e066c4a08a43014e0a341498a1d0cca203a411c5fb078a23e43d9481f8cc6338a3c2c4a1008e1cde459888f089502be0ca8197014e276c40e84ef02320bac16185bf0f76066c4a4859913561b3c0c581990dd21bac0758a97150a14d4063830d015d13be053881d1356276c367819b032a062c0cb8199127227c417585c105861eec39b86e90dd603ac5208a2f0b2614d418680c9015f342c2b4856719f213bc49788ad114e323440288b3015e043239bc195032e27c41cb85c1033624e44d5860907a6231467185970f0a243448a891b25721e940c987010cf61d2c315921b148a190439b8a0a903b276c36780a70c120f4c0cd8195032e066408d811d1262269417582c30eba16fc1c6881d14060d943c3890d122a246c95c87a503261c0433d874b0c56486c4ff86410e6e279a40ec1950332065c4d286e90dd603ac4fc89ed0192342a160c195032e029c4ed82eb058627f41c589b50d9e062c1978ce50dd21bac52d8a33061a032493892590581)))) (q (q (ReplayFast.packedGroup 6 0x1824277874d0c5601943d38117033606540cb89ab127227c45228a3b0526129c90d802711c61fc403f80b4822f0f4c304805709de1d3431580a7033606540cb8199023a24c44d289ff13e6129c90d8539004e238c084c85f081d02a60ca81971a220474500409180ae18241e984ef0e91019602b860907a6065c0328a4709de21fa032c057014e18241e98195032e0474500881d10fd015e053860907a6066c0cb805714862504032828d051e0a4c50e8a11101e1984048833b10fe190447c874a8123015c03280a7032e290c0cd89410526203c05483b7033226bc29d810b00ae019442c8601032e066c4a0828d143a029c5218293101e199c52a85a109420ed41dd819513fa062c3ff88f7257a22d43c585c901222962056c17525f6042a054c197033625041478a11051228a41468a1d033226bc1e9860d07ae009c05680a914a2190c0fc81f70d72090c13a8c88816314ec18a886480df17ec30683d7078a1a5c3da827f092a1c94665843e80cb065c0cd8057128206544fe807f00ca065c02b8a43014e06544fe838b033226bc0c583cd0c0601bc3a7832f0f2e187c41182c30f76172c160814c80df065c02b8199135e066c4a0801900ca04240cb8057148606544fe838b0336250430483d3031602d43f880b1022e0cec3a4806f0ffa276c5198c4306be0ef208bc1970336015c4a081090332329c4d740b1832e066c02b8941021202d43f88199135e02c4653833a816301940cb8057148606544fe838b031601bc08b83bd06c20d7c50e8a330cd602c438a8614822f065c02b8a43014e06543e087bb1886203c16187670167197430a406f8332065c02b89af060e0c3451b8a330e3a02c2032c109032e015c52180a7032a27f41c5819b1282045c2f0814701660b0c0328201016a1fa40a8891b00dd08060cc8197135e066c00c894082a3045c0a3819700ae290c30083650f7a06544fe838b033226bc30483d303161fac3f892bd077a1e1c18a86cf0e920cea032c0b30ef206540cb80a70586045c0a3805713fa066c4a083d7078a01f40408a2902a2019413f8cd71962028c388406580ae065c0ca89fd033625040418a59010228a405380b30586045c0a38109148619ec34a87c900ca203a0a8c19700ae06544fe80a701660b0c08b81470bc2290c30083650f7a0e2c0cc89af0c120f4c0c587010f4a247c49292bd23861e1c18383150d9e28dc56a833a8167065c0ca80a70c02045c2d087c300ae27f40cd89410bf60f140598a5902a202045148697170a1ed4361878282a3015c0cb8601022e06542f08a4306ca1ef44fe838b033226bc0c58cf3146e1c740a6c33b062a33c2059c19700ae180408b859d14b6065405385a10f86178452183650f7a04244fe838b033226bc0cd89410316020c6798a370e3a0cec18a88670fb2226405a80b3004e010c5289219084611e20a3c601032a065c02b89fd0336250452180a70bf60f143a783370eaa1e0404882c314b21ed43d9808314de33846c5826f0139045e0cb8057148618041b287bd021206544fe838b033226bc0cd8941014e062c08b87550586024452c80830b9233cc4cb8a370e3a0cea048c74f0bf60f140ca8197014e180402b8a430eaa0b0c3d987b50cf618241e9809114de297c3a687152485045e0cb805714860d943de8109032a27f41c58199135e029c30483d303161e2c48689171232246c8e18307062a0c3451b833b14661c7416185cb0f4a22ec38085351a3e1d22084c19700ae290c0ca89fd071606644d7819b1282029c304818b0bde17a425084a709361f0c4078a590cce198c300836f01221e2c48c91c306220c1c18a8a11146e0cec3208b608123029c2fd8195032e0f143a7875500bb0b0c34887b480af029c0ca805d136a045c02b810901220ebc19a87a1067614ec0a3860119f61f5448988f70216029c02e8117032a066c4a789b500ae042404883af066a051c67d86010faa245c69c8aa7122a4ae41c48a7d070e2a3c0128a71194618ac321921b101d051e053805d136a045c02b810901221e8419d853b032a065c1c682c3071229f41c38a8f0662066c4a783630bf6062c306814d101e129c0a887570cde19ac55680470b46051c47187f1112622ec059844b08e601f42118aaf0d2e12520a3c19b032a253c25385fb078a2cf433d814682a3129c0228225109a21243f888db016e1ab4012862b194629c20a6c5fb078a197434981478f6a1f143db410983360654053805d022e253c0cb87c10f7a203c55c86630cca2ab403d80471865015e0cd8195014e017408b894f0bf6065c1e2828d05120a4c3ab8a7d101e199402b869301cb1ed43db80c78d861dea02bc19b032a029c02e8117129e0a4c4078197051a1d5c3338aad008e199467d86010cc20d8c4da83d3079a1de410087d51962245c121881701ca015c30a80c315161b041704091832a029c02e811706c626d40c58197079a180c04885e30bce14bc29a853b0a722acc558833b154e1c6c69382c323862b943a78ce50dd21e5a048c195014e017408b89b5032e02441838315061a2a3c19d8a8b0e3a0b0c058860119f61de467287d5122e243448d80c70b8a2acc38f88010d56203a063c19b032a029c02e8117129e062c45d84a70f4a203c3808800816318241e686030ffa1bac50687968123066c0ca80a700ba) (q (ReplayFast.packedGroup 6 0x24e44d580650f7e062c2cb85950b26045c4628a3d1482291433786f30526285c51783670161009e02b80a700de04644d580ad014e015c02e806f0232065c2ca8a3d0b2629040cd8939004e291403289ab00fe0242056c1970336006449c40918336065c49c84a705260c5429d86090c0602d43f687f111ee238c086921b018618b428683e9147501760cd819700ae029c03781191272009c52284a70526170403289ab062a14ec3df818b0be21f7400c80ad0169009e0cd819700ae029c03781191272170403289ab062a14ec3df85fb032a062c1e2811700ba282c04885f1116e22ec3ee88051122245c0138a17051a02dc51e8663020e23141b7874f0ea621ac16183930f6a1a4c5104027822e066c0cb893913560c5429d83d3079a0f5c33288c5117a28bc0d382e10186043401381f90c8628ea05bc19b032e24e4304860d051a012405b844d004e0f7c51d86430841041e08b81970cce198c1b7878b1189024602b80a700de04640cb805d1416066c49c806513560c543df81950942126c2528a3d147e28ec3338643142e024414682c3072e041c063405d814e015c08c81170336065c49c85c100ca26ac18a853b0f7e17ec0ca818b078a0424250849b147a28fc33188c5028e1d3c3a9805c828f04640cb819b1272062c4d585c1022e04242508a3d0cc62314333836f004a1e2c48988f70215045e0cb85970b2a23143318a3c8213009414780ff815a17c43ee80b4818f066c0cb8939031617a42508a3d0cce198c1b788c5015f470c48c878a80df0194053805713560c5429d8609033606540cb8603129227c42cc806f14da009405782c30212041c25084a715262a7433386630eae1de41b680451962235c93f846717122a5a057c19500de29b40cd894900ca015c05385fb078a02bc25084a71a0a2a4c54e87b70f6a198c06340af935606540cd8949004a0a3c0cb89f10b320c5429d87bf03160f343018d35123223942f885610b7a1f5454a88c50f2e1d9c0548a9d24860242054c62f243501be0ca819b1292029c0cb860d07ae01bc68a828d05121d5c53d86671526128408480a90d261ae2037c057032a065c4f885990336252403280a713560c5429d87bf031601bc16185bf01fe2a44057810702121284253849b15262a7454a86670cc62c0c3ab88c514f60db43c58395277504260538057032a065c16181070b7e27c42cc8065135614ec3df818b079a180c45d89170faa23143cb86cb0ef9041e1e686030e9e1e5c67140af832a066c4a4818b0c56190c05740ff804e129403ecd350be101be02b8195032e27c42cc819b1292019405389ab0a761efc0c5806f00fa18ac05480af91be2a72054c5fb078a1abc0a5407d832a066c4a4818b0c1a0f5c03e8a9d0d72024433d8d050d262a544348a7b112e021423d407d8bf60f4c0c583d7078a267433d87b70f6a1b0c0d881f880df0654053805700ca17ec1e983d7078a157c2ad85bd0b762a5454c807d01222a7469587b70f6a298439087270ef606c439281f115b601bc0e740918c1a0f5c34886b880fb06542dd8a990bca17ec1e2862b00fa1ab454e86af0f6e1c84921407d8c5606542de8a950ac2065c4f8859913560c5429d85fb079a180c1e288db11ba4af493287d50e82231438087970e4a2e140bd87b680cb015c053860907a6066c0ca818b032e066403281190b32046c4a489b1153e024405487a70e9a21fc548862b00fa2a7468a85390f82486c4718d3911760c1c2df8789029d02a60488057014e019408c819502362a7c2cc81970c1a0f5c367861f13b6208c05782c3118a16fc67183710f1a243448d80a9076234540c986410cf61ae2054c6cf00ca029c02b811b0232065454f80af118a0dc42cc878d122a4ae4486891b032e187c4ed88230586338c2df80910336252430483d301520ebc3d287010e9618ac320807d0d5a2a72054c6cf00ca029c02b811b0232065454f80af118a0dc42cc878d1232245c0cb861f13b6208c16187bb0122062c8e180a90722053a054c195033226c40cd89490c1234e4548864516c1024602b80a700ca04640ca811b153e06644d8819b1292065c53680250122187c4ed8823015e0b0c6718c848123029c02b8065023606640ca8119153e18241e987490e9a490c38c871701fd01f625384a5153a18fc548406580ae029c30483d30336065c05484ef01221d34032807d135624e40838109094e1294522863f147504260cd81971272282c012828f021202d2083c19b032e24e45058025051e0c440ca89f107a618243a6862b03160f340b98117148a1f0490d83ef11c62394987883b020e077c061819d05760b8451741178c7e2992084c19b032e24e45058025051e0c440ca89f10b820f4c304874d0c56062c30187ed0fe21f7447b887b11c61ab4522863f147630c429c84110be204341ef859301861434520407d87a6182402b84ef0e9a18ac053819b032a065c1e68199023a24c44d289e706220a3c012811713fe18fc35789f318f231f429c84a5021220e40ef81dd033a01f405a87ed11ee043406182bd05c227b203ec1bd032a065c1eb83c500fa095414089ea8213065c0cd8195126212940cc89a50a72042208bc1950332065c0538057023a26940cd8931004a0a3c18884a72436238c47287f1107602d400b81dc80cb029c02b80a907a6) (ReplayFast.packedGroup 6 0xba45168f871ea6196c2b2850b25c114e6261889b23be185c09581d51f6514d626c8ce109d60eb2299c489080514be244928c8a171014409450984920f6a26dc357028d129e3098f63094e13844208f5c894f0e3c7ad84db1eba129c277c61110ee147c20744db894a129e32b865b1ece0ec47ab44a58c2221dc22e840e89432f94220449b8afa2ba44c2844088f7169c30744799eea11de00a8e0888e71014954445d8a1e4cd2208c4110c21113651c8f34886728e41c6441190ee103e9e183e487df0d5415a43e9880a1f440e98e00877b142c2fe850887774da421743b783461b5431d43b58cae196c7c443b186ae335a1d7c5630cae47ea1d6c199032e03ac65a43ab80660e2a1cbc45d0c1d0e56244839387fe100c21e880308810e46019843d16ee01ea1c7c48927c50e3627084e31e750e2e8fd8b7906df1544221843e80b3194402c43698cb21d6a0b0c02f02c10a463df8290821b188c0864367801222a21b2c62713150d8e3148532860b0d7c1824361807e2f4203bc03100ed0cee2098b58825f04bc0e7433597e210f2197c6bf26e50c5618c8ca88623115c4a540bb818202ea186cb57039d0c1e12c931085d71894006850107ed07d636684d683e707d41e881f284cf099c5d042c3806e2caa160c61d16850aee3619232853f196c21642938b4a1f52147c5a511610a36193887e80bb188c02e4027873e009a144c037150d089e01c8432844b188c65f42018756177a0efc03b166907762a587a683270ca4504417b8a822b4a0bac621134105ce01d875082a30e7c603414f8a9a4f420a6c6cd056d052e31493d6828f1b3415a411da4c60ad208bc6c12739043611981b503760004085c21719460aca084c40b07c9041e0e681cf03c6078460940ff836e000410c40e5807e10fa063c6af0c91031631382dd036902d617d80b5016f336c15940b585f60acc15b837305c102c619e89ac815b163c2f9858c815309840e740a78606073a048c6c705fe0aca03ec5ab0f2d01be14a827880cb0de43b6879680bb001c12181b680af0a5c1d081c704f1009e3b985d10f6900662fd8195032e0f140538057004e046c08e80190586024402e85e10bca16f44fb806514060d943c58915257203940cb819b032a24c433d8691167a27fa032c195032e029c00c82c300ae009c08e811b012201742af85e50bc201940cc89a5062a066c49887bf031601bc3b387250c2a27d4335875700f60124650844b033e225464f833100f901be1e6860300dd02461e686030e9e3464037c2eb0f2d01760ca8197014e0064161806500ae009c08d8199023a269429d819b12621efc2fd818b078a01bc1d6838913d602b402e8a030f16245c45d84a7093627fc4fb86930d1a1ed202ec0650f7e029c02b8027023604740ca8199032e269429d806f075a0064161838713de0e244f580ad0162213c19883b1033624c42fd818b078a017445b92b9015227d405a80910ead02d60248224815301740ca81970cc619bc05489fe815b06540cb83cd0c06165c2ca8593140627d44fc87250dc61e5a054c1970336065449883d7078a02a435489e70cf6071c387827a80df06540cb80a700320b0c0328057004e046c0cc811d134a14ec0cd89310f7e17ec1e2806f11ca02b43ab8361051a02c42f485970b2a280c4fa866313fe1aa433d87250f6902c648c81950316065c2f8878b00ba280a056c19703360654498818b015a17c425084a713ea199c4ff40ad832a065c056406f80ca029c02b8027023606540cc8197023a269418a819b12621efc0c5807d0eae01bc056c5970b2a280c33789f480df029c0cb819500ae009c08e818b00ca1efc08d819b126206644d2831500fa1d5c00c82c30a7617ec1e2806f14060246332866b13fe267433d93190f6901f61b0828d238501be03280a700ae009c08d81950332065c08e89a5062a14ec0cd89310f7e062c1b2878b2386245c149828d117627fc3ab84a10cce27d200cc065014e015c013811b032a06640cb811d134a0c5429d819b12621efc0c5875d0b7e0e3400c8a030b2e0d943c58917123222ec8e184a1094e0a344fa89ff0cce1d5a00cc027071a015c2df875d00ca029c08d81950332065c08e89a5062a066c49887bf031600642ca89f50cc619bc4ff875705260d841f791c30c5a24944f981930f4a1a0438189f707f627ea00cc0a700ae009c08d811d00ba16fc03281950332065c4d283150a761efc0c585f1100a06540cc8197134a066c4988019021501760cb819b032a24c425084a713ea198c4ff402780ae06540cb80a7004e187c4ed805d0232208c16185bf033625242cc8065135614ec3df818b00de1e142b485650fae36f2037c057014e017408c8195032e009c30f89db10460b0c2df819b1292166403289ab062a14ec3df8a9300de01f4333875706da011493f80c5150a235c30a86e7152d01f60ca819b1292062c54e8d15094e01f2037c195033600644a4405d814e015c4d5819b032e24e400c8195032e029c013861f13b6208c161805713e217040cd89390d9e01944d583150a761efc0c5805d00de291404883b5051a285c3338665147a223c4624091832e062c4d5819b127206544f885c100de29141cb80ff0942031c40f8a3c80df0a4c25380fe80bb06540cb89f1014e009c30f89db10460b0c1cb80570336))) (q (ReplayFast.packedGroup 6 0x3dba2bfc487072d01e6038931f00f115f6122857f0afa0b841e083170cc91b4e20586d287ab3d6c7af8df907aa1b664378108876b0ed47d186591ef91b4e0ed87d08da3065c0cd80708d5b196446043918286048a122c45f07960df412283908d5709840e443ab94720eaa354c43d0b9e1622340c4a3118119ae2b283ba84570d24115466586ba053224cc1d50931198e17f92988c7f0e84014463d89021ac434c87690ced18be2a684208c5b1954465460189c23e12229c39907b90e5e22983968be70e642e445e98c2617a22f7d1e10c2223cc43b8705179d17b62ff8c8f18dd17a628a854509a5179e1b38cd88bcb043c07a81cd039e0a5c0fc45e383b6330a2f0c5e11f3a19547be45e18ca6196c7c145df8882281457545d185e62d540e645c98736073a2e3c5f30bea14322e2c5ff0c0a1432115c031045516fe24086b10d3916f60cc819701cd168e1d487b484570cf4115825907b908f6122823d07b908ae19e821704560f722c6ccd300660e549f18fa708fa19543288f7f0b1a3eb22bac5751f3e12942cfc6530cb63edc4df8f848aeb185c6708033071e24bc1c58fb70caa19447c28fbf025e08dc66b876f0ae9163e00289c68b1b08dc66b88e119bd15d61c7845f18c619da29ac3e707ca110c202840107fe143c29a889b098514d68ef88bf0346069436f81d1043a1dfc0e58b030ced01be037861325cd13be59483e489930cac66b44a3a3be46e445f81a307ca18cc36e444d8aca10ba1eac6530cb63d844df8f56878f196c25243ad8cb647ea1d5c613016904761d58cbd00660e547b086550ca23d5c7b38617046e335c1ed825918e6337a037c06f075a132425184d9078e04747d48f9f071a194c8f0861107aa47dc8e68f510aca4b8a08ec61309c23dbc7cc865311961f4c22680311efe093c08e44db9ec613847ae44a38946132626c84a78c264bc2251c033086711342198fa8889b1384275844c88230f1c32a8651094613847c284111f7d128e7bf8fad0823185c22f93e3125e1584257856f00ed0f1e7db84e11f4d0eb625383ad078e104432986550ca23df426d8fa2882313bc25343c780de129c1d68f9d09de195c32d8fbb09b63e0a1d6c4a700de00cc2c683ad078e1954328861708be4f8c574847d0ac23e221e3c0330c2e117c9f18ae908fa3eec2b086591f050eb6019861116f221dc22183e5094610f4202856b0aea11f41d68ce10b1d0eb62cf80330a6a2de4221843d08fa128c2ba856b15d20f1c465882f235246b430b85610b4616f40ea84110256145426483ad0c1d16f67a685a11f01168e673860f0a2a104229ac03319ba14d22d0c3372331167e0198cc107d214d22c7c60f0a2a10022c6c033094e01bc65e81650a6b184443b83e70886128c21e856b0aea11f43078515081d129e0378613094e14d42b6858d1f4e3ea47cc86530b1e232c79a88370c2e3e940ea82b305c60ba40e2824f1efd16362c684a50ca619543288f7d07623e8a2c9c45d080116367ce86171f5e163432b865b1f760ec47c1458d8c2221dc0848e068adb00546fc453580de00cc29a858d1f4e3ea4226856d0b1f0af48f086111196233443b882f0dba0f942c7812a8b1b14d401984a70b26167c1c586550b19167e01983ab0caa185c9f1892f08fa15442b08f81147207542e38f31105a04aa2cec41b0b2f1464200459380663edc51c8f39057a185c4978faf0aa207542e3882d034515b632a856d1efd163e31986171f4916367c2856d8c2e4f8c23e8561925e117c0198cd7046e0f6c470898f050219dc66f83cb00f9156e14a82808a6b3d741d581659ec219543288f5702ca3d9a253cf731ede129c29a453b8e661b7229acf6d0ca61292253cf6f00660fa41c544778b4e16bc21f43e99ee619543288f691ef2059666b823707b60d4466f829b050101be1c783e90c260244037884108ee13840a8c0151c0501be29a84d90c263dd427084eb1ede3cbc00284d301de135428d851502b20594307858b0902118c358869d0d320ea40a8876919ae01bc33b43e98122129c1c783e90a730f7c30986170a3e134c2a281288a17184c66c8fb5251a147c8d3848109a615142b643e98a16143c29c853b07d23e7c2ad841087d3143c1f48f990822195c32d8fad07623dfa1f4c50f07d200c4200840507ca21c443b88c90c2216342b0865b0c2e3e022b0c6171f350fa61f486170822195c32d8a39080210141f2887110ea23248fb858d1f6a3e0437f85608b1b07549d745619e6e3d342b2897a87d328e42008f33057a0fa229dc50f1eea3db47b78403080211b420283e510e621d444388cd0a760af47978a2d05d23d0c7b485650abf196c218453ba672185c7b845398a16143c7d58fa10822195c32d8fc11f0e335c207835b10ea3d4c8fb83ea8a17142c29d85391f523e7c99a855b8cae196c7df83b11f0914e6309855f005e00c42ad8f991efe196c8f0861711e614e47d2455b8c2e4cd42b0865b1e8a3e042b28bc303aa1cd42e3889b105a234447591b90ab515867cd81d50e6a130c44e889b1192477c8dc88bf0ab718dc0d083e70db21a8c10e855a8abf157c30b8fa503aa330c701455f9472185c261889b117e00546fa82bd267238122adc4430efe19da29dcf751ede130c309889d11de185c7b88539a70e2f3a285cfbd1f423ddc7d585391e7a) (q (ReplayFast.packedGroup 6 0x99a489c77f03210dbe270836e8323087433c418f8572478a066c18f03220332486c4e3075d24060dc81bb03c608e247fceef044a428247dcfbb0ca63e8a47bc4af017523c62b388c691d7111c8e348e98b120392473d0c90ca2430a472c23506860862471c21d257d237e3c9867691bb110c33c48018cae200205fc2a3017d22962eb87ae8b7f1594452888d25c509d6249919f04ea0ffc29f85bf0841236e3cd836891af47e44bd48cf85a60892462c0171c0522f6357864a9177195c46548b7802e3dfa45ac65b21f522ce329865b227522c632b8630915b194460148a98ea23d82453c0131c9122763c986f88e27194438947858d5e1e1244cc0131c790f8e2a8844307c5225e92991fe911f138c21e84410886154444748958faa47d41ee4893802e3d12447d20312f521fe0098f4890f7004c726486783ca06da432d0ed0ca2439a42fc6511cd921661198b6890a3213c8a086512275213e32c8655230d2136425912d0cae4502425c6590cb645ca424c5ab0ce1210689b8651226120ee329865120e915c623e84870c1e116c2b8843e9003158c4008c468d07473434144e9857213a437d436789c20d9a39dc4eb22dd144e90e85128c63158c318873a9073005c79f48378cae208e2b188c6903f004c72e43d58ace0f5240ec0131e85205e2708c870af9204e2b29104901f3fec32b8fee900b2c340dd480188da4daa3ffc5d70f691ff62b387f1866e30123f7c48b08051fb6236892c8fd7005c7df43e387fe100c202850f07c510ce24992c308661e1432183fe8fd3110c9534713a3c223cc38947dd8026395a3ecc0131c251f5e0098f688fab08bc98d47d180263df2097c269025d1f262b387cc8f8b138c62347c3846206ea3e0c0171eb51efe2b4842e8f77005463847b78026390a3d3c0151cc51e9672987a180263dba3c6d3a103ca06e461e81b68f1712c4637478999b600a23c3c01719a51e1624982750d390c8e37e86f506462b423c1c40b1cc51e0600b8f5c8ee710141fe4769870205a23adc6130a4e1cb23acc3a90d2e2e1a3abc65b27351d562878cba87c7131c90083e28ea7004c74c4751802639123a1c8c90c711d0630f910a8e4f19548b6472589d6478a38fc65311951c7627590008e37187c7ba47198922120c30745238a4612442014717881e1842273c40909ce0f9238ac583125d1c4622383e68e1f194c382c475237d1c0e32986108dff160c21f46f38ace47ea375c61f220115fe2bf85790ade1baa219d19f092609d45d092c308664fd2377c8a311e915fe220857f087d1bb692a84c48dd3005c79d44a1844e1282373c48b044e2f9a36dc4e3071d164e27185930b6d0dbe1f3836f0989164e20285928d03439430c90e88a2f145c20044a198ee122c250466589ca1312300c3510435179e32d91f88b6f138c954425790a2095a2cfc61f0c2e444a2c6c61720d915f627083ea8a73188c29c44a389d6128a2bbc6171e3115d60ea8b4c8adb088c95f456b82d20ddc2b0c381043114ee45f853a8a73188476b450b89c6142a29ac4e309c23aea288c6171dd5142e270900489e3160c22044ef802a39da274c7330c7510ce151843289b70ae40d144338396073c17981f887d3075409543b783b60eda1eac4e109dd0eae20581db25910cc618181cc848b4b1c095422b91960766417812a82cb0d5c10c411d83aa076c72940af89d62de203ac2fd0e5901c603880750b6e05aa037c06f02ca14e430b83d507d2091437483ab005e08ac08e82b908663ea46688cd51efe3d2c274865b241623044658221043e477c45f87d3034607440ec81cb039a092417e82091f560cc419b80af0db510ce2708f510b3e4e6a1eac433059a10cc1d580010456091408e861719b60ae41ef86e709b60f5444d84c30a1e100420287d103a2072c0e683a107ba09842f088c0886708ac122811d0c2e336c15c82e106fe0dcc21984db9f523e947bf8f990946129e32d88c08867184c1ea889b098a23042a8877b07690f5630b91b90a6a15d2115c61719b600c411585e70005091666d8033048a247208ecf5d09b6047430b83d4845708ac66b4427905a103e43b91cd0aee0f8a1c7c87711460d9e9c683e482cb184c0b2884100de05941b382b90822109c30b86810fa2068c376882d1056477c43b88cd11820e3c2058e092672103c28e8e0a871f194c32b86170a163eba1b3c6170066117c9f1838f08fa065c66c836712e1109e30b82b919823dd47b8838f094615b47b6438f8c2e0e3c9f1892f0ad6129c23e84870dd613c42b0857c82cb01bc30b82b902ca109c26d86650dd20fa40ea81a323be230432d8433006218047bf442780de059430b82b90822163430b82b90d021f4496581a3105a477c43b88a311821bb421386ef0816144470146ef8c2e13147d246ed9f36102c700458d9eea3db47b884a30adb230432b865b1ef20ec47b444118ada3d521f4cfa509c23ec20b2c61705720e3c0b284db0cca104446091df0d02068a0b2c617071e24bc2a882b902ca0fa434087d10346101441691df11462304200892f0aa2143c260858c8d0307540e98e0487d33dd47b883e90d0105967ae816523f51bae01983970c1e11f421e46e78c061b9a374cf9f09c23e62373c6090a062c72371c61306920adc1d0821a8dbf110421e85cd0b521622332cf7509c2) (ReplayFast.packedGroup 6 0x161c00c83d3032a0f5c0cc800101f20aa40dd81b30c3a07da2f3c08300e60f4c1eb85e712ea07dc31181b492eb020c4ba89c58d96490a2f3c587003206540cc89c4810713442f3808293d3074c0eb8d488bcf066c0ca83d7078a00e404b8099091a134413d4587833606541eb83c509a2161c2f38039012e290404c49659436011c4b24983948631322f3c4d10107020c2f3494d8146088c4af463384464d4a2f3ca431981020e00b8a448103066c0ca8197010625340408b17008a2892040c081010a2aa22c3c4d10aa217ec0ca81970c06066403981530b0e16143199295011600d401780fb0a1e270c4f484d9130613642f38787802e33122f3c5510f0e179c260498387ae0f1413c8d671982356464c865b0982227c443898293d315444f48d671ab2326496b8443088e14dc6ae49e98aa2005c6698cc519124b5c22184470a6e33224c1d1db086211b404149638c4219e24b0c22323b1251e0cd819712c229344c180451641219e30e886684230844134887c927b115c3274937882e493a498c0151acd022e00085fb032a065c30180190272161a041c19b032a24f404189310096251c045895e9263066c0ca8197126e022c4984083832a065c0248083008e27a249ec93d008e27da49ec19b032e258c025893c94a311d412881fc9477196c1024a27802e35824fbc195032e289c04089f69387358400b8ccc92eb17ec1e68603078a25d2039c073032a06640d886cd01f2188c2fd8603242206c42c282af003126de0a9858692eb0d742c580188cdb1b2c0d846338bf6180c2c383590b0901ce1e683d7048e01cc3108a508a1b19549a8407387ae0f341238a3b0c2a295433683d7079a091c021860907a6066c0cb860d0c06066430f86170e9a25d4039800503f2108428682e1003618cc6a48dc318ea340415e84eb138600ac4db463387a60f3417081970332102c62d8c7d18a6297415e8b7b0c6626da4bac3d7079a091c52a861f0c2e00040168a570c12065c301819914b233644ba80e902a6140a4bacdc30c120f4c0cd8195079a180c28682e11a020af42758a8900fe25d252cc3d7079a091c52a861f0c2e00040168a570c12065c306819914b213640748a5b08420f4c1e682e10c121d341eb81f914ba004c63e4a5d89d6314c0ed840b15b21b545774a5b99c213ac65a4a59843a0f5c1e6824714aa00b452b8a59189a076c205852c94b313445214a57997a005c2688d3694ab19b41eb83cd048e29540168cc9002e13446ae4a558336065c03980051476185467a8c671a7e18241e98197079a180c1eb81990c3e185c6ce850d05c207e46cb82bd03b626da336c3d7079a091c3368a5194761852527c0131969292e0098cc8948f13849654a45802a3132521c013002e3172520c48d04f528fe91e8a3d802a318251dc6090bf606541e6860d0c060f1436586cd0b0a00640b0835c946f13ec27f860e946b1b1c1594a33853a07da517c1e3039928a600789bf037607845b94a2198021d2a50ec54726392826005861d1411285e50081cf074e0f72506c4472379282650480f29417003c4df8a09969e06ea501c54b26fd28060e68297039d27fe0f280f293fb0bec15841ab834e06ac37e49fb8a7a16c430749f987420e6c1e083bf05c21b0415b43a3874603f24fac37f0f2d27ce25485b588d616d433949f1868248a24f7c623036d0e061c0824693db18a40db44bb8c2e193205ec4bb01790d9636082d306c926d615481f5136a038c07b813c93d70df40b74453862e114a4f3c6c1192527963598b0c93c7097c988463f862e059431f923085e30bc416382b282db09cc62540e781ce03b42d9816c93c31b0415a4925802a3a1a136c26d124927764ee89e10aca159c8ac49e1a2c615a48a749dda0d2417c2b1905c939f2db434d49cd939a40e481785632059273692d85690ace43024e5c03f0692099410d49bf801e30d24ddc03f182d204e409910f208215a487d48139026159c2b1903e9027204c82549b58d9a13524d8c03f042d26be311867293570b4c31381b4934b148417f8100932f265c0564885910a234c5fb45618076158409c49a1933a43c487b84e51fd926764ce93a91fe1267627584e32215266e177832101f1265e2c485a9173508be1178218854f0d7c15349958d9a0aca4c9c6c7056d21862dc816c86171b1c36587b0854f0c2c430421386aa00ec10940bd854e02f21b2c3650569263e35f84d493170e8414d83dc930f152c3a247ad891e1eb248ac6171229261633a867107070e0c4bfc5b10f2d25f6228843c92e3169c29e85cd0c1d200e40183f692df111c217475f8ac6195c3af4967862e0c7437b480387f2200c26a494f8baa1252323c3f707ea14f45cf441988324e8c323494b849a0944884471d89c21c7230cc61910c5252616f92dc82b3122c278407982b201e2035c06b01be2eca480c007120115c601e85708f7b1ef4533420f8cb2083a3eac00b0fa9182e32c860a818f185c06346ff807a1bfa278c03d09e1239601d88e492830e9c140493982b204e2496c24f1f6d249612e83dc9247187c850491f84662c3a3c6c61d0f19038601880e0923b00dc10c491b802639a2032c03f0466086433a867308b6019248cc48b07fd245e00b8f66894300e4250488f88da223a48ac6af0c8d1ea632a87a8858715444bd42678586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100a34bc17f01f504d64d28521033204d40fa467d84460692323c5d30bb207d22d1c3030a4e168a31fc355056d15861a185608b47100c20081cf039a168c09480258c8a00943ac872e8b4717d42a580250e5e1a5c2d144318ca211d4442843086d31e6c19b824f06d116e619b836882d716e41c2816a883b12a420e83f48c6f0f2418f80e68c6b158c8df46098c12134a307c2b7056617cc1b9828486cb075c66142278c26469c28f8226803300641b2460d8032279a304c0191005180e00c878884db006413645fb8032191a2f5c019146d17a600c8a288bcf00644fd45df8032262a2e0c0190bbd16f600c89ba8b33006431f4587803225c2229c01908a515fe00c8a0a8ae3006450444f98032285a268c0191201130e00c8894893700643c6412f803204ba23dc0190ae1038600c80e0872700641c9443580321c621f8c0190afd0f7600c849a872f00641cb439580320e5211ec01904790f5e00c84f8820f006408340b1803202c206bc01901ad08e600c823887a7006460b423f803208fa1e6c01913590d8e00c8362841b0064106436180320d821e2c019169d0eee00c8bf28677006419d436d80322f9a186c01906190cd600c833480530064014435380320d4a18dc0190fe50c3e00c886c855f0064307428580320f72129c4e10775089e00c84030b9e29e426985e908f5082e47a88d10e6a082c33e86370c6a074420281cd08020b8c2878bce84171cd447a88d1086a1c3428782e308020734202872a83df006422b86210a6e0fcc0008417082a104c1888395158e183c2d586710cf20a845d341df89162a0a0cdc6570ac621720ccc2ff1325065e01c8a4880cf019c060419584760a944f64185806a06149e6418b82fe242c0bcc0fb0636044a0b0c62511f1054e314870a820b188422b8a8300020fd2055c563085d02962b187a2813b00e462f408b84461f3c5a64083888e476a040c6571ab501ce19582b913c10096361872c803b08cc4f7401b8d960d5c15b40198bf6180c01281df0036007400b808100e60d5c00c8c4d0bd6122c4db4081803a005c00d8025006e3132039c199032a03ec287801d002e006c01281df18b2313464285eb0916054c2368c6b18e2195c96d4021a3be04aa00ec4d118ba006e00d819b03320084011801d124e06540cc80f902a6134401281df0bf60f4c30183d703de07dc30e92110b12006415786148037009400d80810062001403940818106004c04580ab0105006e04184d1013a020400d808b804a00dc0458002813b004c041401b804a00c40cc819501f6010c001801b07f617ac004850f02a6020c2688a4f1496027400980a4813b0f9443a91f7098624c2041c09d01064cdc00280090a1e314c6338153023231c204ec1050116027208cc4e31915022e0008195033203e407d8153004a066c30686030bd6025c1fd801b044e022c157820b128e18541f8846a820b00940018037013b13444c14083804a00c4039c2370da1011e0e981a2805711d43299214804b020c268802b004a00b44e1819b032e020c039802500f6110c30685fb0b0e18240ca8161033203ec28784d1008e3564687815325b2359a023c19b032e020c039802500f6110c015802d0c1a17ec2c38609032a05840cc80fb0a1e054c3c3801719724b646694025804a2d02015c083032a065c2c3813b09a20094039819b0332054c00180fb0a1e02740238d591932359c004800500f6110c0154047808e28f204ec19b032e32846d28009000a01ec6c987e919f1011e0cd819719d20024002807b08861eec015d2d91a2e4a9c675402589a206540cc808301f20b8c2f3858700320cac01282490056011c6358c5d18b60abc32d8209107e46740e281d5248631d2023c02b004a09240cc8195010603e42f3858700320cac00a8d611a6e0abc32d8223041220f48ef92fd248635b2015c3d7078a0f4c1e68a3e804b06540cc8083005603e42f380730b0e00641e9819b079a0f5c1e28097000200d415485bd147e066c0ca809d08da0f5c1e981ef004a34dc00a8c5a804b065c1118047004a317462c8c53028a070450a40258336065c0cc81d3166e24d401289a8808f0064195819b032a065c5628a6b140e254402381191632346a015c02b189a02ae2688081802a3302015c5e7010601cc2c383d3033606540c58197079a0f5c1e2819909a209e40f7802b187648f46308d3b03a6028c4ac8933124e25144a989510b320db408c85c1050a094c0558179020a4d3a015c3d70bce0f4c26881ef078a09e44ab8081010601cc2c380190656066c0cc830f1a6e316c12680a312a624ac01589e9082e25a2187c65b033606540cb8223040e211441e87e523be24a462e824d12be29d450a8047061d24a6111819b0332028c4a6930725fa24a44a8824d088635b40158417128d255e0418ccd09a2289a040c0430bce020c039858700320cac0cd860d0c060f5c1e2846b09a209e44ba808108da27dc4ab8d811ac231ac4b58d4292af111c4ab49f7833635f46ae8c671a7e25ae126894c92af0f5c1e981ef0336255c69b8c5b1a760934051896a92af0f4c0cd83cd07ae0f144fb923d18c2074c051895693ef088c58c497587ae0f4c0f786030c1a010c2358073189a32f46608cc5199a332411181d3088e2b0a2f3c4d1032a065c2c389750276179a4bac08300e6) (ReplayFast.packedGroup 6 0x8ba254c5a90951130e18384c2949705d4233824300ba190c33a4a49897202fa522c62d0fa61432521cc630395290600786290a6e31fc33c454f85f603f21a0c54f0c260d0242ec00f10ba052a51fc26b043528f632d9104946f07e40f98319039d28c61d383a101f1175e2ea85d70d3128a6111842890d3005472443878f220a12182c3870609144e2898868944f0a749354a258bfa18142354a1d85421ae250dc5a90b9a0aba50bca071ce6075472747ab8b9e15bc23e82ae8e63003427b86cd0c11009e17f81990a42009c3668730854700ec1aa84250f5608620adc2fb006a05fc2e880f902b628541a5828512ea097c1518096942b0364158415b82b60cfc09c402594ca2af42938303014e009419842cf85920b3c1424a0b8b024f3c92083592759244e01c8394912f21dc4518366904b159c44b8c9c8e5f083c19b872e904320944898821251127ee0198b9093ab188c070435186a20a124dbc6c706aa25324d9c26f006e085c033809a90bb00743218c0c8a9f002c4db454185f6280442e828487eb1b2c1ab82b48677121c23e800d0bd60fd419d83f8883b105c20e428d8f1e4b7a0e3d1dd2372014c1f3814313a902ce14685410a9e02cc4d989fb038e03f24fdc9b3064e029c3a349b3854a27ea059c0b3051a151c30f89b28e9717d42fe8be2851b0c9c1468a6f0e95282621c843d007a1622503ce3f2172075c84b43298a9e0ca43a549fb864e07da3e7c1d303aa39923acd0a11cb2076c88947458e8a1f3c72b474583a60754749471da15642c427090a68dc346dc84d465d8e3a1d6489e40b38cba1b1c059465d8cba1d143a386e10c291d1632e83c90c2a1b843a285fd0d961e5a035c37d00d523b6007849a829b1b3417d814c83b30af499c81d503b223b24fbc41308c20fca227c44f055d27be9da82d107722b724f6c0171bf91bd63c986f5199e1be24c7c4f5131d27a623e935690bf217c733414d856605344c1c3730be628044c149e7859a27c24e1c03907b913ce28d84f3055d015602a9338904b139415e88249377003431482d107720aca4c1ccdb050912ae17e9298813312ac25c809888ff11fc21e441d8c3610041ff841d0c36260a43ac875189e0ddc0b746358cae18d24dbd1f505f60b442e4472d83a226fa247c0fd14321cb2240c48f090126d600684ff01d912be1ae82b082cf059c142408d895e02324d6c2d514451ffe16880908f6b0b4411247b38c2607340dc81cb100606da3a6ce410ca63912349c27118950d0616892e686170b6c1424201943a1d120b5c07b0cf249f40b5407580ea1a4c10083a913520984142837506f226ba03ac3a9061626a41a087b50ffe1ec42fa82fd00ea4edc08b874c868308041d48341052e1dd2100c3a904020c2c65b4201a5360ea44d48261050a0b2c97383a90d8e08043d985d716bd0d061a08357050a09ec4d4c2ed145d25ae3298b6690b70a549f182468e7f1b2c4b544d785de0b1c158435f80721cfa0afc02d02fe0d7c142835302bd0d7e01682630172025a19cc4d709a6100c53c85cf0b4e1514157430586be0c1442d83388a9315342a489938c0a17f402f846a878b0e6c1e243f180660fc2229c37308a512a62e784a9055d262e2a58748930717542fd469f8c3a18521dcc399037606e418c83c482fb05f434f83b892eb097c0e44971913e221c9c2496d877e0f2c13c496b86ae253615a894d056d25a69a59355082e257e2ea83f492b3050409d8377176504b636086250dfa00344f080ef06f204b4430408d811a25b24abc73527ed254e1118a3a92a312241b6494d862e04cc0cf8bff0051252e15482ab10f9252617b834905611f5600587d5037206ec14e8284928f002c4a44945807608cc00e8219042e06ec5d78297107d1e8e1ff8403082a1e8a1fbc45701390fd600683f507ee12a42f5436387fe100425483629277333c0dd47718ade1dc415784b70d3124d620080fb02221082499c303014e24c69e981009253312c18083a701f1127e287849e868700ec10c8217069e0d0c494492b8816076c967492984b20a1236ec0550db9249e158830f04311eae15a898d00510fbe365803b253216641f7477d8d42100c3cc93888d371eac34d45a5869a1df41d282b682ab16941b8815481a70c94069811292030efc1e5827e91eb0ea43d948d18ce228c433a48bd8c3647cc49d8327268a4d2a3d6c4890872185422d84510cbe100c1ff87ad0a7e0aba44ac3790509006600c811687730dc41dc4643854a190c5d3441f883e493a442c005236510d615784350f1921d64e9928a896312c41574067896a019a322c54f06521d220eec64503ba1d2c35d861f0df91dae921876b00f921b67b7894b21c521760e783a719b603e4080854302260b442f2483f86e60e6c142460d85f618322e4c1bb03720ac42e483c4907b003c0e581cd137e27b4401c3a10c0504be01d812e8fe71abc34c468d89e233fc2c1835b0d19116622c83348fd3185c45e47658eca08243cc82490d411f863e9862c8f9f44440ed909e8f7705fc07c47a38a4a0aba3c6c5250805120624082ae8f13119c1fc43a3874606223c3c65b118d1c7638e912109ca3ff23acc50b224d1cbe422880b02451cae0bf81388e33003427b86088e17160494c89b52481036e36283030a422b3407e810109ae036c3f046d18b9e)) (q (ReplayFast.packedGroup 6 0x51e4ca83b9028d045e17d81168f5f260c15945339dd63b9c2998ef08a07140c87745db8bb61eba4f8c0171f1111ce23983fe87470e8c07d44378bb610da4ecc2331239271e91c8bd4934f4d2c9aa850f08da02024c8c39b04f5191e32393da931f090c4a1498784662902430c6210ce90e161c2886092a3394c74481d51c8524fe293810090b719e442d867692270e641ae4105895a12dc082485b8c2e2c0a3d6c62113091eae28f800d09ee0fe430984d28ee3276408243398d9a0ce2397c82f14ad05e60bc81008d7f051439745078012271a191c6250d7e0c8c2d5898e88ab17fc302850713ed0e461c880ee889f115422746b597361eac07245c1807a116c01e847b0879116e22d8451143617022c3c6170d6a4d1a1fdc1ef08ae27a42c38ac7087200041fd893c88ff00e423f4723847e205433c837f03751c6601a93cb17d1032e63b85a906bd032626c80c30572032c06486fb0dfa286498b89a68b9b10144ab45338a663bcc14792108a670a3c77786570c22228c2998ee90ac6131432b85630f9a3ac400684d907f2110c52a45338d9a1734314800f0e32182475884d90a66015432b81771de517363668ed302ee3bcc32b88bb23c220bc47985cd09b22c6c2878bcf05c60acc15c8a571bc1173602a82bd1d620a3c39845a7846648ea299c2b9057a26540a38ed3001e0ee2297c17f01f200d46278139056228541be8cac8913401481284211fa5074e50b8a0703a6076c87944378e462fd2210c5670cb20cdc65d8b45113e1e648d686a10492182a20dc52f086e122449f843907fe14cc29f85cd141217fc2d3841b03de108231ec45b08a20aba21bc7710c2606c421b456f91de232492244378ee2184c24483ff0a6614fc1ca89510f5a15e421b856f055e12dc31e869d10b60dec4f8477189120ffc299853f0c2a1dc448984388ee312241ff85330a7e15e43b8497da6863daa0e9c1d3140d24fe24484030a32244e22d84b0921f004c71d47679dba138476b44b187fe100c29284b08e43004c72f441b8912185c4bc87f30d5e243c39088f50c2a1d9c338845108b60ffc20d82ae8e4312243f986170a661c8430a490f8bae14ca481c0151d2122461d08399043520560f081e3050913460f081e30c4e134416e82848cc318b42d9c223105e1f4c94345b1882e4b020bdc17b063a262c200459f92ae4e2c940429385aa27820aac293121e05522c8c0131cc10116022893f0092294a022c045009626422acc349050914e611386148507194c1414503a1f2158c878444b84b609ac014883f1239102619e837b04290dc612c8367867a0a12147c28f0a720d9c30981b1044e3b64270861f154a185c55181931da63b7c1b28dde86cf0a3c30f861303623b72147c28f0c3e0d9c3158192851f0d9c14781d503b62a8c6f0428f8c3e0a3c6f78aa3002a3bba147c621051e2ad455180151dc90a3e48982270c42187c1b3862b033a138455181f30b3e1cd46618661189207644be8c570a322bfc28185910bfe16bc2d385b30b6210845798b0714262c44577828f06e2101c2048815120622442ac844a92fb100409489870a8a2bfa2cfc59f1de1244e1138de9002a2a8c77443b79172477c20581db076e330a368c5250da1198677285e31bc1167e00a8df08aef11f44be419385fe064a288c50f0d490d9e30b8abf06ce3c8c28889131e21144630b8abf06ce3c8c2cf82270aee2a8c2888017112e3aac30884930cc22aea55fc6170c423c1a55dc65b1df12ae619e8037156f23641424ab58c423792377d2790dde2f3a3adc8971371064e5ce81930eb50ca619486f89567196432b8ef495631b2c3bd412d85aa04b2035c00106b2490437f858300d604fa557cabf17fa100a555c03d07b9244e4898aab1d550d9e1b38aaf1e210d9e329861110ee228c1138f1906ce167a557cdeb0942004c7554aad912e1842555c01715463baa330c03704de085c330869c954b184c30b81b11db5167e5528aa30b3d2aa69418952954f111c32d8427081e074442281cb0492254a552c0151549109e32d8447084e2d32552c61f0c2e3a5203cc00500f12a8e17d80b69543138c2b292048dc7184c01d86e30545297652e82b2912b0e6c44a40d9864203640894a9f8ff605144e849438c2e250a54ec45f013924e60178938933f11d412891968c1f1cd44cf40b79402184c05b860e92bf0ffc4af840095371e443394a9993ce0a1416382ef15b92816502843f08b60aba54bd095152b005471e4a93a14a2a4600a8e4a8d4f195c3534a8f82562a3696393629517005c7a64517882a145a544c32517b92a1e00a8e8c950b0f040fc4a818a1e4d8a53fc0131ce929f60098e6e94f7196432d915894eb29a43054a73802639c2122c2450cc929c69af866494db0af43d44a6b8cb6083c534c7d30b7d299e2b2866494c3099414246f79022197224fc403080a127a2a3c6f70dfa151c9ee4a5f8e6a31045e74a5d93060ada52dd3c10201296615a83b91469295e0ed81a28e8b06743a24a558cae2aea0c2c5f7030917a631485e8949f195c5ed4a41948248ea37ac61f0de9169636585a4825b1404096457f8c5215fa261c00b0985292e3148a4a944f0c7c513474b8e9612a2059c64101652516311894492d3186c4b44a4d8c422ed20efc03903bd06560078194939f09644e7422f867a) (q (ReplayFast.packedGroup 6 0xa2e27088112069009e2908026840314247644047804a08040239041065e412c40986a682ef47541fc404784020a2c813804702ee0c8c8238e27004a410c82588bb105e076c09584f71f890a2e1008e270402011c012828b20820ce44d3904a86734d8482383e9208a194c19c43e9882e4b0440e4339882e47848fb896908022a047e2428b808e105c597420186720d8c2c58025008e0cbc14584bd015a146c00a82011c7222ec41783e88403146c0068e391176158c41781f31c6a38c439a81d503462c1c15c82008b170a2c1978047004a162c00a8e351c72195c2b187cd12d2383a2c5c0470a371b0468343e99c6238d41f48e0e89ef1b343d584f7244e25dc58d851b0b1514e626c8054865f04dc023432386460cba023c047278d0ce600a8e36808f011c19c80250a7222c482545ef8c6a11b49cc873c8baf1fcc4bc84030bae23d22ccc97917fa214a29cc047067200941b286570ac618448e6896f23c247dc4bd80150a71147628e84008a73383c6ee80052366005c6fb451d8a1e1cf227ac657118d0ce619c8a0920f90a0e1278657235e46fc3ae82828673011c012828b2096410419c9043204e195c36688c10c2a187c82383b71c4d0ce619c828b94120a2a269c2b9144641ec1db8e2e886f111c5bc442b888e02ba1c2c0151bed0d9600a8e38844f230c47788d3233a1e6c12784290e1a1a2c8d7822703890ce682086cd24850a4632b865b20b5089e11083330521011e012804705c627141139061205640f40ea833906ca194c831835705120e121b2c8c3119646744178017038a06847a38249043a10aa19cd02b20c2075483382e3004a413432d88110b3e4192113c9c5008e089c19c9037209242141b2881109e90d9601290590cb62044556908e8673089c4e28047004a0ce421b881109a6411c82184e10d960d5c15a8cd705720d9476044d38672204426981d5002a38d40fac2e303ea4e2c37744f58d960d5c0df82b5006e0ae48f5882d002e225c7a844d38d9606fc01b8a8a886f0b8c0128811086e411c81d904309c2196c2f74437886e075417184d30cb6230c46488ef002a297c71a44d383aa415c2708cc31c5110de00a8e308673409c8188811067240d21b2c9bd088e20ca19cc4e106ca3892113c227058e41f2113c339008e27140128811086e484430981bf006e089c00b8f4a886f10dc17184f52082411c81d90430d92196c3089281239a143c9b884d30aa213642af92a908da1dca27ac2e30d9614e483b905120f6075432d859e886f0d8c8134385802e3d1a0dfc3570b320ad2023c025138a011c0df90372092421400d8add20b20ae432d8498837f00940df9043207a006c56e903b0572196c8f088cd102226f482341bf804a06fc830902b03aa006c826865b002e33bc40888cb1e8e3b14832882f005a04ac51c8fc8837f00941b186cb00362b7415b82b906560e1432d88c3119646bc477882f0492093c12691eb034642047a681bf09261df21c2d05323d620ac46689bd0fb6415a1b1c0151c49011e4e2804706730b1c8204047804a0ce400d8add05720d8c32d88c123be011c8f58e3086c728248284339a05e0b1e364853885833d0c0098e2685170054717405b84d2016a0b0caaf0396273c51b405b90a610dc4bc4025804a0bec4ca4025804a265405b86150d96016a049c0f9175603f202dd075107619643b0906e804b26540b08303132a016c0128161001e073c55e8527127e000c04985dd12650586839805b004a265441e81d103ca41b40b0907112ae10140d5c363029505864ca8117004902d616f8b0f0a020a2a02dd05d132a02d4012833900b641c427088c123720cc40f282c080b702d401286bb067218441c784d909c63f2c5c7894705be2c3c8f281ab00b60e1205ac339016a41c446091b909c200944ca8161058341b40848e2c82c34edc0bd83d9080a0b0205ac025067238b405a906d081623048dc83e509b2138c7e5800b171e0b7c58791e501da016c1c28328816b00944ca81e5276e4e841d089a9047e26aa012c9950a3a00940b086c7012202d416382cd0a81058627a81610a39009628e802513291d86578904e8a3b41cc816876120e2147483688c11172232c417873509ea188471681db0c7604ac202895f1f951476816876109ea186c4ca907106724d2c20b89690a1e3f2c54781d10a391d86306899489eb417427a89950e271b1c17e8a5c89d3232c46092a9105e22e426c84e9034513d627a8712878b0b3415883c5112a19ca389c339155a41c227ac4f51c59191e36089e10566151c195877f0ec116360e581cd04920b8c0fe92490e2513d681684f5132a1634837843310fd16364ca881120ea211c19c80131e920e3c64a84e3209e3f2c67788851d8d147e3f48a03018d13d619c907309ea41c427092a9080a38b40e8899503b641b42c6851d83d219342ce874889eb13d4716451583a2072c0e6824905c6215a27ac81120ea07444ca84f520de4b0c43f44f5932a46a460884f50a1e072c3f6840289eb26549dc871285ff105c53241938326487a15dc2d112921f52058c0b106922ae20fac3d918f64eba013c1f51636009c17f89a50576191a19cd06b0a3e0ce2191c51d0a36145431284f5064627dc1574a13a65a0a124cac995207d147e28f906a94131b3429c4a07801e10724cac0151c59) (ReplayFast.packedGroup 6 0x168e2d186b5088e05442b29207002e00544088e088d6b0a9c346c017002a38022d9c4e309c2405a10ac357045a097410a45378cb6055a288cde914523a2a153c2a70e2a128429b44f788364152153c4a1054e11a21d4d1ed10e90a9e25082a686b7160c37f835b19fe05cc337868d07521de21cac0151bc501ae01e806a854f0a9c1ca803d007e13dc44943958a220e542d1c01727790e561118429002a0e542c3c0171c0d144629b8511091114de1538385802e0e12288c5830dfe0d6c0b981410cde0604346406b80d6000a27bc41b002e3a8411184291e9d13d624689b3013913ce20d8f60854f128415344bf90221c7224fc4e100a90a9e1538469802a0fc600b8df88723136425f839085f31b2c17c834d056d0a9e153846909420fc21f9c015002e37fa1f8c2a707e60fc431e86b487e30fc400a80171bfe146464143f1854e0fcc08a83df25ee1464182c01102220e8a153c4a1060a127c279841b054e06f413e81f307e2005c00a85071bfd0fc620d8017272e00cc00b83f1049e005400185451c0a00140ea8df509c62b2a182c30509e7127c250841b002a005c269ce071452376224fc4a1091300544f64469925e117c9f18cd707b608dc3b7885a886310149d7441f8f1e0b8220cc0151bd10fce2438579239d0fa600a8e88860b16741f842a7858e12840a8c01702a10a4601b826f042d05de26c817684b30bbc159425584aa10c212bc257054d055e1118207034a016e19582b92451011e02d804702ae325494f81bf85f6064612c8093037e073202dc19100b6011c0ab81e905f6073c0e68a0104ca0dc40498285124e0ac45998001059a107c0894191808e32540abc19102ad029e0538303157a24fc2ee93d885171abc33941f583a21dd20abc02505160a4402d804702ae424c0a6907d0ac6146c8478305210a424c2b190371c6e076c12281f51fa90c164b493551faa11b453841f585f6073450081f907820f241ae84d682af016c14580250522188418283e907e61064244849f03ea184446588a3105e11a42b1851d0f9a10147e781571c1d11a671c8fd708d2421a24fc05b0c420fcc0128291001a257c202849f09a6158c30888a30c6a14dc23684d92326100a269ce3902ae421a24fc025052207d2244d34b12d24d54287846d0912184431a88a326c63f5a244c08121211066310829120b6415c71485630832414c0ed87cd12ae3f1c202895e8833415c4b487cd1f8d0fce25e8047004a0a4402d9039139a40d41f990310f9a18d44618fc308da127c4af43f3882e25a47e189710cc90fa628d805a860b0a2c02d86210dde009414880470a360c141f4841907e6232c417814d1c5e3f3483b846983b604aa1f9c0250c424d2c20b93550b0e11b42348b6b07e511a69a5854509e61eaa20cc73112d2257c7179077080a055a1f4c14d20f50c16571905083eb38d4841801303b63d4467783e8837f2a240fc405b80b60646389804682631b2c1ab801b249a48a409881be80b707d402d8047004a064410888b120d108d6234877c82c309a40b08af08323064402d828b008e0094182838710aa325455182fb253e2804049826518c62a241b88285056208d4586438784d24a7a182c419060a424c42a8386860b0a44182885505220f1c2b186110c6a21dc451846d0a3a25ec20184050a1e0f6424485e505f6024c94f443588ea18d2182cd2f1a66416c84388c123be0bec94f81cd257e092442a81d1043e46bc84881a3060a167a20cc29104ea10642b1843520b2422c4dc871f114616cc4bd8ecf110a3f5221ac4352102415471981db081633bc9548ecb09c646cc0028fd0886b158c2c68c051182074419591df03460ae44fe44198522416c84690870e061c7c43b85b31c721064271810888333b444428fd68323011c0c88c9503d2167417d929f1402024c132811306e20a141e2c2cd05610e1e41b908e83230094023805b051618340c884190c2e07a42ce82fb253e0734500809302260e1c357816d078a0a121c3d29f05f6423484483871202158c41684f9114614445af4419852219ec1e3c8c123be0e1e17d929f039a4f540e885f30e19064630682910c22230420791df0886185c0f4859d05f64a7c3a481cd140209c420c81d1050a10d40d0879503210a2e108804683eb016c81583872062011c25e802503ea40e44e684f510aa40d20fad0370516204481a83c720521294329903315e223540e881f4870f12f40238025138a40e44e6860d09ed016e02d85a3008d0c3e17e801a80b7011c012805b0d7641f4817821120fe41dc45d882f0cae230482f82fb039a074426981a284231b2c17d87af253504c666d8131039608061878214826309641c3821080b727143778047004a1aec82f907f0cae41f43ed8c9524863d2c02d907908ea07f409882008fb741fc82886570f551f565ae81ce8f570bec94f859d039a4afc12481d1043a088c764877320f2250c4ad877d890212c23b9c62d235e1d86417875d86561c360d182b905611bbe35d902e80b7016c57846bb829a011a2afc6571116157a353c1bf003514de8ea85368b171b0c683412d8a0204b4284c46725e9136e095882f0e3d064e537819287d3471476643399182477c26d8090808f011c19c83e9032513de27a903487d329bc023433993be011a197c2b901210c8e329865b20a9)))) (q (q (ReplayFast.packedGroup 6 0x426a3bec77d12852bce50491b695df221c4b74aeb888e196c3088b7f10ee11b493a8bde95ab158c56a4ae9888e2952573c22314892b9638b8eb69247188c4914aa9919633bc3e98aa895c7005c7be4adf850a09946254add8ca6195c50d918d13aa215c7944adb802e0ed256cc6570ca6461a56bc623044a06ec1198040846b08f411a867895ab111c9024ad38e2e3c72567ce810ca23a1a565c6570ca6459a564c0151cf52b0e32990e68d171a8c3454ac1866e47fa51ec65914792ace5598f00942f195432c8a7b0836459a3e1c0070f85239e50b88e6906320c487f86512209229645285db0805287e50f912e957f28648544abb8f362d2255cc65b108123464688b0b0ce52696124846d1349208622388aa810720840414ab5866e4692538d1af23c2202404381248c1326a430447578eae100a420ca71108219548bd4ab180263a1223ec47d26f52a965ae859e9517004c7204a8580263942540c30d06da092423681fc94f3262c3244a718cb2210252cca01039a2a149ea4a33837228cc0dd4a53801e08cc42e801d135e0a9457b4a478d5e22f2396c2b90e5903ce16b80f2946f196c32b912a943f195c8a14a1b8cb6194c32b91469433196c32b90b29427108c5094a178ca6195c86b4a138cae23ea501c5690e1d18269898a128a73182415c853886170c2c0dd44e983b6102c2744717888e1c5a2cfc1cf03960b8c0e8859e93fb196c32b90ec93db11b42764515a352304439a879b00b2145428793c3275d273e32d8e6c9367195c72e49639eee004c72d4935a1f2211c87a48219106111c9b747bf88da2efa2e4c4470b911eb60098f7a8ee329e449a40b7935202da098c30f02611b1e22b87ac89470af42514079805e01e231bc6c714b112b6192863680cb184c032437184ca0dc21d9cba70ee104d625683b2804f04d4013476588ae258a2e4c6570f7d0bc636382f080b7067402d44ed8cb21d92193c4e51041077619381dc816f02dc2e4418d831a13b241acf8100263992418c6570ca6446240fc0131c7d18fe0098e7a854718fc15183a108491fc69598bbe8fb7473442347ab8ad21fc23abca79092a1a6e2fa81288d2f243c7aa462f903e3de22a6ca2d1e5512de01a852714ca1a5c53c854d0c5e47b40c5416f8cb6030415386cb096e011c01a924125320d64945898d0fb605fc17b8c4f252a15cc1be80df02de0a1405c92130c0d12de3ab80c180b646da031c44909264b0401b826f0d3a026c10b84b700c60302241c28504c61acc34d43e989064d5a163c0151c81055e358846a80b728244d9805b13da196c0ab89c5058e064c1f481d5002a3a2c96084051d1e255c4088e8c838b026438c405b9412273c0ea89b30ca627b4365824f0f560b8c0e28831106a477c8d681a300b646624f6c2c7103a055c3d349cf941227140ab83e8936700545048157054e39f24d2d20f013d1f3e2b2817782ee47ea24cc03523da26ca0abc2c7103a055a1d6c65b19dd055e09b815683b300546f34157938a064c1d68157138a0a9c3a481d90932196c4d282c68933005427288111ced07668ab91510f9e076424c47cf89ca12664089154875b12640ab82c7054e1f3c4e787db0759273e4e78015054e138c74281d913d9273e4e282a7002a39fa4d2c2a723f61f6e2a88565274e011a3e7c4e3138a16bc00a8e6b03b21f6a2d7c0151cc9055e0ab89cf0a6e1d2400a89a5058d14de00a8e1682af055c24cc9c50325055e00a89cf02ae126224fc1d519dd055e4e282c702ae1f3c920835905720b5429b865b0b5e37c46f7849f1bd51f3e3e7865b054e27de9cd80468f9f055c1638537910a378a0abc9c5058e111c0ab8035248214dc15c82d50f9e291c7344157888e0a9c023856502ae481c3ed4499939e271470a865b13ee490415c84991c3927de70a865b054e011c2b288c7102238824e7c2a71116005416382a71c32273c4428de6939f271415389cf1cfe15d4416889713db204474149cf854e39824dec65b0ca644924dcc0151cf926ce8e28994934b22143f68de48e3305fc38c4939912e3c522d7c17f127114162d785048a6f088c1ac844702ae14dc2a887e5272604fa4cac359248200d40bf8cb306fa4a520afd29924820c5c17b815e92ef088c7924537908a20b429b493f905e1f4c8ca4933802a3a0a449c0090839222e00a8e6e875b138c1d6487f802a38620abc65b12de220c44691df0fa6055a42bc447240d20ee00a8e609057005470a481d806e1a9a3f9cdd90fdb088c32d88cb19de1f4c0e08a3a8fb7204473444a7995e0502163c2a7058e011c1ac8199138a1f6c00b82a7058e011c94c82e324820ae41f787ed03aa068c41391df119223bc2538f871022297c7c247ed802e0a9c163804707de3e0432d86cb242220446838f8f119601bc41787d302ae3aaa3edc9c5054e0b1c023929905c6490415c8359002e3e6c0ea81a3104e066446488ef1f42204452f8f9e8f5f00546fe45a38b02282c920929906b21c2c55883170f220b8228fc0570a3d0b1e16385a28f572b7415b82b90656068c90482088edf196c104460184da180414246b589c6404a2d1c1510b460ec400b86b5026e4d342b284890cb6204400a88c71c111d2600a8e5e8d4f1b2c353471d8fee063a2d1c1370b451c3600a8e0a8ddf105c97045a38b460fca35dc223143d) (q (ReplayFast.packedGroup 6 0x11c219821904d6095442091370ace1f34306913284d7011c2198ab9273609ac19b85670e264a7c17d86930492097c0e682cf0c1607444218245120e45f4456917884d707fc8bd425594364e6a10cc43300522c9485790d70942430c48580470b7e1f4c26e860a83ff0bec0e781cd049207443b9416f866e0bec3ea416984461afa0a4c2fb039a073c50081f904e20f2466d84ae8283159c19b88da827729e4325411b8c4608fc33a40d18282248409d4029941200a437080d10cf6046c1ab86cb0036185438982ed10fa48a4378830f05c1046e01480d1192a3d74869811b218211d41e7902f0fb62efa08dc0d1192a0f3c0b4402981a200a408d881d08d1046e08d802904221a5a08dc0d1103a00a608d81bd0cf600a41f8411b8cf607fc12a80290846011c329869725c24a7c17d81cd029e024a068c0d10cf60524135821881a3046c0de83f102362a5433d814901a2046c0b782c6823719ec0a480d102360a64329826b168238ec4e28b548533084484c42198182426a08dc67b026e0522068c67b02921b2c03582a7094208641358f55212a426c8138fd91682094432a862d23f646bc3fd811b065646d4068426b8cf608440a442198cf6052425082a70d2e19ec0a484a10d964d045ab4169807e0e4c243816883ff00a459f8149005209542e984870d2e05a618682fb01264f4c5448a5a805309540a486e711ce011c4e6802927362d2a014c02904aa05243738047139a02b447381ff152247140c988a50b7e203400a8e111bbe39240a291ff0f361f341958a631c8e05a44f041ff8dce0b1a014c25502921b9c02389cd11ce00a410c8193192a42940ff832b0875086664a9098805309540a486e7008e27344738c95214a3f643e690a10d8200dc0c983970656086c10c82b5056e09ac18b802884ab052414c81bd07fa1b1436887c10326245c2b1836304a91bce0fe92b725511b461aa89c1168a04ca362c14900760d543738b0884ab3cb412a8fe687fb0a640a48b3708d10a660a4803b06aa0ff41e790a51fb2425c328843b213226dc09990a304920a6221dd0971682158c5ea8cd7113e2bbc76943fd829210ec8528fd90ca21a5c85283fd2132158c3e682a3214110ee0a483cf80760d5417d929f039a099449341498292434c85583cf205e10ec55a909a8877052485583cf16b2128421d871321a110ee86090d30f5640ba1e7c1490876426c1e7878088772d641e7c1491c86242c57d4363922e005c4868f588533223c0fe41498f3e052434b81490f3e0fc20a4c79f05320d8c54b8423139a011c0a48a9303260cdc55a81ffa1462d045214149884627340238a9303fe0cdc1cb83691aa205247f343979fb2428c8e288ad12b23b4a1b1c2990f3e2c9454b8363072e064e4ef8192872f0f3c36883970d8a3f0c46b902a872f15444e687ef091600e498585250a3210ec1cb80108da33fa486490bf096f138c22e43cfa14a2d04379902686c707fc54983cf096e0d8c362c36910d112de0ef89cc879f428c3fe902685331e7c54b84b7079e2c943628997164a1e7c1e782990ac6108c12786d10656236c43442998ac62d0484b8a4f118e11b4850860717d22cac14c82f704f5265e8e28423132e302c0c54997806a17f42fa89968d8b1e7c549445d88ba1fba25bc9df096d0f3e3cf8b3509161b141e7479f96b21e7c2118b25121627da3cfc79f16b30bec94f93d50be627e41584b5785f6296652c929e8f3f242c3cec7130942432485490c7008e27343cd85b98b721376124929e831b0dfc20f41498ac6093c19b85a10b7217e44cf88450f3e1e74237880b1146048c0928c9d029213740c64b45852a0a045ff89f925392d0e19588ac94872d1464e43f196860fc2152ca43054a31ca5aad0970db242725a7c4e30db12d2e7ef88d721692d268ff923711592d1644f922311592d0e00980151ea9113e544851905e603f21fec48b06be113c2a8841519ee0ff25a0cfd909c6425a2d6c5ad0b092cfe5458f5a967b11ec1c94b3b87f64d2a3e2c48b0f891026245850713d21c62187c81d077e0f2c204837f05020c3c4a545618782158259cc009171915861e882ef059d05e62fa85d50bba05e2034c03f00060d544e0817f084a04e42b080691966135c1e64b3786aa15ea151c6c105452b7e0f48ade966b390400a90989103158c440934923f5288e2fa8112932f16141d446df807e0efc1e5828116dd174e01f91cf0dbe265c2fa85d302f115ee01d91c502fe313c57f8561195d113e5cd91cf0af6113a4c8c79b0ad22cd24acd23723fd0b3e1678a228a5f00f437f858312b10f3e0bf83cf0c0e0a6413d834b074214ba161c2c3125d1b16945817f007a0f3c30380610172264409c44b5896a12a4303452188864bd2247c6c5060614842474b35866e157a485c15b05f605fc48585d127812cc6006930a965f0d2c1584b2b82fe1b04159890b01f20b249df416986fa05a2594c35519ad2ade1368ab6964f4f8c1ed845f046e216a592cb2521ae19548594b258cb219448574b21914617ba58fc30317392c7657f89f69637194c74d4b19a33e4b042718c36962f018c79746d1989e00d43684b09989e1b460bf86d116112c565548f0c9623000420e45b58d5e16d44a14b098b0a16b409c4b0780c62c0600a8a0911892bfe01d91ec8f43018c3d04afb802a) (ReplayFast.packedGroup 6 0x1b4474b475d92361b8601f89cb0dc11c9e1e788e88e1f415c540854e8b3345141e790888a9f452c1e79090878b0bec0b681e90789147e1118f1e886b18fc10443c5a6ce0f1414242018402195c4e742019d0e196473041618e2608040b042618cb20bec0e681cf03cf0744124872681d303a40f382611f1a08447cb841b11623e2a130c41b0e2615b41308f99026e05847d683b51efe22ec55487d31d52002494f92770492182c7a5426184221c4c2b68161253e0bec13081cd03f20bec66d82b106562a242a7850f253e092420d83b523c246bc8fb8f890e7a3df20f3c0e903ce1c4c1088f911f2e3e547c684351ef619440ff44358ca22a047c5939b079e3d1a0f3c1bf16761152074c71301d2079c21a856d14e5113e28f8598886b079c20d843501d20844426844f22c6453c89088bb105e4a7c17d8249039a46bc0e8875c889f113c20d884d0e1d113e9c0841b109a23048ef929f05f605b413081cd059e07440fc913d0256113c5448cdb20021ca64da84808e1f1c3c94f463f86560ac2074c1e7086a03a42b682110c7e1ca432b85630e42106c9b3929f05f605b40f48249039a4afc14281d1043a1e04158832b067e1dbc53480468f030ae40d1882d239a10bc22189428ee7195c53a43c5867e0f12394c41b14f918fe31f856da6aa4a7c3068695117903a607488b10ad91c9e46091af23be1d72387c2fb049209840e681f919b62f84158456d81d210d40f3841b04221c3c88f8a17118246a48ef91ad253e0bec0b6824904c207342b6860b059e0744781804722aa04ac516900a8e1f1c3c32c841b00261c9c02391e905f615b46f347278cb20cdc2b38a708e1f4e0420d929f05f605b413081cd059e07e40e89133089e2a2466d84810a9e26d42878a8f1ffd03a621a81e704221c3c31f9381253e0bec0b6824904c2073416781f903a2113c5448cdb0ba212042a780930562060c074850f23d20cac393865b04124afc422822311463cac9b18ebc8e4f452c54790088e1f106c8ac9381253e0bec0b68261039a0b3c0fc81d122fe113c54485d10902153c049818301d2143c547901a886b0e1c0f3421385f607a40e78a01039a09941b88adf124e0ac401d82cd0be9079e38981e7037e1154539821103ce06fc22a821305321c3c21a916703fe44aa387c29922a607fc88f421384261c3c53e8435886a29fa387d15915961c9a22ac60d08a906fe0df8b568427458c8ae914f22c2163438f84750e1e074441781fd13ba0684124821d04251c9e1e789f6837f4a7c1e781be83cf0844393871316761b440f391652252195417d8b59257e163c1118f0a83cf079c50b92ef04461ca4784858f16b11ca650b81fe83cf490c360861722564494328879b0b1a4a7c5ac88c303ce0924480868b8b1e234c123868b11a11b464e5803f061a0bec0f486d08e4f2d5c378c9cb007e0f3c370c30d06da121c9e982fb0ba21b460e68371124d095617d85f484034934134835711aa08041fa4105949a041412a46c594322afc32c90c88d7f1c9c89646978d2e194c32d8efa8d2f3bd432a8f128d0b284c47d86511f3910ce2198f830cb23eea219c6550ca23e2214cc2990865198632c8e9a891f071c44140db81b6123a325c03f23d917d60e780931512044c2fa8543126117062ce8b3c81a7034c09c416b949205aa23dc47b0b82100a2e9c0131be1173e32886531d0d120624087a28b7f00243108788886307442184455941225a430d934b26aa11544a7420b841618422dcc0291fc51456014875082d315a40b441498ad20522257c6550cb24632045c211011502e64378bac80e302e403841678052430a074c00d0bd626d40748cdb02cd11a62b28856886726f488f436384463c9a176c551064d0a6632d865522a509ae1118f1a84ab1d9450e8a4c82df00a4866415b8052435a045c16f02b6022c442843309420bb464a8397008e1c4c12a9141227644b477b913f0ad209ac89e829306560d8a135c8ab23c2230c22388f31192448428a89692271095638988a5072e02b4135833704aa2aa478d82991e3d09561cb825484d70e5c135917285db056c04584a1008e02b421990d3219a43043898c95114a434414c90aa84ab258478741498f7e13b2045c15b02de052444284330942011c2578c95043209549cd8c95110a159c94f82fb049207344d681d10116231c899408b866e182c04589391089095612a82ec8293056c0b78713192a221421984a1008e0864257814913ba16e49cd911f22ae454c781833708d116e610c9159162a44aa0a4cc9512d20522257c15b094212bc64a8433043227da257c4a1086632540ad879d218511a65c18729115910ee006817682b7056c0b743fda2823c84553917287e3196411188cb105e1f4c96a439795b245cc328916c86c744ec602913e85db086489b8f170cc245ea115c5ff0e31086650d8840830b173c0c2416f992a10cc10c8713094222940b790212002407480f90111216011c056829882df10cc10c885102de42ac94f82fb0d26097c0e682cf03a208ac89e416f8866128410c885105da461c485816f008d0bb6219821910a207fc01442998ad20cdc3cd899111b611b4342824907fe308432181ca84d72aa47904219886612844858047043209ac12a8ffe84d71c4c55c939b2032405480d879b0ace16e210cc4a11216))) (q (ReplayFast.packedGroup 6 0x3d9a05fc06f00563d840148969037d028e9cd8f4080f32854518402b80de1d44037802b005228b41e7929705f62a8c94f8b5701b226b4500890127aa07a4000824709f217cc5188b5f05620354292813d0ed60c4c33c402b80de1edc03780a3008e01e417d85f5253e08440e689ad1402092404988e7139a2a240fc8213120213e45af850f098e227c44388a9114e034c01590a8814701e403782fb0de217d42c7929f16ae08440e689ad04924f54049847d114a02fc2f983a705622d7c06e850f01d2433481790d11db242ac72190d301461e6c19b898081d32c9444c819101d21d420c8d0bd21ba40dc47890d881d3034c8158e251d7e40e481a80a30f3613844cc40d3828242fc33f90da80f3341c03c8455037d01e659d82fb0c2601bc52c836d06761452037c14d00f206443898fab05f6034c7cc80e900de4a7c0e68a5d1f5a09240e886c10cae09ac5788f7f06c60952037c6cb0322034c03c8f9901d204c47bf8aa700de3aa203cc211032207fc06980e900f2080c38983df23160bec551929f070e195c0e68249227e074455392bf03ce3c7c10e840f0a3e110c18642038e2645c203cc71301a606440ff820304220e5c074918523160bec94f847514020924105913f16b22a9c95f85f91e3e087403c804684170f3c50180468407064c8b841ff8c1a07fc07480d3032208441058701070e213410182fb253e073412481d104aa09841b1c1e7081e110c227819101a6213407482fb039a074494f824904c2079c2078443257e087455183df061b19d4358869518dd098617d81cd03a202a40b6929f15460f7c89e8261227207a41e282852002197419f82bd05624b2c301837f11b909863c1895684ab4a7c124819101a621340238569172a0bec054816d253e024c54482850e0219140e6819101a6213407481f9122a095420282cd23760ac477b83750a3d080e426914107fa462417d8aa3253e073495f824903a208740f3851f081e460c22189570cea101434a83fe83ff03a406981910422082c1308203154e2b640ff8a511e364a7c5ac8249145a2e5402341ff832207fc8c34203a276080c8a04261879e084407480d30322082c56c804700263a442b487051d15080e94f84750405082e17d929f039a297412481d10d8245bc1058387225a213495f821d04463c3c28f916b154a1d84465420ba2e645b41cb81fd0de6232c236882f0806068c28786d500b1064607480d304c208440c8820b0cb60d8a105c26104220dc410580e901a6064441b830c86e3034c13082110d0a03a40c883638c622ab41b1419183260bec94f8fa114ba09243608f9f09c20dc413483b5253e09a47be82fb03210dc67d186850de63e72037c81100de1852130c71301d209841e383710cb6183455680131d390f1e13080d30e262ac2130c60d01d2034c108837107aa10d413084e105f64a7c0e6824903a20f1a227c44f11c6250a130caa705f64a7c0e6824903a2098427183c7871e079e41688450346079c3b7426184c20f1a21ac65b13ed0f561b880e901a609ac10884af0c1a0f5444b882d108a0bec94f81cd0492074409581a309ee0ae432c84348a3f256c2ce877c89ef138480d83c522ee178c74344af86e203a40698211008e004c257860d07a912be44b8845253e09243058e8687ab09848bf437181d20dc410883d50c1a004c73488371cd90f5606983710b210f1e2a6902486e30e1c135c0d304d6084c1088219078d09ae5ab80e901a60f7c3ab83cf253e0bec12a85e50125034e20d826b01a60dc40fd8713230a195417d8b59257e163c28f43718e261bc489f426b81a60dc40fd8211109e0f5417d8b59257e163c13543d586e20844069884f03fd0dc606983710de244ea1b8c6f101a608441b891410b1a4a7c5518b590f36230c1248901052e183434543718de221421b1c60d1f7d0c3617d816d070e02a41678f8484170e1c7c440d38836034a0f3c2b90c7d034e38980d301d2079c3788f871f721d6c42a8fbc83cf03a410881e703f610cc1058fbb253e0bec5ac93d50c1a17cc5188fb7142a23c401e8f4e841707ec21981fe83cf03a410881e70de23e0a0f3d29f0de209242198f890de613843068f848323079c0e640d381d2084410580d3032207ec8c7865905f62d6495f858f06c50646069865503f60bec5ac92bf0b1e088c2e940d381a618340c840d3a53e0bec0e68a010de22d5c480827f20b207a42ce84f90be628c401e80d30e71064608a8191112e20b494f82fb0126073454481d103460ae415885f306e24f520c8d149253e0bec3688190841703a4108820b0c1a0f5418684af09ee166632c8aac89ef07ec2a7908c895f07ec25782fb16b24afc2c7897687ab0c343a984e1112e004c4228e9b066e159c30580870dd90c3632a81fe841718340748211061a0f5427084f7041621dc45183d907ce1014221840107fe143c23686a50aa203942cc803d087d166682d84dd03f913de27b83cf0a9f00f406cd29f05f62d5c2ce93d50be628c406c82b089ef1b8427b420b908e082c2a783cf007a17048a1454fa0b61b4484343d58b32153c387879b0ca200f48d4929f18220924347846d07250c3607481150eba225c00987811cce0454186836d090e4f4c74d856707aa481c202844308021c9c2fe82fb0da2024c2e885e502251e06423820b1cda) (q (ReplayFast.packedGroup 6 0x26e40c8c1e904c6064407983fd086a095400a8dee84ab158c3c341e984c6064407981c780160b440dd821d088e196c168800b038d064613180f3032224cc32c800b05a206ec10e84e104aa005421c81e88323002c16881bb043a06e40e883d507fa45fc8c08e8709c210a4661917b22ee034c0c880030926080a131c0f300160b440dd821d07fa098c4268ef7225a111c0e34263907603cc1fe82631dfa3c04559882284c7002c16881bb043a111c13186570ac6123c4b7426387fa0dc2079c05904c6002c16881bb07fa458c8a783d522c20ed400b8f8d03720a740de843913ba417c2568375066e0da411f915d04ee03ca131c3b5073e016400582d1037608741d98263087200545358e2a8873002c9454435802a37ca208c6af16190e7e02c888a84c701641fe8ac881e703cc13189790f3211b4242855f0b6a15444ee823f073e313a0c2cc4f006a1cac0ae81850b090936126892c838f071c460440f8fd2262c06343fd8c460fea1c8c3eb07222f0a1fdc00b13dd0f5600582d10c6d0f3e9178024878f46cc0a843c5888e0a3a1dac0590e910ece02c83f2875308e40db438780160e1a1cec0150b0d0e1e98583f286eb12b40fb433b8e8621c2131c85301e61874005827704c60c2e11f830a80b3188490880588673196c32990ae85d70cec4f481ef08ae17ac2bc843885c7005c38642138c52119c121805d175e084c33a426b80661162130c2611495038e0718a4900f50986233898e830f1b2c130405980b21884398405980b2061c48f818700b206f44b48629001a00744a285a713aa08cc2568b0d042706540fb4187830e192c02c4187830e084c006805908920542109c0590426195c58e4213801a1124189418780b20034224868c81db043c07640598426016202fc0170865016609680a312d204b4175826b017e00341d482190672450489c913d2276075400b8f7f078a44fc39a879b12ae016430784050a1e0b8c327805f020211840c34339825a0bac1d4821912d247848fb826b0c4200341c381d5073a0ce41d9928b008e0dd42b384d902ee017c89985cd22690ece10c9137251627da19cc1d504320ce21cec2190c420034571888113e10e1e10c8621001a450c440912e85d70d8c4b4826b073a0ea410c8387076600341da849f11961f4c94582eb008e16849cd8f16878b148c28b83e9055d0ed60de93b114521d1467743b38c4200341d9849f002e3a9c4408eae8767005c7d78a291d550ea631080bf001a0d3a1cec39d238a28b41d480171f4e3eb455a8f4a87530e7410c8621145a003400b80151c021f3c6fb439d825a14242338621130a1ac427d80bf09010e1e46091df070e28a420c43879d1618cc78d437587d6327489b4371802a39b21b6c5d908050bae46091df05d615d4789939b1d950bae840939b22e907a600b8e00830f061c2f5419181e60b440f481bb05620bdc11f40b58a022c3c175894712220b7c05a866f03210d8e22b8911014509861688260859b158c8ed4213801a10748f682cd251606f44eb8212859b06f4166421385a218a40068212869f4e04240854513110c4e00b8226859b18a400682d1137e28cc19282ef09ae03e41ce80fc84d70374006930b04d6003405f80dd2516011c1668313219a2ad48554313862622c48544313866e22c48d290c2859b124c9c087a284d71b1431090d321920374006817725162732109c213137d09864dd82b484ab46a48d683af041e00920f4c2d1069607a211ac755233d089e00a8e0c842712b4519420b84520d3c14242098c522202101c00115ad07fe045895083f3181425a41e981e615c20f3cc9500550776045909a81e707b4079406f833a01ba045c08b005506fe32882268323152c0ee4161806a0ea2074c5630cb2232c8f086350fa6241c4f640d58cb2035206ec0dd0056104206ec0170056243a05fc621017d034e35785d6817f119427f92f28153188432b85630875028e20d81ef07f61b1c9a583b3020a0f2c4bf402b8056053438980a2805701bc01580a9029a3d72054c02b00de05343db402b8e2612f4037802b01523d6405f8f4100de08441c382fb1ece3d5c52e865911e21b047b140bf80de02a47ac84bd005605b417d8a01059e3d8c94b8f670cf613cc41b8f5a815312f4054802b00de084405f881f025e05b417d8a01059e034c85490b3106e42c2069ca8b05f605b45008aa3025e1b1406981e90b3a4df4142833f05620dec1bf82350b6902fe25e8211015200ac0378047070e02fc85f90b5214e036626e8772817f01bc25e80a904221b140158899008e01bc0b682fb039e28042fa824901260b3c0878285059a0ac41958209108a004c4518e470afa3902054c41b0055028e03780a301b23d6c0158f5d026e3d9c32b85630ada0bec0b680a9017e0b3c79687cd1ec50366051802b00de19ec27940d58ac61f32051c06f0f6e01bc015856d02c2028a05fd38105f62a8c05481cd12be07e420a831f064a1ca2051c41b0146084405f40d385f602a494f81cd049207e418f82b10656082442280131642392a05fc41b0c22004c4518e4b0bde3902051c1370d8900ae037802b1eba3d8401480bf1eb2034c7ad8653014628b438b8ea28147194c03780a281a701bc7b08f6501a6153c0378f6501a63d5c7a0806f253e084412481411ecd034e03781311502) (ReplayFast.packedGroup 6 0x8cc4d8862309ea096c1e682c5036a07b4086806511c22bdc23f403180622824038838704660e0c4ea836502a2071c346839709c2138c29a882120490e5e00b8015075e38321c3c07106ca0e1c50383f2870f06f41f981958c4608cc2d38153161a06549cf436580e208cc1c1862313aa2824018803713b2000c10b832b0162003c13782c5036a07b41928319146a0e1c1b281c7072e0054567856515b90e5e00a8611114603f4287867f17863a0a0e3c015038d0d961cb80151cfa3a341b28e1a870f27749e293b3002a385c73d8e75169239e21c1c35517b1071e01281c7088e377213ec6e707e5071e0128a551c71035659981130a920fe2057c355007604fa038c9a3006201c406a8a09038e02bc051865d105609f400a885e84fb09f43e2848884fb397c22e87ac815f28240e380d510a244f4018900100e2028c89080af088631dc45b41c7883601c206ac0d513f601c206ac0710062071c16980d513c20cac20d8015234a387a06ac0710836071c16980d513c20cac00a91a51d35035606a807104fa071c169801913c20cac1c18017002a19648d2841b096e381a1c1c3f303260e1a0c5c8750bfa062a13ec1c70463003c00c41058c52115c08283f9070629020e3c0d500e200c420d81c7046209f4018801503b2385c710848b073f1384239427d806201c40e3800f2616076600b80151be9071e038841b01aa071c0ec8017002a39ec7068e9b0caa12da0ecc00f26160c4a0e3c0d500e2106c5048031037a19640c981c7077a07640008017002a0e7c1f9827d05c6381c70484e30f36093c4638b5b0aa2176c220439f8cb212dc1c3c48b002a000420d8e751cf2093c0a08e2b0e3205fc04c83fe83b3071c32c80d500e2005c00a873926160fcc70488f11bed071e32c80d500e2003c9858017002a1ce41cf85671bed0356504890301aa0b4c038841b14122784195801502a23a2c1d9824f11b615441af40d5941200c41c38a0900e2106c42780d514122a1c27592a9080a0ffc245815081ab01c4504801501a9065e0c084a681ab035401c88c481ab0cd4738407180e220ec03880311056065c06a81c700e20dc42718019000e195c2b18bd5113e221c4b78394838f01c40ec4197878e001c0e38071006228240cb865d075e46cc4f843c7832e28240388031038e197406a83710cae158c5ea889f110e25bc4638efc838f01c450480d5109a44f40e38ef7000e0f1a0e3c031141210ac80040d580e2065c3a4407193461064208800700e246cc06a80310b66071c8fd80171f46159c1e7441981aa1044038819701da45540188a0920161f3491789dc81ab10440038071006203548d984190dd2106400391b30062095441c4419800e46cc32d84e308320ebc3f5441989c6231c1d780150aca48bc71c44118822106449944298ace009220cc071082210642cc8924883310440cb888a882301c4018865b01aa104420c8031002a388220cc4e1086e0ebc75e4411921a196c1b384e3086e3caa06ac071032e0354018853681ab13bc06a8ac8876b16ec2958555093a1cda0e3c1bd0432188c02e82250486071c4f282c503ed0e1e00a8e1a80e30e1c0388a09109618741da8a0911961f4c0e380151d223a2c2d08e2e876b001c504928b02a101c600a8007141200c40de805d044a005c9cf82cb058a380c1e1928b00e10e1e504884b032e0e1c8b78a0915a6457a1c3c387141226e21c3c0311412212c1c38ae5141213ac5bc844708310e1e504819727910d962758b79088e3c6436c8de8844f00d40e24197801e00640cb883b044e065c018882b06e2195c2b180150f9a39a2113c19703b328243d34197801e00640cb8387001e07648d9868c83b300c443f8925001e0764012928b0d1907660ec8337104a13944994197870e089c00a865b001e18a401880170f9e065a113c00f0cb6082400a8e9f002e1f34113856525160d92104c65b001e08221c3ca09137228244258015001e28247488017070e380c9458e2e8767064c747439f8f9a38220a4c337235a221c9118148870f15a445d91c70fa6110c107821d148109862238657015d08a611481eb135508e614d883e8427001c130821280e300b4003823900e20a120fcd1ff24a60faa0cbce0f251637d204ec48d013a065c0fc871886eb158c332436988ca13f41fc433588ae0cd21b3c4eb094908ae1158874867b111c27189c7059907160bf92c10926071216bca250a090aee32c865b20350ab62ce847a8463196432a902281e3122c07841b38d5a13ac15640f5a012195c7ff40f1807a10f422887188063282401840ed946e29ec88f40e780161ce202fc00b05ae03b2018c05f00b200c206bc34906cd00c600582d10062035c08586130c3a0ad4159833d01ce03d407887708217002c1688031057503ce01d826d01e500c63e182310062184c30e810b03650aee06b82bb04ef002c16b84ad0371093658686b915ee17fc4fa8bcc841700dc1e680f2813f00dc04f88f7012d03ce10d820b042d017e079805f00b20e1a02fc05f01e6002c13b405f801603cc1fe841b2616017c0798aad00164c2c20d801907fa1ffc39c8489049a005c7df8fb71f7a05047a84277a6160542131c41b1c0d07a6009843281e7002c00c87b501e5071e12184110449064617b828481e7188c0798263032207a40e3841883d3))))) (q (q (q (ReplayFast.packedGroup 6 0x171c2f34045808a2594591439f84020e7c1d883ef008e1b2c7288a091ca6204468392110aca396472783c5240d0e7e133802a872f016c3a642e59ca2194c72b420185ca080401882a700b6390417282010062016c32d8e3c84030e5c100436196322b6a172c36105ca0ea4045802b13860e7a1d4c66d073f0d841cbc41b10be195433043878d96019494d92e706e620521b0c2e504220802199d24d0c110bde34f86c305ed0cb618a8327860208fa188c815047e4c6a185d31302da0c2a0a6c14d01150bde34f81e50d7a031c607840e85cb393432d82e51ca107be27081ee85cb106c17242e789c2204487442e59c9a195472b409b806a026a163c08b21290b1650482c2850700c400a82831c950b0e426802d22810a0e141806306250a0e00a8a09033a022c20d8e5d04020a0a12ac61904a90a0e0168e6c84ab0f7c141801504a90a0e00a841714123a4474f84e501463a1c5328401117a143c3578b1b2669095673d80591c45085603282151531093e50f865b143e19648bb424b86562092113c055267e255a110c6a9087d087e0e08e5083df204488041c3889207060098f6c837f004c72c408d8026378203bc3db164e117c49793e30b56023403b417d9c260c9c72c41198026394a066ce53002612847b740c180263dca04cc9e901460c441eb81ee80e718bc32887dd1ee5018672c80131ee900b60608073005a018400b809911961f4c3088119002a106c451805b1c1a381c2d082c30199046604c841b002a134a04cc0170132016c00a868d1c1a243412a817d019b37dc5168df48133232c125805b1d5e3a9c12a82c680c32c04016c0c100e607040308707002a00b451c80990c22228c02d80cd1c463a1c74d84e312f646941f585510656313c71c40cd805a28e404c804311961f4c30888a3019a387c70c8c5518a2093c141873d0ede29541d78a3b08de11c4294832d0666166c10f851310d60b940df40cd8c22228c3fc890d09c603344bd8c6d16f24aa41da93348133184443b92c1233e101428783d902320054162406183821c1c0e080c100e6232c3e98611239a202c01683df00b6282400a8e911cfa24fc8d982f7043a38bc0bf80991d160a0c8d2846d0656181c030872a813300b4960919f0a3e026463441c1818201cc50488cb049600546f481c11bce106c25b848b1bda376c1cf824f1bde2f8414941c19196092c00a8c4500b637cc6248a091bd21844451873d17aa295431a893f0a1e14a42e184df088a088410f919f0a260b9c0df8dec80e70304113807306c20fcc1b0802d1472016c01881bd119646a4417893f1822005410e8e1718ca39ec0c98e79070e074c0e081c30a3e128473a8e6f17ee11bc0df43878256215473b4361a38a016c00b80150a0e38344588e0080e703041138073002a0e1c6f242c790aa3ab2162c8551c4101ce039801500b6184446588a304960b1400b8dd8858b37cc6f5841726aa14742458de680e70b1402c801503aa232c24f882f1bda376c09581a3049e22840398dee858b106c16282c7002e00543f9868c858f106c2d880151bd61fb473f42c5858a005c00a849f1bb10b1620d805b233e143c00a8611093e228c6f9873d1bcd089e58080c1044e28249e480c1238a00545048510844f28240a88a09044e47149e44227844e00545048360844f00545048e711bd216c424f8e888183030401880dd044e0b1c2458397073e0b14149832b234a00c420d9376872f037420d84b70b710b1e01883a908360e5a113c03115e5030601880dd01820b1c4428226858f0f1c01882c6878f0f1c01880150e2e377a1e3c39700620ea602c935c872f00c4113c02900624dda0adc031217e01640ad41d7806242ec86a818580b200a2060c0c1006203749608405030a075c442885507be30ac95441d780620374960840503ae215426790c483af00c442a83df01ba4b0420281d724220f14308871710ee1d9c1f041d781ba467c28786110e2e228c7708edd0ac61a920c2c03101ba03040c281d7238a42d20ebc185006203749cd8047251600249ae418580620b1c01880dd2736089c02340c1806228240eb816f219a093c50480312182016485b80dd110a3b6422391af238e03041958185139903060188a090181075e504803121820374960840503ae42dc308871710ee3b640168a391fc22d1c42a90ce83af00c406e92c1080a282420b90cb1c86075c8658855219e255c310921f21a10e1e465824b844624fa0bed1a92446232c3e9861110160cdc2b4860b0246241409287630496172c0be436584464ac21b0ce030d7637a217cc53519490bc64f382f105f2120a0afc15f13290d362b1842885ef15a419b8bbf134a182a162c031002a391a0ecc6e703b1096611981ed0c4e276401b821704b60f342258895018a2f3433982d70c822272055c657015507b631382d903da06d20cbc353032d027e0bf809e84730c940da422f8ac6215a0b5c629000e0174121846702d605d2114c2850d66046a018c66d006107ae1628258838f0b1418a82b2821b001c1d440718c3a07ac0db82a1027501961a682f7249500c601882d30d8201c40328229046626ac5a889e103da1562032c0310d8201c4169810c806301c41198623070600c401f89b1033e08bc03281c7036a0d8419283190125071e31182c504722c32032c03f045e) (q (ReplayFast.packedGroup 6 0x39601f80e51092088207cc03f042e216c5cd40f781f2040407b93be81bf1cfc06f40f7864208e206fc21101bd0276989816d050a0bcc04e40df84da007420d80f70072037a07bc26d08360f740948139150610f4220811108861544903881101ed04e6136841b003a122c06f41358c420baa094d0e30caa4422088d0df0caa43d207bd0e90caa445a06fc0df0caa030206fc7d70039036e365806503d608fa04fc2f3064d02760b68815039901a608885190745019e06d80df013e00f4034858306b61c54033824707020d1c09f406781be007404f80690dfe019c06d835b04da00f409c82952662106c07b87d680d3007400a8069013e036c09c841b00e501a604f80db0272027409a8069013f007400a80db027204a406e90990cb6194c84a809f213d04a606d813901be0874094813d07c24384365924106b2168c032898d0572438c11e81a51a0e3b8c41690df10ee0b9c388413d803a036c09c83ef084a20c413782e4813f037c11b826f013d04a632d81fb003a036c1f086cb2482168c15c83cd1a0e04a207bc26d1556022c09e40df81b60e0c06f806b01ee04e409ac12f026903de20d80de813b2a7404e40df8706036c07b8219252e490494c83590cc60bbc4a587910f1e0b8406f805b0237046c56190e08237195432d90fe81bf036c06e928b006a037c39540f78706036c08d80dd01ee1b1208dc15900b6046a0acc01d01b60e0c09c8157802a0f8209cc90b0055046e1c180db003a4a5c36592410b460ae41e68d070236196c094d0ef03de1b4c4e290fc8237007486f82e70da6271487240f786b2490401a815f0e56037c00140f3803a005441840db84f203cc06d82330685036e06d929701e5036e07b800301e604a410c816d04f24c4c142823f0c46007400780ed01b60dcc1bc81b5135e19e414581d10d46110c127840b06762eb206dc129043209e4079816d047e4c4c1428157000e003c07b8623027204fc0c18159023616a44f985850d3a1a6406d88f482b303dc094821904f203cc0b6823f26260a140ab81390306001c09f800f0c461ac426686790f2a28242c24157800e002c0078623262e058c4d781570cf104a60798129033e0562094c0f701e62e3c39c89fb04f2188c2c184f1025214bc0c08197055a18541528673262e1db409f4197a6260d4c1428791135e1a443bc4113822600720acc01d0836044e25081e881e7044c20d8279022603cc00e8031026a04f40ac87d6827b007432a8159018104d61cf886481e700c44728233041603cc0b98072822709e4018811311ca08cc0798173106104a6003800b047609040cb823e822700c410083cf01ee04a48708655022643fa094c0f70062196c32990e7022748bc0e240f78062007401e803b006a0f6c017803d0002188c24d831903c2044c180832d102a18540dd8ccf06fe0df41b9867315ee1ac407b812908ca0d3a094ca25025103de017803d01ee04f42d483bb08d5044e18c81e10002126c0178035007a09e4311811301fa03e40c18181047e20540dd837f0cf219cc57b86b1039e04d419282af08ca31ba192ca770a7a264a089c319005e00f400082790c460c9408985490a8604040c08722864b0c6401a803b007a000413c831102da0f1a188c62306210c66000827b8f6606c213cc9a904f200ec01a803d006208041e742798062007413c81e306320c943dd827b07b61eec018823302e60d4218fd10f0cae43ea13dc27b0dfe09e418c832501fa146422d427b883609e418c83250f760c7c11281e307a20f040188281073e09ec11989b0873f195432c911884f3188c018805d073e0ed413c936d04f6195432c83f32232027431743f3803a14bc0bf841b018109ee00e83d10782106c13d83b10fad0f864fe8a3d21c109e600e803100ba0e7c9b683d104f20ec41edc013079d0f4e7f7865b1fd50f3e7b4865b1ed90f3645a90e2878f00741e1c0130bc10ed6005939487632fa4614933084f30e7c02e83d1078209e40e2827a873f08cc1c14351803a0b960098f6d0cae3de2086c0070c4e4cac268810c841b00c41da420180260072097c015003b04bc1a8820d0d1a04bc1a8801d0cae0c4a097c12f041a00744d98e50825f083410081e705ca099c134885915e204bc2a982a904050b660cf81e6841b08341cf801d1cba194420d8e56841b2824100801d0116067e183803f10b208cc31189b1033e08341d8889503c606d416c824c8763188c1198af917990e7e018841b073e19441a88587073e194410081e71cad0e7e10081e7003a397400e835106250e5e01d842506aa0e0c4728cd7045a2504253435184021b9c100806305c90bb6563845705d9086e01b80b10436112c15a42e5803a173c56786571d350a9e4d48307068a16f2136c031054d0976014909e803b080439f801d072e08041198623175e0004353401d803a0e5c100835105ca0ec411986230aa600040db825d04da07dc3c8828a85cb0e5c00e82e486a30d5c100401d872e0804183801d06a20d141e94351872e078c10082330c46336c0da401d84020e5c000835103c600721a8c201072e0c1c1a2855304020c1c132826915fa0a121a2c34506a10b9601882e4872f0e7c1cb820103ce0b921cbc397073f08041cf83b580b6207406e43b196a62adc1e1860087531b241d485c509a90ea636484d526e2) (ReplayFast.packedGroup 6 0x1842076c01b23f1039600d838a81c70b6c04e40df850a259c16740d781ae037c7d880e3006223b47ba40e3805611e2070c16b044a01740ba84670486038c28440df9412382406f808b002a3dd205fc0eb082a20f40f18413001e0c4405f818106020abc292810081bf00c47ba89a901ae003c31582fb016e0b2c2a040d781ae11e206dc27f0d6e192206bc01b1f2628247d480d7068200aa06bc38d094903060f28307046603fc9db8453036901ce00d920a80d33dc41db8dfa80cf006c8d140658062016c06e401d9352007418380d68053188c0dc81bb0482205200ec30701ca154c57e8a608037282403980650036007409787a1003601cc0328069003a043c03980650036019c00e80130052018c7a1407d90222682014c07300ca006c03e8029003a004c06280c1162d03160318f6a81830074009856500e6019400d84e312f6481444d8447237204240318ea51ee208dc28f407380ca006c034806703ce216404e826701ca0dcc1014065803601a403280db0cb201cc06080c51412037c88283611099037e00d806900ca01cc00e80c1018a282406f812f00262c641e740dfa1f600c402d90c0818b01cc06d807d00d20aec07983d2818301cc032802900d243bc01880f88167138c39d4073818201a40328029003a01cc0098f8a80e701a4032806714121dd403980c1029a007403e81d103ca029c0098f99071a3e7c7cd8cc31f4101ce00d814d013a09040b68069154601f40148687021a1e4c16e80c500e619cc16b80b30df1030600d80290181036e00d806500d204bc8708029003a1f44060c78504e901965048029003a196c00d806900ca03b400a801321be3dec06d814c80cb007403e865b0cae006c034806700ca030482d80f50aca0054271920507c2110c223814d013a01cc78087930f2a27d411240c180ce196c014801d003601a400a80130182011c81d8f4501b70bdc13a40c1803a0194014807d0cb61bdc0098015003615941f592051136110c8dc83e5080a03040a6809d0f2201ca060c01b00d24b041e740658cb601a44268065079a00c402d90aa80cb00a4034884d003600740a682f7002609d47bf401b8182019c034812f0036046c551821900fa0bec4d480db265a0e1c03280f7050a07244ba809314460622060c069025e030400dc12f00fa01a406f8831003604bc06f80690cda20c206fc13100d2007464a80130d0903060a6811a80370d5c00d83f503320bbc4a5830f083d01f6034807d0182037c10c811b00b600c419c90a90caa430a06fc12f02260304070807d00d204a48708ee70446037a094c0c100fa01a41f08113043a038401480670cb6437c81d8ee30252185c35787c7051a0f3423490e8825301f407080c10cb63b8c01490df088e01a41f08113043a007406f90e50026076c2058bad079e21c446486390d460a3487493af05e243aa089c0c101c201f40148069003a044c06f812f07c204a432d90e521be3b8c22383aa825300a4034801d21de43f420581db25fa14b441384d903de232440890fb22022b349d7910281bf007400a806900fa030409483fd01bd04a6362803107c1044e03480c100fa00744e28156818304bc03e8069018220c403180c100d201f41a840c180fa01a400e80c1103a0702060c07d042a007432980c0821f018c0e040e185d2038207cc02900d203b4877805b2169038603480e100fa007444280dd07b6016c56d40e180fa01a400e803101c2004c4428f6c81c301a4018807d13aa090c587811b0052019c32d90df21d240ec070851f21c9038600e865b0062102c40b8a0921c501f600e8069154603e40708005021e47d403e93910785043e442802a81c303840f340f980ce2a8c089810f03ce09dc005891f09360c1c11980f9049a06ea087c06900ce044c10c80690052019c08982990d2e043c19184470252282445941298ca6196c2b2920710224512087c067022601a408784bd011609dc0058615171e1ecc02086930621044e0a68277001601f2087c06914121afa07cc30709860d14132855281e7016c0188fdf0cb608347ed40e584d2154a014c02908c2119431080691412039409b8219025e20c404588ed0c2a0a9452982330b4e1b9458640eb941206ac04540e5869e12041f6859680531884908802881bf426432d90948053037c92b80690052053409783e08053037c92b8029029a01a400e8063025e0b92014c62101be0fe400092f324ae01a407280f300d21a9c08d805b0052430c32d90ae81cb037c92b814c81bf01a4097813701be0864418898703cd037e09b812f09b201a403380e5008e053406f83e1220a282418f80f901d6002400682891dce092c40740f980d20f8422480eb80d2070400e40e5826e04bc0348987001e01e41f040df8cae04dc0978069029a0f84031862e81832074060407d8c460c2a03cc623013a06c4120893a80e7022c04e8623048219e2034c41b00d2037c0894069a5ee106c06f82d900ee00fc373809900d20044018807280d3039406f803f02220b6420d80670dce1b7c2bb807700d218f450282af15da01f423b80f9045a01e40c482851336043c0754079807e2ffc1a480790265039606f803f0132044416c841b00ce1b9c36f8577141201dc30f86c10ac22df44a688e106920394142863d045a236414b851913560c12088c4870f19))) (q (ReplayFast.packedGroup 6 0x440401286c1043e158410d41598036056409ec05f21de051c7f7861b082e4d2c287813d0c3244042728a8f26c6074444d853b0c9904f60a38fef057a04f202fc11b00be138409ec6192201017e09e84e100be440209ec01b21fa1b647284079803616da02fc01b21fa394436c80792132189c26c84e31fde002c02f4079803643f4728840b03b6046c27080b9119601e4221882f0dd604f2085c10b140e43ba085c10b02be44020bdca4500d1042e098801b02160d9c7f7410b821604c20afca0921f6057c7f7816d801600620afc01b0462057a012c01b02da3b9c87082231ca218940ed8365035e0924195817b004a2a14034817f006a47b425383cb076105ee11192fd105246b41079211220905b6728800902d746cc097410b8036051c08541638036232a0a3c01b001a25a4465882f21fa39440139099028e076c7738b4d0386438209bc0ed26c5009e013801b21fa43bc09b91010032002c7f78e5114122d3c87d41378262006c085caad21dd009e00d90fd0c52003c01390fb02c63fbc08582d121c248ec51991a9043a4c5426b40278036003c00c91010c521b34013813682c7006c728800f003244041098ee70c5213940b58163220a1b2c0f58a330e3a47820b5c025251604ba0b1c01b0f91057e2c990ee82b343f4465882f14ae39420a3c01b213243f40ed862102ea119c20288cb00f220bc09ec6a325fa087433a4137828e14e48814131941243ea097c01300d1043e00d8ae0820f00c472940718c3a01c409d829b18350306568836b08010176015805d022e035a05fc01b234102de17a82b680bb1b3c02e802b0c46043c06082a5017e067c05b81070cea19cc5858901253d041e015823b035204bc0e540b7805606c402e86cf01820a9408787b303c6041411f82f5016d04163118804816f00ac0d887b3034e02da05fc6cf017e017406082a5021e00ac31181050bda04c413d8107037609043cb8670818300ac9db82fd018104c601580bf021e1b3c311805d054a04142f68131039606a433a41318056303448087970cee08ec0d4812f84fe044e17a81cc820f27d45138676820b031c5c985d50d3502fe087802b0d9e01740d5800f107a23b40828643022600ac41e81e30356104c20a80bf029e24a411f886108ca12c40bc82ae817f00ac0708091017e0efc18081070081049e27c8a5a82271034015410f8cda00aa06dc1e30c46205411f8a9a818300ac31181e501824edc9d0817b0742036a07fc2f5016d027617d93b68123002c31191f5047e0c440db40798036049a02ec02b00f200ac02e86230c2a024404e822501fe0aac0e7410980364a8204ed29f00560174311809d061a106c063869513e5031e3c583fe813b00ac120809c80bb106c31181e511da4df49d080c700ba16d41398c0f047d01e60078623069e119403c40ff80ba090c11286230c2a09cc40a84d1199e2c342318b0318dd03d60d584311079028e00d88c281230ccc015406981223dac0348f6d14123dbc42a80d7014620dc7bc40a3825e024628d813d01ae3cbc00d8a091ede13940488f7100d23db40c98f7700aa1f341d782b90aca3de49208f42812301a47b6813d026101a600d80a31ed601a406e8a091ede02447bc91e123ee23048dc8dfb01fe3dc434f86c101ae138464e80f481ff28247b781090816138408980d680d3006c5048f6f118246e40518f6b00d23ddc53789df01ae3dc41ec840b1bf501a60488f79014601a47b540a38122028c0008098814703fc04880a281ff189407f84d908ae0fe207fc01b14123dbc0488f7923c247dc64e87391e85024600d8a091ede03fc087800102b218a48f088cd0d96024400c83fb038e3ddc06b8f2f026e13947b8933b14650566087803d1e8600cc752803f1ed2000407f801b1ed647843fb8159043a188c0dd82b905a20b4c797872501ad056600d91e10fee28248ec832b276a48a400c8f2f1342063a087c10f025f04bc7b5410f866a03fe5048f6f01fe3a9401985071ed60394270810f01ad03fe06e841b1ee603fc39f8f6881ff006c8d491ad0d962e0c96887a88123056406e801b0d9603fc9a08f71119620bc04882b914ae37ea0acc01b01fe1f7c06b8a091ede18443fc806b1e8618a413583d51d4a3cbc272832f23c503fe7b58a6f01fd055e8ef813f8036230209ec12d01ae25a40c98f711eee006c0068a091ede1c048d48735027a478446588c1100e221c7b68dfb23ee20bc45c813f0c7610140ab80dd14ae0ae40ac8f79248248a47a1832b07210566504851d1edd055e5048f6f0296061c22180ab1ef104fe0e881db01ba0b444df413d803600347bb86cf083604e47b88dfb127a10144ab81db01ba04d40824139882e24f209bcf2f0c3628247b78b1102623db419a82ed01b904c630d841714123dbc79784e507fe11b452792111ef104be40880fe8253138c08dc38f01e5044e00d8a091ede0064954800b09c63cba02fc05f05be28ca087c01b0d82233c06e86cf14de3ddc6fd80691ef24d847b8871b09d103fe07f80d680d3006c5048f6f0c22228c46080690ace3d0c08786db1e5d043e00d91a9235a03fc06b82d513c20cac1aa8a2d1ed22e0c75240ff803628245568f6e80d3106c7b98a091ede30144bd832b1e5e0a4c06b84e1193a3d0c156806881f3228c43b836e81eb0ab47a140f38036) (q (ReplayFast.packedGroup 6 0xbc0f7903c813f0a9c0cf409b807e03e407940918ad22d22042c14313a501ee349809080d7181c1ff84b90e31014674182371bdd0116504808b0482027c0e681e3024d010e2368186805f1b2c68383ef00d60d640178a2d276a1c2c021801b00b63b5425f90a90496429a021c02f0e160d649da808b145a490415c83ef0086425c86f8ee502ae19f2021c045005e1c2c1ac93b501164c0c011806b004a010c516924125320ae41f78447078a3ba403d877f00a24eaa03dc6cb0ef61ddc1468671074a0a8418d4051919a0602022c02f0e160d649da808b145a4c0c01183ef00d6009492082b90d96014490880450c2e15443bd877f00f60774883892b1ca50146045909721be3b9433e8223105a20a43f291cd235a014414f8953014211b4042824901363daa021c043242101ee27088332755011604581471106477c022807b0cfa3ba41018ee480f7022c0ee8203212d0116871820321bd010e035802f145a28941ac86cb0cd21dec2b984a9145a01ac51284b0805f490494c8317057201ac1ac874f022a09fc908861f0c46185c1de82e1011606341e5837d06f60a240f88551008a010c017807b0cee110c3958065004a01f4011828b038a05540e98a0e80f700bc1ac865f00f61cac40d4045a4824a6418b92110c46187c170837b06fa09fc04583bd06b20a3c0cc865f008a02f601a872a808b019405e807d0089066613f92110c46022c144924125320c5c30f82e1031a0dec1f7806b06b219dc51284a90332252c4ca896d0d390a3633c867309661332145c147038a43c44418889117e47dc33293ab1fd90a269209299062e1b2c1ac89db0ef61e4433682e084ff1b2c1ac8a0b0b020ea43bd42799fea22b47fc4275804a111c4ea8ee882cb08740b28443043a3fc401290e30f4a394c9c881dd04ee13ac13a427780461d0443142759fe20af43698cc70326441c484910d138a250c8879109066e08e20b2c7a513aa07741488027804e064c8864027806e442413a904104ee3fc43738163105e09e48878165043a4a24408802684f3057c9118025104208e42648ee884ef410401b86a7110a443c3738ee91042009213ac3550dce009411b8cd71dd109be10e838284d33ba477288371de507de26b82848103009401690e5088e02e4726402d805a00940fb8feb0102437c104c4e304950206726841708020ffc10f850f08da40ec040801321da1264034402d805a39320fbc1f712d2437a0fbc025088e18ac50490e3138a43b42b18ad50156080c26c888900461a0448386c105260b5437e832b0efe04f20dfc4e10495066e50490e309ca063c28787ef10f601a2041d0e30046018627081a88047082488e80831412442c0fb90f7037e4284011844711fe0b444d083ae8047082488e8a092216020c01191170336143c8cf8060841306fc491921083ef008c88b81bf2142003c314802721d2282430a910b1cb2004c0348493233e4a2c287904708421b2c88e41bf9412008c88b81bf083600920dfc1bf21ee03cc885802721d22bac0f78eef04ee411a0dfd10b037e01a4011911707ee00940ce802721d2467c2d8850f0eb2063c1d684d90b7e3bba011c023010709a4012402d802600b2011c1f7214239641048a092216009c874856504de09d47778023043e43da011c0830046109a13ac26f1cb22824885801300d2224c87b8885134220044e2911c84df082472c8a092216004c034856504de3bbc0d284d90b7e22144d0426f83ee1d6401390e9075a4282104d04703ee428401390e904124474137884704ee3bbc111827502f509de504910b21ee28b44d0838e84eb00d413a82492662028401390e903ee4284111862d04ca1f9c195804d02861caa13ac02721d207dc8508223223a1f843dc426f84de01a40fb90a1004e43a48f48ae71ddd09be88e81f72142009c87491c51dde28248858409004a269c3ac821284d7088c132420980c2411c0bf803503ee000c365929506b249041be898d183907de33681f71412442a0fbc1bf00d2447401390e904d200940fb8ff7041243dc19e93911ddd082601390e904d20094104911c83ef06fc034800b04d618a4168923b137e0a7450391b3251609dc0fb426b8016447413480250ac606fc034802721d243dc135911b23664a2c777904704220cdc4448907047109ae0ce892307a909a60df802d894201a200dc01b0059099e00d8364844f006c11342658036476205cc01b0171094e00d87ce849f006c36c424d803613a2125c01b086d091e00d8a0c847b006c552423980362aea11bc01b0e2d05de00d81768443006c2cf421f80361bba10cc01b0c8d085600d86dc80ab006c02a4213803633ba108c01b12dd082e00d8970840f006c4ab4205803646ba0d7c01b035d080e00d82528403006c34141ef80364e6a0f5c01b242907a600d866a838f006c46341c5803646f20e1c01b0899070600d89548357006c3e641a980362de20d2c01b23f5065e00d91be831f006c99a41898036471a0c3c01b15e9060e00d92e08303006c8f0415f803646a20acc01b0859051e00d842e827b006c3b141318036081a02fc01b0409009e013805f208e0fbc01d8355141206fc58480688217006c475405f9412006c01380252736442a013ce590dce04ba012c131004a42640858026804b017c87781471fde04f487e8159057a) (ReplayFast.packedGroup 6 0x15bc89c4171802e07bc7be4159941222147ff81ef2001055e06e88851fb500ae5d0802b102a1aac142406f80de01a205bc34b016d051e11f8815036d051612f8271050904963bf813d2446057a090c00f0016403a08cc22300bd026684b801b214d01de74e879b1d3100fe002803f04da026403b803100224bda072c4e301c904564fc82808213005400240df800a00c42dc805b141206048fb801503b2386c71185ef1c31031622983b8803b067c37c4005818a007400240c583ce001204ac0950d4102f61d7802481633bb45168ff481373fb45168ee4812315940e3404f880a082a013c6c104360f041e883c9131a0b2416780df06560c743bf86fb09b20702002c04f013600940138143004e013c0fd809101ba00140318aff04b90286017806c8123282404d802503f60fbc0368091018a02842238b2910aa09a401140a18136009401385630406087a048c3ef0076000c5048b3915fe02441f683ff0e9602bc4728bb2812b11b40cb409195fe026c012802707de01b42b183550dc621540be857b025d009e0278a0903ba009c048904115fe09bc1518ff1019a008a048ca090c42487c8868b391dd2026c0128115010a01a401b8063103a47b4884806d102602b47f8856b0f3602440a28a63065628fc3d8408594120462035c35500d6313c05e84910b59009e04d804f141207740fd80c5010a018c013408594121e92027c085141207ec0ce8005009e3fc400580b0810b0424007844900d2013c3ec8629001e026c012844900d2004c1298aff1c4d013e0ce81fb010a001459c81fb033a0214002800f089201a4001803b00260254713804f1bc102560fd819d010a001404a844310b9021604a8a09013600940fd910913aa3ba408480c504ea04640348449020e021405091cd2442211c03640a18136009450489d51dd204240fd80c504ea030c08c80690892041c042821102b21544236822b1022204a042c0c31342091c1f3855110e621e43f187fb0142274404290408213282400780b188921e9204ac06300d2282408c819d03f60014314800f0c2a10741a782330b4e051c9398465175e333c0ca85a5045101fe2b080b0809f026c0128565028a070c04a8883111208748ee8809009e47fc090832b00fe247403440cd82ae4a2204fc1090026101448c80688137026c04f8a090199027e04f81e68137026c25e809f0115026e04d8355007e05cc353806d01e6058c4068181120e029416088a30656159c65d8c9d038e04f428784d9024a008c3bf81710d822df40c9810101f60aa4194409b82e62534360809b004505ce0fd81d3007e1a9c04c40c98016384a04bcee9145a3fc2036ca09009b025c012910f009a42941048172809b03240d7806d1ff6003431781af221e025c026844921d903260f581ae80db030c036862f012e443c0d2818f0aa2204c287818a80db06740d7910f012e009427280230c4a39740098069009a43b40368063222a07cc88c81db0e3e1b04064872e835f43e40f8910e812f07b47798a09221e085c87c809709c63fec125800b035d092e985862e835f06bc852421783be05ca0f6c1eb03da43e20f5d1c50c5d06be504910f035e3fec2718096835f2824887825900460b544f0824b0656412c1aa826b21d9013610b91c51de6088c0068ffb009a06bc88a934b0a1e18640118a8d11f906be72e8ef30446076c0d782670656092465983cb03d5013672e800d1ff64714779819d097a00948258813015a01340a2911503e6076c50887691589085e012928b03de412a104c20921f2003c314928b04a6412a104d3911de6085c825928b001608247fd40979412025a12cca09221e138404b424b83da3bcc07991cd0496009422381c2849702940b941f183e2087e42a8022842f39740f78025002601a4985800b0f8a3fea0f8c4e1097a025a0f6ca09221e046c504910f09c63fec442817280e3079403841eb806a0ec2069cabd01a507a6171896282e718bc032c0650625051e3108368815700c401240a18fce2a7a04bc11b221d01362b2804d111a4acc0f5404d828a01b487682230fce20343e9804d0242254c050817104922c4404b40958f96051a036c06d209602540128a09043e443a04ac03f013101b617f8b39082e00ec30d88e506aa10941c18619117a291c333806d094e0e5c04a9354814b122c1af83e318ed00160e981f10512001413f844900164e44125844900164e4401b80ab1d62138c0528443179a27643bf832b12e61a9c77940a595423b040b980a51de502ae224800b00c600dc5048447123a085c195825b015609640b9834503da3f1403e81e883db111c2718aa1049e410c03081ed0045096622384230892002c9c88a091ff6138c1278061222a096401140ab8ac602ac1018889004647dc4838c0912f609e2002c1d3000a07c2144c1f104660016002827f8dce0092002c44900c609740028ed3088e207485285630406008c491886283e3037411981f0849737841048e1283e3037403480130236138c2708023161e384a0e9d0df018a1b9c4be40c5a1be2824062802521e2159428183ef207903160128a0921e208049a18069018a207449a41cb802601720d3c02f2079067e0d381cd1006072a010c021027d0666265813e831b06ac011416781ba018c0b341558bba0db20a1c1ef008d049e018804681f3)))) (q (q (ReplayFast.packedGroup 6 0x3bc431681810ff647dc0278023057a13940d5936300aa033c2a8850f1dd6040c1af82ad02220e8a027c05f001a047409f91b9030247dc00f8eb1192e326c21186c116fa3bac0278ee509c601e44bd818f09ce06a42038066809f077c0274033801a007c38380690fb2003408e870700d2141c01980e52685019e2ca85bb0e6d018600f800d00be04740028ee31fd6141c01980e521bd007e006811d00be007c01181350b1e3b94030844318ee013e0468068803f1b04921815f2446003402f881100da1d3c4d6829307320b5436080c30836001430f921f0a8e08643c9835d016228b43cd8ef0801b0474012800d003e013c03880e300da158c037808900461b0430f809505260b5403386fd09b2200204acff3049a384a044c00d009e01c401280e300da01bc41b811c801b017c00283df011200340cf8ee28113146c08e80a10c4202242338009236601a4009817c81130474050802300be06ac758400d804a017c08e819d01860034044818123ee0fac0238a2d051e02840bb4089804a017c26c808900da03e404a812d001a24dc2df858b0a65022626c802500be01bc04480958b7e3ac2044c4d9023a148452a406f823a017c0ce806e80e3282401280e300da047406180bd10aa2682027c025023a0014027401f804a0474002801f009f437c03880a1009d007e30c8023004a0474071806d003e047401280e300da017c0ce8023106e01be012856301363fb4023833701d201ba00fc563057a13941ba8245009e226c3fa80cf003e393a037cee5013243d2033c32b024a01b2016c005005a057202fc11d000a017c033806d10aa008c037819b09ca02f2037c8550046019c036811d00be0014016815d1fd601bc01280a900e101be002813503a613841278e4c80cf065408e805f01e61b2c683889703a5017e0378025044604740508067027e058c13291df0fa60cac33e805f05720924934922905622abc04a4067823a01bc050808900ce01bc0128197023235c46b98223027e099410991df07120a1c12b867c823311b4037802504460474344818104ca1ea48fb890706560ae44f09229004601b4201875f0a1e1b5c2604089823a01bc050802500ce02240cb40a1804a06742b285630142011a037c2130232128403741198232106c11181630fa614343a241198836088c4e284a100da01a40b182650fa60cdc28682ad2089019e0338118826b04d41b1411d94120524774811d004a282400290e30446106c88484a102f50526504811d004a394c383812e823b28240a490f1000a438c0c9910d02d2442442a8023148e04720b4ca09032644340a490f1000a438c0b4802302ea25a44498ff114da3ba20baca09000a438c08ed107035e05d4774811d042506be5048405023a081a0b4ca09029243c4211819d035e011c0b48ee9238a1e920b4ca09029243c40968ff1000a438c0b4881100d906be50486c1029243c400290e3005e47a403683f11dd10526504827707be038c03682371412058c3e9815f1dd2108c00290e3033a06bc7f88097110a011c305814910d906be504800521c61ab48dc84eb00420af42518b4703a2085488384050e6612ea071c0e301f228244e291071022008c09f8193221a0edc72940e381f2067421180e2809f138c262804f139103e650480f921e1067e00491b300d2001443d41959022008a070d1c501c105ce17a8b2e82e3282474540278c3e009a0b5c09d0115057600290e482af2994198814f163d049e06e80630926429c9aa90ac81df001c0b5402b84e600aa071c02f1022011c048802281a708947604099933e221403440839412022c0068495055e17ac0ae80e301dd0206038882b010201c404c930306e201c404c8a2d01a6158c0af888704220e52040c0710062034c04c80811ffa3f6c802805b106e4022040ca2d0e9200c40408031037e3b5402d88371e0102068588efd00b6111c0934071941201c47fe817321bd01c650480d3013202047f5808b0c1a142c038900915aa3acc003824310ce400c1278e1480e328243069005011626a492684ab24824cb41429007057201c402a9002810328245168083011602047714083945a0b4400580192482055c4ff8ee3088e020a0abc00b00320b440b88447078a3be477e8637037213840ab81d11986378a0b8c00b0032049a041ca090105055e8a68eff045e4522093ca5500c2452a069ca09224244b404c8a09200228b411b8ef68133282404c815701a6049c0b89121225a4004871913b006242ac0af805b110e0b0c5df85c908ea3bdc4428f7e82e3055c0b8883b004905c60ab81ef01a5049e09381579412022c0ab83412001055e0b8818b03de3f1a04cca090132055c045800f0c5205c40c5900104a63f1a0c5ca0902e70d040454171941205c404541578132049e0698127004a01647ff412783de2824800805921c5034e093903a8133282404c80d3058e055c012817186823ffa0abca090132034c163815702b32824800834121c5055e50482c703de40ec1a08fc681a728240ce808b008e438c0f78024813300c402380d3006206f40ab8099215208dc76a415780b603cc451815f110e055c0b882350505055e5049121225a3bdc2e482c481a72824018804702ae016c0af80a3110e05640b8912d058a2efc2368a090806143c1ff8405032644fc42a80d3227a) (q (ReplayFast.packedGroup 6 0x2b22004ca09000200141068059007e00d401b80090bfe17dc209858516720fa400a80af13d600ea00ac031008e060c3464009800200d401b800500b200fc10680510892002400a82552696143c5048005041a01ac1a6810e802b000401a803700a2112400480050062016406f803f041a004431080bb002a059c0ad85630356009c0eb4015800a06f490f803103e6005c02d81d5002a042400281d5041a3a6c0cc84db05723a7c03f89e0802b0014106801d0f62158c09f8021002a009c8ef8def00ee068452a804912b9016e002805b0ac600540d580271d29016e002820d02123a5a00bc005041a00540b181811cfe3a047438e85105e241c0ea879b0256068c00b8e8280a300140328059007e0144031817900b5018e01f8051000a125402dc031008e100c2878cbb11460e74381868c80a3001401881bd00760e0c2128295022900de0008035000a018c02c8005007e06048fb806e806b00040028059007e00c401b804700a2018c28d80dd14120e0c10e8109006a386a028cd0714120014018805902de037c3608383043a03340848e8c806f00040028b071412001402c820d0062037c0b78d070d82057c08488871cfa3a443f88a0903fe00847464035819a3a3200ec037069228fa008c001003a004200bc2b90431004600882e9141200d400b8e2f000a03cc8e6820d1d2237a42e48e7d0dce054200bca090022001401880351c860d544728383043a08b403982b9129207da008c00500620f7c00b80111412001401a88c480234a2c5948010802f282401a800502be488c1068e911c5e005c701803f1cfa20846f48cd70766018c195823902e100d6002805101e6228c01a805b00df1a342f78064807700ec00281bd253a22441c1855b0849016e1aa803b000a00c406e81bd1382106c099821d052a01cc14082b911224a7201ac193000a014407988a3041a016c00b8e0d1c1632742b384e309c237d406b82e9052600d41958e01180a098a02dc3850009014637383df000a00c402d815f244603cc451820d00c61124008806f1d023a1c0288047069a32742708e8303260a4c5a18e8480a3001401883df00b61124008805101e501be002803107be016c224801101e64734037804700a30d54149889700a101be002820d0aca02441088def004e37ca02dc063110a04a406f40359bb22ba4706401d8212000602d806f000200d400e80190316142c08d406f80b600c4726805b006204bc037807100024c2c02d80ab00f63ffa038c03502520072037c035000246cc945806f03de3b0a037c2370039016e504805b00e1019e13d81e30c46185424d8ca304e600ac014823f199e0b74082805f9606031a000c035003a016c033800100bd00b625081ca8003000430e8007005a07949db93a113521c4c08b813b0bbe0b2c1208a2a805b00c43158035005a3b8a033ca0900b6019a000ca0900b60004033c00b00e1000601a801d00b60004018805f82523f6a000ca09006a007402d82c7000e017c8018ef909c6007401a80010352069422184470aa210fc897405f9412016c163800700be0074000803501e61b6c00e80f310ee3854759840b175a2f7c2218fff087a122c0e5405f806a00740ae8feb1c9a138c1274035941200741ef805b215600c4871815901861c4c89f809d05f6045c89c8e63039a44f432e81d119850076504803500b642ac01890e32242003c00e849b227100765048035003a44fc504803500b642ac01890e30102448200eca090c5600d402d90ab0062438c890805f003a44f202fca09027e22e401a805b215600c487180f5224100d602f8035223e397c00984a11ef500d602f805b214e00c486f80671ef6278c0f780f3209a080401a8551171e05fc2e880d114b5019e390805f9412016c02f86290c4a0b1c06e8067216201648578fdb026e143c8cf405f80be282402d806f00e32a54163406f80e2003c018808300de01a2041d30b251600940f7903a80e318ac41e807103c6018417d85410561007641e80eb016a053c0f1841302ae24a4510881505ba48ec2f4801d07ae055429280fa8103103400780eb0826105418180a702ae2af42938101006a1ce42ee808280e320f40f181e1001e17cc06289830afd017e02f9123106a016c856800f25164c2c82981ef225d018617d82cb0561017e02d806100be437c01890a680bf016c038803100ce017a038ca0900b6281c163406f806221ea033ca0900b606141634061941205aa02fc127215d016e504807100c228240ce808b001a0054504806700de017c0ce808b001a016c6f18e6115d239b2037c06700de0294504807100c101be504806e80e328240ce808b001a01c420b808112321222040ca09033a022c006806700e2016c12a89a7107501c6504819d011600342d78a09033a022c006805903aa2154504819d0116003400a8e15004239a202fca0900be00248d9806f833a022c00687af1412067404580170019019e504806680bf282402f806780e2398a02fc06700de017a038ca09033a022c00a800c80df04a4504819d011600342c7882a80cf2824030c19d01161d24006405f94120674045800d107628241ef819d0116003402d8081121a0dc2027c1230f7a04f2019c4e10329007e50491c50e3217fc2fb858502c10036030801f001a106c02f811d00663ac41478eed243e) (ReplayFast.packedGroup 6 0x282400580ab0062062400786292516484440940119412002c01880ab001e00440c480690d964a2c40940119412000400580ab16fe00c40088475009a44240f7802f208900460008a0916fe295423a91088017062c0088a0905f6022c8e2800b245e07340e78093029e2c4c184400b9412022c17d81e303922824045800f0c52002c5d74011808a2824045800f093618a491d8baf00220dfc2a0401194120014045800f0c522ebc17d80f7247610343b280d501fa17640478041005e29042328461055e14fc2fd4007805e0102001c00305f6001c0088003145e07340028015068207940e7801727aa0e9c52d40179412073c311841b11f209cc01580c1047e043416e8793113a0b5c33c4015836207340f28015047e205400b8029199e0dfc4d7805f039d005e00081cd039e09240d682b10656081200ac1cd002a06b40e7839b056100560e686cb03ca188c0e78067054a03fc5138b0c800f000c008800713520bec0e78145039a07441a08015002e102c00e80210236028c05280b9046e136446484430b66006431d4021803a005400b840b05f6073c13881cd17424edc152939106820604052807923ee3ad42f780db1d7900765048017002a26a417d81cf028a09c45d093b7054a4e441a0801d049e02e411f82f90886237a00ec1cf028a07340e884a11412102c051824f017208dc46484d90886404431d80b300331ccc37a401794124e4400b8de9046e128473e4017a7220d0408d80a509c6386411b8dda802b0bec9db93910682005400b82fb276e00541a08237014a1ad408d401782523ae200aca0905f64edc9c88f19046e12848b5400b8492087405f8000800f000c00880070002002c31180151cde106c2508e7500ba094400b8e2b007a00bc1c98e7b08da1c4c0fe8e78802f000420d8e7504a21c4c9088e79028239ea00ac00b022e02740c5802d14120ef438989a90182455c8aa91512016139411087350146063c03a8c15119223bc38481f514bd002e504914f005a39c2003c0030022002c0008a09002e417c00380190e2600548af916122c60cdc24d823d22b5002e00880030682002c0038018802b26a4926932d0029002e5048017084619b44ee81ef26ca0692003c66d14120004003800b002e108c4ee8117013a00748b1905f201a3c140af88071581007650489a90e261d1c00583bd084602b44ee8021003a4d948309067160a4192010c121035645a200ec0d90001005e00b801d02e6005c00e89a90c4608fc0da8815067e018200ec9a9035a0b2c089828505f6280200bc01702e600a200bc9a90596005405b87b303ca150200ac623028d000e50480110062000c00a89fb044a233c1688fed003a40f40178503002d00765048031002a233c11282d11fda27ec01290f10aca005e504818d21e1005600b80ed141200c419580270046005401290f100423fb41ba8a6700390086195862300160b440dd82b10476090418a8190803b069c87c4017941200c400a80250c46007487c850302be282400090f1235a221c9118131059a04f410e8443002d00765048031002a0094772862321e200bc1fd807d207a3fb42b281f8802b00c4250897c8027000412880131cb6050471340038022000c5048031009a0054019811a802b005400e8a090062009411b80ef1dd100765048106802b28240188e530062004c0348c770886027a001c011003a282401880150156000c72980070e9e004c0108068804f0b4c4f0402194120d7c08880f101961622001c001141200c400a80ab00423fc400c8023004e410419b815f03660994102880713f6000c7748039009601a4043811e804f005439c80aa8043282400080050016008426c815f235a1d3c01882d1115e039c820820f043a06ec30982b505660ddc489402180161ce40008a0902be46b400580312082083c10e82d103761874883824f1ca500760088015015600c400e800b01e6228c0108c9d004e4c2c160402781ce0042010c011003a00c4270816d0045007608d8a0900220054055803109c6267401880190192004c0528068802b28240188015003a2ba44868eb1000e0ebc00c899c803b282400a803108461d3c4d183bd1342007482080ad1026091c0e28ee904860594596401d941200c400a89a300463fc4130922f1dd100565048031002a35a46b2800b0186057c07987e3110e21dc00e8097088e08445ef81a9030e155c2ae8531092e188c2f8881900420afc951805280430004311800b2546099200ec0011412057c91191ad002a108c3a780312082204c4558337041e110c09e821d0c46005e3bf8678802b030c0188a5502be03cc22388072446228c00a801705a2034a00bc0010ac60cdc2be804e802b0004002815f2446221c8d6863508da2954223856300161d3c0188a2d078a4a2c034896b1dda13b419582d107aa0ac40dc8aaf00ae1a82008ca09011600240ee9097002a0044012802f214a158c00b8a090012022c84b80150022009401790a503ba2d044004017945a042c76940119412037404580090022425a00aca090116002484b8017002a009200bca090116409c50481dd0116024410f40159412077405280dc802302940ee400980360002002c1fb000328240008009002a001400893c8802b00240008005002209f40048001000a004444588b100120004002820d0022))) (q (ReplayFast.packedGroup 3 0x940178142800b000c0058031001e00149858007004604e400880131caa4c2c0974013800200c40058069001e18a4522821d2476054c15c81d1044e07a2008d30b00d2106c3ee4007941200c4005800f2616106c03480070fbe0132003c0310e72021400987dc800b000c11880030016003c0188023000a052c92b925f080a136400880070c524842008ca090062002c886910700aa1cb41034007801600c4036925709b20ebc0554005800610342218003001602ac02180030362110c0088a0907fe1014201850f1622110c018800b004602ac0518189000a01b42b1910d0ade441a002c005088600540708006802b) (q (ReplayFast.packedGroup 1 0x400d8007000a0374001800b1662106c12e400794120014001800b000e429406e81dd004a18d4236801f0285001e5048003001600140ee80dd0942) (ReplayFast.packedGroup 0 0x12000c0068000800705340ce80018326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39617 : (runProg 6 (evenMask 217) (s39617,get4 s39617 0) p39617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h75 h89 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39617 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7231,(R u65 Z20 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5070,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5834,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2479 112),(R Z6740 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3660,Z7475,Z308⟩,⟨Z1199,Z5233,Z1199,Z1199⟩,⟨(R u99 Z2009 99),(R Z6022 u68 68),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2795,(R Z6859 u68 68),Z2795,Z2795⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3866,Z7609,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u75 Z1403 75),Z5401,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2182,Z6210,Z2182,Z2182⟩,⟨Z2999,Z6981,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z762 75),Z4858,Z7817,(R u75 Z762 75)⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6462,Z2340,Z2340⟩,⟨Z3164,Z7112,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3464,Z7277,(R u3 Z150 3)⟩,⟨Z1100,Z5104,Z1100,Z1100⟩,⟨(R Z1870 u68 68),Z5865,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6761 u68 68),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z353,Z3703,Z7498,Z353⟩,⟨(R u96 Z1242 96),Z5266,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z6070,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6886,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3884,Z7645,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2231 75),Z6326,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3037,Z7021,Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4902,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1603 96),Z5716,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6564,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3228,Z7150,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z244,Z3521,Z7416,Z244⟩,⟨(R u118 Z1139 118),Z5141,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5946,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2672,(R Z6798 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R Z405 u68 68),Z3765,Z7539,(R Z405 u68 68)⟩,⟨(R Z1330 u25 25),Z5312,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6118,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6933,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4763,Z7672,(R Z670 u73 73)⟩,⟨(R u89 Z1499 89),Z5540,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2274 112),Z6364,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z7068,Z3077,Z3077⟩⟩,⟨⟨(R u3 Z942 3),Z4981,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1644 96),Z5748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6660,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7172,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z284,Z3614,Z7447,Z284⟩,⟨Z1181,Z5185,Z1181,Z1181⟩,⟨(R u118 Z1962 118),(R Z5982 u68 68),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2773 118),(R Z6821 u68 68),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z503,Z3830,Z7570,Z503⟩,⟨Z1359,Z5360,Z1359,Z1359⟩,⟨Z2144,Z6158,Z2144,Z2144⟩,⟨Z2973,Z6958,Z2973,Z2973⟩⟩,⟨⟨Z706,Z4803,Z7752,Z706⟩,⟨(R u32 Z1521 32),Z5577,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z6418,Z2311,Z2311⟩,⟨(R Z3127 u57 57),Z7091,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1016,Z5050,Z1016,Z1016⟩,⟨(R (R Z1733 u33 33) u50 50),Z5784,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6718 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3446,Z7237,(R u65 Z68 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5075,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1832,Z5844,Z1832,Z1832⟩,⟨(R u112 Z2483 112),(R Z6745 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3666,Z7483,(R u3 Z319 3)⟩,⟨(R u32 Z1209 32),Z5240,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2015 99),Z6030,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2807,(R Z6863 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u11 11),Z3871,Z7614,(R Z588 u11 11)⟩,⟨(R u32 Z1420 32),Z5411,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2186,Z6228,Z2186,Z2186⟩,⟨Z3018,Z6997,Z3018,Z3018⟩⟩,⟨⟨Z774,Z4865,Z7831,Z774⟩,⟨(R u32 Z1574 32),Z5692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,⟨Z3181,Z7117,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3491,Z7399,Z160⟩,⟨Z1122,Z5110,Z1122,Z1122⟩,⟨(R Z1892 u33 33),Z5869,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2558 113),(R Z6781 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z3710,Z7504,Z359⟩,⟨(R u89 Z1281 89),Z5277,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),Z6088,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2864 u54 54),Z6894,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z647,Z4736,Z7650,Z647⟩,⟨(R u96 Z1458 96),Z5484,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6338,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u115 115),Z7033,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z921,Z4906,Z921,Z921⟩,⟨(R u96 Z1607 96),Z5727,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6606,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3236,Z7155,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z263,Z3528,Z7421,Z263⟩,⟨Z1148,Z5146,Z1148,Z1148⟩,⟨Z1946,(R Z5955 u68 68),Z1946,Z1946⟩,⟨(R Z2676 u115 115),(R Z6804 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z475,Z3773,Z7545,Z475⟩,⟨(R u89 Z1337 89),Z5332,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2110,Z6130,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z6939,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z678,Z4773,Z7685,Z678⟩,⟨(R u89 Z1503 89),Z5559,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2281 112),Z6378,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7074,Z3101,Z3101⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5002,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6672,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7192,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z290,Z3618,Z7452,Z290⟩,⟨Z1187,Z5192,Z1187,Z1187⟩,⟨(R u118 Z1970 118),(R Z5992 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2777 118),(R Z6826 u68 68),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z507 u73 73),Z3847,Z7575,(R Z507 u73 73)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5369,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2153,Z6168,Z2153,Z2153⟩,⟨Z2984,Z6964,Z2984,Z2984⟩⟩,⟨⟨Z718,Z4816,Z7767,Z718⟩,⟨(R u32 Z1531 32),Z5582,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6423,Z2315,Z2315⟩,⟨Z3134,Z7095,Z3134,Z3134⟩⟩,⟨⟨Z1024,Z5058,Z1024,Z1024⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R Z6724 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3392,Z7214,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3452,Z7265,(R Z87 u68 68)⟩,⟨Z1082,Z5083,Z1082,Z1082⟩,⟨Z1844,Z5849,Z1844,Z1844⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6750 u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z341,Z3675,Z7487,Z341⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2021 99),Z6042,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2821,(R Z6868 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z595 75),Z3875,Z7619,(R u75 Z595 75)⟩,⟨(R u32 Z1430 32),Z5415,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2211 u11 11) u35 35),Z6300,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨(R Z3024 u51 51),Z7010,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4869,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,Z6492,Z2348,Z2348⟩,⟨(R u118 Z3193 118),Z7133,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3498,Z7405,(R u65 Z226 65)⟩,⟨Z1127,Z5117,Z1127,Z1127⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5875 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2647,(R Z6787 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z374,Z3756,Z7509,Z374⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5293,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2869 118),Z6904,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z658,Z4751,Z7663,Z658⟩,⟨Z1480,Z5508,Z1480,Z1480⟩,⟨(R u48 Z2253 48),Z6346,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u115 115),Z7041,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z927,Z4926,Z927,Z927⟩,⟨(R u32 Z1629 32),Z5733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6624,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3259,Z7160,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3536,Z7427,(R (R Z270 u2 2) u5 5)⟩,⟨Z1164,Z5152,Z1164,Z1164⟩,⟨(R u118 Z1953 118),(R Z5961 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u49 Z2692 49),(R Z6810 u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3799,Z7550,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1341 89),Z5336,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6141,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,Z6945,Z2958,Z2958⟩⟩,⟨⟨Z693,Z4784,Z7742,Z693⟩,⟨Z1507,Z5564,Z1507,Z1507⟩,⟨Z2295,Z6395,Z2295,Z2295⟩,⟨Z3107,Z7079,Z3107,Z3107⟩⟩,⟨⟨Z989,Z5013,Z989,Z989⟩,⟨(R u96 Z1652 96),Z5765,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6704,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,Z7198,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z294,Z3633,Z7465,Z294⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨Z1991,(R Z6002 u68 68),Z1991,Z1991⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6841 u68 68),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3854,Z7590,(R u75 Z544 75)⟩,⟨(R u89 Z1390 89),Z5381,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2166,Z6186,Z2166,Z2166⟩,⟨Z2990,Z6969,Z2990,Z2990⟩⟩,⟨⟨Z724,Z4825,Z7801,Z724⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,Z6433,Z2330,Z2330⟩,⟨Z3143,Z7101,Z3143,Z3143⟩⟩,⟨⟨Z1037,Z5062,Z1037,Z1037⟩,⟨Z1757,Z5801,Z1757,Z1757⟩,⟨(R u48 Z2471 48),(R Z6729 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3458,Z7270,(R u3 Z146 3)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5092,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u99 Z1850 99),Z5859,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2550 113),(R Z6756 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3684,Z7493,(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z5262,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6050,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6878 u68 68),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z622,Z3879,Z7629,Z622⟩,⟨(R u96 Z1444 96),Z5423,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z6312,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨Z3029,Z7016,Z3029,Z3029⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4888,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),Z5712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6548,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7145,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3514,Z7410,(R u65 Z233 65)⟩,⟨Z1133,Z5137,Z1133,Z1133⟩,⟨(R (R Z1918 u97 97) u117 117),Z5895,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6792 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3761,Z7525,Z382⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6110,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,Z6911,Z2891,Z2891⟩⟩,⟨⟨(R Z665 u73 73),Z4757,Z7667,(R Z665 u73 73)⟩,⟨(R Z1489 u25 25),Z5534,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),Z6352,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,Z7049,Z3056,Z3056⟩⟩,⟨⟨(R Z933 u81 81),Z4942,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1638 32),Z5744,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6644,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z7168,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z277,Z3575,Z7432,Z277⟩,⟨Z1175,Z5167,Z1175,Z1175⟩,⟨Z1957,(R Z5970 u68 68),Z1957,Z1957⟩,⟨(R u49 Z2699 49),(R Z6815 u68 68),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z499,Z3824,Z7564,Z499⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),Z6952,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z702,Z4794,Z7747,Z702⟩,⟨(R u89 Z1511 89),Z5570,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2306,Z6402,Z2306,Z2306⟩,⟨Z3115,Z7085,Z3115,Z3115⟩⟩,⟨⟨Z1004,Z5019,Z1004,Z1004⟩,⟨(R u96 Z1656 96),Z5779,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R Z6713 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z298,Z3641,Z7470,Z298⟩,⟨Z1195,Z5217,Z1195,Z1195⟩,⟨(R Z1999 u35 35),(R Z6014 u68 68),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6846 u68 68),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3859,Z7596,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u89 Z1399 89),Z5394,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2176,Z6202,Z2176,Z2176⟩,⟨Z2995,Z6976,Z2995,Z2995⟩⟩,⟨⟨(R Z747 u11 11),Z4848,Z7812,(R Z747 u11 11)⟩,⟨(R u96 Z1549 96),Z5624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z6444,Z2335,Z2335⟩,⟨(R Z3155 u117 117),Z7106,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z1041 u68 68),Z5066,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1763 u97 97),Z5830,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2475 112),(R Z6734 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3418,Z7225,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3437,Z7232,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R Z1064 u17 17),Z5071,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5836,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6741 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3661,Z7476,Z309⟩,⟨Z1200,Z5234,Z1200,Z1200⟩,⟨(R u99 Z2010 99),(R Z6024 u68 68),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2796,(R Z6860 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z565,Z3868,Z7610,Z565⟩,⟨(R u75 Z1406 75),Z5402,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2183,Z6212,Z2183,Z2183⟩,⟨Z3005,Z6993,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z763 75),Z4859,Z7822,(R u75 Z763 75)⟩,⟨(R u96 Z1560 96),Z5668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z6464,Z2341,Z2341⟩,⟨Z3165,Z7114,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3465,Z7289,(R u3 Z151 3)⟩,⟨Z1101,Z5105,Z1101,Z1101⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6763 u68 68),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z354,Z3704,Z7499,Z354⟩,⟨(R u96 Z1244 96),Z5267,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6074,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3885,Z7646,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5474,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2232 99),Z6328,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3038,Z7023,Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4903,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1604 96),Z5718,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z6568,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3229,Z7151,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z247,Z3522,Z7417,Z247⟩,⟨(R u118 Z1140 118),Z5143,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,Z5951,Z1924,Z1924⟩,⟨Z2673,(R Z6799 u68 68),Z2673,Z2673⟩⟩,⟨⟨Z459,Z3767,Z7542,Z459⟩,⟨Z1333,Z5318,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6120,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),Z6934,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z4767,Z7677,Z671⟩,⟨Z1500,Z5541,Z1500,Z1500⟩,⟨(R u112 Z2275 112),Z6370,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z7069,Z3078,Z3078⟩⟩,⟨⟨(R u3 Z944 3),Z4984,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1645 96),Z5749,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6662,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7188,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z285,Z3615,Z7449,Z285⟩,⟨Z1184,Z5186,Z1184,Z1184⟩,⟨(R u118 Z1966 118),(R Z5984 u68 68),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),(R Z6822 u68 68),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z504,Z3831,Z7571,Z504⟩,⟨Z1360,Z5362,Z1360,Z1360⟩,⟨Z2145,Z6160,Z2145,Z2145⟩,⟨Z2978,Z6959,Z2978,Z2978⟩⟩,⟨⟨Z707,Z4805,Z7753,Z707⟩,⟨(R u32 Z1522 32),Z5579,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6420,Z2312,Z2312⟩,⟨(R Z3130 u57 57),Z7092,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1017,Z5053,Z1017,Z1017⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5785,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z6719 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3447,Z7249,(R u65 Z69 65)⟩,⟨Z1070,Z5077,Z1070,Z1070⟩,⟨Z1834,Z5846,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R Z6746 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3668,Z7484,Z320⟩,⟨(R u32 Z1210 32),Z5242,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2016 99),Z6032,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2809 u51 51),(R Z6865 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z590 u11 11),Z3872,Z7615,(R Z590 u11 11)⟩,⟨(R u32 Z1424 32),Z5412,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2187,Z6230,Z2187,Z2187⟩,⟨(R (R Z3020 u51 51) u57 57),Z6999,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z777,Z4866,Z7832,Z777⟩,⟨(R u32 Z1575 32),Z5700,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨(R Z3182 u54 54),Z7129,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z7401,Z161⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨(R (R Z1893 u5 5) u33 33),Z5870,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2628,(R Z6783 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z360,Z3712,Z7505,Z360⟩,⟨(R u89 Z1284 89),Z5278,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2061 112),Z6090,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z6895,Z2865,Z2865⟩⟩,⟨⟨Z648,Z4737,Z7651,Z648⟩,⟨Z1466,Z5487,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6340,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3047 u115 115),Z7035,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z922,Z4910,Z922,Z922⟩,⟨(R u96 Z1608 96),Z5728,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6608,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3248,Z7156,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z267,Z3531,Z7422,Z267⟩,⟨Z1159,Z5147,Z1159,Z1159⟩,⟨(R Z1948 u54 54),(R Z5956 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2677 u115 115),(R Z6805 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z478,Z3774,Z7546,Z478⟩,⟨(R u89 Z1338 89),Z5333,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2112,Z6132,Z2112,Z2112⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6942,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z679,Z4774,Z7686,Z679⟩,⟨(R u89 Z1504 89),Z5561,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2285 112),Z6380,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z7075,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5007,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5754,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6692,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z291,Z3619,Z7461,Z291⟩,⟨Z1188,Z5193,Z1188,Z1188⟩,⟨Z1972,(R Z5998 u68 68),Z1972,Z1972⟩,⟨(R u118 Z2778 118),(R Z6827 u68 68),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z508 u73 73),Z3848,Z7576,(R Z508 u73 73)⟩,⟨(R Z1382 u25 25),Z5370,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2156,Z6174,Z2156,Z2156⟩,⟨Z2985,Z6965,Z2985,Z2985⟩⟩,⟨⟨Z720,Z4817,Z7797,Z720⟩,⟨(R u32 Z1532 32),Z5583,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z6424,Z2326,Z2326⟩,⟨Z3137,Z7097,Z3137,Z3137⟩⟩,⟨⟨Z1028,Z5059,Z1028,Z1028⟩,⟨Z1750,Z5791,Z1750,Z1750⟩,⟨(R u48 Z2465 48),(R Z6725 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3393,Z7215,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3454,Z7266,(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1089 u81 81),Z5085,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u99 Z1845 99),Z5850,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2508 113),(R Z6751 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z342,Z3677,Z7488,Z342⟩,⟨(R u32 Z1221 32),Z5259,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2022 99),Z6046,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2822,(R Z6870 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R Z617 u68 68),Z3876,Z7620,(R Z617 u68 68)⟩,⟨(R u32 Z1431 32),Z5416,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2214 u11 11) u35 35),Z6302,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7012,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4873,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5706,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6538,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3202 118),Z7134,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3500,Z7407,(R u65 Z227 65)⟩,⟨(R u118 Z1128 118),Z5122,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨Z2648,(R Z6789 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z377,Z3758,Z7511,Z377⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5298,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6100,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2870 118),Z6905,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z659,Z4752,Z7664,Z659⟩,⟨Z1481,Z5511,Z1481,Z1481⟩,⟨(R u48 Z2254 48),Z6347,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7045,Z3052,Z3052⟩⟩,⟨⟨(R Z930 u81 81),Z4927,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1632 32),Z5735,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),Z6628,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7161,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3564,Z7428,(R (R Z272 u2 2) u5 5)⟩,⟨Z1165,Z5158,Z1165,Z1165⟩,⟨Z1954,(R Z5962 u68 68),Z1954,Z1954⟩,⟨(R u49 Z2693 49),(R Z6811 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z496,Z3820,Z7551,Z496⟩,⟨(R u89 Z1342 89),Z5337,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6142,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2959,Z6946,Z2959,Z2959⟩⟩,⟨⟨Z694,Z4785,Z7744,Z694⟩,⟨Z1508,Z5565,Z1508,Z1508⟩,⟨Z2300,Z6396,Z2300,Z2300⟩,⟨Z3108,Z7080,Z3108,Z3108⟩⟩,⟨⟨Z992,Z5014,Z992,Z992⟩,⟨(R u96 Z1653 96),Z5769,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6708,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,Z7199,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z295,Z3635,Z7466,Z295⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨Z1992,(R Z6004 u68 68),Z1992,Z1992⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6842 u68 68),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3855,Z7591,(R u75 Z545 75)⟩,⟨(R u75 Z1394 75),Z5387,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2167,Z6188,Z2167,Z2167⟩,⟨Z2991,Z6970,Z2991,Z2991⟩⟩,⟨⟨Z738,Z4828,Z7802,Z738⟩,⟨(R u96 Z1546 96),Z5597,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2331,Z6435,Z2331,Z2331⟩,⟨Z3147,Z7103,Z3147,Z3147⟩⟩,⟨⟨(R Z1038 u68 68),Z5063,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1759 u97 97),Z5813,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6730 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3399,Z7221,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3460,Z7271,(R u3 Z147 3)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5095,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u99 Z1852 99),Z5862,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2551 113),(R Z6757 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3697,Z7494,(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z5263,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z6051,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6880 u68 68),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z628,Z3880,Z7630,Z628⟩,⟨(R u96 Z1445 96),Z5427,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2226 99),Z6318,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3031,Z7018,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4896,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5713,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z6556,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3222,Z7146,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3515,Z7411,(R u65 Z237 65)⟩,⟨(R u118 Z1134 118),Z5138,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1919 u97 97),Z5907,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6793 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z401 u68 68),Z3762,Z7528,(R Z401 u68 68)⟩,⟨Z1324,Z5306,Z1324,Z1324⟩,⟨(R u112 Z2076 112),Z6112,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),Z6914,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4758,Z7669,(R Z666 u73 73)⟩,⟨Z1490,Z5537,Z1490,Z1490⟩,⟨(R u48 Z2261 48),Z6354,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,Z7050,Z3066,Z3066⟩⟩,⟨⟨(R Z934 u81 81),Z4968,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1640 32),Z5745,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6648,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7169,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z281,Z3591,Z7433,Z281⟩,⟨Z1177,Z5173,Z1177,Z1177⟩,⟨(R u118 Z1958 118),(R Z5974 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2700 49),(R Z6816 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z500,Z3827,Z7565,Z500⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,⟨Z2138,Z6148,Z2138,Z2138⟩,⟨(R (R Z2968 u50 50) u57 57),Z6953,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z703,Z4796,Z7748,Z703⟩,⟨Z1512,Z5571,Z1512,Z1512⟩,⟨Z2308,Z6404,Z2308,Z2308⟩,⟨Z3120,Z7087,Z3120,Z3120⟩⟩,⟨⟨Z1005,Z5020,Z1005,Z1005⟩,⟨(R u96 Z1657 96),Z5780,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R Z6714 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z299,Z3654,Z7471,Z299⟩,⟨Z1196,Z5224,Z1196,Z1196⟩,⟨(R Z2002 u35 35),(R Z6016 u68 68),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2787,(R Z6847 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3860,Z7605,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5398,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2177,Z6204,Z2177,Z2177⟩,⟨Z2996,Z6978,Z2996,Z2996⟩⟩,⟨⟨Z748,Z4849,Z7814,Z748⟩,⟨(R u96 Z1556 96),Z5635,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,⟨(R Z3156 u117 117),Z7108,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1042,Z5067,Z1042,Z1042⟩,⟨(R u99 Z1796 99),Z5831,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2476 112),(R Z6735 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3420,Z7226,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z3439,Z7235,(R u65 Z66 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5072,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6742 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3663,Z7477,Z310⟩,⟨(R u32 Z1203 32),Z5236,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,(R Z6026 u68 68),Z2013,Z2013⟩,⟨Z2797,(R Z6861 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z579,Z3869,Z7611,Z579⟩,⟨(R u32 Z1414 32),Z5408,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2184,Z6220,Z2184,Z2184⟩,⟨Z3006,Z6994,Z3006,Z3006⟩⟩,⟨⟨Z765,Z4861,Z7828,Z765⟩,⟨(R u96 Z1561 96),Z5669,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z6468,Z2342,Z2342⟩,⟨(R Z3179 u54 54),Z7115,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z158,Z3488,Z7291,Z158⟩,⟨(R Z1119 u54 54),Z5106,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1873,Z5867,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z6779 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3706,Z7500,Z356⟩,⟨(R u96 Z1245 96),Z5270,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6076,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2846,Z6888,Z2846,Z2846⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3886,Z7648,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5478,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z6334,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3041,Z7031,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4904,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1605 96),Z5720,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6602,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,Z7152,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z261,Z3524,Z7419,Z261⟩,⟨(R u118 Z1141 118),Z5144,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1925,(R Z5953 u68 68),Z1925,Z1925⟩,⟨Z2674,(R Z6802 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z471,Z3769,Z7543,Z471⟩,⟨(R u89 Z1335 89),Z5322,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6122,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z6936,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z676,Z4768,Z7682,Z676⟩,⟨Z1501,Z5547,Z1501,Z1501⟩,⟨(R u112 Z2279 112),Z6372,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3099,Z7070,Z3099,Z3099⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4992,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5750,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6664,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7189,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z286,Z3616,Z7450,Z286⟩,⟨Z1185,Z5188,Z1185,Z1185⟩,⟨(R u118 Z1967 118),(R Z5989 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),(R Z6823 u68 68),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z505,Z3832,Z7572,Z505⟩,⟨Z1369,Z5363,Z1369,Z1369⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨Z2979,Z6961,Z2979,Z2979⟩⟩,⟨⟨Z715,Z4806,Z7764,Z715⟩,⟨(R u32 Z1523 32),Z5580,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z6421,Z2313,Z2313⟩,⟨(R Z3131 u57 57),Z7093,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1019,Z5056,Z1019,Z1019⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5786,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6721 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z7212,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3449,Z7250,(R u65 Z70 65)⟩,⟨Z1071,Z5078,Z1071,Z1071⟩,⟨(R Z1839 u35 35),Z5847,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2485 112),(R Z6747 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3670,Z7485,Z336⟩,⟨(R u32 Z1215 32),Z5247,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,Z6034,Z2019,Z2019⟩,⟨(R Z2810 u51 51),(R Z6866 u68 68),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z591,Z3873,Z7616,Z591⟩,⟨(R u32 Z1425 32),Z5413,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2188,Z6294,Z2188,Z2188⟩,⟨(R (R Z3021 u51 51) u57 57),Z7000,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4867,Z7850,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5701,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z6484,Z2346,Z2346⟩,⟨(R Z3184 u54 54),Z7130,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3495,Z7403,(R u65 Z221 65)⟩,⟨(R u118 Z1125 118),Z5114,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5871,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2645,(R Z6785 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z365,Z3715,Z7506,Z365⟩,⟨(R u89 Z1287 89),Z5280,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2064 112),Z6092,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u54 54),Z6898,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z652,Z4741,Z7660,Z652⟩,⟨Z1475,Z5489,Z1475,Z1475⟩,⟨(R u48 Z2248 48),Z6342,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3049 u115 115),Z7039,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z923,Z4911,Z923,Z923⟩,⟨(R u32 Z1627 32),Z5730,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6616,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3251,Z7157,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3533,Z7424,(R (R Z268 u2 2) u5 5)⟩,⟨Z1160,Z5148,Z1160,Z1160⟩,⟨(R Z1950 u54 54),(R Z5958 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2678 u115 115),(R Z6806 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3793,Z7548,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1339 89),Z5334,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2121,Z6138,Z2121,Z2121⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6943,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z680,Z4775,Z7687,Z680⟩,⟨(R u89 Z1505 89),Z5562,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2286 112),Z6388,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z7076,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5010,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5758,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6696,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,Z7195,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z292,Z3620,Z7462,Z292⟩,⟨Z1189,Z5197,Z1189,Z1189⟩,⟨Z1977,(R Z5999 u68 68),Z1977,Z1977⟩,⟨(R u118 Z2779 118),(R Z6828 u68 68),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z509 u73 73),Z3849,Z7577,(R Z509 u73 73)⟩,⟨(R u89 Z1388 89),Z5374,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2158,Z6182,Z2158,Z2158⟩,⟨Z2988,Z6967,Z2988,Z2988⟩⟩,⟨⟨Z721,Z4822,Z7799,Z721⟩,⟨(R u32 Z1533 32),Z5584,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6426,Z2327,Z2327⟩,⟨Z3138,Z7099,Z3138,Z3138⟩⟩,⟨⟨Z1030,Z5060,Z1030,Z1030⟩,⟨Z1751,Z5797,Z1751,Z1751⟩,⟨(R u48 Z2466 48),(R Z6727 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,Z7217,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3455,Z7268,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5088,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u99 Z1846 99),Z5851,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6752 u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨Z346,Z3679,Z7489,Z346⟩,⟨(R u96 Z1229 96),Z5260,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,Z6048,Z2027,Z2027⟩,⟨Z2823,(R Z6871 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z618,Z3877,Z7622,Z618⟩,⟨(R u32 Z1432 32),Z5417,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2217 99),Z6304,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3026,Z7013,Z3026,Z3026⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4878,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5707,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6540,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3204 118),Z7135,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3501,Z7408,(R u65 Z231 65)⟩,⟨(R u118 Z1130 118),Z5127,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1901,Z5882,Z1901,Z1901⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6790 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3759,Z7523,Z378⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5303,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z6102,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2878 118),Z6909,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z660,Z4753,Z7665,Z660⟩,⟨Z1482,Z5514,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z6348,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z7046,Z3054,Z3054⟩⟩,⟨⟨(R Z931 u81 81),Z4932,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1633 32),Z5736,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z6632,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,Z7162,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z275,Z3566,Z7430,Z275⟩,⟨Z1167,Z5160,Z1167,Z1167⟩,⟨Z1955,(R Z5963 u68 68),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z6812 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z497,Z3821,Z7561,Z497⟩,⟨(R u89 Z1343 89),Z5338,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6143,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2962,Z6947,Z2962,Z2962⟩⟩,⟨⟨Z695,Z4789,Z7745,Z695⟩,⟨(R u89 Z1509 89),Z5568,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2301,Z6398,Z2301,Z2301⟩,⟨Z3109,Z7082,Z3109,Z3109⟩⟩,⟨⟨Z993,Z5016,Z993,Z993⟩,⟨(R u96 Z1654 96),Z5770,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,Z7200,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z296,Z3637,Z7467,Z296⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z1993,(R Z6006 u68 68),Z1993,Z1993⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6844 u68 68),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3856,Z7593,(R u75 Z548 75)⟩,⟨(R u89 Z1397 89),Z5389,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2170,Z6194,Z2170,Z2170⟩,⟨Z2993,Z6974,Z2993,Z2993⟩⟩,⟨⟨Z739,Z4831,Z7804,Z739⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z6436,Z2332,Z2332⟩,⟨(R Z3152 u117 117),Z7104,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z1039 u68 68),Z5064,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1761 u97 97),Z5815,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2473 112),(R Z6731 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3412,Z7223,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3462,Z7274,(R u3 Z148 3)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1856,Z5863,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6758 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3699,Z7495,(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z5264,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6881 u68 68),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z634,Z3881,Z7631,Z634⟩,⟨(R u96 Z1446 96),Z5430,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2229 99),Z6322,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3032,Z7019,Z3032,Z3032⟩⟩,⟨⟨Z883,Z4897,Z883,Z883⟩,⟨(R u96 Z1601 96),Z5714,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6558,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,Z7148,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3517,Z7413,(R u65 Z238 65)⟩,⟨(R u118 Z1137 118),Z5139,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5930,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2670,(R Z6794 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z403,Z3763,Z7529,Z403⟩,⟨Z1327,Z5308,Z1327,Z1327⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z6916,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4760,Z7670,(R Z667 u73 73)⟩,⟨(R u89 Z1497 89),Z5538,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),Z6356,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,Z7051,Z3067,Z3067⟩⟩,⟨⟨Z936,Z4969,Z936,Z936⟩,⟨(R u32 Z1642 32),Z5746,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6650,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7170,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z282,Z3595,Z7445,Z282⟩,⟨Z1178,Z5183,Z1178,Z1178⟩,⟨Z1959,(R Z5978 u68 68),Z1959,Z1959⟩,⟨(R u118 Z2771 118),(R Z6817 u68 68),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z501,Z3828,Z7566,Z501⟩,⟨Z1351,Z5353,Z1351,Z1351⟩,⟨Z2140,Z6154,Z2140,Z2140⟩,⟨(R (R Z2970 u50 50) u57 57),Z6956,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z704,Z4798,Z7750,Z704⟩,⟨Z1516,Z5573,Z1516,Z1516⟩,⟨Z2309,Z6410,Z2309,Z2309⟩,⟨Z3121,Z7088,Z3121,Z3121⟩⟩,⟨⟨Z1014,Z5022,Z1014,Z1014⟩,⟨(R u96 Z1658 96),Z5781,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R Z6716 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,Z7205,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z300,Z3656,Z7472,Z300⟩,⟨Z1197,Z5230,Z1197,Z1197⟩,⟨(R u99 Z2004 99),(R Z6018 u68 68),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2789,(R Z6856 u68 68),Z2789,Z2789⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3861,Z7606,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u89 Z1401 89),Z5399,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2179,Z6206,Z2179,Z2179⟩,⟨Z2997,Z6979,Z2997,Z2997⟩⟩,⟨⟨(R Z749 u11 11),Z4854,Z7815,(R Z749 u11 11)⟩,⟨(R u96 Z1557 96),Z5649,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,Z6454,Z2338,Z2338⟩,⟨(R Z3157 u117 117),Z7110,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1044,Z5068,Z1044,Z1044⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5832,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2477 112),(R Z6736 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3432,Z7228,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z67 65),Z3445,Z7236,(R u65 Z67 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5073,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1830,Z5843,Z1830,Z1830⟩,⟨(R u112 Z2482 112),(R Z6744 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3665,Z7478,(R u3 Z317 3)⟩,⟨(R u32 Z1206 32),Z5237,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2014 99),(R Z6028 u68 68),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2802,(R Z6862 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R Z586 u11 11),Z3870,Z7612,(R Z586 u11 11)⟩,⟨(R u32 Z1419 32),Z5409,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2185,Z6224,Z2185,Z2185⟩,⟨Z3009,Z6995,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z768 75),Z4863,Z7829,(R u75 Z768 75)⟩,⟨(R u32 Z1573 32),Z5671,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨(R Z3180 u54 54),Z7116,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z159,Z3489,Z7398,Z159⟩,⟨(R Z1121 u54 54),Z5107,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1879,Z5868,Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R Z6780 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3708,Z7502,Z357⟩,⟨(R u96 Z1247 96),Z5272,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6080,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2847,Z6893,Z2847,Z2847⟩⟩,⟨⟨Z646,Z4735,Z7649,Z646⟩,⟨(R u96 Z1457 96),Z5483,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z6336,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z3044,Z7032,Z3044,Z3044⟩⟩,⟨⟨Z920,Z4905,Z920,Z920⟩,⟨(R u96 Z1606 96),Z5723,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6604,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3235,Z7154,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z262,Z3525,Z7420,Z262⟩,⟨Z1142,Z5145,Z1142,Z1142⟩,⟨Z1931,(R Z5954 u68 68),Z1931,Z1931⟩,⟨(R Z2675 u115 115),(R Z6803 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z472,Z3771,Z7544,Z472⟩,⟨(R u89 Z1336 89),Z5330,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6124,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6938,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z677,Z4769,Z7684,Z677⟩,⟨Z1502,Z5548,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z6376,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3100,Z7072,Z3100,Z3100⟩⟩,⟨⟨Z967,Z5001,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5751,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6668,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7190,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3617,Z7451,Z289⟩,⟨Z1186,Z5189,Z1186,Z1186⟩,⟨(R u118 Z1969 118),(R Z5990 u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2776 118),(R Z6825 u68 68),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z506 u73 73),Z3842,Z7574,(R Z506 u73 73)⟩,⟨Z1378,Z5368,Z1378,Z1378⟩,⟨Z2151,Z6166,Z2151,Z2151⟩,⟨Z2982,Z6963,Z2982,Z2982⟩⟩,⟨⟨Z716,Z4815,Z7765,Z716⟩,⟨(R u32 Z1530 32),Z5581,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z6422,Z2314,Z2314⟩,⟨Z3132,Z7094,Z3132,Z3132⟩⟩,⟨⟨Z1022,Z5057,Z1022,Z1022⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5787,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6723 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,Z7213,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3451,Z7256,(R u65 Z71 65)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨(R Z1843 u35 35),Z5848,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2487 112),(R Z6749 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z340,Z3672,Z7486,Z340⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2020 99),Z6036,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R Z2813 u51 51),(R Z6867 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u75 Z594 75),Z3874,Z7617,(R u75 Z594 75)⟩,⟨(R u32 Z1426 32),Z5414,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨(R (R Z3023 u51 51) u57 57),Z7009,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4868,Z7851,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5702,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,Z6488,Z2347,Z2347⟩,⟨(R u118 Z3189 118),Z7131,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3496,Z7404,(R u65 Z225 65)⟩,⟨Z1126,Z5116,Z1126,Z1126⟩,⟨(R (R Z1896 u5 5) u33 33),Z5872,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2646,(R Z6786 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z366,Z3716,Z7508,Z366⟩,⟨(R u89 Z1293 89),Z5287,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2065 112),Z6096,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2867 118),Z6900,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z654,Z4746,Z7661,Z654⟩,⟨Z1476,Z5505,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z6345,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3050 u115 115),Z7040,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z926,Z4916,Z926,Z926⟩,⟨(R u32 Z1628 32),Z5731,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6620,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,Z7159,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3534,Z7426,(R (R Z269 u2 2) u5 5)⟩,⟨Z1161,Z5150,Z1161,Z1161⟩,⟨Z1951,(R Z5960 u68 68),Z1951,Z1951⟩,⟨(R Z2679 u115 115),(R Z6808 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3794,Z7549,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1340 89),Z5335,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2130 u97 97),Z6140,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2946,Z6944,Z2946,Z2946⟩⟩,⟨⟨Z692,Z4779,Z7741,Z692⟩,⟨Z1506,Z5563,Z1506,Z1506⟩,⟨(R u112 Z2287 112),Z6392,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5011,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5764,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6700,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3322,Z7196,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z293,Z3632,Z7464,Z293⟩,⟨Z1190,Z5198,Z1190,Z1190⟩,⟨Z1980,(R Z6000 u68 68),Z1980,Z1980⟩,⟨(R u118 Z2780 118),(R Z6840 u68 68),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z510 u73 73),Z3852,Z7589,(R Z510 u73 73)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5379,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨Z2989,Z6968,Z2989,Z2989⟩⟩,⟨⟨Z723,Z4824,Z7800,Z723⟩,⟨(R u32 Z1534 32),Z5585,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3141,Z7100,Z3141,Z3141⟩⟩,⟨⟨(R Z1036 u68 68),Z5061,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨(R u48 Z2468 48),(R Z6728 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3395,Z7219,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3456,Z7269,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5091,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u99 Z1847 99),Z5852,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6754 u68 68),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3680,Z7491,(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z5261,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6049,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,(R Z6873 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z621,Z3878,Z7627,Z621⟩,⟨(R u96 Z1440 96),Z5422,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2223 99),Z6310,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3028,Z7015,Z3028,Z3028⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4884,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5710,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6546,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,Z7136,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3506,Z7409,(R u65 Z232 65)⟩,⟨(R u118 Z1131 118),Z5133,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1906,Z5887,Z1906,Z1906⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6791 u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3760,Z7524,Z379⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5304,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6104,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2879 118),Z6910,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z664,Z4754,Z7666,Z664⟩,⟨Z1486,Z5520,Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z6350,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,Z7047,Z3055,Z3055⟩⟩,⟨⟨(R Z932 u81 81),Z4939,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1636 32),Z5743,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z6640,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,Z7167,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z276,Z3572,Z7431,Z276⟩,⟨Z1173,Z5162,Z1173,Z1173⟩,⟨(R u118 Z1956 118),(R Z5964 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2698 49),(R Z6814 u68 68),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z498,Z3823,Z7563,Z498⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨(R (R Z2135 u73 73) u97 97),Z6144,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2965,Z6949,Z2965,Z2965⟩⟩,⟨⟨Z697,Z4790,Z7746,Z697⟩,⟨(R u89 Z1510 89),Z5569,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2303,Z6400,Z2303,Z2303⟩,⟨Z3114,Z7083,Z3114,Z3114⟩⟩,⟨⟨Z999,Z5017,Z999,Z999⟩,⟨(R u96 Z1655 96),Z5771,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,Z7201,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z297,Z3639,Z7468,Z297⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z1997,(R Z6008 u68 68),Z1997,Z1997⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6845 u68 68),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3858,Z7594,(R u75 Z557 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5393,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2171,Z6196,Z2171,Z2171⟩,⟨Z2994,Z6975,Z2994,Z2994⟩⟩,⟨⟨Z740,Z4837,Z7807,Z740⟩,⟨(R u96 Z1548 96),Z5612,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z6440,Z2333,Z2333⟩,⟨(R Z3153 u117 117),Z7105,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z1040 u68 68),Z5065,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1762 u97 97),Z5816,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2474 112),(R Z6733 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3417,Z7224,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z3463,Z7276,(R u3 Z149 3)⟩,⟨Z1096,Z5100,Z1096,Z1096⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6760 u68 68),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3701,Z7497,(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z5265,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z6054,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2838 u115 115),(R Z6882 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3882,Z7644,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),Z5459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z6324,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3035,Z7020,Z3035,Z3035⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4900,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1602 96),Z5715,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6560,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,Z7149,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3519,Z7415,(R u65 Z239 65)⟩,⟨Z1138,Z5140,Z1138,Z1138⟩,⟨(R (R Z1922 u97 97) u117 117),Z5943,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2671,(R Z6796 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R Z404 u68 68),Z3764,Z7530,(R Z404 u68 68)⟩,⟨(R Z1329 u25 25),Z5309,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2084,Z6116,Z2084,Z2084⟩,⟨(R u113 Z2927 113),Z6932,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4761,Z7671,(R Z669 u73 73)⟩,⟨(R u89 Z1498 89),Z5539,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),Z6362,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z7052,Z3075,Z3075⟩⟩,⟨⟨Z941,Z4978,Z941,Z941⟩,⟨(R u96 Z1643 96),Z5747,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6652,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7171,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3613,Z7446,Z283⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨(R u118 Z1960 118),(R Z5980 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2772 118),(R Z6819 u68 68),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z502,Z3829,Z7568,Z502⟩,⟨Z1353,Z5359,Z1353,Z1353⟩,⟨Z2141,Z6156,Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),Z6957,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z705,Z4799,Z7751,Z705⟩,⟨(R u32 Z1520 32),Z5574,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,Z6412,Z2310,Z2310⟩,⟨(R Z3126 u57 57),Z7089,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1015,Z5049,Z1015,Z1015⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R Z6717 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3341,Z7207,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3658,Z7473,(R u3 Z305 3)⟩,⟨Z1198,Z5231,Z1198,Z1198⟩,⟨Z2007,(R Z6020 u68 68),Z2007,Z2007⟩,⟨Z2791,(R Z6857 u68 68),Z2791,Z2791⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3864,Z7608,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5400,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2180,Z6208,Z2180,Z2180⟩,⟨Z2998,Z6980,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z761 75),Z4857,Z7816,(R u75 Z761 75)⟩,⟨(R u96 Z1558 96),Z5652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,Z6456,Z2339,Z2339⟩,⟨Z3158,Z7111,Z3158,Z3158⟩⟩,⟨⟨Z1046,Z5069,Z1046,Z1046⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5833,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2478 112),(R Z6738 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,Z7230,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39617 ok39617)
