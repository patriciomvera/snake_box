import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s39187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 891795194558070806) (lf 90117)) (node (lf 127005875364007) (lf 8043591149838238384156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515697) (lf 9371909869724328706120) (lf 1515697) (lf 1515697)) (node (lf 16040911015) (lf 1126030759531855982) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3506553) (lf 1107976775717699622) (lf 15944059559941)) (node (lf 6936768500368374268044) (lf 7600878300367170224158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271330891) (lf 141296371580936) (lf 61029271330891) (lf 61029271330891)) (node (lf 2007283) (lf 8781596009781667708936) (lf 2007283) (lf 2007283))) (node (node (lf 1543675923) (lf 8043564121643404345360) (lf 1543675923) (lf 1543675923)) (node (lf 16308986003) (lf 8855337967672552390696) (lf 16308986003) (lf 16308986003)) (node (lf 65426781003847) (lf 11007172628) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034555501134042) (lf 1107962482066538508) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3959660563) (lf 7822203197156533583896) (lf 3959660563) (lf 3959660563)) (node (lf 11585104751533025091626) (lf 9371909855430677545006) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8389369947) (lf 1157518573862993958) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 91270471270420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 945847192219435046) (lf 11208351879)) (node (lf 101716168319113) (lf 9371864809538799108124) (lf 101716168319113) (lf 101716168319113)) (node (lf 179226167328839) (lf 9371909873022863589454) (lf 179226167328839) (lf 179226167328839)) (node (lf 2056427) (lf 1098955284019249160) (lf 2056427) (lf 2056427))) (node (node (lf 112711552868493) (lf 3408255) (lf 1071950177185120298) (lf 112711552868493)) (node (lf 97318524477583) (lf 7527172388865490616350) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 1157507577001721868) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 747674506507747340) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 8043708236831480463376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675520925860) (lf 9298122875837170237480) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976533143) (lf 141303753916436) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549821) (lf 6124994650483552600078) (lf 16980549821) (lf 16980549821))) (node (node (lf 6241361941) (lf 7896107267041817853976) (lf 6241361941) (lf 6241361941)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 891806195512819754) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 1125991174495322132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061028098951421956) (lf 3424597) (lf 1107994370991112262) (lf 9740061028098951421956)) (node (lf 102815948431499) (lf 9372080982320913285148) (lf 102815948431499) (lf 102815948431499)) (node (lf 5973286983) (lf 9298140915524447191126) (lf 5973286983) (lf 5973286983)) (node (lf 138554572898476) (lf 945830694041583624) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 87420906365067) (lf 6420169578360718196752) (lf 9224317901636362715206) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 8855419026968287068190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 141303619878924) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 747687707492532236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834835) (lf 7379400274593406222360) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282290327) (lf 7379517380278345973806) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 1157555956185153558) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106302) (lf 6272640660667535507470) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218043535) (lf 6420178592157042720796) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 8855337977568157040698) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 945864784204152902) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 137447141359636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3260783) (lf 1126035157779693686) (lf 1138699)) (node (lf 1351112876580225036) (lf 6715398556030482104350) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132458688525) (lf 11007172737) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407143362735) (lf 6272640657369000624136) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 44531361898505) (lf 7895918111459421437968) (lf 1126034063234121838) (lf 44531361898505)) (node (lf 16174686383) (lf 7379517376979811090472) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 1157518572252381198) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 9224119711366920847372) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 8043492068447412797464) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 9371846805035894243374) (lf 8120639513) (lf 8120639513)) (node (lf 8255168603) (lf 11006910538) (lf 8255168603) (lf 8255168603)) (node (lf 3227907) (lf 9224263827654508593166) (lf 3227907) (lf 3227907))) (node (node (lf 98967590600869) (lf 7895963154052764991516) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819226783) (lf 9150566947541339553850) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 135250735710282) (lf 1810649) (lf 1810649)) (node (lf 3260715) (lf 134151425671190) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 945838390623420438) (lf 1138823)) (node (lf 1035927981531660455) (lf 9371765730346996776988) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105521) (lf 9298239987019668127816) (lf 2105521) (lf 2105521)) (node (lf 1108016365720617126) (lf 137455329353850) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217707533) (lf 3277179) (lf 9076743931454231822374) (lf 42334217707533)) (node (lf 26941189316623) (lf 8855256897381701435422) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 134151224229896) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 1108019657879502856) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 7822239221555506102288) (lf 5570224147) (lf 5570224147)) (node (lf 133053390684306) (lf 7822347321140702724136) (lf 133053390684306) (lf 133053390684306)) (node (lf 103367511432038939215052822) (lf 93469293232148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 9076743917160580661260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959676947) (lf 7896017195049270280216) (lf 3959676947) (lf 3959676947)) (node (lf 12819325099) (lf 9372026949020989390894) (lf 12819325099) (lf 12819325099)) (node (lf 6241820701) (lf 141298384846886) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 115459727441940) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 1125991177314582566) (lf 13356032135)) (node (lf 828755251310133384) (lf 7896161312436369653788) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 738668413341253640) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401546) (lf 3539327) (lf 1098993769208496170) (lf 918828891648401546)) (node (lf 96218744414351) (lf 7822347315643144585246) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 765700456734605324) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 945832893064839180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 9371873810140984098832) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9371927866530652176424) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 141298251251734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243663455) (lf 7748308128972945932302) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103364831715468) (lf 9298086838244058185752) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685107373) (lf 9371900852629469298742) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 945849391041364010) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 1071950177184858132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 16375906378) (lf 92918464454791)) (node (lf 129205167022219) (lf 6715371534432717832222) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564270279) (lf 9372062999808240975958) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 738672811387830280) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124955787) (lf 7600761199080276983824) (lf 1126034060549767238) (lf 113810124955787)) (node (lf 3288719405) (lf 9298239963929923944478) (lf 3288719405) (lf 3288719405)) (node (lf 12470404365078758055954) (lf 1157562552583929868) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372063017957968232630) (lf 945846091097194508) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118207768879239) (lf 9371648634557661675544) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 9150404811357684154414) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1157560354231730198) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 8781397854696597929998) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609742) (lf 7379409283991684235292) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228309023) (lf 9371864826031473524794) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 134153707462726) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 1126015363751493652) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 8781415882289246978086) (lf 5033271307)) (node (lf 103915460059301) (lf 7600842271570151194654) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712333) (lf 1157502079175065608) (lf 1712333) (lf 1712333)) (node (lf 9372026984762365821102) (lf 8781397851398063046664) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849072136) (lf 6862945479326081286160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 8855256902879259574312) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122708) (lf 141296774234126) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827243499579) (lf 8781415867995595816972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210760) (lf 9371657641756916432920) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 8043708253324154880046) (lf 16711622839) (lf 16711622839)) (node (lf 8255135819) (lf 115459727827026) (lf 8255135819) (lf 8255135819)) (node (lf 3293443) (lf 1098993767329447950) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 516145) (lf 9298239979323086733370) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 1071972170840522834) (lf 1777873) (lf 1777873)) (node (lf 3440941) (lf 7305658333195195957270) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 1098993767866318870) (lf 872488965)) (node (lf 1384489) (lf 7822257242551085383708) (lf 1384489) (lf 1384489)) (node (lf 14228750536) (lf 9372026965513663807564) (lf 14228750536) (lf 14228750536)) (node (lf 991305) (lf 5534653800828964536328) (lf 991305) (lf 991305))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 9224443984833743274022) (lf 81000833945388945089052676)) (node (lf 61026049810447) (lf 7527109338470707314718) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439662223) (lf 1157560353292206088) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 6124958620587021942796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1728659) (lf 8043618164838932889616) (lf 1728659) (lf 1728659)) (node (lf 1387141674337476628) (lf 9150512894450206359592) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 119311441649815) (lf 8657649684) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438235534573628) (lf 1126034056657453068) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 6107389971) (lf 7822239225953552613400) (lf 6107389971) (lf 6107389971)) (node (lf 1126004373065261226) (lf 8043744285419708792884) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 1157555957258895398) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 137449960325140) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541129293829) (lf 3457359) (lf 1071950180809293866) (lf 22541129293829)) (node (lf 32438747504683) (lf 9298122869240100470812) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023044231) (lf 9372062995410194464846) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980517069) (lf 8781289765007005958152) (lf 16980517069) (lf 16980517069))) (node (node (lf 25840603766799) (lf 6715299469142098378768) (lf 1108019660161204266) (lf 25840603766799)) (node (lf 131403384971407) (lf 9298086841542593069086) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448525) (lf 141296640016396) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672231) (lf 1125976880844013580) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836387863) (lf 9372026932528314974224) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639143) (lf 9372080988917983051816) (lf 12416639143) (lf 12416639143)) (node (lf 1777753) (lf 1157518572789252118) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 765702106136264718) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 990895282853224588) (lf 8043744270026546003992) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 9371909859828724056118) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 134151828414506) (lf 8523604055) (lf 8523604055)) (node (lf 3162395) (lf 108856617779220) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 134154512793682) (lf 110511187435657)) (node (lf 1053944578930204810) (lf 7822176178857304195102) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 972891882211819656) (lf 9372026973210245202010) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735783) (lf 765702105733611528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842263877932630150) (lf 6198817656675055681552) (lf 1126015363751493706) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 7379481348182792060968) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 1157507577135939598) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1125990076192342028) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145159) (lf 6641539518842936737816) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 8855274920576303972398) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 141298385584166) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 765690006944956430) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 9298086856935755857978) (lf 8523341855) (lf 8523341855)) (node (lf 1056861) (lf 1126008769299300422) (lf 1056861) (lf 1056861)) (node (lf 3522847) (lf 137455329034260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 352267) (lf 3228023) (lf 7748524314949199642662) (lf 352267)) (node (lf 11611234445) (lf 8855220868584682405918) (lf 11611234445) (lf 11611234445)) (node (lf 1679501) (lf 725162012505718792) (lf 1679501) (lf 1679501)) (node (lf 13577380161132323012656) (lf 7748398197666958622728) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 97316511015049) (lf 9150341744470226436112) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405011) (lf 7527109343968265453608) (lf 12282405011) (lf 12282405011)) (node (lf 16443416787) (lf 1157555955648282638) (lf 16443416787) (lf 16443416787)) (node (lf 140204713140411) (lf 891789696999931916) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 972865490711134344) (lf 7895963151853741735960) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416524441) (lf 9371873826633658515502) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051474) (lf 16375906465) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 747680004065902612) (lf 3416479) (lf 3416479))) (node (node (lf 161631833489447) (lf 6715398554930970476572) (lf 161631833489447) (lf 161631833489447)) (node (lf 1564857) (lf 8855365006862502707272) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1108000967859552338) (lf 1712289) (lf 1712289)) (node (lf 3522863) (lf 9076545764274534137878) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 10134560903) (lf 3293511) (lf 1126034057328541718) (lf 10134560903)) (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 7305541231908302716936) (lf 8121098281) (lf 8121098281))) (node (node (lf 112709673787531) (lf 3506557) (lf 7748524317148222898218) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 8855274911780210950174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999913480378695822) (lf 88520081440780) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982863540) (lf 8781289767206029213708) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46732801155093) (lf 9298059812248247402512) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443220149) (lf 9371900844932887904296) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164807) (lf 130852689133588) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599029) (lf 891790796242714638) (lf 16980599029) (lf 16980599029))) (node (node (lf 10404369013426501074954) (lf 9297978751853001097240) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 8389107771) (lf 9297996782744185028662) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 141303620091942) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 945847186716147732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 108862657609798) (lf 22541666230281)) (node (lf 1342104577746755594) (lf 9298140883638609985564) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1035945575462789254) (lf 9372026969911710318676) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 138554573144268) (lf 747672307484491784) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 9961448981879765196810) (lf 7895891089861657165840) (lf 134153706750022) (lf 9961448981879765196810)) (node (lf 131404458745999) (lf 8043744273325080887326) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 1157555955514064908) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 675616914885754892) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256632915856673923090) (lf 6198808653873847435288) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135802102669479) (lf 7896161321232462676012) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 141297311105046) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824415) (lf 1071946880798015502) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4228112399) (lf 9372026936926361485336) (lf 4228112399) (lf 4228112399)) (node (lf 16980091037) (lf 9150666024534118629430) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1125993376136511530) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 115454224449556) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900803498022609030) (lf 3514795) (lf 1108016361223667822) (lf 900803498022609030)) (node (lf 33538124898317) (lf 6862963501421172195358) (lf 33538124898317) (lf 33538124898317)) (node (lf 1486237360156401674) (lf 9372063014101892137072) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507191861423) (lf 1071946880395362312) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 7379409277394614468624) (lf 1126035154961088586) (lf 1187857)) (node (lf 7583703057) (lf 8855220874082240544808) (lf 7583703057) (lf 7583703057)) (node (lf 1089988771796639890) (lf 141298251186190) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153058410315284696) (lf 7748380185467472363532) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7896026202252887867526) (lf 7526983234382605828120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 7896107279136445759534) (lf 3825639449) (lf 3825639449)) (node (lf 6241869899) (lf 108862658322502) (lf 6241869899) (lf 6241869899)) (node (lf 2105585) (lf 7748524301755060109326) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 8855401027962940342330) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 130852689133642) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 891802896239738902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476770955) (lf 3342711) (lf 9224263840848648126502) (lf 11476770955)) (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 765700456466169864) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731607728) (lf 7748524298456525225992) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674638256168252850316) (lf 7527055287578597376016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16308936851) (lf 9371783751342576058408) (lf 16308936851) (lf 16308936851)) (node (lf 1761367) (lf 1157560353694859278) (lf 1761367) (lf 1761367)) (node (lf 140204578791643) (lf 9224263826554996965388) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 2080612371) (lf 7895981166252251250712) (lf 2080612371) (lf 2080612371)) (node (lf 4094124075) (lf 8043744282121173909550) (lf 4094124075) (lf 4094124075)) (node (lf 137453719216338) (lf 141303754293366) (lf 137453719216338) (lf 137453719216338)) (node (lf 3547567) (lf 945838390622994452) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 8855220867485170778140) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548473) (lf 8043744296414825070664) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 134156391817326) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 7748398205363540017174) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7748524306153106620438) (lf 155653)) (node (lf 127005338427527) (lf 6863008536317934354460) (lf 127005338427527) (lf 127005338427527)) (node (lf 1515681) (lf 8855419050058031251528) (lf 1515681) (lf 1515681)) (node (lf 16577781959) (lf 1157562559160598638) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 3187075) (lf 1125991174495617062) (lf 42332338626565)) (node (lf 1433647) (lf 7822239229252087496734) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 945844441561317384) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846348531) (lf 1098993766926794760) (lf 16846348531) (lf 16846348531))) (node (node (lf 172051) (lf 8855220860888101011472) (lf 172051) (lf 172051)) (node (lf 102266796671122) (lf 9150485872852442087464) (lf 102266796671122) (lf 102266796671122)) (node (lf 47834326425623) (lf 17248321556) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501134010) (lf 1125976880844455948) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6107144211) (lf 7895990173451506008088) (lf 6107144211) (lf 6107144211)) (node (lf 12685107371) (lf 9298140893534214635566) (lf 12685107371) (lf 12685107371)) (node (lf 6241869853) (lf 891803996489564198) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 93469494558740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1071947981786038310) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 7896134290838605381660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118211393167559) (lf 8855419053356566134862) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925291) (lf 9076428662987640897544) (lf 1925291) (lf 1925291))) (node (node (lf 112711552966797) (lf 3441023) (lf 134151827701802) (lf 112711552966797)) (node (lf 131403519221927) (lf 7600959365160463040542) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465229) (lf 90170759151628) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 765688905285664780) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 83418980732527781374738436) (lf 8855364976076177129488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 9371909852132142661672) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 137449758998548) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 6272568603073497448462) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241361933) (lf 7896134288639582126104) (lf 6241361933) (lf 6241361933)) (node (lf 8389107757) (lf 9298086854736732602422) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1157533967294447658) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 891806189405683732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143287027277828) (lf 3490133) (lf 1126008769500627014) (lf 9740205143287027277828)) (node (lf 129205167038635) (lf 6346436652957855711262) (lf 129205167038635) (lf 129205167038635)) (node (lf 4899528713) (lf 9371927891819419615318) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1071931485487005704) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 6641530507245635469328) (lf 1099009164250562630) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 9150566932148176764958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 1107974028415385612) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 765702106002046988) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118207768879251) (lf 7600761203478323494936) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577388711) (lf 7600878309163263246382) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 134151224344598) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 7305658328797149446158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855771900802154638) (lf 6641539521041959993372) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341791) (lf 9150485882748046737466) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 1157540566243360838) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 1071972167417741332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006739467) (lf 3285391) (lf 7305676356389798494246) (lf 1006739467)) (node (lf 1351112876781576204) (lf 6862972508620426952734) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1495245659191222346) (lf 91270270689318) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 9372026984762366017742) (lf 7305658325498614562824) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82208726765350394861289480) (lf 8043492064049366286352) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879686313) (lf 7822239234749645635624) (lf 11879686313) (lf 11879686313)) (node (lf 51132995624981) (lf 891801246435426318) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979483) (lf 7305676342096147333132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31337759285257) (lf 8855148807692109463576) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 7600977388355065577518) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 17248321610) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 945833992576909326) (lf 3252619) (lf 3252619))) (node (node (lf 11544101029) (lf 8043537106642709839900) (lf 11544101029) (lf 11544101029)) (node (lf 17114325167) (lf 9298140900131284402234) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 141303753916490) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 1107975678353915926) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 134150485524502) (lf 1204359)) (node (lf 1035923583082487942) (lf 7379535384781250838556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 2105505) (lf 9372026963314640552008) (lf 2105505) (lf 2105505)) (node (lf 991345) (lf 141304023384186) (lf 991345) (lf 991345))) (node (node (lf 42333143932933) (lf 3309947) (lf 9224317884044176670758) (lf 42333143932933)) (node (lf 34637770743847) (lf 9150404802561591132190) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 134149546450952) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056435) (lf 1126034056389017608) (lf 2056435) (lf 2056435))) (node (node (lf 679955) (lf 7896026197850478526480) (lf 679955) (lf 679955)) (node (lf 133053390700690) (lf 7896134297435675148328) (lf 133053390700690) (lf 133053390700690)) (node (lf 119311441748167) (lf 141298653020180) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372076526007534436538) (lf 9224317869750525509644) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6107160595) (lf 8043591147639215128600) (lf 6107160595) (lf 6107160595)) (node (lf 16845889723) (lf 9372062977818008420398) (lf 16845889723) (lf 16845889723)) (node (lf 8389369933) (lf 945847192018108454) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 130852890460180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 891806195714146346) (lf 7305658333200028598407)) (node (lf 828759099802173576) (lf 8043735265026314502172) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127007083520135) (lf 9150666037728258162766) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175161517) (lf 6124958618387998687240) (lf 16175161517) (lf 16175161517))) (node (node (lf 918828892453707914) (lf 5756068777307456864272) (lf 9224317886243199926314) (lf 918828892453707914)) (node (lf 131403384971431) (lf 8043708244528061857822) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 1157518572118163468) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923153974) (lf 1071933684510261260) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 17044108140563) (lf 9371900831738748370960) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 9298239969427482083368) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 747686058896179222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243663423) (lf 8781325797102559870990) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120957017759884) (lf 9371873814539030609944) (lf 120957017759884) (lf 120957017759884)) (node (lf 12685107357) (lf 8043744286519220420662) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 1157540564364312618) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 134151827439636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 135250937036874) (lf 110510650499207)) (node (lf 837765199746654346) (lf 6862945487022662680606) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490512009) (lf 9372081014206750490710) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 6124994647185017716744) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198697611) (lf 7822122127965194256400) (lf 9224480031222948347974) (lf 113811198697611)) (node (lf 3288719401) (lf 9372026940224896368670) (lf 3288719401) (lf 3288719401)) (node (lf 1522263958689046546) (lf 88520215658510) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9150697582724241866934) (lf 1071946880663797772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782161559) (lf 6198817661073102192664) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9371765740242601426990) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1125988427595989014) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 1098969578073276430) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843072142) (lf 7526983236581629083676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 7896134307331279798330) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 141303620354118) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 134156391399444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122891) (lf 3457393) (lf 1098971778707177510) (lf 122891)) (node (lf 95119232770189) (lf 7822203200455068467230) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 725157614459142152) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762097385646) (lf 1098969577670623240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849055752) (lf 7379454313390888255504) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686377) (lf 9150404808059149271080) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 945844441963970574) (lf 14564368595) (lf 14564368595)) (node (lf 1702429936701104218) (lf 1098971776962347020) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 84628054252200188107194376) (lf 6715371531134182948888) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 141301338374226) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 1099009160492466190) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 8043555121041219354652) (lf 30239724216359) (lf 30239724216359)) (node (lf 466993) (lf 9372026955618059157562) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 1157555960211685458) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 7748380190965030502422) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 9076743922658138800150) (lf 1409359877)) (node (lf 2751782921) (lf 8043618171436002656284) (lf 2751782921) (lf 2751782921)) (node (lf 1671368) (lf 9372062994310682837068) (lf 1671368) (lf 1671368)) (node (lf 991273) (lf 738667313829609480) (lf 991273) (lf 991273))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 1108019659892768806) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 7600896314765679738910) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 1125988426656464904) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 6272532573176966791180) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944596496389) (lf 7600959357463881646096) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622757) (lf 9298086847040151207976) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 17247584276) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 9224479999337111142412) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10404224882845128212490) (lf 7896026202248525037592) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 4094124085) (lf 9371909858729212428340) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 134151558971425) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 765703198936973332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3195219) (lf 134151828439082) (lf 40133315338245)) (node (lf 10994520702001000833034) (lf 9371909845535072895004) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1035945575865450695) (lf 9372081009808703979598) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16980517037) (lf 1098956383530893320) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789811215) (lf 6862873421732043227152) (lf 1126034058670719018) (lf 43432789811215)) (node (lf 105015105872015) (lf 9371873817837565493278) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 945844441829752844) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672183) (lf 738672811656265740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447000599) (lf 9372062961325334003728) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639127) (lf 9297978762848117375020) (lf 12416639127) (lf 12416639127)) (node (lf 5973401685) (lf 891801246972297238) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889967) (lf 891802895702867982) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1302559) (lf 8855401009271242670104) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 8855419040162426601526) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 141303620124714) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 945864778902454292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261177481) (lf 3440993) (lf 1108000968060878930) (lf 110512261177481)) (node (lf 1053944579064422538) (lf 7895963155152276619294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033081294923) (lf 9298276025712291807322) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192058063) (lf 891802895300214792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581174410) (lf 6346391609265000529936) (lf 134156391399498) (lf 7600842271574581174410)) (node (lf 3288702993) (lf 7600842277067709333544) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 90169483206670) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147449) (lf 6272640659568023879692) (lf 8121147449) (lf 8121147449))) (node (node (lf 6715326495144419672198) (lf 6715326495137909162008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 9297996778346138517550) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 93469495533610) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 7748398200965493506062) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 9371873833230728282170) (lf 12819325111) (lf 12819325111)) (node (lf 729169) (lf 1157562556476244038) (lf 729169) (lf 729169)) (node (lf 3211559) (lf 1126035154961088532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3252619) (lf 8781541983078813581350) (lf 614411)) (node (lf 97318390243469) (lf 9371729702649489375262) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1157507576733286408) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 8781415865796572561416) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697059465) (lf 6420241635954756255760) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953269) (lf 8043618178033072422952) (lf 16308953269) (lf 16308953269)) (node (lf 16443449557) (lf 134151224279054) (lf 16443449557) (lf 16443449557)) (node (lf 139105067229371) (lf 7748524300655548481548) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 972878685320454294) (lf 8043537104443686584344) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622825) (lf 7896161322331974303790) (lf 16711622825) (lf 16711622825)) (node (lf 122060556427474) (lf 17248977060) (lf 122060556427474) (lf 122060556427474)) (node (lf 3449251) (lf 765694402843820052) (lf 3449251) (lf 3449251))) (node (node (lf 161631833538599) (lf 7600842270470639566876) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564849) (lf 9150512912042392404040) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 1157560358258262098) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 9224119716864478986262) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11208302727) (lf 3342663) (lf 765703207124287526) (lf 11208302727)) (node (lf 97318121824393) (lf 9371783744745506291740) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757857351) (lf 8855401038958056620110) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7583899689) (lf 630578719588712456) (lf 7583899689) (lf 7583899689))) (node (node (lf 95118293049483) (lf 3539325) (lf 1098987172138631210) (lf 95118293049483)) (node (lf 97318524510375) (lf 9150422816960100646942) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416623758) (lf 76974471151628) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1117027414004367540) (lf 1098956383799328780) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 29139004465157) (lf 9371846788543219826704) (lf 29139004465157) (lf 29139004465157)) (node (lf 16443154597) (lf 8043744278822639026216) (lf 16443154597) (lf 16443154597)) (node (lf 118211661586583) (lf 16375881748) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245757) (lf 78070291791886) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8855337975369133785142) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1107976778603741222) (lf 16980353237) (lf 16980353237)) (node (lf 3227925) (lf 1071947978161569812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 945864784405479494) (lf 40133852274697)) (node (lf 1342104577880973322) (lf 9371927859933582409756) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1035945575865442438) (lf 9372081013107238862932) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554573144236) (lf 765686706262409224) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 9961593097067841052682) (lf 8043465042451602014224) (lf 1126008766681661510) (lf 9961593097067841052682)) (node (lf 7010555477762724118670) (lf 8855401012569777553438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 134149814099980) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 7748308127873434304524) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777031044749778962) (lf 6420169582758764707864) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819292327) (lf 9298122878036193493036) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 945844442500841494) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824383) (lf 134151425605646) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6375596047) (lf 9372062965723380514840) (lf 6375596047) (lf 6375596047)) (node (lf 9298010295745849426076) (lf 9372026953419035902006) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070935) (lf 1157562554597195818) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 130849266286612) (lf 3326235) (lf 3326235)))) (node (node (node (lf 900812294115631238) (lf 3539297) (lf 1126030759733182574) (lf 900812294115631238)) (node (lf 11068316686594672508940) (lf 8043555122140730982430) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486237360290619402) (lf 9372081028500401651824) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203773485263) (lf 134151425556488) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 7526983229984559317008) (lf 1099009165055869010) (lf 9346855575561)) (node (lf 11879702701) (lf 9150368779262130241576) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895442) (lf 747686058359308302) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812229816) (lf 8781397853597086302220) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7896026205551489900678) (lf 7600770210677578252312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639541) (lf 8043681231726390607918) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 108862658060358) (lf 8255152219) (lf 8255152219)) (node (lf 3162371) (lf 8781541969884674048014) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 9298122885732774887482) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 141303216980042) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 90170020413462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 945847186716442662) (lf 11476787339)) (node (lf 12684992677) (lf 8043591150937750011934) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534087) (lf 1157518571849728008) (lf 52232104534087) (lf 52232104534087)) (node (lf 16577896691) (lf 1098987169856929800) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850312) (lf 7600842263873569800208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856851) (lf 7600959370658021179432) (lf 12550856851) (lf 12550856851)) (node (lf 48934106587159) (lf 1125988427059118094) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578791611) (lf 945832893065281548) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 2080612363) (lf 6715398552731947221016) (lf 2080612363) (lf 2080612363)) (node (lf 8254890043) (lf 8855401021365870575662) (lf 8254890043) (lf 8254890043)) (node (lf 137453853434066) (lf 137449960644730) (lf 137453853434066) (lf 137453853434066)) (node (lf 3383707) (lf 1071939182068416532) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 9297942725255005323292) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548465) (lf 8855401035659521736776) (lf 1548465) (lf 1548465)) (node (lf 16242262246) (lf 141303620681838) (lf 16242262246) (lf 16242262246)) (node (lf 3473719) (lf 8781415873493153955862) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 1098987170796453910) (lf 155659)) (node (lf 127005875298439) (lf 7896026204447548293148) (lf 127005875298439) (lf 127005875298439)) (node (lf 2105529) (lf 9150566955237920948296) (lf 2105529) (lf 2105529)) (node (lf 16577781927) (lf 135256306098294) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3219847) (lf 8781596026274342125606) (lf 24740957921293)) (node (lf 26941189349415) (lf 7896026205547059920926) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1071945231127920648) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1099009160089813000) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 9371729694952907980816) (lf 5570207763) (lf 5570207763)) (node (lf 133053390700724) (lf 9371846801737359360040) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426781003799) (lf 91270269943828) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501002938) (lf 8781596011980690964492) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 6107144203) (lf 8043564126041450856472) (lf 6107144203) (lf 6107144203)) (node (lf 16845873339) (lf 9371927869829187059758) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 1157533967026012198) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 108862657576980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 134151560003622) (lf 11208417415)) (node (lf 828759099802173604) (lf 8043708243428550230044) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007486189767) (lf 9150566958536455831630) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846282987) (lf 9224002615577585745928) (lf 16846282987) (lf 16846282987))) (node (node (lf 774704907479523466) (lf 3473791) (lf 1107978974740955178) (lf 774704907479523466)) (node (lf 131403519221903) (lf 7600977379558972555294) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 141298251169804) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 891789696731086860) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 83418980840614172431630340) (lf 9150512881256066826256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 8855419032465845207080) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 141304022384660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 6241624093) (lf 8043708241229526974488) (lf 6241624093) (lf 6241624093)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 93469293494314) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 93463454760980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205152083120300036) (lf 3539285) (lf 115459727441994) (lf 9740205152083120300036)) (node (lf 102816082649227) (lf 6420223629252828135454) (lf 102816082649227) (lf 102816082649227)) (node (lf 12101460473106039095304) (lf 9150666042126304673878) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 134149545558024) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113809185431691) (lf 6862891436130552741904) (lf 9224444002425929318470) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 9298140884738121613342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1157560353560641548) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363734) (lf 891802895568650252) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985504407) (lf 7895909108658213191704) (lf 100615985504407) (lf 100615985504407)) (node (lf 16577388695) (lf 7822239238048180518958) (lf 16577388695) (lf 16577388695)) (node (lf 14564384969) (lf 141303619960854) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 747675608435441678) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999887088878010510) (lf 6715326497336932417564) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1071965573770756166) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 134154512121876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3309935) (lf 765703201084489766) (lf 106507)) (node (lf 97318390292645) (lf 7379481342685233922078) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493458444) (lf 93469293944874) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762366017710) (lf 747672309900558344) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82209907356971112272592904) (lf 6420223621556246741008) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879686289) (lf 7896026211044618059816) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731860) (lf 1157533965415399438) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827377979451) (lf 765688907433328652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 48929945329673) (lf 9150296712871999160344) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639145) (lf 7822347324439237607470) (lf 12416639145) (lf 12416639145)) (node (lf 6107586635) (lf 115459727441953) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 134149948653582) (lf 3260675) (lf 3260675))) (node (node (lf 12080971941) (lf 9371702679952213475356) (lf 12080971941) (lf 12080971941)) (node (lf 17114325151) (lf 9371927876426256826426) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 137449758998602) (lf 2105565) (lf 2105565)) (node (lf 3326251) (lf 1125990076863430678) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1107967979624677398) (lf 1204363)) (node (lf 1035927981128999046) (lf 7527109337371195686940) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 925769) (lf 1157562559697469558) (lf 925769) (lf 925769))) (node (node (lf 42334217805837) (lf 3342715) (lf 1099009162103078950) (lf 42334217805837)) (node (lf 25841409253391) (lf 9297978755151535980574) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 141303619846152) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990867) (lf 639588114242846732) (lf 1990867) (lf 1990867))) (node (node (lf 1237139) (lf 9297978747454954586128) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 8043708250025619996712) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 108862456250388) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1099009160358248460) (lf 2072701) (lf 2072701))) (node (node (lf 6107160587) (lf 7379517368183718068248) (lf 6107160587) (lf 6107160587)) (node (lf 138001528610987) (lf 9372080992216517935150) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 1157540564095877158) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 16375906324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3457357) (lf 93469494820906) (lf 1122313)) (node (lf 828759099802157192) (lf 9371900838335818137628) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127008023109831) (lf 9298239990318203011150) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980467885) (lf 7305550239107557474312) (lf 16980467885) (lf 16980467885))) (node (node (lf 918828892453732493) (lf 5829855753602429288464) (lf 1099009162371514410) (lf 918828892453732493)) (node (lf 105015105904783) (lf 8855364983772758523934) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 891801246301208588) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 134149813993484) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238247673875) (lf 8043744265628499492880) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437260579666835849238) (lf 9372026945722454507560) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798002144061472918) (lf 1157516373765963798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634616894) (lf 1098960781980123150) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120958896832669) (lf 7896161310237346398232) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091067) (lf 8855401025763917086774) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 1071950180607967274) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1107978974740693012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 137449960325194) (lf 110512261111943)) (node (lf 1053944579064430763) (lf 7379454321087469649950) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027399305) (lf 9150666044325327929434) (lf 14027399305) (lf 14027399305)) (node (lf 1648379043718479918) (lf 7748308125674411048968) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 6420178585566483398790) (lf 8043483056850111528976) (lf 1071972167417741386) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 9372080983420424912926) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302098) (lf 141296773791758) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 9372063017957162926262) (lf 134151425589260) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171532435) (lf 6346391613663047041048) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 7600896323561772761134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1157562553255018518) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 9224119712466432475150) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 8043708259921224646714) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 1108016358136594452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885804043) (lf 3482023) (lf 9224137740059081523238) (lf 2885804043)) (node (lf 11611234469) (lf 7895990176750040891422) (lf 11611234469) (lf 11611234469)) (node (lf 1810637) (lf 1157503178686709768) (lf 1810637) (lf 1810637)) (node (lf 9372022478413690945710) (lf 7305676339897124077576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 79724190736521) (lf 7822176171160722800656) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 9297978760649094119464) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 1157540562485264398) (lf 14832804051) (lf 14832804051)) (node (lf 1702428837122097210) (lf 9076563773175485513740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119307280507017) (lf 6862945483724127797272) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 130852890878062) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 1108019658282156046) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 9297933718055750565916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 9298276008120105762874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 134154512769106) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 8781397859094644441110) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1409392645) (lf 3227975) (lf 1099009161029337110) (lf 1409392645)) (node (lf 97318121824421) (lf 8855274910680699322396) (lf 97318121824421) (lf 97318121824421)) (node (lf 1736904) (lf 9372081008709192351820) (lf 1736904) (lf 1736904)) (node (lf 598057) (lf 6124949611188743929864) (lf 598057) (lf 598057))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 1126034058402283558) (lf 81000834017453136196747268)) (node (lf 61026049777679) (lf 7822257243650597011486) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491791) (lf 1157562552315494408) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664330421) (lf 7305550241306580729868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 7896107262643771342864) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443187381) (lf 9371873823335123632168) (lf 16443187381) (lf 16443187381)) (node (lf 135804653068499) (lf 115459526115348) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227422780) (lf 90169483100174) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10404368998033204068362) (lf 8855256894083166552088) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 4094124077) (lf 9372026952319524274228) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 134151559979046) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 891803990382395412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209157) (lf 3227987) (lf 1107978977828323370) (lf 40133852209157)) (node (lf 1342104577880981547) (lf 8855419025868775440412) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 963883583378350214) (lf 9298122900026426048596) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16174915757) (lf 675614712372822024) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863553039) (lf 7600743184681767469072) (lf 945864778902487110) (lf 43433863553039)) (node (lf 131404458746023) (lf 7896161313535881281566) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 1157540562351046668) (lf 16174948559) (lf 16174948559)) (node (lf 136905775440087) (lf 6124994649384040972300) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836371475) (lf 9372080975723843518480) (lf 47830836371475) (lf 47830836371475)) (node (lf 16577405111) (lf 8043618180232095678508) (lf 16577405111) (lf 16577405111)) (node (lf 8120901719) (lf 1157533965952270358) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889951) (lf 90169483542542) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 2080563215) (lf 9298122867041077215256) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 1107978977626996778) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 1071965570347876372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261243017) (lf 3473761) (lf 1126015366570393682) (lf 110512261243017)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 12175256455500821782538) (lf 9372063002007264231514) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192058031) (lf 90169080889352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581174406) (lf 6420178585559972954128) (lf 135256305745994) (lf 7600842271574581174406)) (node (lf 7583703085) (lf 7822203205952626606120) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954121427) (lf 90170759168014) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 7305658327697637818380) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7895918115861830975622) (lf 6862900447727854010392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 9371783754641110941742) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 141298654019626) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 1098971777096564750) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 115459526115402) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 747687708163620886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033517067) (lf 3277175) (lf 1098987171870195750) (lf 5033517067)) (node (lf 11879686309) (lf 6862999530218191224862) (lf 11879686309) (lf 11879686309)) (node (lf 44535523139655) (lf 90170759118856) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194289) (lf 1098971776693911560) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316510998665) (lf 7600833256674315042832) (lf 97316510998665) (lf 97316510998665)) (node (lf 12550840467) (lf 8855274917277769089064) (lf 12550840467) (lf 12550840467)) (node (lf 16443482325) (lf 141303619895310) (lf 16443482325) (lf 16443482325)) (node (lf 139105067163867) (lf 8781541968785162420236) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7969822190145161576584) (lf 9297915701458217795608) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 9298113871936450363438) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051474) (lf 135250937389174) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3482023) (lf 891795194289242132) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 7822203199355556839452) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564833) (lf 9371873840927309676616) (lf 1564833) (lf 1564833)) (node (lf 1925351) (lf 1126015366369067090) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7305676347593705472022) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 13355786375) (lf 3408201) (lf 891803996690890790) (lf 13355786375)) (node (lf 101716168335497) (lf 7896107269240841109532) (lf 101716168335497) (lf 101716168335497)) (node (lf 179225630408775) (lf 9150548944137946316878) (lf 179225630408775) (lf 179225630408775)) (node (lf 8120770601) (lf 7748263089678137262088) (lf 8120770601) (lf 8120770601))) (node (node (lf 112710479093899) (lf 3359103) (lf 9224263843047671382058) (lf 112710479093899)) (node (lf 97318524510351) (lf 9297996769550045495326) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065200782) (lf 141296639574028) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1135041812513849524) (lf 675616911396077580) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46731190509573) (lf 7600977371862391160848) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 8855401018067335692328) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 17248976916) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599005) (lf 134149948211214) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946329101) (lf 7600896311467144855576) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 9150485880549023481910) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1157560355305472038) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 134151558971412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 1071965573972082758) (lf 40134926016521)) (node (lf 102816082665643) (lf 9372026939125384740892) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 8855419057754612645974) (lf 1646665) (lf 1646665)) (node (lf 131957100478636) (lf 891787497707831304) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 9961593105863934074890) (lf 5829873768000938803216) (lf 8781596043866528170054) (lf 9961593105863934074890)) (node (lf 8781505959783715651750) (lf 9298122870339612098590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 134151224262668) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323415) (lf 1098960781845905420) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044238889312274) (lf 6715317487938654404632) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12819292311) (lf 9371927868729675431980) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 1157540563022135318) (lf 5973385241) (lf 5973385241)) (node (lf 140203773386943) (lf 1107975677817045006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 9372080980121890029592) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 108862456283206) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 16375169044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652502150) (lf 3211631) (lf 135256306122870) (lf 900812294652502150)) (node (lf 1351112876781576234) (lf 9297933719155262193694) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1107975677414391816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854093) (lf 7600770206279531741200) (lf 1108019662845558866) (lf 26939175854093)) (node (lf 11879702697) (lf 9297942731852075089960) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954113170) (lf 1157516373229092878) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410315055288) (lf 1098969577939058700) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7896026205551422750854) (lf 7822131139562495524888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 141300533067846) (lf 6376087635) (lf 6376087635)) (node (lf 3195139) (lf 1098987170259582990) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 7379454319987958022172) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 9371909862027747311674) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 16375881802) (lf 2105567) (lf 2105567)) (node (lf 3195179) (lf 945846091768283158) (lf 3195179) (lf 3195179)))) (node (node (node (lf 93468018966667) (lf 3424633) (lf 1071947978161864742) (lf 93468018966667)) (node (lf 11611185293) (lf 6863008537417445982238) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556295) (lf 891801246032773128) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 134149546000392) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 7822203192758487072784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16308986039) (lf 7896107275837910876200) (lf 16308986039) (lf 16308986039)) (node (lf 48934106488855) (lf 1157562552718147598) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578660539) (lf 1071933684510703628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3959676957) (lf 6862972505321892069400) (lf 3959676957) (lf 3959676957)) (node (lf 4228341803) (lf 9150548926545760272430) (lf 4228341803) (lf 4228341803)) (node (lf 1810525) (lf 141304022728826) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 134150485098516) (lf 3178761) (lf 3178761))) (node (node (lf 127004935774343) (lf 9371729701549977747484) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548449) (lf 9150548940839411433544) (lf 1548449) (lf 1548449)) (node (lf 16577847527) (lf 1108016361022341230) (lf 16577847527) (lf 16577847527)) (node (lf 3522871) (lf 1098971777633435670) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 141838208024580) (lf 3440961) (lf 9224263832052555104278) (lf 141838208024580)) (node (lf 819750800968704134) (lf 9297978754052024352796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1450145) (lf 9371927884122838220872) (lf 1450145) (lf 1450145)) (node (lf 15503777959) (lf 141303754948726) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3244411) (lf 1098993768940060710) (lf 42333143965709)) (node (lf 26941189349391) (lf 8043600158137004769310) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 1157555955245629448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023667) (lf 9076870015751124008968) (lf 2023667) (lf 2023667))) (node (node (lf 188435) (lf 7379517363785671557136) (lf 188435) (lf 188435)) (node (lf 133053122248850) (lf 9371864816135868874792) (lf 133053122248850) (lf 133053122248850)) (node (lf 65426780905495) (lf 141298384551956) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034554964132026) (lf 1098993767195230220) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6107389981) (lf 8855220865286147522584) (lf 6107389981) (lf 6107389981)) (node (lf 138001394393259) (lf 9150666020136072118318) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 91270270238758) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 11006459924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 1107976778805067814) (lf 13355901063)) (node (lf 792726454291169416) (lf 9298086840443081441308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 113812943986823) (lf 9298140911126400680014) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 639585915219591176) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379338) (lf 3506559) (lf 1125993373518872618) (lf 918820095555379338)) (node (lf 105015105904807) (lf 8043699237328807100446) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 747686058225090572) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 76970780164108) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 83418980840616371454885892) (lf 9298086833846011674640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424767508519) (lf 9150566937645734903848) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 90170759233558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243729007) (lf 675618014397382670) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85837127663781805736230924) (lf 8855364980474223640600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 7896161326730020814902) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 141298653282346) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 945849385739436052) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152083657170948) (lf 3359063) (lf 130852890460234) (lf 9740205152083657170948)) (node (lf 129205167055019) (lf 6641584558137745408030) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399367) (lf 9372026971011221946454) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 1107960283042840584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 7379400270195359711248) (lf 1108019662040252486) (lf 96217938911371)) (node (lf 1450033) (lf 9371927861033094037534) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 1125988426924900364) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363702) (lf 90169349324812) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171548823) (lf 8043483061248158040088) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 7896026214343152943150) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 1107974029086474262) (lf 16711885015) (lf 16711885015)) (node (lf 9445881518900173848766) (lf 7748380186566983991310) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581619609750) (lf 6862900449926877265948) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228309039) (lf 9298077849736501100602) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1157555959406379078) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 1108000964973576212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885787659) (lf 3342703) (lf 7748398214159633039398) (lf 2885787659)) (node (lf 11879686315) (lf 7527055295275178770462) (lf 11879686315) (lf 11879686315)) (node (lf 1495245659191222284) (lf 725156514947497992) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8855513644349823500462) (lf 7748380183268449107976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 6641584550441164013584) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686381) (lf 8043600163634562908200) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 88520216100878) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727731871803) (lf 7748398199865981878284) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210772) (lf 9297870665461944008728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 7896134300734210031662) (lf 12416639129) (lf 12416639129)) (node (lf 8255135827) (lf 115459728089170) (lf 8255135827) (lf 8255135827)) (node (lf 3285391) (lf 8781596013080202592270) (lf 3285391) (lf 3285391))) (node (node (lf 12081004709) (lf 6862963500321660567580) (lf 12081004709) (lf 12081004709)) (node (lf 9371806279240076607646) (lf 9150666026733141884986) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810593) (lf 141304022384714) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 6272640665065582018582) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 9799024774) (lf 3547567) (lf 8781596017478249103382) (lf 9799024774)) (node (lf 1035927981531652230) (lf 7600896313666168111132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295867593) (lf 9371927886321861476428) (lf 14295867593) (lf 14295867593)) (node (lf 925737) (lf 5239505895649074839560) (lf 925737) (lf 925737))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 9076870032243798425638) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 9371765731446508404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491847) (lf 1107974028146950152) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028053) (lf 738668413609689100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 7600896307069098344464) (lf 14161207443) (lf 14161207443)) (node (lf 1387141674337476628) (lf 8855364989270316662824) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 135804250415303) (lf 10805133332) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438235534573660) (lf 1108019658147938316) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 6107389983) (lf 7600878297068635340824) (lf 6107389983) (lf 6107389983)) (node (lf 16845856939) (lf 8043618184630142189620) (lf 16845856939) (lf 16845856939)) (node (lf 8389369885) (lf 1071947981584711718) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 135250937036820) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3490125) (lf 945849391242690602) (lf 13745036271621)) (node (lf 1400875) (lf 8043744272225569259548) (lf 1400875) (lf 1400875)) (node (lf 127007486173319) (lf 9372026966613175435342) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772262573) (lf 639585918843469832) (lf 15772262573) (lf 15772262573))) (node (node (lf 1171471) (lf 6420151563962208682000) (lf 9076870034442821681194) (lf 1171471)) (node (lf 131404458746027) (lf 9150512888952648220702) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965201) (lf 88520081883148) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 1107962482066096140) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 9298122862643030704144) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 9372062974519473537064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 765700457405693974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186097745982) (lf 747687707626749966) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282853224588) (lf 9371900836136794882072) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058221) (lf 9150548930943806783542) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1157555957527330858) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 1125993373518610452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 1071972171041849426) (lf 92919001391241)) (node (lf 1053937981860438154) (lf 7527028273677414498334) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564270217) (lf 9298239996915272777818) (lf 14564270217) (lf 14564270217)) (node (lf 1648386740299874350) (lf 747687707224096776) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600770206283894702214) (lf 9371648630159615164432) (lf 134154512121930) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 7379472340983537303592) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846519826) (lf 725162012908371982) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9372058511608756486326) (lf 1107975677682827276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 6420178589958019465240) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 8043618181331607306286) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 91270472278054) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 7305676343195658960910) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 7822131141761518780444) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 8855364999165921312826) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 135256305745940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3211639) (lf 891803990651093030) (lf 5033287691)) (node (lf 12684992683) (lf 8043564129339985739806) (lf 12684992683) (lf 12684992683)) (node (lf 14832738445) (lf 88519813005320) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 765686708410073096) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 8043537100045640073232) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550856885) (lf 7379535391378320605224) (lf 12550856885) (lf 12550856885)) (node (lf 134705007206611) (lf 1071945231530573838) (lf 134705007206611) (lf 134705007206611)) (node (lf 1702429936633724986) (lf 9224137725765430362124) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 828750302635278472) (lf 7379454317788934766616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 141303217422446) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 90170019987476) (lf 3350935) (lf 3350935))) (node (node (lf 161631296618535) (lf 9371720694350722990108) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564861) (lf 9372062984415078187066) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 141303620452434) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 1098969578610147350) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 9597689991) (lf 3260743) (lf 1108019658819026966) (lf 9597689991)) (node (lf 101716168335525) (lf 9150422815860589019164) (lf 101716168335525) (lf 101716168335525)) (node (lf 1736908) (lf 7896161339924160348238) (lf 1736908) (lf 1736908)) (node (lf 8121098313) (lf 6272523563778688778248) (lf 8121098313) (lf 8121098313))) (node (node (lf 95117487743115) (lf 3473789) (lf 891806189674348586) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 8043618172535514284062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065200838) (lf 725157614727577612) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135043461982863572) (lf 639588117866725388) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190542357) (lf 8855337954478412857360) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058213) (lf 7896161319033439420456) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631447) (lf 141301337702420) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711438235534327868) (lf 765690004797292558) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 10404369013426366857226) (lf 9150404799263056248856) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 134151559716902) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 91264431472660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134925950981) (lf 3277139) (lf 1125993376337838122) (lf 40134925950981)) (node (lf 1342097980676988938) (lf 9150566931048665137180) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1035941177416278150) (lf 9371909876321398472788) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980222125) (lf 90169080446984) (lf 16980222125) (lf 16980222125))) (node (node (lf 43433863667727) (lf 7822104113566684741648) (lf 1071965570347909190) (lf 43433863667727)) (node (lf 131403384938639) (lf 8043735266125826129950) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1071945231396356108) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440055) (lf 6272568601973985820684) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8043708252224643252268) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 88520752971798) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889919) (lf 945846091231412238) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 6375596055) (lf 9371909843336049639448) (lf 6375596055) (lf 6375596055)) (node (lf 16980091053) (lf 9298140897932261146678) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1157560355573907498) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 134153706717204) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756688309946753158) (lf 3490145) (lf 134156391841902) (lf 756688309946753158)) (node (lf 26941055131661) (lf 6420241643651337650206) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486230763086635018) (lf 9298276037806919712880) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140203907735727) (lf 945846090828759048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574514024582) (lf 6862900443329807499280) (lf 137455329034314) (lf 7600842271574514024582)) (node (lf 3288670225) (lf 7895990182247599030312) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 90169483993102) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775554777) (lf 747674508923813900) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7896026205551489900690) (lf 7379409281792660979736) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639543) (lf 7600959373956556062766) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 108862657576993) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 9076563774274997141518) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 141301337702474) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 765702106673135638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597722763) (lf 3309943) (lf 9076689888258703278118) (lf 9597722763)) (node (lf 11879686285) (lf 7600869293167915466782) (lf 11879686285) (lf 11879686285)) (node (lf 61028331806795) (lf 747686057956655112) (lf 61028331806795) (lf 61028331806795)) (node (lf 16174948529) (lf 9076563770976462258184) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674566190327676371080) (lf 7379481334988652527632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16308986037) (lf 9150422822457658785832) (lf 16308986037) (lf 16308986037)) (node (lf 1098999269854716114) (lf 1107974028549603342) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067032763) (lf 1098987170125365260) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878685320454280) (lf 9371702677753190219800) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 9371900848231422787630) (lf 1531963) (lf 1531963)) (node (lf 137453853442267) (lf 135250937127030) (lf 137453853442267) (lf 137453853442267)) (node (lf 3514795) (lf 82468338319380) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 7895990175650529263644) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105535) (lf 7896161336625625464904) (lf 2105535) (lf 2105535)) (node (lf 1990887) (lf 1157562557281550418) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 765694404991467542) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 10134610055) (lf 3162443) (lf 91270471565350) (lf 10134610055)) (node (lf 97318121808009) (lf 8043699236229295472668) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167279687) (lf 9298122896727891165262) (lf 179226167279687) (lf 179226167279687)) (node (lf 1958123) (lf 8781280757807751200776) (lf 1958123) (lf 1958123))) (node (node (lf 112711552835723) (lf 3383707) (lf 945849385739698218) (lf 112711552835723)) (node (lf 131403519221931) (lf 9371783745845017919518) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125265038) (lf 725162012774154252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982617780) (lf 90169348882444) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46732801187861) (lf 7822347307946563190800) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 9150548923247225389096) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 135250735710228) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980598973) (lf 738672811790483470) (lf 16980598973) (lf 16980598973))) (node (node (lf 4093878293) (lf 8043618169236979400728) (lf 4093878293) (lf 4093878293)) (node (lf 8389107765) (lf 7822347328837284118582) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1157562554328760358) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 1107976775717404692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 134153707487302) (lf 40134926082057)) (node (lf 96218878664843) (lf 9372062967922403770396) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436416071) (lf 9150566962934502342742) (lf 5436416071) (lf 5436416071)) (node (lf 138554170245292) (lf 74771756908552) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 9961593105864873598986) (lf 6198808649475800924176) (lf 1098993771087544390) (lf 9961593105864873598986)) (node (lf 8781442908838841073806) (lf 9371909846634584522782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 134149814886412) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323383) (lf 9224047653772882788364) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044239291965458) (lf 6862891440528599253016) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16577454263) (lf 9372026947921477763116) (lf 16577454263) (lf 16577454263)) (node (lf 8120901705) (lf 1071945232067444758) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 1125990076326559758) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86441664369572614550765582) (lf 6346391615862070296604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341815) (lf 8043681238323460374586) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 141300532330566) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 135247849668628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652559497) (lf 3244399) (lf 137455329378426) (lf 900812294652559497)) (node (lf 11068316686594672508940) (lf 9371720695450234617886) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 44535388921869) (lf 88520216551438) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411798191) (lf 1125990075923906568) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854089) (lf 7822131135164449013776) (lf 1126034061355073618) (lf 26939175854089)) (node (lf 11879702673) (lf 9371729708147047514152) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 765700456868823054) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 9076545758776975998988) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1253401) (lf 7895918115857467949080) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9150485876150976970798) (lf 8120639529) (lf 8120639529)) (node (lf 6376087627) (lf 11007172682) (lf 6376087627) (lf 6376087627)) (node (lf 3219847) (lf 9076689875064563744782) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 7600815248872875294748) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 8855419042361449857082) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 17248976970) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 1071946881334886422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3449251) (lf 134151559266342) (lf 1155085)) (node (lf 12684992653) (lf 7379517371482252951582) (lf 12684992653) (lf 12684992653)) (node (lf 43435743043599) (lf 88519813447688) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 1107960283043282952) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 7895990169053459496976) (lf 1204243) (lf 1204243)) (node (lf 16308953235) (lf 8043681228427855724584) (lf 16308953235) (lf 16308953235)) (node (lf 65427317907539) (lf 88520752545812) (lf 65427317907539) (lf 65427317907539)) (node (lf 138004481663163) (lf 134149814435852) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6107160605) (lf 7600842268271616311320) (lf 6107160605) (lf 6107160605)) (node (lf 8254873643) (lf 9298122879135705120814) (lf 8254873643) (lf 8254873643)) (node (lf 6241869901) (lf 765703206922960934) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1125982378402168852) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 6862999529118679597084) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105533) (lf 9298122893429356281928) (lf 2105533) (lf 2105533)) (node (lf 16040911047) (lf 1157560360137310318) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 9076563778673043652630) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p39187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc401781b5236617440cd80df03aa036405791c105060a5414980b50ffe1e8c1c080130022000c000888708b60e5c41088250ebe1d9c3cf8889027604e4192832923761dec375889d0e9616c43984381805e0754000845b002600440018001104220943af87670f3e1edc1c047a38aae15942b491cd001a01e4018802f236600cc00980031f5e1a2c8e1841d102e1d9c3d191d2a3b717f42fd51d3827613e426e8fa6a39b00c401791b303d204a401980d9002600b400080a5014e11748e991cd23b310748ebc81323ab1d7c4108456a3a709ac8e591c920aa41848e8c685001e473c01551c98c5247228e7c51909b947360098faf238746e48e18fa2a3731a2c2fd86251f511ffe0cd801323710e060cc8139072e0e04194889f0ffd46ce001832b2365472e0888f88a3930e3c12951c58c4a17ea8e0c031036a00048e08031005e06d48c6832b0ba2066c06c8013000611cc8dc848308fe07bc3eb87670f4604ec27c91c7001201e423880ad238a470c21d51c788e2029a8e2c27d2055470e2ff8603215d470605f91bf8f161d8c3ea81eea37346fc0528271237146fe03c8fa4a37b1d2c2da8730a27744ec0cc47bd8e961cc2194c7bd10060ca28ddc74d0b1e0fb40d3880511261efa8cec3a104b61f9c3f587710eea20143e18329a33a0ca28dcc27d205946de13e81e6910f000c00081990f6e1d9c412845a909720d443988868ad711c405644fd8a0613f42b585d51096227c427513ba2761eca8dac07904d602928d9c1390f461d9c3eb81f086530c9419483eca3631a1c2fd4847913e211a8d7c6870d9546b618586870d163f4a8d3d129226117462e88031051a469a8d5c7dd046d469e00091a7046d174606f81d5002600441d085d12353069c3e187750fd6098a8d3d13b0fb917460da802f00620a348c6832506520e8400881d501be17448d2c3ed100a1dc43f38262a347044475451a18bfa1b2a3e0c7f30fea1dc43b988050f820fb48cec5d1034d463600181ed027245e63eb913590c61e8a88ac7590eaa1d4c619864718593386147829519c12bde2f285dd022215d257ac56722d12bbe3ac875715ee2bbc30b8af48fbf4454312868b0fbe17ea690d179083933164268818992301b4146823a8fbf463488a85fd0c4a1d543a9868b0e060e3c1bb87010aae1d643ef8db71bc601c464891350eb21d4c3ee87e30ebe1dac3e9882703de116c14184730cd13246038917d0426095464882390fc21f8c3b3876b0f6e209c690845b02064574239847f0332331467c81b300ee03b4882c017019d1f7e88a86250eaa1d4c345870306ee1d643ef86690506467488287dd0ebe1f4c0f78615231a4454312868b0eaa1d4c38183770eb21f7c3348283233a44143ee875f10261f4c0f981ef233e1d5c20f86a90c1e31628cfc6a70c3a107a8ced1150c4a1d543a9868b0e060e3c6d9912b1aa9466e2288414a32f040c00a9195a2ba001c63dd1390f691f7e88a86250d161d543a987010aae1c0c1bb838f231a17942ee8573022217fc2f7847309321f7c6d3807308b62084412875f0ece204c3db841d088631ec00b91091a16457465547df8bba445423986250d161d543a987010aae1c0c1bb918d0bca15cc03891970ec61f7c8ca5199801e005c115515d820645728cbc0710222205421084f909b246543f1876b104e116c2788ddea32b1d643aa9134a32706cc0cc516b8eb21d5c8b5476f8ede1f928c6d1150d1617fc8c651918fc6463e00387698ed61da28c6cdcb2256357289bd13708b5462e22d91292209462688d841ca30f1dbc3ed51858fb610848c1c76f103546064428788a2ff146c013815ca2fb08440f18d78a2f707bc8bcc819109a1f628bbc4df082d45d620e9173887a104a8b8c8130ebe208422d4bb98eb21d5c30d861d177145be267916da2ce10828b5c61b0c3a31128b4c5010842439c8b3c81322cb2214419516390e6208a88ac7550ea6188488a868b0e01458634585faa2bf01940ce8015012945463ac875522a11ec63d8879991061e628aec19d032d456e3058bbaa2b300640075157803208aa41cc84d1071455611e863aa2a7218c41b515184da18ea88ad115229f17942ee8572a29b0a3c11b514b852a07ca88ac6210eaa1d4c3448703071e4452269c4d3001d4526081819d002a049a8a3c04d04554516007824103cd450e4418782a283116489fc007104644e64398760a22b0ddc2ab87590eaa44546d791390c7144f6076801700ee034289dd0f303dd44e66ed80710eb21d5422e9131226f209c3b587e3226b08e4897c2550c7544563ac87550c720ddc897855708ba43b43f1876b104e44c43ab8755222944ce3548b8aa26301d422c512f8eae1d548898db2a25b01dc891512b8eae1d5418d8698a2531f8c893c84d104d4496039845aa247008c007512188fa447e22d911d8842446e8808820a2331d5c3a985190d89445e28d843aa22b377c889c4f10d2d4446086910f803e003a886c0772217005c007510980ee003a883d0f504754416038823aa2071f8c11d5101910a204a87fc8730fbd43f66ed85651bd543ee6148647184543e628d84dca1ef43b40f990f58fba43ce44287d2a1e311f421050ef9a820a3c69850ed80e20a3c11d50eb883e43a621e8414a1cf042c26750e58eae1d543a986c905de1a62871c6050d8d) (ReplayFast.packedGroup 6 0x3e4a3b1c03101b2004c001800106160c1c1bb91d1062606643db87670fc220943b187a1815a1e2622e84588ec70e9c1bb800104aa09cc0ef8233148a0f546854205840a16a60098f8689fb0b6c1718a44840b0c940cd81b5015e13f4004878900260a0c1028a6704f209cc3b185a88f1304a40178013005a1e240f387a123ba0c2a3c4c01304f209cc8688d610ec70ddc3c4830889fb036400984fd0149080e192819b01b2004c0c38203050602d43b1800b001a044405280a704aa11745788a4f0bee1a2c17f820f1f412bc62b291291f4d293e7cb8fc11f4a0a445788fba8ec7004c52785650ec6293c2b28203016a061c2ab8325033606d40578d130012344405a8283005e0364009800300023e0c14891b3064604e43cf875f0fba20848dc51b39f1646cc7c04d11836a066c1928187040602d4527802f01b2000c688832302721e7c3af87dd1042471a8dcd1b908ae095422e80aca38f00048e380ad08ba115a8e3c01304aa09e413991b91f260cc48e0c33b1a173424685840ca373000411c4d11815e06d40cd83250aae061c10180b5149e15946898009050604a4017803101b2004c0168d11015a11748dc8f9323ca081a8dcc28300060004148845710421d7c3cf813b09f213747cc8fc3236718041074d1381b2004c05280a704aa11746898f832253000486cc457225208e2689c0d9014e11740528129005e00c4009802d000600046888323027247543cf4d1186160c1c8e890d8949f004c8f082030506061c19281b50026293c00485a914ce407c816904d0522411c578c6250c0217ea533c2050f43079c0f18363062e3e5c6898d0f0676479a102c30b060e0e9c1898f971f82344c6878205040d16a601780130006000412a90d1064604e43cf875f0fba1e8412a800104f209cc11c90651b4a369c19885a8949f066c06c91c68f4308e481644fd84f209cc8e084fd0f130d8c7cb8d131a1e16a619d840c89fb16a418442038b06061c192819b036a036400982030016003408880a5014e095422e84fd0aca3e647e491b309063f0c2aec6250c02458227ec1b5005e03840ea8013000600047dc8f971a223e942ae82330fba1d7c3c4879f017e04ec23984f909fa477c7d845a99f2e3f046898d0f03ca0e2c10b840c8407004c2d4856504061d8e345868d1f91080e2d48203030e0c940da8129005e00c4057801300060004527832302721e7c3d0875f0ec61f743c580bf08a6120c11d8f931f06299c0f181fb23723eba533c09f14ce0bbc0ef8af094cf0c240f291d103ea299a527c5a90aca080c00481870aae0c940cd81b5025200bc06c80af00260c2c18391d1149e02b422e91e91f06000c000823b23661f74239848308fe1d7c3cf813b09f21374810904f2076180421d51e980260c1c189830b074e000c00081e323ca08ec3ee875f0f3e04ec27c84dd1f923e6468a8d170409479e10a840ca3cb0c1c189830b074e3e4c6848d0b1f5e081610a8204949f155c019802f0062004c016800104aa027c86c8a4f08a602fc3c4875f0fba2a861198f82949f293c4ac8aa106d605d60ed855302e9436618990d903be136c26e894b0a86478e0ed81748b53061c0da80131ac216a48f0c68b1f8135860178003064604e43cf875f0fba004c000823b1f4916a610180090b06061c19281b5025200bc07081d5015e004c016800300020c2c18390d123ba407c8168d6104761f743af87890f3e02fc09d84730b5213e427e903923bf181c21d51dd874e0c4c7e08d131a1e05bc1c581c3081a078c16e894ea1a347047c342038b06061c192819b036a04a4017803101c2075406c80130006000405280a704aa080c11987dd0ebe1e243cf80bf027604e419184f90b52155c00790d10aca11fc8ee868b0d1a422c01490c0a3bb1374185830721b24084014903aa1b30ea413983131f92345468b8204a1a347748e086870d161a3486c850521a1470618591c1060d477680f8d61005213f481c51c1875209cc1898fc11a26343c102c38b0819080e22e80af0026003c8e085f71f26081410181fd061629148e8c1d707ae070a8e0c0131f4a3e4c01491b3090611fc8dc909ca367000405f8457235b1e244428820805700ac00751a3a2ca1f4a8ced163106944ee3dc8ea7909a222a2e8c0bf07031ffc40a4325864a00c401781b523661744009801107023a8c75391ad22760a5405a91c11e023bf42fe919c9d4f00cc0188013002200048d18eaf0d0e47442fd86271d563a9c14a848308b607bc8e9d0f31041474600980110006180c75291cd8a06107c8b384cea38717fc2fd51c1800600048ddc45b110e20841bb875f06161e7c1918138a277004400991b3227646b63438eaea33b3bf48c6c6270bf544ee0018001231a0c8c185837722753c4e31391da87030c940098011070215a47534a57817e1f543ffc8730f150e062ab8325006200bc0da91b30ba207a409480df03aa02bc0098011005a0e042b291a30ffe3c4c52b82951d62468c3458629071e1c2c8d6830907be0d8c1a686c10e6613747824a57a36604a40098011231a0c8c8ce91ad07120e3c1228241198e070c52b4f138022004c8d18031005e46cc0f48129005a3c4c1c791c9235a0a0c191918c9e273c4c8e88f0a8fff3bb403e91d11dcd1e8e14191c88e631a1c8ed438180260ca60088ea6864b)) (q (ReplayFast.packedGroup 6 0x1f062c88593082d1ece6818d0108191e7e31386648ebf256c058897e8d9b20141f646c9826e263a263c4b3098e17ca2d3c4d709b21a242bb457d8afa02d40598a648afb2a8c0588b5689cb1f041f641c583ae0712263c4490931109e213800e86231b242fb86cc861f1de442d41c38ee621f20bac80511261f9a09dc129006600bc01880df01c207540578013000600040da817503860fc41fc84031a220c4449b894b06d60d941b9895112a625943a7830f03261ecc3af879f027606b42be85970b3a25844ae85a7098d0c3e1df830e8623100c094802d23bd070e0ba81b5005e00b48b281c3126e076418883ef035a16742d08416814707642d080a3035d131e29984c70baa139442887ed912620fa3f4c77710ae1752188c1b5005e00b400880e101be00c40ba9165038624dc0ec894b06220ec40d6859d0b42168c3f4895912ce25341d184668fd346e40518416862300b400881d501c2037c018802f036a05d48b281c3129624dc4a883110fd207640d6840d0b42168c171895912ce25341cf84668fd30fec1da91d488cf162c13184670fda216441747c19006163644f889c8623004c00180010e921d4c3aa875712d2259c4b2839f06b60c443f98771100a0fb41e283cb032604e41c9c7b3064b22143cf41c3805a00bc0ba9165025202bc0eb81c3038a0f841f785d70b9606b41924351a0aa1594826430f87260d44101c3ed04060c3a1a7c22b00521142192c93b016a250a101c7f3112620120bac1b5025200bc01880df03aa02bc009801102ea1b84101834f07e20fe4688832512960dac1b2895112a60e746aa8af1072208bc18787f50f821dcc1e387e9129e096c11e894c864b0fe41f8834f06da0dc41b38d61149629245238391073a08bc18787f50f821dcc1e387e9148a096c11e8a42840705d419281b5025200cc017803101be07540098011005a25f48b2894b12ae080c64e8e9f193632647508215134a10342c6895103be25341d091e1235116361de839d0b1a25742c481a70f7e1dc440283ed06a20d6c4a989650692479e2a886dc8b1b0e741de854b081e25642c681a70f7e1dc440283ed06a20d6c4a9896506921b724d2d1c7075209a44aa837f1d451ed60cc856b906a09e643987b4840700b4017812912fa06d40198011002600c40ba916512960c9406f820307e609e411680d903aa06d4094897d22ca252c4ab819b03be02b4052894d081e00241d0895d0b12069c3e187750fd6096c1bf89a484f300b4017803112960fcc8db822c840700b4017897d0062252c0cd80d90026080c2b58279075e0e9c052895500f20dfc7c1456b9296066c8da831723cd080e017803112960364009802d040609e41fd822c84f33404681840d05c615aa101d1b503ce0b8c13c8202a3cf1b841c8820312aa08541bf8f9284071b84685839106fe25520bac325036a04a4019802f006202bc0098011005a080c0ba83f11a22479c4a58e9f042e3a828f3c4030252477e1b88a4d0aa605c20bac203064a06d40948033005e00c406f81d500260044016897d02ea0fcc8ef816f1296255c8f5894d23aa0e8475891a923ce3ab28d4c95d0b1246a28f5c00d23da077c8d98ed11d8218a48f551ed9d6247a475051eb871a0a9c12951e987161a2c19d8304a3cf103c34a91e58c4218fa8f0c3a1081e25642c691a8a3bf00b4017812912fa004400980310066080c19281751d623a848eec38b067646ee345830a82eb06d4094816f129605d48dd51d583ce08b28e3c31703cd05d68dc82e31d62327474f8c991d421a2c20683a904d20c1475181f503f605d42fd82910c4a3aaa8ddd1bb193a3a7c64c8ea1062e479a8e0c6210c7946ee0f38e9ea3730b8c1d781df194b3294651840ca3670b8c1d781df05014596094816e9aab0e746aa51299af635f420650d183be08b27e9c6830bf5261631485fa92fb02bc0eb81c312fa061c4c2499d8a9e26726b0c397069e0db41b88367148e29246aac3bf0f820c3a689c6070bf526961f9812902de06d4057897d1296255c4aa84b907a60f540ba80b512b608ac10786070c02126a0b7c1db02dd26161fa80af038a0f842ec85c10b96478c4c280b5134934460eb81c29a0f18842fd499d8aa610524bec3f5015e07141eb83e10bb2172c8f1899d016a25f2578ca4b06e22552550cd051a0e1032533c5c10ae5293e0eb81db12951f866bf8d8108191e86014800e8ecf085c0f247638c4a470a0baca6502ea253a101c19b01b2080c03c820584e20292101c325033606d401780d90406081400680a5014e095413e845d0016004c001800123963e0c7c08f8708b22084413875f0ed61e7c3f1813b027208dc281832305063e14303820e840b080c0da802f00260814343868b0d1a000c7e98fc90a0a04ec26784fda2ca1e7a139c7b710c61f82102c203064a066c0da802f015e000c000820504e61d8c094802f0062036400180010ece0c8c09c879f0ebe1ecc3ee882103320ddc18487a106c6000412a83af046e406c6a98d550676070c27e840c8ecf0364001800106160ddc0cc87b70ece1f8441287a106ee004c0008255154109ce1028203064a066c0da802f015e000c00082730ec702d48dd4273825200bc06c8013000600043b1832302721e7c3af87b30fba20840cc837706120d8c18b87a10002095413982372382) (q (ReplayFast.packedGroup 6 0x1e7c5ca87e71a3a04540d68a3c8fcf027407187530eb226e412d826103ee003c3cf87570eaa1a643ac87530bd6177420283f70cf619fc1a6852924491e7e3ac87530bba102c1fb82f10cd6071c0978aca8ed704bc33542618eaa1d4c3ac8c5b0bca17741ff83f700f201dc66e87df072215dc67e8beb0dce314212dc0e30ea61d642ee840b07ee02bc0e581b51595038e3b580e303ee096c3ac87530eae316404e89b906c215040e982608ed731cc69687590ea61024202822b0ed505d60ba83ec8f231d643a985ff0f3d096e69687590ea634c412d8cd10f222e2487784930cd11e466968d3104b633443a98759081210141fb82bd092617fc21b844b045631cc3b5c2131659096e3ac875308120fdc057828d05762e22071cd2d0eb21d4c20483f701c633443b582bb04b634c23b5c7530eae1d6462c809d13720d842a081d32452098601681690f561dc43f38d29045e1d4c3ac807f0eaa316c1358b3f07460982071cd2d1a6a038c1419229015e07dc3a987570eb2316404e89b906c215040e9807f005a03b40b4893100ae01643d68211087a1dcc0f787910fb203943b584a910321072071c7530eb22e2491480af0ea61d5c3ac8c59013a26e41b0854103a601fc01680ed02d224c43d682cd0ee61e4407141f783ee48ac3a987570eb231642f7840b081203ec02580491609096e1468b8883ef1d4c3ac893110fa30440268c0b095a177400b83f7081600640e58acb00360074016809d13721024202822504b60aec5c480b103ee33746688ce1244e17f467841f79822005c00e85ef03ed096e3a98759013a26e40e9807f0eaa316c117826b167e0e8c169825b01d61f9c449878e982321f42f78409080a3044911822b03fa07de57881f6a447002c0049221804246620fbc87d0ea61d644988c2f03ee2e2433480b519e23394609c47d19d107de3ac875308120fdc0fb82bb0586189c3314c1188121014608487d8ea61d64498800b001202744dc81d300fe2cb401c82d710fa304c91087730f2203ac07184a9015e30bc2139222a44300e43a987570eb231641b0854103a617bc2f587ad02d204a4228800b00121d643a985dd08160fdc2138023185e31b40e580b3159521f63a9875912622cb416b809d137200e43ab8c5906c215040e9807f0e92005c00c801d0036488407587910ee61eb443e8169244e1a8436a52218ea61d642f79220a457008c00b8021245317bc2f58409080a08ac2288c12a44f1d643a985eb0bba10141fb852d069a489662381330cd5210e3bb8842a4471d4c3ac85ef0812102c07d8931244317742548499185d02768f8921b021a02723fec7790ff9027690d81290eb21d4c3ab87550bca1774205800f00ee02745328a3d159606e43fb866b02fe05f46288beb0ae60bbc3468698913f0a446c847f787921d4c3ab875918b20d5c3aa8c5b074a163c3a485e50bba05fc62885770dc21f7c389832d111e1dee44f87f683731d543a9875918b60e942c7840b14ca2b2c094875718b21d242f285dd19ea05fc0dc8c510aee1b843ef87131b32223c1a0877b0cd61fdc1ab832ca43f0bbc0be8beaa43b13440bf8c50813b1d543ac809ca437102c20285eb02e5486651e809d813a026c32047af90b21eba90bc3a5034d48163ac87570eaa1a5c2fc863a960b1d643a98b050c2e4812582c7590ea62c1460550d18812101486852158eb21d5431d52138f92213a908c7ad10fe214a907c07714c91e4e3ba87928f93227c3e4520d801e005c228520b82d61efc0d3486f910a21ba904c21903c9481e3ab87530a461b12902c61d16592c1630c8b04937726ec35389b6982b1a9c6234c138eb21d5c3a98c59165a187460547978ef21e5a1a7c5ef0bd61024202804d069d3046014822a960f44ac1404a21982a28843aa87590c821d4c3ab8c13182248140ef8619160d305651087550eb219045e4920504da18e43108c151c1548163aa8759240a19025e4c7590eae1d5434c85f90c7128863aa87590c8209c43a985e508160ffc31c8621179206b45104c0f880a0ffc19047bf8f7e224c3d54bc98ea617942ee83ff07ee0e442bb8bc9030e303a435c77510d5305637087530eaa30542f285dd07fe0fdc1c8857717921b9c607520588120ffc6aa8280a33310242029198a40717ac205840502e647c4900c10d001d47fe0869158a3fb009c00751fb8ad2375a8fcc893112147de2f7840b0812028407e51f58cfe444a8adc7570eaa102420285fb0d32181c5dec1df044919ae3a98757177a1d648ad46698cd617d433451f3833a34728f8c5eb081610140b9801902ed47be03d800ea3db01bc22b51eb9ba611f4701512b8d0244aa8f0c4cf106f001c41b88630ec9477e2b98700a3ab1d643aa87530c4a198c2fb8702a37317fc21d51a9a1fe20d23bec8830ef9460e3ed9183083d4596013843a9ac3158c2664d558eb21d5431186389a071d4c2e485f299370f5c0e449ed85c643424f3c9e707320e544f649e793ce0e8c50c4af18bba1262532c3f70bba0722525c59d12a5291e13e81e2948b150c20a4a438baa1cb42c6884e934b0ec44a6497d876225960ec859d0359256616e81f50455254e1d5894d83b206b22d3c5a70ae52276345830690af02d4059894e907f19f42fd482f9026107a3fac54b09ed131e2de87c1098d1fce2ee85df0819) (ReplayFast.packedGroup 6 0x32e3aa87530cfa1c1204ec40907fe027403d8b07019505163aa8753028908c63aa87530bca17742bb85730c421a2438141f78ef21f42065c09d00f617941ff840b035e1d643ab87550ea617741fb92150bea17e434b86410c42103c2bb839110fa10dc06280c9019605240fb835704ba32c46558cb5046215945f2425d809e1d5c3a9808504b90d5e3a98a5f02fe2cf212ec9330c2e246a0fbc75313de07dc1188a1a813b027403e87590eaa188c31d41f7809e1d543a988cf13de279c16c81f7112e1dd43f5825c83ef1d543a98a410e9217942ee87170e22160437085771475027620584090bca0ffc0d7804f0eae1d4c202807d048207dc136887d044a02742f285dd0ae6102c532875304b60b5e02787570ea62fbc30c8af884b7061c0be8ac683ef01f42ee85ef047e1e4424e8409080a181c21b820b089609b411641498ea605244fe41b99b3e36040d6c37f047105263a98b85030e2d520a3c04f0eae1d4c606861b165d027651f861913c9013e3ac87530bca102c1ff809d009e06bc51e41458c421c1a0a0cd552365013e3a987590282013c61c40e38f8a1ddc44c8716809f013c09487590ea617ac2f285dd081610141fb81c7159605f40bf8beb18a215dc37f80e28283013c09487550ea61d6462d83a50b1e1d5c62c87490bd617942ee840b080a0fdc29d81c7159605fc62885770ae61b842628713112a1dcc42084e7022e0502071c0e3028305cc4dc40e38ea61d641fb85dd009e04a420581c7159617ac098812f188e19ac26885290d86038a072c773108213a2071c6bb0bf5037e00b91ee81bb0444007404f8eb21d4c027877111221d5462d83a50b1e1d2438b404f8eaa1d4c3ac8c5b074a074404e875718b217bc20584090f5603745ca804f137215041b0816902ce00b408b80fd187224c401c803b165a302c06f81df167e0214169840f144212ac23340df88121014116404f8bd6102c2028173013a1d4c3ab875918b217bc205840901be24c402780fc81bf1d4c3ab875918b2037c62380dd172a038c0a0835f01ca2cb20a0c7530eb203745ca80df188e20140e887550ea61d6462d83a50e92038c1f6885101ca47c420584050bd605dc06c805b24061d4c3ab875918b214d43aa8c5b0b1e07443a485ef0bba050456585b3079a17545c484a9185e032c225849882831d643a985dd0816051433583bf078e2fac5c480c71935039620584050bd605dc01687530eae1d6462c853510a21e3c3aa8c5b0b1e07443a48055181612b42ea80e90b6602bc5328aca81c702743ac875305ae0b4c1668b2d167e2e248d9823f2405037e3a98759100a1d5462d83a503a21d5c62c8749028e050c0a58149159619ac1ab83c907da1d4c3ac80dd172a1d5c62c85eb081610140bb80df009e24c206fc09d0eb21d4c16b82d3059a2cb459f8b89236608fc00740dd900a1f2c3d587550ea61d6462d83a503a202743ab8c590e9217bc205840906b6038c4dc80e50b9e14d429f8c471816486c0a3814b159619ac1e483ed037e02bc07c893101be1d643a985eb080a0fa416b80dd165a06fc02a8acb028e478a06fc7530eb21d5c62c80e50a7e302c29a8c470b9e1eac07189b906b620143e5875518b60e940e8809d0e9232840a3814b159619ac1e483ed037e0b5c06f8b2d00aa31a2072c7530eb21d5c62c87ab01c626e41ad830d10f61e3c0e887490bd6102c20286d5035a047c0bb91f102e630e40168141001e06e4027893103ee039407541f78eb21d4c25584ad1442103c60540e5805a02743ac875308120ffc1fb82d705a60b345968b3f1712015411f8c0b050212b490480e5015e0aea027c04f00a22c120dcc19d035905063a987570eb2050462c41ad8ea61d5c3ac8c5906b61d2443d86d50f56038c4dc830d035a06e468e41418286050462386a70cd506e63aa87570d3e102c20285eb02ee00b43508851103a1d4c3ac8c5b0b1e074462c87490bba13c468b81b9081e302c582804f126212b42ea844509fe10642928c4683731d4c3ac8a210826021c0288930835b027464e40e386b607442a0811502cd02763aa87530eb2316c3ab8c5900fe02744dc81d30a820d840dc8b9501c61efc2f2840b07fe06b2071c7590ea602744dc825b159604c462381290eaa06e45ca80e303ee17ac2ee8d290a5204440078077243204540da8ccc83731d4c3ac825b1596038c0fb875718b202744dc83610a8201fc3aa8c5b0bd617942ee840b07fe34a40dc912b0ed6003c03b8c73035a28f42c783a5182a045c61c879f025204c4623921d0a511e7e3a9875907fe179420581ad147a096c56587f7243e19aa3b5c10d02220bc43cf8c110cd506e63a9875904b62b2c0fb809d137206e4007810d05e21dac6a241b98ea61d6412d8acb0bca102c1ff807719ea06b40da8a3d03723512694c7570ea618141a186870d8d31ce3ac87530bde102c2048405005a08b407d8b2d007224c260ac1d3241530463a987570eb231642f585dd1a9214a460a487d8eae1d548fa47ad90fe1eb212dc1f704b6201e00787e78bba102c1fb810d038d1efe51e858f022a485c3df816684c3201c1f6425b8816483a071c1f701c648043ac87550ea6102c20483f700f201dc13082bb14ca2e2456580b11262026404b864081c71d4c3ac809d1372038c12d826103ee003c2f2840b07fe)))) (q (q (ReplayFast.packedGroup 6 0x2bc11f888307fe08fc1fb83910812024c0578a1b058205144118ddb00fa026c0a44b3d8bca17742bb4a1b812602bc11f8930828b024c057823f1262051441180610bee17d43ac87550ea606bc3ef87030e020ddc2ab9137090611fc6c886071b8d06be20480af07ee0b042f285dd07fe0e442bb81af14362d345e682911479286e2f285dd0aee102c0578a65090628f454b80b7169d06be2f285dd0aee102c0578a6514420a442418a1b031e2da2049c093028a2c1c6c487df035d2c1e2f785dd0c02181c24b41af960e01dc2f785e5047e0ffc0498145081606bc06484730ea617741fb83910aee379c12d8b371bb6125c39386031bc52cde2fe85ff1bc636fc6ef8af510fa375a583c09319d20516239823f110601dc2fa87590eaa18ec11f882300c217d43ac875508120ffc12a82810c72117422b8827109a1f8c11c8377028a2c168958af986fe382a441c5ef0bba24c424e40938bea1d643aa8093110618ec03b823f08120ffc1408a5fa256377a0a4cde706fe17942ee85770eaa05243938de30c0a36241478b4f0dc62d4a0a4c753009e05243248bd293df221418587d312530c8c0f9488399d2024e2fa87590eaa024c31d47838dc61ba45e3409fa2563362049c5f50eb21d54049809f0c71024e12a823f104601842fb85f50eb21d543a9863908ba27bc04987030e020ddc2ab81b9a34e08e2049c7590eaa17d4204823f0c7211744948255104601841fb809305060af411b86070fc62134413913108ae15a48f540938bca17741ff823f07ee0e4420581af0eb21d542fa863908ba24a412a882300c200244fc8827103e213444187e30f0608e40dc81c701aa036452f809306fe3322049c0150125297e1bf8d2493f317942ee85772262115c51e89f9147f192c324804e93f31d640a4864516a2061c4fc4a3d8ad2380a0dcc3ff047e0fdc1c8882300c200342fb823704720c2c1a081b9051e28861bf8e0293df08fc03e492984aa08fc41180610bee17d43ac87550ea619a414182370c721f8c22e884d104e44c42ab87010ad2159448ecdf710fa382a11fc23f0ea617dc2fa87550e06090412e490f88a2104a47cc8f9123a02dc46d49059b220864643423f80f617bc2fa87590eaa1d4c2ee89050bfe1264334823f0c7524162f285dd0aee102c03d8a6507fe01e40d784090bde03e43a983f7093a243c6f38ce91bb6241412282c304b618143938de2920b1d643a989ef1252362414a890311f6191448249298ea6181c3028dbf1bc61214393892893df1d643a98a21016602d4538864514e5243e2f285dd0aee102c03d8a6500f210242f780f907ee243c4f7848308fe380c6e385690c0e0b0c480ca3d11c602dc4804a3d816602d453749ef8ea610241fb8cf119fa11f42b48ce50c0e180c1618cf90e4e013c3248b84921f177403d85ef093a17942bb840b14ca0ffc03c81af081203e43aa8753121e32e46788e030ad2309c5128c2912422aac372808501622f3459b823d16d1243e2f285dd0aee102c03d8a6507fe01e40d784090bde03e44f78cfd04ba08fc1208a1b1442243c0be88c89443286c05889f302fe2da250dc7590ea62acc556864714d127be2b487590eaa1d4c6118c271852191c3728b69048a2f32411c93300fa1d643aa85f50c72369c4118daf126610241ff845d195601842fb87530bde177420283f713de360430386051b46125c6db847d08ae209443187b71436051438083770aae45746854a1b9b4e1d4c2f285dd1b7615dc2b48727185127be2f283ff081624cc0d787590eaa17d431c8da7104636bc22e80610eae17bc2ee840907ee07a43ef82bd1b760e442bb856908b22084442881313de1c9c6db86031b46125c23e841d1846185c61249ef8ea6013c0a4825b0c92032461448238eb21d542fa86391b4e117403085f70eae102420283ff07ee18043f087df1b7615a422c882310e620d46d9887d0d2e36ac26f89bb82161332499c5f50eb21d542388638926317d42f785dd0cc617fc24c491b96ae2fd43238bf0912315f4489481d820e06d43c5c0bf000e44e43c546638eb21d4c20483f70cd2198c30082ba900b0b9407c47f78b7e1d1a3e8cb4922662df211ad0f504691f2e19e830b07ae054a3e2c4c305da03ea3dfc4b109311e7e25c85930be51e5626080f88f230b3c338478f8d2a166c39141b183b206c23bcc15d02ae00641b681768eef1a1c3bac11109b91dce1d287148ee315142e184b30be51dae00f80cc8e27073c25180b70e0f175490981be834f07441d08085034d1c160038c7b03251a7e2ea921102cd03c600b80f1043e016a2e7d18303e114fe27b841484630aa412941458462051229ac6030a6914ee03c800e8a6b1a1488c44ff88162992269c8590f29039e16c84af01cd119e3ab87550ea63174305804e81c707441d2858f01c6485a222c51b02a90fa6225841286bf19ec2fd435b889601721abc7570ea626ea12ec7590eaa17d431d40cb8c0e341a04ec0cb0d0202743ab87550d320bd4007425b84b628ec50d818f13b5096e12d8a9f02fe2f920a3cb05028d032e06585e5013a1d5c3aa85dd0d021a5c2698572819717941ff840b035e02743a980cb04ba2f9450d817f100e2a7a12ec3ff2256179420581af013a1d4c12e8a3b100e096a12ec3ff08121d543a9840507ee061c52086e72251) (q (ReplayFast.packedGroup 6 0x149c188832305f6094c1418b0497b734840f94bcb8eaa1d4c5a88af917ba1b8c5ed4b058bd6177429385e50aea17bc24b8b051b3e37dc7018d4d1bce140c8f58818960b2f2c62481f30fb620044338bd90c9e208e23e8dd70a0634e2327c7550c9e208c57c8b0497b337ac2818d4097971d643a98b5121fa2be45ee8bd90c8a2f2a666cccd0841217e439885e9027204c3044b2b8e4e159c2828c42902710141fb8b2b021a0d3457b85eb0bba33d429280930bee17d43ac87570eaa1d4c158866904a611cc17a86991c0e204c6e98d851b8634d46df85631a630cac2828baa902734c462b87550bea1d642108813110a208431c845d15ea375c039845696572cac1588608965733d4595860898131d643a98dff1bc637cc23e856318112cae2ee85e50aea024c3ac87570ea619a48cc8b3708e62cac6e98dc30ace30f2595c5dd0bca15d45958d30967f1d5c59f81470ad21a8c602cc03180a186c5934d3da27e116a595c09323322caa698ce0d1bee379c692c56522d133d62fb811119ea347659e84dc9a2f1c9c3774d0b80ca457267ac111012617742f5910f0a592cae3ab814719ea1b8c5748b2a99eb1d5c61ecc0315d3182c3078ae897eb01cc2b4845a9607026c04985f50bde17942ee840907ee33f46728b030bfa0b0c678849f04a630f467a8bf50ae933d62fb90e519e9313630e8c2a987b1d643a98ce908fa15a4604d0fb16d12c0e6728cfd1606313467c8ced0a02337467e87590eae1d4c2f285dd0aea159c6218c3d187e1a946044b518eaa1d4c5a88bd6989b33f45818c118bee17942ee8111180f15dc26e4b0399f2339466e87530bde17ac2ee84f90a4a14b45818cf1093e1c9c5fa8ce908fa15a46144bf58bee1d5c3aa84d10d2e33d2581c757184e301c5fa85cf1822051c3528b0297eb024c2218bf49033108440a881910e6213442f87d90c9a183c0f74c038eb21d5c6018c4d0c3a2c9256cc7590eae2b623b4c0070ed21f625e1c619178533668a88224999b2054393887310be193a62bcca118ad31ee8a88cd898bb158c6744b478eb21d4c5a38b66813f443c293409b8ea617dc2fa875501361c0462e809f18f6453a664cba10d4a3072622c7590eae31143528bac995732846e185051a69328628085071a792c763ac8b1c993b0d040ae4c9b80ea462a63dc11118e700845e3409f813e33d2636c5031735317662e809a900f201c06b4c69a256354262ec7530bee17d43aa8c598fbe1c042f285dd0ae62f9e43e8d989783051c3ac875716561b945778be70c3a2f02595c7590eae1d545954c579be6140c6a44b1d963a45ac5fd4c518dde212c2674c499a5a140c6c64ad78eb21d5c56b4b5f8c32186c5af4ad9970e2b6430e8b5c988f1d5c3a9804f189218645914ad796fa2b5c30c8b7a9883041c617c50717352e7630185f70eae1d4c2f585dd06222e7418547e58fca1bbc400888c97730c8c1854b9d821a04442934b9b88422bae0038813110a1d72417c885105d2b863ac875715c22ee45cd861917392ba63068b0295c31d643ab8ae915d6185c5704c278bfe024c2f785eb23fe1142608c6011817024c204840523fe08aa604c6190c2e173a603c09304262fd68ff8c6c97d72b9430c8bae961f01d43aa875316e22dbc37286e323152bee5878b110c2e2bea5e9c28f1b3d2f46393864e978f024c00747d18eae1d4c3e84b578eb21d5c5b68b6b0c2e2d5a5ccc755164245ac5ff4b479842191c60d47d18fa22e6435286a3168d2e663a987570fa219ac3538b8090bb221442e4b958e4e240a5aad18503e52c7e30b8b1e96a7381c43e8df296a331043728c4296931f4c44287dd225e08da59fc5f709f2140426e8dd69657315c595861d18112cde04985ef0bd64832597c7550cd62e5c3718b9895f31ba4373846692071d5c3a9804f0c1e182c597409b8bca177420483ff07ee0e442bb809b143636ec6d3856900e62be46d78b370c0e180c15e89031b6d2cde6d78da70eaa1d4c2f785dd1b46125c23e8b07904630a4582c6e5184d2be62fa87590eae1d54204840507fe0fdc30085fd0bfe1f846db8da30c72117422c8821110a204c3e981f303de467c538c60f1899240e39389029437286c52fca5f1ac5286e2fa87590eaa01d44fc86390c76117412a82370fc621344138569226127e6204840507fe0fdc441ce0b225644a204dc5e50bba15dc1ff83f707220a0c04d8dbb1b4e15a44418daf147e286c4fc8bcc943736bc3ab87530bde177424b8603084a36dc3938c070c2231524fcca3f0ea644543728c2891071d643a985fd0bfe19a46db8da308e645a46d5887d1b65026e14183ff07ee0e442fa87590eaa102404d888300ea18e431d845d014609544fc8827109a1f8c11c8af9225624ce4998280910717942ee85771bce376c1bf828f147e362458388238eaa1d4c5e68bd30dc62f4204dc933013508fe442843d1026107204dc2830eb21d4c33484730bea1d5431c863b08ba095404d8145166e379a0a2c07521b1026e20483ff0bea1d643aa863b160a0a02049c09b0fbe1d4c2fb85f50eaa1c0c1bb8409012602bc1fb823f14360b040a2882300c21d643ab88831bb636241488607047636fc3ee8485110a2dac5b688130c2e1072481c75308ce2e143738b54813717d43ac8755013618ea0a4c645120602cc538409b8126) (ReplayFast.packedGroup 6 0x2df453680b311fe2b5c30b80fb00a62d621abc09b015e0fdc20482970bfa0b0c2ee85ef093e17ac16b832d06ae1b0c2938c0b10462b6a1abc09b052e17f42ee85ef015e127c04985e505ae17d41fb84090586094c2ba832d0bee1d5c3a9831121ca198c1a2835716d22b9e5a88e0a86af0d5c6e382951b090d5e624829517b10cb61ab832c95b71d643ab8ad996d62db430c8ad2904717742f285750bde02bc24f87590ea6208c6c28d911b1a367c242856721f5208e2ee85ef015e127c14a8dc721fa376c573847f03d62c32331c5dd0bde02bc24f87570ea60c441a2866306ae2d1a331c40b015e299487e8d41036a2ae214bc5eb0bba149414b8dcf1046182404d8d9d1b6e0a3420483f7015e0aec2fa87570cc611cc57f8c57184e302c568cad916be2b6c30b8ad095ff1d643ab8b7b16fa108430c917a90470a5c6e7809b015e17bc2f285dd08120fdc16b8e0d1046127c16185751811208e14b82d71c1a373c3ab8b1b18ae309c605809f10460b5c7068df30eae17942ee823d0aea45f42b38aff1805027e04d80af0eb21d4c2f785dd013d2bfe593861715fd2c6e14b8dcf0bd617742928b1b163a309c6058812963b0b5c706809b163a198458f8b3788fe378a58fc5e50bba15d467a4b1d9a92026c05785dd08160fdc0e581b514d92c6e2ee809b015e1d643a985ef0506027a14bc5eb0bba149404d80af0bea1d643aa840907ee0a5c15d8b1b113e1f441918b1d073e2bdc581806d1692452a58ec5dd0bde026c057849f0eb21d4c5b38b7b17021914196c32d1b8d227e44f828d052a36ba44fc89f1b012c6e14b8931813602bc4984b039b0a14046c64af79b5614046d147fb87ee0ffc1c847ef88420f1e88087dc86af120c2428dbe85af17dc2fa87550ea62c0a14bc5f522a217ac2ee8525013602bc04985f50bca102420283f7052e0b0c11282d704a20e3c2ba83c7069a0bec61387ef06ae17742f2857517ba2c6c5fc43c78816026c0578a650bba102420282250bd614941e3810d02ae47c40ae43c799561d5c6238c4517d617742f285750eae0f1c3528b51187d0b5e2048405013602bc1fb82970586089433085eb0bba149411e91d505ae0d3461387fb15ee1024202822506ad1fee2048405044a1fec57bcd6b0a0235723fdc7590eae2fec5fe861915f91fbe6ae8b3f08cf14046fb42d78bee0c2c57b810d08ce0b5c6fb8de70aca2b9a233c3c716a22f2c3548b2a878f367c1958d4c873f371c2808dea86af1d5c58e916b163d0cb623f8dda852f177404d80af0eb21d4c2f78609013f1264334409b8bee17d43aa875301362c0c04d85f518f60a5c0888c73013d0a5e2f285dd0aea027c30286070bd6177429286010ea60a5c67e8ce519e233e46768c5d0e4e14046214297813e026c1548021178e024c2fa809b04a6027c30286070bd61774292860103d208bc2fb87570eaa0bec17a810d0d32480c70387d11bf60a5c3238727188a32846e942978ea61d24233804f0cd60d5c16783c703a60d5414b87ef10da20243fd83ed065a0e7c0998b92813f17dc2fa87550ea6316404f425d97c21864579409f84ba027c0498bb3166e2e625d9c09f04ba180c049912319f12e761868698966f2cdc04d85f5081210143939151044a240a5ccd12319f92d4e8958d7896a3159c8fd4b3784ba027c2ff8093224633c2597d12b1add2b9e3ac8757176a2ecc30c8ae696571d5c3a9804f18aa18645944ae98bca17742ba42d7965e2be43aa866b165e1b945db425d813e180c2ff809b0ea617ac2ee8af7021a0444294825d19fa33c467c8cd1165633b212ec5ff0c062bdc086811104ba17742f585290ea6367c6c88d9d1a5a2cac6c6425d84ba180c57b810d022217dc20283f7069a0c142ee85eb0a520b5c5748e0d1a9a34c46fb4ae98bee180c20283f7021a0d3418285f508121f9c8a88225181e1d5c2fb87550d2e17d43ac8639081e2ba23f3c7590eaa013c62786e517bd0b5e2ff860315ee043408887e7012617d412885f7166e456c58d8af905ae1c9c2b38b52966f454460747e78bba17ac2948e031bfe43f46a08deb0a0a2d4212ec1110bee1d543ab82f50d3217ac2f284f70fce002c049825d047a035c2128414963737dc2b28de6813f026c2fb85f50eaa1d4c04f8b03871e1c0a04fc09b160617942ee8577013d2c162fa87590eaa4552411cae91781204e3ab8ae91639027e04f88130eee1b0c5ce85f50eb21d548aa85ef102617f42ee849707ee102c04f87770a3a071c0888b371801027e40980930eae17942ee8575013e374c6e185671046466459b8c3c904717dc3ab87550ea617ac2ee810d0a4e0c4417886991b95027e2ee85e50aea204c04987570ea62c148cc88231b3e37dc04f84f90a060c441a28d4c813f17f47018b37012617ac2ee809f028e1d5c3a98311163a0c8c323864516a9208e04985eb0bba027c4114b118216439c039883690472cdc04991990bfa1d5c3a9831106460d141fb85dd0816071c2f78497163631245ec8b990506208c0f987db1002219c3ab8bdb0c9a185c30d8b10973317bc2ee84971801246e3ac875312352c6e5ee8b99028e45ac3718b1a99eb1d543a98c1f18421b8c60c4c01812617d412780d701a6005c8fb841297bb1d543a98c0117f21b8c5ff4b058bba204c2fe80930bea1d5c3a985eb021a))) (q (ReplayFast.packedGroup 6 0x2bc15d8875113e1f4243ac09f1261119e2338ad08ec31d84003409f813e050c08882d7013602bc04f86070bba17bc300849f0fb70cb421742d78c0e024c2f785eb08a20a5e00d800e813f027c5f38142813f1f7c04d80af07ee102404f82c30bfa0a5c2ff8dcf0cc20b5c59b842e852f050c08887df013602bc1fb8409013e0b0c2ff85fd012617dc16b839f0fb621d414b830a90eb2c1404f481389a210523edc1430fbe3042217c75915de10bc30e861917e110be3ac87571856186c5f9439f828e17ac2ee840507ee14b41a6839f10250b5e0a181110bfe17f42fb85eb0bca1774613852d180d027e04d82d7013e17fc3018d9d1bfe0a54568842515ad027e04f842f0fa317742f7809b015e127c4118ada885f1d643a9842f0cd1027e0a1809f17cd1efe10981f0813f027c04d8295028621f46fd442f813602bc2ee87bf1aa90b5e16b842f0fa21a8420283f7069a050c013809301b91f463ed87d088cf10ac00742d7885e17fc350809b05ae21d46c88d9f08ce1c9c212814690eb024c0a18111085e1a8420283f710ea47f41a6487581360a5443a85ff028610a428d8ae10656350243ac14302220b5c2fb8d1c8d53218c43a442f8eb21d4c3508609085e19a227fc863111110be2f7809b015e2bc21cfc6a915c10a5e0a8800e8287026c05785f50eb21d5420483f7052e17fc30386030586050c27c839f113e10bc10884ff0fa236746db806d169207ba27fc42f052e180c303840507ee302c1a6442f89fe10bc04d82970c0e17fc1cf889f015e0fdc20482c30c0624cc56bcadb0906378a499c09b052e181c2ff839f113e050c27c80af07ee10241618603012610143e8834d0cc7009c90044ff81360a5c30385ff073e227c05783f708120b0c2128ad0885f026c14b86070bfe0e7c44f814309f202bc1fb84090586180c04984051bfe1f44568834d085648021cfc14309f20a5c3038409080a10bc1cf822b003a112c21a44678eae1d4c51f82951b3a367c393804f1862186458a439f873e10bc04d80af052e181c1fb84090bfe0b0c30185e50bba0b5c2ba8467052a2b6c2418de71bc61c9c5a88b2a88cf36746c68d891b3e158c3938b2a873f0a5c1cf842b052e17fc0a186031bfe37ac28289331a8110be04985f5013602bc14b860707ee10242ff82c3049e102c2f78405084a10bc1cf8225045609ac07c846700b10e7e049809b015e0a5c30383f7081217fc1618603073e13fc14a8ad089ff36740a387272392367a1cfc2970bfe050c30187571bfe37ac0a386a305ae2ba470185671809050e04d80af052e181c30185eb0bba050c1cf84ff0cc6302c29446638136181c2ff889f015e0fdc20482c30cc6026c057860707ee10242ff82c3113e1d5c5be875916f6109430b8b58873f026c14b86070bfe050c44f80af07ee1024161839f0fb710a4568439f813602bc30383f7081217fc1618ad68287026c05782970c0e0fdc20485ff0586180c04985f5081617bc2f585dd080a093c129839f0fb60894115826b03be007407c914509fe050c2398afe8fb72bdc3ed4ae985ae2ba257bc2970c0617742f58529086224ce04992008fb70e7c04d80af052e181c1fb84090bfe0b0c3ac87530fb628fc5bd864517011f6e1cf809b015e0a5c30383f7081217fc1618ad7016e0a5c2ff8deb013602bc20585e50bba0b5c701857514ca159c55c439f8bea0a5c3038409080a33641cf4143885214a40a1805888cf024c901439f813602bc14b860707ee10242ff82c30c0617ac2ee839f163610a4294846712361d643ab8af7028d119e30385ff012636443ed8aee873f10942168812852f026c14b8601065a026c14b86010c0a2bec1cf846714360a4420483f7015e0b042ee85ef093e17d43ac87570eaa17ac1ff8b6b16da2d5c30c845115a60864499863a95f717742f7809b015e0a5c300849f0bd61814292840907ee119c160832d0c0a18043ac87570ea6306c6108c1d168e37fc3528619174207ec58544678bea17743a985f70eaa119c2f291de95ef2bbc57b8b5688cf0a5c3028b0308ce2bec2ee85ef013602bc300849f0eaa1d4c2f28575065a2d445834b03852e024c2fa8afb04a608042f585dd0c0a149430085e50aea2c0a58dc7590eae306c60e861916152c0e2ee85ef013602bc24f87570ea62f2c1968e0d199230821cfc39f1bfd2bfe33180b5016e238257dc5dd052e18142f7809b015e180424f85f50eb21d542f28575065a2bfc8aa85eb0bba14943aa875315f62dc45b78b690dc6119a57fc5dd0bca15d42f585250eb21d5c3a9828315f6119c5a88c25184630a435186471bfd2bee5a38b1f1c052b463ab8ad095ef191c6264aef8eb21d5c57d4a1b95ee36da433c75717862bba233cdd308ce38323e9cb031b39193e0498409080a4564115435784e2094214bc5eb0bba0a5c2fe83570c9e149c60587d310470cb404d47db842647fc64347d38136227c05783f708120b0c2ee85ef093e2b6a327c09b052e17f41ab889f015e0fdc20482c30bba17bc24f87570ea6102c1888323068a072c331882303e61f6c3e98801110a219c3ee8aff0ea617dc2fa87550e0617742f7809b015e127c2f2857514360cb46d7864f1b752bfe04d85f706ee43946488db291ff0ffc1fb87df0721208e6248d848cc702bc3ac8757081617bc2048b6716f6) (q (ReplayFast.packedGroup 6 0x4341844dc388fa115a624cc491029368e2e484969b3b19f46644d8d8a9205da366d1f90d9936168c882389b03067404a87850ec12ede12a8bb690ff21fc11c4d798206463a6b1c7650f6e06526aec3af05b610326aac5ff086d32d665a8cb30819354633e86950e1135368c882369a9311741f44d41889608aa3b3c68b062e1d9a66cc50719b134e62a781729a6b0c340f24d318d521f5a68ec31b03c92f1e0818bc699fb042467e4c45965e215422e8833082644046224cfd8a0a0cac09f4cf98a02107a67ac10517251396272872e96f7079c184825516f533b61b5822a99cb141466cc32b1741334626f84cc99930c6c18348938896224a655c02900463cba600cc0110513286088830a993b11f404f4c7b86460c1a639c2830475317634484db09b2142c6124c5989122fea62bc1070ed92e860808ba0989f1c2438183df0fed3136088830890db11fc4364c49a1fe08e2623c45d082d311621e841e90db21b420e4c3f831e02fa61ec4f108292d7e0808b5e985b155c27c8c1a984f089402b4c258ada15bc2f94c1d89e2105a60dc68909b9304e0098764982310f42084c0f88b6302e8ce84cc9813189441f4b378aca2cda603c1430fc5301641b84ca98070cac0f94c018ede08da5fec44b08292fee223843697f30a4411b4bf38962104a5f8c47d08352f9e3e783ec97bb06cc06b4bdb88e6447a418c28d03e5121e243883110a12f6620a84130a8616642f94bcf887a2f2e26f841497730ddc5dc4bc7802a463a3b1c68b0ec52f0e14682369783110c20f4b039072449c2b2810b16052ede10881e2976b0c8c108820c976711fc88e8456974305840098b99827a44d43b24b9380261db23b3c38506110c7618e876696fb12f407d4b7b86ee08e25b3c60105460854105446f88de105a5afc013231d2d6628085051fb12d46392866c969313e4239843a967f159421b843908e613e459bc45b233a2152597c56510aa46748984261859e0982557c2b70415286e108805c912711cc21b48858d1604341a0830a90ff09540f3487390de1ab2389c3cd0e2521b622b8863887a1174209482f905e1d7242dc44b003a016242cc68b10af043418548558aca439a429c47f0841213635784cf0e4a155c385439f8d420e7a0a4c64b029106be11781ae901f190c557475f90ae1d7a400c7d114351e463a887908f9704343e547738e9a1dca396c74b0e591cbe3a5872e8dab1d3c36a47118e9a1c42075c1d501d505ae0e9816a82cf074c0b3416983a605a238bc74d0e2d1c3e3a6870e8e2b1d3438a46718ea219c23f8c80f0fe11f1e40787c68f9f21643e7476d90021db23ddc8010f751e9e40087a68f0320043c047b9909a1ee23d2c84d0f491e1e4268786906321b4418482d90da20b23f5c86d0fd5212643f8848908321fc42047f990fe1fe2415c89310551ede43187b68f3b218c3ce478590e61e123bfc8850efd175642d85d490a321542ea484f90a61752405c8510ba9202642785d487db202c1f6475b90120fb2003c75b000d1db63b680068ebb1d7400340e983aa03a20dfc1cf037d1fde3a987f68f1f1d543c74b2b8eae479a402c1dd10091e560ee879481cf07540734b27804e445a58fc04d240d2c7651f911481fb077407e40f783ba03da07dc1dd01f503e60ee80f8835707640d541a983b206a20e5c1d70395071e0eb81c68cf31d6433c417783b605da0b8c1db02e105ce0ed81728dbf1d5c36f47478ea61d1a36ec7570db91b6e3ab86da8db31d5c36c41c983ae07223a2c7530e891d0e3a987428e831d4c3a0473f8ea61cfa391c7550e450d5e03c83568f8b07743e240a3876a028a406c7d11b450c3e1f685d5061e2032401c80307d92c6e1f6880f10192c2e30986ac960f17fc249802308752c1603b80ed01512c0e8988aff899a2bee22e917695ef116c578d19d099d12862808563094200148b744a18a02158c88f449b852a0a4483142c58942176c24d42bf857e0fcc162481d80d62072577c07b0552008406b4ae98d0a17ea118c07b04612b8634485fa95af009464e48278dde3a9c41343578c460d5a557c32d18252a8e242916e8ecb1d940034a65855200841074933965e37ea498c68710e9248e02787590eaa248a492c7550ea62c1a491cbcf0dca30b2444c68d10eb188c2fd482380f6035a3e8c6230fa11f6e03d82508fa301342fd86810c9d1e3606d80bc8c9f45446b9440b8ace133216bc567099d07f652b81f2828721343c6409f8a0e1082049c56721cd013604f81430126044402681fd001d01360a18111013e024c2048405009a08ac04dc01d001d013616b809b065a102c04d82d7113e17742f780af0099102e16b88230816026c05782d70bba17bc026c49f013602bc16b83f708120b0c0a18111013e024c202822b001e01345ab440b85ae102404f8405081628fc112912b1bf5102e205809b015e024c2fa82d707ee10241618a65049e17742f7849f0286044404f87590eae1014112822b04d603e40078467009a193c05889130c2e248a327caad0c2e2a8a233caaf0162249216bc1430222027c2fb85f50eb21d54204840507ee18042fe864f044a0d3418381df0c75027e04f86070bba17bc04d80af0c02127c0a1811105ae1f6a04fc40907ee027c04d80af0576050c04981110fa217fc44f84668fa310241fb809f0136) (ReplayFast.packedGroup 6 0x101630f804d0d0217ea1ffc1b5017d0e7e3f2823a869f013441f432d852a07ba17dc01d087102761cf804d10ea02720a3c62304e201e41274141a3f2202a04ec04d02821d5c3a9839f0d8e10141a78147009a050486c839f0bf6188404e85eb0e4e27e204ec141069e43dc3ab804d0ea60e7c363814721b217ec310832d05f619ac1ff802306560a3c8778db3021a442404e42fb87d61c9c5e94141828e0e7c02685fb0c4243dc3ab8753028214d458f86c5068613e42f285dd0ae2297c17d89f8884f44ac6be42fb85f637bc8958d6a85f70c8c3ab87550ac60bec6968d4521de1a642f58b8305de1b945a742fb8212133c41990f305f607c41ffcc691b310bee3ac87570c2629c20a0d0f71266051c1cf804d0bf6188452f8141080a297c19187570ea60ffc6d98e0b00ea1c9c027864f0c16183443b9119181a449c618845b084e2be417d8bee87ff1d5c3aa87530bca177434c887d22560bbc2b88d6b1afa158c39387e70c1631520a0c0090646051c1cf804d0bf618841ff8473223210dc22584050282182c317840f009e48142f743ff86460e7c02685fb0c420ffc22e814707d20c8c1cf804d0bf6188420281418eb21d543208061001a1a9c6d98e0b1ae61c9c13e89030c9e050443890ff16f51a9e3ab87550d3244ac8688b951af90ffe0308457104221bc1ff840596a6381a1ffc409080a0ffc1fb864f0e4e220a327c04f0c161aaa217c07508ad0e7e340834f085e28fc3aa87590bf218e422e863b028e01342388ddf198201a422b881f2286193c6cc90d90d4e00a421c86bb073d1a9e660825508ba112c646801123e60252327c28f0c2f193c6d945ef8e4e382a2f5c7570ea62e2c0278409080a17ba217c68b085e17aa2f7c6190c2e2b7c6a08b608bd71d4c2f285dd0d021a342b88ae7170910be34586811c160d3c3438681085d11d64ca813115110cb6204840507fe0fdc670832d0fc110be3938e0687d736ec3938db6873f0d042f585dd0d1a14a21a7d0f712650cb6148828f19b909763c0881a835f0f1c11b41478bde43dc2ee84970fa201343ac87570eaa10241ff81471b4e376c0d78cb100ce097431d825505020cb458e8d89051e08dc3ee90f303de184c3078b86865b36fc2f785eb19021144221891a85170bbc0f3425d828e43dc6ed85ef0bba125c12e8c2b123509760a3825d0c5e103c9028dde84bb1f440a385f91b4e06bc658806721ee376c6df85ef0bba125c02687590eae1d543a985eb0c820954209843d08a209745ae8d89051e2b6c11b91190fba4404879841f03e613e435386c51bc509763ac87550c8246cc5e48dde835f43dc3e881471bb6369c6df85ef0bba125c3ac87550bd611c431c84130c4211446f3913d19d2203c1488b4c828f43dc3e987d10bde177424b804d028e33c41968807035e2d7444f8ada835f43dc19687d11b5e17bc2ee84971002380c587834f113d051e0a3800d001243dc3e98dc70fa236bc2f785dd092e1d5c3aa87490bca0ffc0579109197206c40d7802d0516097402980551ade24143ef88ff1c0628f45108577124a284c5f08be3133e244423d84750b1e06742a083ea84bb36bc02687590eae17942ee8b5d1b221f7c47f8a3d144215dc12e8bde85171f4487b804d051636445ae834f843235ba145cdaf0eb21d5c2f285dd0fbe23fc51e8a210aee2f7c5f08617177d06be87b87d300121f446e385ef0bba125c02685eb081210141fb8451190e03f422180d5038e06bc1158341041d06be6d7804d0eb2082c6c890fb0fbe23fc5808a2110cd051e87b87d31b8e1f446d785ef0bba125c3ac85eb035e0d3c00b90fd003e00842288c8715a20e7c6c890fb085e051c221828b160211d48de8791101b21ac452434fa1ee17bc2ee84970fa233c419688070036227c5ab834f15b5201e6788dc70bde17ac2048451190e03ec209844308e2244c06d8cb8835f43dc3e9880719e21f446d785ef0bba125c40081ae900f17bc87b85dd092e201a400c04d0c4220fc6fd47d38fa628fc23e880d0fa243dc2f285dd07fe0fdc40091eb0aee0e442b4837f169d20060268621107e372a3e9c5ef0bd643dc2ee8497223a246c22887d1009a1d643aa840907fe44bc49186210c7218ec23882810bf61a243418525168e200414787d3163b08645ae4923a25e17bc87b85dd092e1f4458e8dbb0eae1d4c4914b1d8bde43dc2ee8497225e17ac88e891b08a21f443ab8753163a3254491c923009e182c618492387fe0fdc323839112452c761478b1d009a1d642f285dd16ba367c4818d990c8e1b8c43e8571184532560168c94a25f17bc87b85dd092e1d643ab8b6b0c162db25a6c75516de1d4c5b883ff07ee1b941c88b4c992b36ec64a828f1b3e08646be511d8bde43dc2ee84971855446651f87590eae1d4c5c38645171530ae3ac87570c1a18445c38a3f1855445e310883e96bb006c105491b8eb21d4c48d8a3f16ba19145b0511580ce08da87ec00b244143ee64382131b2143de02687590ea6187c332485186d21b721f5c1d510a2213c3c987ad01d20fac0b540f7801203e407b82e900b9169e2f085d90a9e15242d350e58b2215da86cc029041d3a9e15f82c100520b741064e0d87c207226ffc05506e205da6fbcaeb083937ce184830706ee0c8c87b4deb81ae033c6ebc2df01f9374e17881e09b9f))))) (q (q (q (ReplayFast.packedGroup 6 0x7742388c52a33307740ec80a6a31746648c5444583ae076c0878444840b01cc8cf81dd03b201840328205195d467e03980711b492ba62fe8ae8a33301d40338caea31732a40348da4a313100c203822d003608928c2c5ed0bbe1814303852ca2fb1a04183517b816233528b8c1dd03b6084401c805f18cd45ae23980cea2bb1bec3a2515b86ce0832694c36b06c608323f2c5f5044210341348d2904a103562c885bb0fc9034e069800901a9455602b805d098220128a8c8e1025e22e28a7cd87065634da89ec47f173514be1b181e48a5714bc2ec852aa2731514292513789561614427495986ca2562899c01902b9072e088868d03960c2c897d1d107ae072428b912e83971a3408883dd03960724897c5c109b9102e085840aa25717e42fa820f041a0c1c18583d505ba0dac18c840ca23b152c2a18438a2330be40f350fd8bae178c24e50fb84f609d4206478f87661e3a87bc2e10cb235cc5a64aaf804218045574fd38c0a3f4a877c5470db143660128347041d434628184ca9c170b940f14e078c02006c10c804f163a2d9c0f282b51bf60132701c4c101f537ee00d8dfb06da07926fdc0570f2a02726f7c3e50b9a07226f3c2a708192476135891c9bc709b431e491d849e094448e8dae9bbf16fc37e87429bb715442a684149b9717241ef8742948b16ec2f9854514891dc63b885c3082a150c2f94c5d8b7631726e3c4bd01f936fe136863e9b77171c7064daf84d60fdc6c88daf03cd303e2b18c0e9b67094412781e303ce367c1d38db29b5f0e9c6d74db78c4e093a6d9c3d51b5f0b742064dab88ba02426d3c59d0361367e0f3836b03c5366611081e49b2309ac1fb836b03cd3626005801f1836136c2a1852c9afb1eec4144b4d80522d326b9c4bf0cf135be1d98b469ad708646a24d5d8042180415b820e9a8b078c1d781e49a6b148c0ac4d2d805210ea59fc62304d20fec0f383b3167d34a61d381e699e3158c2674ce989621272670c3b103cd33762a386de998317243a24cb987560292658c37102a5325600d821d040d323630390d8990f05840234af78ac62bda618c07b055200843138601186208c2640c2530752093a634c29b05d60b9c1058009049d31762a2879e98ab120c22d48618d522182629c2710cd530c6105824f07a630ae1b28c00984b094c600824e83970f740a785c70395308e162802907ba172c162849d0396181c259814f087130362418c0788b646b405f4c0185c60ea42064bef8ad21bba5f6c4bf08a12fa610582070bea0f4c1294b8780422e1a5eccd2718e22f260ee81db00362f225e9c19d1a091a9e0eb81db0d4d2f2610c8056972b07740eb8b8697170e3c2ba4b87855203320adc60302b52e16195896a970707740eb81b511c12dee0ee81d703b6268c45c80b312bd2d8634684d896bb0ecc318878f082d2d5e31d863d07662d4e2cf87228cb312d432c82e10cf12d363038436968f17d459fc63f0c762cf625d8678963f171c0e24b0f827e10843d3881a9603150c2e185f295f31bf41854ae78d160c2256fc31b06092b6e3b481f095a301dc0768b05014e2a7e1da894c9513151c36e4a718a8613442944a5f875e0ea4626852894b7043c28e868509b129661b986de947b171451e4a4381aa28fe2e3814f07ba071a51ec3df0d821d0a510c55506ea05da50cc2ed01f927e62a2855302b127163408319060924f62aa81728c5718ac2fd89338caa19e20adc0270a4610ea0abc1570016056a492c68323b5248e2388412923b01e412783d504a1246e2c9859909b5241605580a705ca03ea026c04d1ab9240e0268bd891ff013462e48a5809a30923cfc04d0f3d1dc60268770898f013426345f3809a17ca206c04d0819227e33c82e11107099c127487d809a093c105820f04ce0d9420646bb8d762b12438c17f143121ae2dc83d11485219e1e8872e903f16e41e8830e901f27440978944900f2714098893c90031a0c4c247d180e61f423fdca1f154e05f45e247e7937e296c0c38a588fcb13442b947df816602c41f547d381da01623e1c7930f851f462828b368f231074431842e8eb30dfc11d47578ad245c23aac5070656173a3a9ca4915ca04c44b54749887a107235dcbe302fa28e2355c56906fe326a353c34102a519ae03c80a88c9f1594266462f8052083230bc1b30506035a1c9c1b500d606641c9813e8bdf1c9c62845eb980e02fa2f2c6e3153d177621e853588fe46248f64427805210e2204c073167d0fde13581e2813b006c10c805c809f08640f1404d8fa2013c04e804d23610d3e2398b54813b013c04e840907ee187c69482bc809f1d543a985e50bba14d4262804f0c420d3c33e91de869f0d3c29a804f084e188430b442780ea188404e82830eb21d5431d863904aa117411b87e3224e159489843eb80ea0faa027c04f1c16013c2134535809e24741a785351bde188404e82830eb21d543a9867d242a18e4381870104aa08f422e85571b5644c403a8c008a6b18840268ae0869f013c6f38621069e377a22bc2111a69101630f85fa87d7300422b404f87d608bc3708b3d0ff6013c29a87e70c16101229ac7590eae1d5457c86e317d2182c5f6404f8dc20fac117804e87d71f441f544058eae1d5462986e517c10fae3708db3080a36bc1f5804f809e2cf43fd860b0eae1d4c62a8af917dd) (ReplayFast.packedGroup 6 0x1cbc3f483cf0952298c32c8a928233195c90981d703b2047c101893f023205fc2c1835f04b60de43fd86e30e1e2254420837b152a14f40db437b83ae1a4c53a81151a450de60eb9213040604640bf893f0d1e2a5408b837a8233080c49f921303ae07641af825b06f21a3c3488a1113fe04641bdcd230ad2343a1bcc1d703b2271c1e885ad0bda100c3fd86e30b020de43874203a42617b420181d703b2061c0c7835f04b61ba42d583c5040627641cc871106f3223c2c6872d0d421b72101c1d703b6076449b868f0d22273c4e181191a45047e2f684030dba047c30786450ea2258432b921303ba075c0e681d906f205f41cb88e3077e0b641af825b06f621c43478691156e29ec08b835904050dee0eb81d9242605f41af825b077e0e5c3508961039a0dec35d8ac50e2e223c44d858d16361cb41aa85b1150e1ae455c437b83ae1a3c55b81171a450de632b86a1023e183c322875112c2484c20181dd03ae07641fe840707ea23344e9835f05b20f0c12d85b906f61cb445088a9225247e4359839506f227ac1368db88d6707340ec8711163628e41ac869114010dee0eb81d924260d7c12d89d3078625840e6837b10e21a3c3488a2b14020d6408c82028c1f183c32b464583ae076451a817d1581047e32b811f17be183e3c18776823f17b420186dd03ba244425781d7152e076432b921306be096c2dc86b30d4219ec499860f0c1a2bcc5df811f0bea188c32287bd101a19c2322c1d703b2096c2ef85f1080e0fd43238645169e2f3415e849703ea108c367411f8cae19ec499811f03ae2a5c0ec8a1302f605e40ee891103b6267c90985fb0c061ad435b8bd702ae48440988d371a6634fc64f847d010237da3c1c5f1080e1b0633d89330cf1047e0eb81d90cae484c1af825b023e1b021afc5df07ea1d143a186b10c3e0d7a08fc1d91426100c1fe840707ea1a3c3488bd5171e047c3d946c1880617b435d86dd03b2284c2c783a50e2e223c2c6889b03ae2a5c2dc8c610d66077448881db133e100c0e685f1080e1a843de86430cf22f7c16c860f0c8e2c6c5798b4f06aa08940fa86c08d7b280c5f046bb83ae076435d46578d7a38246b886570f0615a46ee46579c120ff42f387230bbe075c0ec83f506fe21c46d8825b0c4609b412687450cae18ea3c1cd71080617b436f86bd1c120ff42f387230bbe07740eb81d90be2101c1fa81db1426267c4888be317c20e942c7860b0a820d8438b8bdf112a19e40e1861f0daa48443508cbd0e860214043825b166a18d43c146bd8f5e37b42ef86bd07ea1884345870b0e8e17ec2ff8b970aca37723d7c5df0d7a0fd4310868b0e161d1c3928e05194204443d785fb0646306c6ca85ff09f23724357887710f233148c3841f0c2a07c25cbcded1c0a17b42ef81d703b237242928501145e2f5c0be8ab894fb101c1fa8251049a01ec1614a3784da0932501c1d703b228da360c1d703b22e5c53e817f14051af63da87331bf2188434181d703b617ec30186bd0d7e37240ab8d431bba11f48c286c11bd946162818b3697cf18142fd4af18d1a17ea490c1dd03ae2aac49080b116d12a6e2fe835e942f1a148e749338c3e476a398c61f0e61219e20383f50576180416047c38be2101c499467185b219c23d7c111194217ec26e834123091b9e39386ae8dcb1f0c07545e595e21162187c48305220faa0dec1bd0dce1b9456341bd8bca2a5a0ddd1f90e2906de08b84e8834716e443340e7836e12bc16c830f07da06840d184d30f5e039c0da8166836f0b640de81bb036e0fb426987af17cd1ace0eb8a9703b20f441e4825b0d662e5a1dfc1d703b20efc1e28a870d66096a3bbc5ed08061b72359c5ed08061acc36e46c182220c2c360877692ab075c0ec8a9b02fe285a3fdc1d703b21fea49fc1d703b2076c49f817f12a92f9e073819d02cd28de51b817d15852b160be858f158925860eb81d903b625840be8946953b04bc1aa8be7037d21c60eb81d90dd21b9435d46e383ae076437187fb90e22a723c1c1d703b21e0c3fd52358c4a18048d851d786c60d325f8c47d082a105c21e845d23ae2fc2919c10302163e22918c59712992a7e2cb8a9ea45f0e0c184800d04a12f0e0368bc2a45b0db4915c54f02ed48a6154820aa44f189c333522585221932911c5c7038d48861b786930dbd487e17280fca43b13cc27a85f2a437189c1588252a43301c43b64b3780e62cda603c483052a301a90bc439096610ea90ac003036a04e23dac6830c421c2a2f5c5eb04750b5e16b85670f69484e310867d0e321c22329c653096a19e2908c27d236e11c431e8b5d0c7d0bee22582faa41f120c69e520d9052116a905c5cd0e85481e2c9841509722912902c31b0d021a72901c2ad053a10328fec30906c60c2a615c3d303ce30ac0f2475780e611f43ab90f0960312c4344891b0d12306c58084daa3f70e2c19f8ca0a3ef04142b184cd10961bb28fac5050bdd47ce0ee81d9014e32b28f8c06b00ca325a5d6c1dd03ae101c1fa80d3019e008415e4abb83ae076c5d68abb025e26ca5d8c1d703b62ec455f812f136d47ae27c8154a3cf054c0ab80270a49478e00f80cea3bf14042818d46a20b07740eb910492df25bc0988a4ca3ab07740ed8056a3a310f402c51bd83ba076405251a7a34e01d40378cdea34f36940368ce698a7)) (q (ReplayFast.packedGroup 6 0xd0c5324a1386861b2a508c503084128361478d4c94171e8c8174a0387c2071a500c565101a20ec26449ff8a06107a4f5c2ab041d154e0b781730aa6016a2d0c0a5015216844a647f3881a1fcc2f6852693cf16f487249e389f216c24ebc0a516fa02aa4eac36f0dbd274e08489cf8a0645ba4e4c34304111e5e0e7879693870f6c2bc49bb86420e3c1b18578933f0f6c02649898a3e12724b0c3d3081925561e983d51919254637b83ad0e45251e01283371962083249fc3d5041d24f62068339043a0832492c7230c81238e4718a79025e2622488c36702e5238e09b813312a1235e1f18744918b12642de85c3045109fe13f8277081921e60888878910315944dd487f86ee0d5a43ec56508b121ee08490d090f30d0c183487186820dea436d127224921ae0888306905b0dfc876482b86ee158240fc38f06ad20360398c569007057c02347fb871e15823f6c55704511fae2b2807322811f9e0398107105d133641b84cc8f67188c43e47af851e37ca3d5c06f10d91e5e3a5881e8f07074c54e411f8a7a047a3bbc06f227917ae03685ea8eeb008c6c4462b85c218aa3b9c1cf10d51d6e10c8dfa8e9f2f2470342d782160b5a397c3d51b5d0e4e08383928e23040460946e980de2eca1dfc4b1077d046632181188a5f0d9429741b980ea06e2371c62512491b561538be88ce3188c51b44af895e19c235ec021245108a63468774844f08a420082268d77043c87c46b38d0a47ea353cc311ab91a462dd8a708d1f01ec5ca4659821a1a9a32bc07b170d19163408ade86b700741ad46138b1e1dca16cc02505b10b3608682cc834b0f640d2460f8a9a48822eac07b2435111601384448b63181c69645ad87ca482a213c607084d16ae2a88a588b17130c50c458382222d821bac375127916061ec8dde8af7154c6ff45798d1a32822b0c68d1899156e2ab84f909b91506340831b15be0ddc43f44ab84da079a232c20d041e085c10a8de688c70dc40b943c5896e03e21e1c31f03c10efe2598412873b121414a8b5487330e0c901437b821a0c1a1bcc57b0bae15e21b0c601004a0a8c107435f8a0e107a16cc6050696083a166c687068a0c1a12fc6810d35096e2ca872284070b6c15d41bd83d605a4197877b0f51069637e85bf0e8905ae2f684030be2101c1158d2d08a1047e08b816b09d21fb43d540e98baa1e5c074411983d2075c0ec840707ea02bc14a82c31381039e3418d0681cb07740eb81cd03b2076c32b92130232047c35e874f0406097c54b899f122206f42a0825b0b72039c1d0839d034a067c1d28b35171e2f8c34a863717aa2f14072913681cf047c0eb825f152e076432b9213037a096c1e881190d7a076c4cf836103ba2444101874f039a039c59a82d3010a4692073c11f04be07340eb8a9703ba244410181db133e046435e874f06c2076432b9213037a096c1e8854101ce2f7c2dc86330c6a1aec5e2858f0e2e12ac0a0425f8406046408f86bd0e9e195c90981dd03ae07340ec85f1080e25840be839706c2238c0de825b078a182c322825f0d7621c45628773111e226c33c858d1636190c166872f14de16d432c8aaa84bf047c0e681190d7a080c1cb896106c207740eb817d11c6076432b9213037a096c1e2860b0c8a1d3c3188633154e1f9c056808705a6331c3ad837f0fd6097a101c119023e1af40ec8a1304060e541cc89eb147218cc30586448407080c0eb81d9023e274c32b9213037a096c2dc8a130786046435e81db128e0d842a081dd119a1d3c0e6837905a60b641af89eb0c8a1aec31a8711143e47e4255858b10150de63a781cd0be2101c401858d0e5e182c32183788407076432b811f1426046435e85f1080e1a04101860b06f319e4322435f83b207744668a1305a60b644f586330c89080e30f811f03b2284c0eb8657242606f412d887102321af420184070bf61804309860b13c619140db8224837b177c1fa8202823f195c90985df03ae07641fa811f037a1ba412d82038e8a1d0c0e1c67b126506f608f818703ae076c0ec818f126e04644eb854103ba22f432b9213039a06f44e584ab0386276420181d703b20ff420383f50c1644a40db89d4838715fc3a7835f112e226441687e90abe118a0dec1d703b2275c305861113aa080c4e4411f8232195c909811f037a070a1afc5810e1d070e0ec8955038628343058611142a282c101c40f0c62379434b85650cfe37d20e1c1d703b2271c2d681dd118a24fc2a0874f080607341fe840707ea12ac2bf87e911321c3c30587fb225206dc50a41bd83ae076408f89c70b5a0774462893f023225542a0874f039a15a42ad81bd141a12ac405882b08c506f62ad81d703b2047c4e385ad03ba231449f811912aa15043a781cd037a21ec44091f90fd212bc50a86310c6a1fec4f38716837b047c49f811912aa0d842a086572426177c0eb81d907ea1b54350860b0e86285412d86310dc5047e49f811912aa15043a781dd03ae07340bf858311ae047c3fd81bd0ad215840e18a910c62182c54c41c38956021c405882b08c906f632b92130806075c1fe840707ea182c8948a99036f18cc5ae81e6823f075c0ee817f11ae160c49f811912aa0d842a0874f0cae484c2ef81cd03b217c420383f5074a1c5c44788951132182c2c681c315321b5433c86a10c861d0c12d81bd0b56) (q (ReplayFast.packedGroup 6 0x4ab619d8206a27b0bac0f15091a12215a483e508ba27a422c2b4907aa27b159c89e52ab8d1a4aa608884da8f63342c3d891489b7f188c6df52a78b2615da952c31b03c1296e0888a5aa5471a1c2918603068a1b3a52dca5b0a3a0d141669283a26648b40ab4947866204340128947252a4a0a950cb470bf54a7e34383430c0a1b3a56bc10d15ad475e2bc91d70ac14a76410929b90ba2f4294ccf3b252f06d47f0529586660db40a95293821a071a948c56115ce0de2947c57906161a2c1bc528d87ba0c2a8e3c269238d49f610a927c95bf033456f80d090d71a34435528b8c46094a944c021040d4a1e2618678a50b1a1c18541b18b4606c2941c5f706f522a6343868b0e811ff63fe88a8a50300941a082068fe31fc44544f138d0e3c4a93fc389071e1d0a93ec26503c549ee005868106360c1c93ccc2b061149de33f800b18ba136293ac67f09b51b662a886d8a4e719f434e86970aa20dbc36e412582c2004c0925271804e14440bb8152876f18f431c83b70b361c8a937c67f09e21362936c4431bed317662e8414a4d70364048519d90aa467443e4c5d882e317426d52698b7a17ca928c28d05224212605c56717c11e3614a878c927b181449e478387921e0a3f2c21f0fc91c4e2db8712980f042c60544658bee11925e2c01317892e560378b94948717fc521411f8b12047a3bac06f180d18ae3448774897f12fc31547738e961dca58ec01b1639321e0098c868eb710043ad5207a40e105a071c74d01c50ce603d8338986318149284a158c0a285250fc023186127ae30089ea90f31a1443c46a78c52287a347c6a700421a3a32cc0250cb1499e01091eea4cb006c29d526385561804105429f853e1032930c5d90ae5497e38c8700a43709b490d4c258f3a048a19cc60500420aa434783391849247603c891c97ab01e45ea525d8c4608c2612c6bd0552494461251e58e32479292dc10d1fb5162e2c580d0a4b31c6431d525788fa34928b3c4cb22ce107a910c67d2441495619588308c370a3c0f7861b0c9908d60f281e70422095411a81eea4a7188c816525186920acc107524f80d23b8a4e7c56308fa273a5f3c43d13fd2d46039883716f91bbe5a886ee8cf719ec5f341ad80e206b2926c567217506360c6918e8dd71c9c37552438a0a490a925c5652249492618d81e685af06d416b524785d203ea922c5c50e7d490e195920ea48313f4265523f8bee1c649098703168e0fcc3fb523d8e4e0e7a91dc31b236d48e61418758a43717d4127829d168d1e9634c8d992435063628287a5107233f40c684cea46f0ba4112522985221d62911c769229515ae2b58d0a9a5b1c646969212a4431c6434e521b8a9a1b72907c5630dce2f7c267520d82c204f2379c6f30c7d482e2b980e4a40709b40f151fb8bce15d28e7c1b5033136ce3118db298171594605887ca38b003413e8a4700a602a28d2c2910475464e03a845a9b6700341368db2a2db01bc9075141a2a6102a89ec565210544de5ab81e68eb301c43ac512986fe324288fc5c50e892b863128ae094df002c53750f9821a3dca7a0c06b036a3d043b250d18646055a53ac06d14e92f8603581b517c21d925e6cbcd0d893dfe0868f709e8344d409f4ebb8d521b9a748c10d1fad2c765e48b1c9c1301d40378f409c0f01bc0348e909bff409c33d902483ef1ef40df81f7115137ee0868f7e9bcf0a3c8c787d90fc6379a6a6c10d1eed2f565ea8d4c9be70c8c2a04ded851e379e11b8bb703dd377e13581e69b731a2c8e24daf8ad211624c2c68b13092c766b58b1d0432013c10681e505b60f6c694840c9b130cac0f84d719a5201326a6c627123934b63808cc187b21d1a5eac26b237905360a68bd499731a7434b836f1511119600582ff223209a4232481d89062072658c071232243b2400c603100132860868f6e98c30444804414d8016124c1588b07029a208a62bc295017d06a61d581a8903b0a4440e4c4d8a3210ea196c76906591246248848b0be530c628f84910875304e2b2883b1052215427c843b08e644925f4c7d903e524f614d893c97c703640cd80a6927b0a9c49e4aaf8fb207c253ad18f14e929c61488d4c94872c1c24982b71aba2abc5f18a7114852f8e5838493056e35745578a4300a610da5f0c7b703312f7e41c8876947f002c0068b07056e35742498a3f01ad2f56005800d0926175458382b101ae0f5c9114bcd8d960f7c660450f8a1e10e25e2c44302c2084c0234bbf842607ba43ec07310f92d560888b54969f04445a74bb380e611fc51c920c86d30da436f4b9787ae071a5cac47f223d2e3e22e8b04970f0ac400580ff001a094c411837723252df6281885496c311fc40e4b5d99721682575caeb13fd2d560868fdc969f04347bc4ac58422057c5624b35821a3fe2579c111021a3aea56fc5cb038d2b1621e805c9583043474e4ab793fe459c43d4aa783520eac1da8250953b018c8c740bba30202ea3e9c54b0a9e1f4a54cc22b03c12a5e242829510392a5614191c920a92a4687981f094f7121414881b50bd529e60da8fdc94eb1f8c5e14a7185d228aa537c0ed00ad299610c8aae94c745b42654a3980d61db219cc339041d28de10880569457082c107836504592866076800b1431287e1c78250899b159403984cc94331f4c231c46300b5154e2a98056942b) (ReplayFast.packedGroup 6 0xfd4506868d029217ec310839115cd0526506868d10ce09540a4816b120200340ad81dd03ae101c1fa8643057a034c1fe807710de100c2fa8603085a194c990834d045213641bb83910dee21ac2ab84df0c720c3418d845d146e06e46ee4a379a121ec46544a0d82b607740eb840707ea190c15e80d307fa17b42ef85e70ae603941c8868b0c4217ec30184251a5a14fa437c5df03ae0ff42f383f503b611140aa81530ae610b407282fd0da3341c1c8415b9202018400682550292219c0b586430bbe075c2f881db093a337c66d8ccb051e08cc11b8ccf0fba1f8c222815b02aa054c437883919d633dc27c8323020a132c35684df0da2097c679490184aa05240b5840707ea190c15e81dd03ae03348d38cdf19b6332c1199201199d08ce14782370fba43cc3f181dd03b62d7c95f8a3718d505ae00e8027004631ac66791a719be336c6658101002628320a4c40707ea190c15e886704aa17b42ef85f10bce02bc24e81490c061a1c5a1816b12420394480837704660c8c2fd86fb0d8e2d2c21b84150016332427b4b4b8806101c6a08d1d260505ae343860310ce1464219843b045200742fd816b0df2347498186c4968705242ef85e70db614642bb82288db70fd42ef83fd0bce4c3a0a4c5f10c86101c36d867902912b9e2bb80e48db7177c2f88643015e127420383f5057a09540eb81db004e1114086815306461b6c2b8837712422404119cad9015e469c56981f30faa43fc1198da50aca36a2569cd870aca362a490c5df0bce15ca2b8c5df0bce039457385708db70c8c56c80af234e219c12a81dd03b6077c02b8ad3046e1f743f190f3224e0bbc8a580e51b0e155c62a414987ea177c321874715b217c4057849d080e0af443382550bda100c0ee81d703b2076c1a6814912fe23ec4f98a6916e22d0c0978d372626351c22e80870d4a1c9c64f8b6d1a9624846ce86da95b3100c1fe840707ea4cca569c5df0be2190c057849d080e0fd415e840307fa369463c87e109060a54569486784aa177c20181dd03ae07641fe85f1080e0fd40ed8281265a248449180a7001201dc98e93110c4217ec4338df92662088c99a84290c0617fc21281550cf21d1c66a8d6d266617b420186dd15b2052620183f5069a07740eb8483029237848a78b4aa66b17b42f88450a6670a4414a87e095a707740ed897f11f600e456953318bda17c468984509bf307740ec80a700ee4c7431093110bf601840048923087a100c2f8840703b6112c02b82250c0219e496d87190c0237e46799331090a4cbc6de5331a66210746e45331902a43fc9988bf91b494cc640a916321fe116c2ab80e506ee08e46d8492183ba076400680a6920307740eb890112414cbe23e848319c54c5e98b845aa63b177c2f3857726394cb620383fd265711c4140520b88e64412120c5df0bce090490553298206041c67f51d58806101c11291d4a64f041c69351e383ba075c8f14be1820e2f82992c107021615e469d53238426353a605c109181515f60ee81d70af94c868eb860323614c7e1158d1ca63b03941fe83f5072146468c881aca637362c6d48cb11bd123de47b889119fd23de44881051a75224608481011a2915f62be889111ee02dc46c489183ba075c44853198bbe07740eb85f10042033406782b7092d4c5e11c93158aae0ddc07253139a7e34bc1878ccea623177c1fe85e707ea1a2c346930f8ae20e44072530d819a034c0118496a6174c2c6e28ce3061e3682985c40303ae0ff420383f503b64c246d687e119be34bc24182950dd225fc0988a68a6134c246778cdb051e11f41f5530988fe0c3c1f5828d1b1d34d60138d34a60f1a1c183530585c608aa981cddb0b5627540f2530187b20e4297fc68119914bf62cc84f6a5f7085c18981e4a5f3376c36e41fb8bee07ec18351af8c0a46ba705d2ed041e0f84206425f8636097a10fc21f1c16017a946c68d02220f5c94652e9a5d205ca97bc1e51802079a97ac5bf0451272630289c8a5e708a495585430b8614b2978c60506864bb266ed2810412082c1a180290a592a263468111151221e4307831b19ba160a544c6dd1512153426c52ef841e006c11652ed841a0b7410747f78e8e1fdc2e28228a5d70db443552e98a92153c26c50e38d0e438c94f854713a94ace01292b281fb0ba407e4f499e8a3d2423e8f42a5cf077c34e459b8a86166c2f943dd87ba05640e252e587661c8a949d293038e0724971c01f02b146863a291a10e854b863788742a5bf00640a9524d870a2b9a85ad2df249a42d296fc5650ad2430296ec2df0cd14b6e2fa8638a5b30b9414052d787a60d32945c3db07a64a2a96ac4bd0c794b4e25e8412a5a312f420852cf80f209ac125426584ca4b3610f81e2955f2a7455752798d020c6c93c52cb88d2104a964c50509954b1e3038b1c90f721ec5e789fe89df13bc93a52c580ce00543ae52c38426110c3aa496186c62582960c10b231d4afe14781eea57b187c33a8b56933f0d8c353899f23914aee38c862124261c0c2df85910ae54ae615a90d8a56f0d2c012820c829b01ec0a6800ea56b1a0418452b390e20d042fb820ca56304443468ba10e220c8c3ce8307061a04928e7c06b020e473a14fc2af053d31a6313860118d219921a8c3510ad2159c8224c23858a308c2e58e0d19194abe5ac85032081)))) (q (q (ReplayFast.packedGroup 6 0xfd415e85df0be2125c0eb81d903b636946d68da11a5e342423f8ad9020227cc4bf8a69022604c45cd43eb83ae076c0a98155064613e41e08dad073a36821e0cbc3072f43d4418416b83ba075c2ef85f1092e101c1fa82bd01a6338c6778cdf19ce336c997828f02d6080c8d5430f8dfe4c720b5ccef19be05ac66542878d1a341c98e41bb99de337c3d78cda825705242f685df03ba075c0ed830f025606ec00f876b23c6197c330810d02a605541a28af10a4906ee98e828707ea0ff42038403154205246c18d7f0256467c18782550c4a1a2c2fd8d2b0bfa366c28381bb06ee08e43ee87e322022d7c210920b18ed06ee2ef85e707ea06ec0724287829204ac8cf830f04aa177c2f383f5050e3684699931d0c4a1a2c68683970fc608e41bb80e50ae6476c8eb439783ba075c5af8c7d002e441406686610bf50d3e00a8cac850f0d3c1cb812b002e002c143919f061e177c20185e707ea4c742b986250d1217ec2fe834d07820fac1bb928e87d74c742ab825503ba075c0dc823908ba1f8c893845b08e6034c3e192db0dee4a3a1e0cd2f18f24b0c6da43978256005c0a4830f10ce17b42ef84030be2179c203931d0d1618942fd85fd045611443158d1d0a7d0d3e095830f03ba075c06680cf0cc2197c8b0931c85130a0c1a7428782560c3c0a481dd03ae36f46c3828705120a0c06980cd08e6005c8cf8c7f1a6e343c0808b931036284404f8dd51bc20d6630f8ae8851304ac0a48dbd1b0e0a1c69b8da505121f743f190f303de0844687919f03ba076c5af8c7f002e015a144c255040a08da143cda504aa07740eb876b23c60a0c23982030fba467c11b420383ae076c88090f3084207cc27c90d08377475c2b9412b8256339c0dd8d87051a469c12a82370256339c0dd8d87051a05246de83f504061f7488090f3106207bc1088287042631fa143c1dd03ae076c02f8057087a006420f8d37028b04cc09b894e825706ec0a485df0be212641fa8203234e219c095814508ba466464b91a704aa0a1c072837704721f8c5e38cca850f177c2f38573183a33ca0a2c86702920c3c8d383f50406177c2f88499037604ac12a85e7028a155c22c81b910520ddc98e85730c4a1a242fd8111001e17f466591d702062e4c00c8c6a828b469c12a80e506ee08e43f19127234e17b42ef931d0d16189443e8ccb19d6040c114918f0bf6004c2fe8c6b23fe14b2095c25503ba075c0ec81db028a11fc6c18bc3051a1f8c893828711aa2304457812b02fe44c2095c2550bda17c422e9199195a022c53a841301fe04ac228800f003234ca143cbc30fc6449c146847f03ae07640ed875f01662704143845908ba021c8f94287830629d40898d0c828b0954144829308ce05141f5842f0fbe0e5c1e0828d050e20848b18d8322020d6404081810ec10d660eb81db0ebe107463181dd03ae07340ed843d007612b463b80eb00be134c0ef83ed06b229da233c29303b6075c3af825508ba46640438ca7195a2f0c14687dd220243cc3a4429383ae07644f980b113990a2612a81dd03ae076447d88dd11920a346c1828908ba4664653808b082610f420e881b02f21db2144c17d028906ee0a485df0be212641fa8203234e0c3c20181dd03ae07641fe840703b636943f08da119be11fc25781bb11ba22d414480a708ba14d437491ed087a13e409888211a5e43cc0ab832303e2084401f805f18f10a266d0847f03b2077446481db116a075c46e8289052617b42f88ca908ce23e40458413087a11446fb80ff0256003c00c8d2e88cf187c0ec81dd119231942f685df0806075c0e683f50c6e18d449386690cce0e942c785fd0e861b746da86e108ce1c5436986cc837712bc23f86430bbe075c0ec83f503b61d7c05889cd10de32a430f8087154a18dc31a8ab10cd2199c0dd8aac90df11fc0ee81d903b6029c22e85350dd247b421e803b104231e4879805900be00641088d2f026607c2257c47f03ba075c0ec81db12fe23ec53484af014e117429a86e9087a00ec0988c791a5e21a600c8058895f077447d81d913e6190c2ef83f51952187c0438b630c6e18d45b786690cce2dac0ddc3a50b1e17f4257874310d21b840dd430f8292219c12a85df080607740ec83fd0be2101c1fa81db092e0af45d6827d061e36946d687e11b42337c654932f052a27cc47d80db010e31e448091d10a690c3e433827d0bbe17c40a48497175a469c20383f5057a09540ee81d910de0c3c5068dc51b1e33bc65b847f051a2b9a506c30f080e0fd415e81dd03b24cbc5068cdb192e0a3c573c9f3010e23ea506c40707ea0af40ee81d903b62b6411b89f312fe23ec3ee8087220243cc6538cad0e9307bc3a4917090df177c2f8849703ba075c0ed8caf1b7a361c6ec8ce7090a0a544bf88fb14d221bc06d812b01fe31fc8ac8d36861f4c24671830f1b89240620383f5057a177c2f88497080607741fe81db1b4a36b43f08da119be4cbc98582950a6a00644bf88fb007631e2437c1d903b636f46c38ce7090a0a5453a89f312fe044c687414990ce09f498e814904aa100c0ee81d7080e0fd40ed868b1a0e180c2ff82bd1b5a363c68c8cb71bfa00540818a7519de008c06980cd084a10b4006805902aa3214115834d1a7e05841098b84846718dc209416b8466333a0adc6891a0d05262ef83fd0bce) (q (ReplayFast.packedGroup 6 0x5540048019237a31dc65380db0022232446e817917652026222855703ba0764146880910d244c422e8089015a32b2434c821105243cc3b788311922219e19183770af12026102855708fe116c101882088c302542228ce30cb2336c62f810d040a155c09481dd03ae07340ec81db1996040c22f8c97015a11748de9131001220a40aa8153172613e4191857118d5117e0818557033a005490c87610eca20a413c879d2262116c685819508c2117c23d837706fa06fc94887c9061a20248a4853d02410e5e1cb8c908fbf07740eb88eb016629323e1cb951a1d1d0e3a18c6e8f0f035420a474988fe214c88d84548e87004464c4715a37e02f2374c1dd03b621a224fc47d23b104666c18dc50bbe07740ec85f1080e0fd4671849f05860a5408c88c1016627ca32fc1dd03b2036c0ce88c28ae307740ed805700b2084421e85ce893707740ed849b00ad14fe00c8154847b08f48de441b991e147464143eb80260054633428783ae076c1434293802a1db2044c1dd03ae0a4c044830f011a234c05b88f2861f07740eb81d9118202dc45e408983ae076404480b3010e26fa149c30f010e0a4a187c1dd03b223d404688c8846731fc1f58dbc812b0254119860501ce4c72119d31d0466025420d802110ce2f2412a85ed0bbe07740eb85f10d1219640889329019644248cf852d0b0608a42be8d070c42137c2ab830f092e4cc40f280d308260c34100845d0af20ddc51b81b91a6e31fc6f08d0f1b7a141c95842338bbe179c2b9931d012a219c3458bc90bbe0fd42be86210e8e4cc41198700883702542f685df0be2196420d86070a7e14a42d8849d1b721b6a29fc0950836181c014840707ea1a3432f868d022214fc04a886717920c3c11484db09f2137c2788d1b234e04049588c888a7f025420d86070052196443391a704aa2f6469b8d2f19fe004c29f85711af21f8a369c48305222f422b8c255046e08e414183770416077c2b0453f8bda177c29488f70b621db48c7847310521f8c98b441b812a19648d3841b11ee14fc5ec8ccf1a6e33fc6998d3b08fe004c8ef8b9a8a7f219c04a8659083623dc2f685df0a5a17c424c8bc903b215c4315853f18fe31ac6418c6f08fe2dec511811714c514fe31591a70da6343c665847f0a7d1b4e31591a702c22d7c3f18b7b1742337c191854119e518ae28185071be115c663e8ce31b9a34346e081610a0a2dea20dc5ed012a19642ef852d10ce2f2411485570c5631f46de8d331a1a040400985710c02106a315c8670bda025432c85df0a5a08a48d3862b0aae2f2436986e90a0e37846478cf71a3e11fc08080131a791ba604a86591a851b4e2f680950cb2177c29682290aae1b4c6678b951a6d1b4e43385ed012a19642ef852d0b0608a48d385f10932155c26f8bc90cce2dec5ca8c7f02c2343a333cc6b1996198608092b08cbf082c20282c0861f1a34088809510ce077c0fd830f0ac118ae3468111012a219c68e831b256a07ec187c30f0bf515f630084048ae3338c8b68dc48a7f2e0c09d8b9a895f2f24429841f088631fa1f5c5ed0bbe17c420c8443093211442be434f802605ae3bf875c8293125c15e80d282571b8c98e4095812a219c0a4812b001200340ed81dd07d6015c0ef84af11ee15c41bb806104aa05ac6d08d831a1a08d411c828d0fc6338c8c78077069d05ae0a4812b0012003404a886703b607741f5805703be12bc02c843d042205ac29f8d3b1b161d543988df08a7f0fac433812b03b600240ee8057012a052400681df095e23dc2b8837700b210f403082550a7e18ac6978cff046a08e414687e3199e463c03b8015193d18ae281849b06464c44183453f9afe34ac62489fe895f17b42ef81d703b60554166852487d7219c0a480950bda17c42f383eb09ee466a20dcdb926390fb6201840704550fae2018407263d0a1e1a28152812b219c0958061001a00240a482550bda07742f881db0d1a0fb41438d8719ce343c03b8103195e00540ce8bc70ec21f643c2809508ba0fac02b890e87d708440ef8c7b03e10a1e1f6828710ce05ac20185fd0d1a04ac030800d0012052412a81dd03ae0ff420383f503b60fac1a6815509f20c8c2578d7f19b6360c5508077194e2f4c00a853f00ae01640ef843d06120ddc11c87dd0fc644043c387b9083602542298d0a8a7f100c203822b1a3a36521f5c28710ce05ac2fe868d02560034004814904aa17b42ef81dd03ae17c40ed8153060e0c2c29683eb061a077c1bb858309ba01dc02b84df0aae11442098a370a6b11740dc44af8bda100c36e800d0012075c1fa81db069a05542578dc909e2097a269c5ed080607740ec85f1080e076c115845118fa231c4a0803913b912be27c85ed03ba17c40ed849b03ca015c17784511026039224dc40303ba101c0ed8211045647442e743ed815e0fae433812b04fa01f20b5c12b029209540b541af851a36b20b5c00900c205ac00681d703b60fb40aa83eb09f2361c6bf8d8f1b06214c56c81ae87db07740eb85df0be2125c20383f5057a034c004806102d612bc1f6849b09a60a341488d8e89a7018400481dd03ae076c11b897f11f629a43ee9101083a108421e803b02620164638449b880e0fd415e81d903b6371424d8d0d1a6627cc4bf8101022629c2257c4671b7a4cbc6e2446788fe12146ec43ed880e) (ReplayFast.packedGroup 6 0x234a22ac46108aa075c0ed810d061e0c8c0ab84f9083e206c96f8a39020631ba230c45500d619640eb81db061e0c8c0ab84f9083e206c40a87ff1022450c3be807f08060ff420383f50ae228e40818aa108c2340406d8045042207ac05c817903c60954047457180fe0044009846183ba076464c91b51a0111560eb81db021a0c3c1918153003e4b7c6358ccb0026075c0ed810d061e0c8c0a9801f1996040c32c8cdb02ae13e403f81dd03b221348da8cd4861f196422a8d0508c2196422a8d8b061e043400981030ae2336c035882f09f249bc6ca4571821a01fc00f91ee88ab0c3c230810d00fe177c0eb85e703b6115427c81550012007c2b88ceb04520814665801302061d7487988c28ae3076c0eb810d08aa13e40aa830f005a10642f685f10ae2206c20e886f08a2084c3ef4571a30e1efa22ac30f0426173a20dc10317250c3e230841b0832043432c85ed03ae17c40ed853f0ae20c3c0ab92df09f231dc20f881b230e07cc141845108a915c6086865903ae076c2b88c6b18ee0a2600f91eb0511213614491f1105d15c60ed81d7021a00640aa84f90cb201fc06f857119b514fe08685ed0bbe075c0ed85250a7e320a187c10d03ae076c42684f902aa002400c8c6f0cb231dc035810311aa319c5e38015033a1f646fb81f3016a0a0c18748d58cc601fa426c65900fe177c2f3841f1036461c42680090032054463b8229118707cc14191c90aed2136086807f1186003c03c884d11a7319c00a8c6e909b19642b88ca7002a2132461c41f103628e40818c6f109b196424d8d048513043403f81d703b6007c03d82890646054a230c1db03ae04342f684190bbe106c262852502aa007c8f383230cb201fc08588c3109a14042308d9b00d6234c3ae90f30f7d234e0ee81d90022330c8da8d74909b230c08581db03ae04342f684190bbe106c262852502aa007c00491e70646196403f841f102e206c8a986a9230e234c3458629071e4724426828303e6366a461c1db03ae04342f684190bbe106c262852502aa006400491e70646196403f8c77191e140467c88171036454c8c3809303e61e8c649441b821a01fc0eb81db0d420d14343815725be0c2c27c838f1186205c8a988d50836024c64948d583ae296c03f810d1186206c143801f080607740ec83fd080e0fd446a8ceb11ba004465a91b51acd237651c81031a2923560eb81db068a055c27c807f021a1a1c185838f1186205c8a9881b050e007c469c1dd03b2042c0498cfb1472004466391b51af5230e0eb834503b6055c27c841e8f5f460c0f947698ed207ba331c2712379080e241924a81130ac424b407f8cb2230c6a788c31aa6230c101810d011203940eb81db0012054c03f807719aa0c8c1bb839680ff0fd41fe8407080601fc4618ca48407196403f8095021a022407283770cc646f46568ca7195e32a4101910f192d0bf665982bb821615948f0407f8576196403f81db003e230c20181dd080e309a03fc7af05fa0a0c461807f2316022407283771a022f1c88147af9186354a17ec1d703b6043415d801f02a6055427c807f2316230c04480e505de0bf46a981dd03ae034c2398d4f18ea340400881030f5e2e6c6b684931ab10aee4618cd51186354c20388c30806234c32c822307ea0aec0ee8d4f18ea0a3406d821311c9234e461840303ba101c0ed801900ae1964112411982322316686819d1959080e23f828d1922080c3ee48c3812a079c0f1810d011203940eb81db10de0bbc0a9486f8806101c012915690d307740ed885a8f87360c2218c768ed72b7458980b714a906be56c81ae8e93040c8ca446199ee1404671445583ba075c4838b41016229fa119c40307fa101c1fa8d8b1542360c082916e8113177c2f380890ae50736082801523c102260868659040a075c0ed8445011236f46c381cd003e05540a984f909a20c8c14480770ae232bc6878c7f0206004422f41cd83ae196422280891b7a361c6d2810d080e0fd40ed82bb19ce073427c845502a60c8c41887d9198a107c21e86e90466339a22ac10d012a1114044840707ea196415d8d871b4a339c14681cd09a213e46de855703ba07640ed8009003246f463f8caf0f86036c45788c1022e23f20e6cce703ae076c0aa8019046502262228095021a19641028557080607740eb83fd0be2101c1fa81db039a36843f08461118a0aec66f847f011211543a4882109f24404879815702aa1074191801903e231e401e803f116902260ee81d908ba02240568ca888c30fd420183fd0cb2101c3f084451b42043410281d703b6007c0aa815309f21344191828900ee32a46848103002a117e874882e839b111404a84610ed6073422f8cac839b07340eb84450ed6076c0868461003e054c191815509a208142ab81dd1a1a040c43480d305062f1c5f44869888a34340eb8a5b03b619642f6840303ba101c239845b10522e4c63e80570dba089412f8dc88ed707340eb81db021a118400f81530646055426884f9040a155c0ee876b17b6034a3b5c28303e61f6466290ea8513007c0ee81d70ed60a2406741cd88c2025432c81cd194e117e03b91bc839b19642228d8318c6043423080af040a04a40e6845f1a09202621e86e888c311140eb8095021a19642ab81dd03b217c420383f503b6231415d84611012360c23f8b9509f2))) (q (ReplayFast.packedGroup 6 0xc3c5f08c0b0aca37922bac56917c115c628191e08a7f14148f044d3a31e440a230c61f238511160da8d62884703942ef91fa87db137c608430f808a0c3c04a8d432492349a1cdc4f124e90c3e0228d27008a350c17ec26d24910b460f1920301290aee2ef81dd03ae17c40a48657263a341c30381f9092e034a0a4c5df080607740eb85f1080e0fd40ed822b10b6037c0a4428b87221582144c3fd0bce1bdc391403180f600c2119c99702622eba0b2c1dd03ae076c46c8035115900c60b28031002e02220b2c869006101fe1908306806307740eb8657011e353c0ee81d70cae01fc0188023019a023c0b280230bbe179c1c780e50ae604448844165a646328c6af8011050607bc3ec804500d24c9c8c7408f880e100c1159202806301fc0ee81d70cae011420181d9080e023c99a80311a5608ac221821311d6277469391b504da327c0428ace806301fc047844300624cd403f81dd03ae195c2018407045605943538233051209b4991428983ae076c4b7423383ba076c48a89a100722bf20b2c0450bda177c29382410d862612018c07f011e07740eb8657008a17b42ef81db0a5a0a243ec828b057605948a881dd03ae195c20183f5008a0d34345838f23920904072830b0506155c10280ff0016033c2398233173600c40f742bb851607740eb865708060fd4022834d23920904141862b040a07cc5d08d04851701140ee81d70cae100c1fa834d02ca1a2c1c7824101ca0c2c9928d3b0aae002c8b5916e851307740eb865708060fd4022834d198a05942108473019e002c143c68b071e0c2a0b2c40307ea01141a6816504830e3c2bc4165808a477c3158d3a811f01fc0ee81d70cae360c8e48283040a023c0a8c7d9177d023e0228d3316be343203fc1dd03ae195c63b808f071e472408880e500fe155c63f815118fa07740eb865718ee0a0c15881f3190a1f6423e886c8113177c0ee81d70be2033c04480cc82a307740eb8023019e0334239828303e6474c892408f9242058a03fc04518e20c8c1959285191d0116047810d00fe075c0ed8045068a296c14386871a6a055c96f830b1906007c63e84f9071e042c6358c930ace45bc23f8c7e808b01fc0a8838f01ca0594022843d021a075c0ed80090f0e05520b2c16500fe1a9c047826d18e905460478045087a05443748c9302f6011421e86e9011e076c0eb810d02aa007c635802718fa323c0ee82290a7e159c57a8501157202cc496417b8bbe179c2bb4151811e01fc2f685df02f60024013801f003205442928c930af20ddc63782410cc6319a120cc6b00d600543a4856918fd05ee27c808f008a10f40bd86e9191d05ee022843d02f61ba4047810d00fe14ec633417b83ae076c0868153064609040bd804500ca2f1c3ec887703e218743564241811e0594637417d80ca2f1a0bdc659011e31dc0b2c8090089023e022807f0bbe07740eb81d90bce076c047803d007e22ac456817f02fa22ec0bd88b2811f01142038659080600b40b28223057615c404781dd07fa3414120803b022a045c47388ed06421a4c30888f08483011415d807f0bbe075c2f381db129605fc0be897312da05ee1c7857682cb196403f8571011e00b402281dd03b246d46538bd305160aea047c02d008a04340eb81db011e1114013815306460904145816505760a2401d817b12950aee0ee81d903b622fc01d8938851719641f64289811e111412081d703b604340138153064600b432c840303ba101c144822b11a10a260bc817b82f62b6a120c04500fe177c0ee81d703b2179c0ed803d007e22ac456817f02fa22ec5c588b2811f084c01686590806101c115804502ca023c102918f0fb2177c2f3807f03ba075c46881d9117e05f4474838f02fe23bc2ba81db008a10f40f883231026055a047c04502ca01fc0ee81d703b2076c01d8939129605ec12091b5118a05ec3b4808f0162325c0ce8cca848335643b4808f22f505960eb81d903b6059401d893902f2252a0b2c1dd03ae076445f817911a1023e08681d703b60a22022c241021a01fc0eb81db05160aec222802702aa13e4022808f23e2325c6758ccb19ea0044085883b23c2024c2ab8cfb02c70e3c072408f8576009c08691ef00fd0116145807f015e47c412081db03ae043415d802702aa13e4222804519323454008810b23c2155c2b380e5071e348a022c28b015e47c412081d703b6043415d802702aa13e42228013008a0bf465740458206090400981d703b60434013815302aa0a1c222807f0bbe07740ec85e701b6067445e88ab118e001c0b1816508461df48a188c9008a023c04884a305a215cc07288cd24fe0bbc2bf88cf0cbe0e6c3cb42bb85160c3c6568d0d033a1964120802d061e134a145cc5300fd090618785cf061e0a2c086865900fe07740eb81db048232b46c18c7d00324b7c19180df00ae3434671821102062aba120c30f0516076c0eb810d004e054c222807f0bbe179c00785730482039417782bb03ce118215dc10d004e003c03081db03ae055427c844519060aec63f428b851635642308c748b9f043403f8079001e47fc0138c7c88c3009c32c91d48517043403f85df03ba075c0ec85e703b646d422a8445004e054c007857304820a2c0724455995a0054686430f821a01fc0ee81d703b2076c187832325be118422a8c75236a) (q (ReplayFast.packedGroup 6 0x15dc26d412b8d1a00ac022840307ea21ac689834c81cf1a34015804508060ff41fa80e7255613c4190886b01960d32073c1110d1a00ac2f6840307fa039c37f86f525220c8427886dd0d2d039e346802b0bf617b4201868d0dba01141fe83f50c0e4c841a686f710d6444c190402b8bda100c1fe86870056039c08881490c061464114926f02560c842b086fd0b9d04ae28c81110dc608a430886030d0e177c2f891b1130a1be404a86c503c62d2c0958433004612720a4c02b01ce0114994802f0bbe100c1fe85f1029218a4312919f012a125c0d781bb064205ec0f186ff042215e4191834315b605920ddc1110d0e49bc27884db0dfe1bd41f58578835f177c01580e70be2052431284970c52467c022932902221a1c01781dd03ae101c1fa886b10f20c8c15e8165231e034c3ec81bb035e07ca0bdc0e72556052401580e50df618a404a85f50d0e079c177860f0d8d052601580e7008a4ca4088802f08060ff42f8840702f61b8c33c820501ca4aac114838f09e213e48cf8095047a0c847e981e302ca08440a4918f0eda1f6441481ef0c7a06bc22e8ce719de370c6714205808a039c994802f040a00ac08882490c221db4414918f0fb21a1c2f6840324de1b7c43683230aae05ec37183fd08aa0e3c53e87fb04da26ea22ac1dd03ae101c1fa82bd01a605940f981af19ce33bc997912482cb07740eb840707ea0af4069816519b5092601580e7008a4ca427c84d1082a105c8d8843d08ba1b0c12082050aae00bc3b68829105e126a11ec02b0d0e039c022932902f61b8c088802f061e07740eb840707ea21ac43c87fb06460af40698f41037505ee2ef85f10dc6125a073c30f112200ac01780450bda177c2f380e70ae6375407286e300e60ddc1c78da9263618141a1817b0a4e08f4646411980e201948f880311951039e18788910056177c0ee81d70be2179c20383f50ae603941bb838f0dc6039c3028603057a125c069811919ce36946ec8a7b1b7908f614184d282f70d0c2f68403235e4a7c37d883f0dbd046618780e506ee00bc2b28be1008a100c1fe840707ea0b0466f8cef1962336c1a18c8d0fe64cbc6718503183100ae017830f07fa0fd4015889108460ddc1c88f13023246c4123824908aa15d46758ce70fd62bec266411987ea0ff4015842307223c4c30183f507fa0e441bb830f11220464039806500c20fd41fe839106ee127c22a823d195d046601781190eba1d943b6910122a620a40bd8de91bea3754233c47d17e905ee1878503012638048788de482331ae4445802f061e37046e88c0b0ace338c376807b0e1a486c6ac408f8806101c8a281e5228e1052015c687005e01142ef840303ba07641fe83f502224ca40bd80e5255608a41c884df09e213e428c8f130e8a1d0c01586c3060e0c3419091b5011e037c8f8811917361d94233879d192e4524665408f87ea0ff4072808f072100ae07292ab09e21d0c78982290a3213e402281112362090c123824908aa1f8417781e700560114994802f0fbe46f421e91f1105e04623f0c6870d8e183c18347438686438c43c46b9805e463a349c7b7032d127e017857500e6339a24dcda1226236f222ac5df03ba075c2f8930c87d71ae434b4165861e100c0eb83fd080e0fd46c387e11b1e120c0da829114d104ae20184070c0614646a08438805f00bc040c4710d2500be022840303ba0ff420383f503b61154040802f0fe6216c095408188aa059404083ea805f059400a802f1026202222ac165002a0fac000830f03ba076c095885b179211546828d1b09e2307420a845d087a0b44687821123b21d5423e8d1f038634620b2c3eb000207740ed8cbd0256326442d8bc908aa059424d81c309e2307465b841508ba10f424f8cae89370fac0ed81dd0256216c22a8c99061e01142f685df08060ff420383f5196a2044293850310990fae65180151a0104ae1f58742810300540088c6f179234140ed81dd10b6343418780450bda177c20183f51a2a149c28188690102126c1a680170256332c1ce8d18810307740ec8a050102242a434c30f03ba075c0ec81db026e203c040915082573c4c095484d8026319c5e48165061e17b42ef81d703b2179c1fa81db10d20c8c407812f023a046c4d688e30d0e0c6c30784f7062208a4426857890d3004c6338bc9194e0c3c24d8017036a325a0b2cca708320c3c02285ed0bbe100c0ec83f503b60d34661852d0a0e0cac5028113132500be0178c9918de10540b284f11a3505960ed81dd10b60c3c02285ed0bbe149c4348808805f075c0ed8165005e00cc4ab481187ea100c1fe8407196a0c3c02285ed0bbe149c6568503102121b62ef83f506160c44426c6fd2341204e00a80111026103c42648699a1a140c68a484d89f20c3c0ee81db0b0631bc68a885b0a063432409c1dd03ae076440988bd0106272a409c1dd03ae022c04088da9023075c0ec81db13a2257c0898c98901307740eb81d911c202044e847df83ba076c02f918900b11e1e388879d02411d2627c8b9a8dd329b4097898283270c3c3b287b70325023604681968d2707740ec80ad014e01e404a4663820e197e658828f0eba0ddc4f7465992520c2a308c683253e0d0c57c40b9807202e20c9c1b503264c5422245cf8dbe1b122bfcce70ad233ea2bac30f0afe37542ba8df48aff) (ReplayFast.packedGroup 6 0x42c8f04667890a0a5438a46578982104a315c2131f0118667f48ff10a023faa244c48902f5185e238841687bb0f740e440eb89ea03aa308c7e30f72065a075c46d082d00f601e80ea8be70b9c14045f18f8a0bb458386788bdb041c51c45eb8c0e16c490b85bd02f5179e60181b514ad06162de859109d60e640bd818517e5177e0068009087617dc26c4445820600540ce8444808b05540ae854f0089177617792828b9b01d40338ed68b8f17042e3822887cb07cc8bc813e867317742e683e506721a3c3a345dd8b9a0f942e7c6290c4e1d122d1c483253a116a1cfc72706fe0a3c1cf459b86fe0e7a10ec21b043a05922bfc5a3077225322bac5c3082612c40ec452d89b2279c26e45298cfe13c424845258a861492263c28d0bd5124624884d8895f105c20a845d0bb9127e006800b01a100ae0159278893700ac93d44918056317223ac02b1ae10a7e015829e88cb00ac2cd445f805649da22ac02b133d108e0158960881b00ac97b44078056382a201c02b08c90ff60158db287eb00ac48e43eb805624f21ccc02b092109fe015827e861f00ac90e42f780560e62168c02b0fc90aee01590fa851300ac9034249805630aa121c02b225508f60158b00846700ac600422380562912102c02b0e5d0776015877083b700ac3d9404d805601320ecc02b1205075e01588fe837700ac45241af80561e7a0c9c02b0ef1061601584c682ff00ac681417b805617ca0b2c02b0819058e31f814985ce35ca0a2c5630bc904660848c032346132a08accfd0c2e300a073c34525090396050921e812b09d489e408f80de11fc6fb4089821a0d14899408182aa01161b38176805f00ac087844b0a3610d421c85f7005e105435d891b096213ac934403b8c0a46c2018c6211fa500be2128412805700bc18780450bda177c2f3802b011e14b401885770452224401d8dcd1b7a42d46e080730a7d00ee2ef85e7006215dc01585ed008a023c29680e504520c3c3158377005e15d4040808f0bbe179c0188577005617b4022852d07ea03941148377005e15d4187862b263a100c0ee81d703b2076c2bf8657069a00ec043c80f140900ee04785df0bce00c42bb802b0bda011429683f501ca08a41bb802f0aea15fc98e807b0112005c0ee81d70cae2b4c201834d061e18ac44881db030a05fc0a48a8512be238401d832b191d02061fa80310bbe179c2bb80e5263a00ac2f68045011e14b4187840303ba075c0ec81db13622ae4517812f17560d341778657172204546654031810201140739329023200ac20183f5012a00c40a28087069a09020a2c02f198633dc68f819d0325021e04a8031005e046402280e726520c3c0a2875d2202021c26f850702c62f24257866682c70254073808709e2100c1fe83210ff50256047804501ce4ca40178119061e05143ae9101080617b4015808709e21a242ef852d03ba075c1fe8407012a058c702809f02ca11cc98c80d3001a0adc26e817b0642158414486ff254105ee0479319001a0aec0f14165a2020c3c2838ddd10a633ca0b1c02f0232023c02280e726520c3c0a2875d2202463c3ec808709e200ac7028db11b2a058c92a8cf282c70c3c0ee81d703b60d7c04f843d08e6034c1418c030f86005c02c4145810e039c278808f1b91039e08c808709be023c015802f061e22440738dcd1b8236f42828a0081cf00ac187862b0bbe179c2b980e506ee2244017918f0eba1d943f1910122a6039c265802f03ba075c5cd847310a633ac01880d318e636a2073c4cb1ba9021e01585ed008a177c047852d01ce051418781dd03b2058c0b28dcd1b8236846de8cad0a0a1594597892d010e28ba0b2d19f061e2244015802f0c56117a0b1c0e702c50526017830f0c5620ba0a2c68909a9039e047802b0bda01142ef852d0bce160c2b9408f81ce03940b2808f0bbe179c683857681cf039c0b2808f0bf6076c0ee885b0806101c0a481e30456039c0b2808f0bf605240f383f505de0ff40a28c8c811f039c2f685e70d021a2c34684f708461b6c17b8301228a00a4047416581ce100c0ed81dd10b6181c203822b05a105261218094828b091c36840e783b6077442d802b008a17b42ef8403080e039c2948145044605ec0a48165061d05160a285df008a17b401580e70a52076c0ee885b03ae17c420386570c0e00a42d88a2b055612720bdc5df008a17b429481db03ba216c201840707ea0d34111817b02934c8c63a41458bbe01142f6802b01ce14a40ed81dd10b6100c20386db0292088c3b1814482f70c3c0eb81db0ea505960b281370266293a0b2c30f03ae076c4b8812f14a5051620183f5008a0d342ef84070e8e0af40dd8165040a06bc0bd8647028908162f684030dba2fac2f684030dba0fd42ef874703ae08145308a8f1516191c3518dfc840b17b420186dd061e076c09882330c3225aa0b2c30f03ae076c0b28475157506ee2f884070cf1051618781d703b60514374417b861e05ec6c741af861e075c0ed8bb1026e04cc4b4417b865637f20b2c30f03ae076c55d81370266258a0a2c30f03ae076c0a2414981ce1b6c095c68b0195039e073931d025617d407381db03ba216c01580450bda177c20183fd0bce101c1fa857701ca4aac114824709e20c84435822d19ba0d32095c0e702221a342ef840307fa179c095832109e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488433e87190d2e188431d8a4f0bf619f438c86970dae151c2a885550a6247942c986210c7612ec910836f0dc216043818953007a059432984230dfe19e41eb8643034630d461b8b3916e62fdc4d68a29182e2e9c55a83a50592163c1aa41a39492068c1d08a31146628744a289e913ee288c50289d107460b241aac4a506aa1e5a1d0c1d1022e26844db89b513461d2c38785b5113100f616382eb05c20bb40ea8a49007a2ffc59d89b5164224bc518835d007e02141d08117182900f63a6870f112a225c44d88410f26139c01e894513d227844fb81d307460d7458d83cf146500f608b89a112f222e44b88085095a00f20eacc3503aa30dc59c8b1716e626b4514874d07460d741e786cd0c25293e1b786210cfa241c90983d9074e059433a85fb0d621b742ec8d2c949b1ac42fd42d386de2ffc59d89b5165623c44a68051005a28c4169892e89cb0d4c2724a498b12161c51841a389ce20f4421858d11321c3c55e81a31895160631087190c761604328923e948b180c28c84329473113c20a854f00b114761a2851d0349240643c83430c0a24020d2c86b0d1a08a42c1860f034928de12084550ff522ee01383450d0e039c30188bb0bf5284e0139216941b042c2b2916c862b0c5418c81649407170494949ef852a179a4f3c0230c0631324eec483187e233229fc1090a7d273e00588910871272e409829125361f724dfc68509b925f62b3856b081518460d6837f0c2102b64918471236e09f4523841700a625f405649b186da34e24cfc92308e24712102c357040a051a4cdc38d02c9265e0118d54800b00141479107257d25be00b807701da2b7a4b6c62324061f7c6f1496b8ef2195c07e496985ba0f6c0fa82bc92c30dc40b74787802605840808786929700a4303820a87c30d0497683e102c92506008918e85e74afc87a82f282931c6420991e5029218e249fc0cf1406034249ec50122dd24e60068528925b266c09b8968925704c40998a8291974bbc11241d583aa074446549298e6a1ce436e84010cf10f361e681f69213154420a44e58e9613923a3c6510e8d237e48488b7016a192c46f8e3104262942484cb1903d62ea246fc3cd0c9607dc71882130ea522de49588df116e24241e7812f03ed249e0838cb082cf045c0b3429983d60a621e8c3d10e59248608780250d1a0d044808306923b176c2f4852685131344144491b8916008c2238434922311748ba490f802a385a485c54d0c1e214418341a58af21b2c18885fd0349241e33e862124bd240e08489ce920323ec2bc48ff8d961b1c1ec911e91f74bb41078d290dfd136e26e84db11f3144c372c4ed02f50b4e16986e491ef01948cb48f5814e2a7c054469b8bee1a6a08cc505023123ce25984c1019d23c634185fb0c061142477c785012123b61eb840c91d7007c8844489891e1222474c1090a0a490467e4575884e15d45a648e78a02132a0ffc5f7041a079410581ff03c523962ab8b9491c7008461848dd8b7615da2bfc0ad0afe18fa46dc32b07c92366088802a91530d3410a816487c70fcc19d822a854722a446d83e325f60a8c0b283a90dfe079a454c8dd115207e40f148a991ba0f8c45492fb11b21d1488f87410bb2284c92486de91b3236c1f188d911ba239246dc3e325f6236c45488dd11c60c5c0b288e585ba078a471c305061207d46e948db87c64bec1518165062e236c1f192fb0546059418b88e303ea0c0c15d911891c74bec1518d4502c91116031844491c3040c0838f7891bb0f8c97d82ba91b70c140fa8d4491b30e141c7816525f60af246ac3130099234e66291270f5523460808c2e919b01bc62a40bb80c6036c05d875c918f06cc27c815c918b180c28c88c389ba22fe26c843b242e16f42c8911d02f522ee2fc860308761b3c2e483d90cb645720b3c3550266059a459c165057635bc0f34339867237ba441c6231105108e1d38422915716f4258817a914b04243ae48918b860762445c4df08ba301a437c45d233921b68808be690d30a84103484da5d2153c48892ea8ccb17f4332481380da469223ac10103ce078c1868211024a2f3c64343c797f212141e3841c85e70a3c88a420185de0bcc62741ff83fe080423a462f8c0e18ba127c62304da480c128824f03ce367c16e86fe902338340ae425d84ba011a077c0ef014d2026085806500221d923f9c10918d91fc60e58a5a8f7b0d04646473385be380a372c1a7010a1b9234fc2eb0d822962332c7330c4a1992197c35303d60cba2dcc1d30b12045c34f43eb80360faa0fbc5b9016e192c0fb42998f7a1fc414c45b787161c2c1ef830a87930f242db81be8fcb0fbc1fd82c08fc313b420b402b80564bfa217c42f00ea44fa2dac5b5094a1fa20a0c1d10b1e050430947df85d635ca3e2c2ed25b91f0e2e081c88f67373c1a6479f8b6e1c1a3bcc4bd01c91dc603b8b05076a029a3a9c7530ee225c409b896a8ee304bc0988ae48ea7294c4a58133149109863a882608e870f6497045978b2e06aa397c3cb0e591c567a3925120cd0f8610783e107de4bb469486ff06161a04106815302ba1524190821902ed1bfe1d383d502c91bde0f381e5060607ec119c93f04651bd60148607041618bc0f281e308eb0f6c23a46e989d605ea36dc47d051e326a368c32b0a0e04f222fc4f108bd1ae62808aa28d1f) (ReplayFast.packedGroup 6 0xebc1b786210c721b5c02f81650e6e241c38185bb0b4a176c33d8bbd0146164c45583d70dfe108c1de86a10dc2028401c803f01621cb4591897716622c54596853703a6045a058c8a1114647e43d6827f164207dc4ba80e115d900fe58c8a5115aa0f3458440398d421b8405881d3016600b401f803911e21de448a89131232245c0b382d281670d7405980b502d21ea42c6872d151e06f453940b58a6e14f455a40b386ba02cc05a83d111461eb40b485370a7a305a05ac35d18422dc45d28537037902ce1ae80b3016a02dc0df87cd0f5a1fe40b4832f0a6e14f45d340b593fa2e345bb8b890e9a14f425385b881670f441e688a30f5a05a429b853d16e502c605889371276250c1e68948816303940588981135e0f344ae40b183a2162405880b5016614cc4db83cd130503960e889a9135625fc4c789a7074a191c16584e4816b129c4dc83cd130d02ce0718773137902c60c9895e8143488433e87190d2e00f41d7836f0c4218e436b805f02ca1cdc483856f0e0616ec0f586030b4a176c37f86650146164c45583d708460e341de867b0d421b8404381d10162039405080f9005a46cc0578753016602d4097811f0327259c4b1895b02cf129c163412f936e26cc4c9898313460b3c3248298823f04dc299898f1332265408bc4a701c502d64c889ad026e2572059c35d023e24ac55a812f174d02c601e9221075e19f438c869706de0594310870301460f5c2118087120e164c45586ff071a02c499592e70ea61054228802d016502c6910867d0e321a5c1b786210e061bfc01e83af02ca0f5c05189070aae108c1c6845d01a6055c1bb825502ce02c478d81b91e2d017e01e82db0cca0b94171826704ea09dc33e87190d2e1b5c310867b0d4218e4910846d08d205ec39a8703120e0ddc2ab88ab010a170405180d305de0bd48d881930742180c02f8451005a02c41648753010e3c54059c1d506aa0d7408f40b181a60f2c0d381d506aa02c408b80b501650f2e0698087079e12b47a4819d1d323a5c74a86db1d25017e069805f0796129405881a7010e0f3e1e789a30d92256a1e7c3cf022e305a058c1d506aa045c4e688c9016227ca252c0d3094a12a40d381d506aa045c059c9c101662302254c0d3010e12a4256c1d5022e0d52254c19d1d1d129606980b5034e12943a940b583aa0d5405b80b5022e22f2252c08701a6129425488df022e075471444a99c5639a42428e62894b034c0b0821303aa3cba1e5c2c90ea60b863158e36858f14cc071427f8b0e1c3a071c74d0b0e038a0f5c36f0cfa059421183d9120e1b3c36e85e124c1068e173867882cf0e2c13f40e3901647e438740e18a66059a042c5930b7605ea01ed1e50346241c2c9855724421c64310867d0e060e9c1bb803d0c7612ec34b836f0dc2445c0f586dd115605ec350867b0dc61b0434f86030d6e1ad42d285c1058e0b8417680d305ea0e3c4a983a10326021407181a703aa0d540e984e109c6045c0fb874d0e1e223c44a88990b1a1eb43f480e1117a0f4446740e181c212a40b4835d13bd0d561698355155202c45b24355816602d453542d3923e22dc47e41d58ebe22d445680b7115d069e7938f2b1e423c9436d8f2281c7075427084e3010e045c0d389b7136a268c45c874b01c5069e496874b034e04dc3b988b10952263a0d3c8ad12ce256c071c4a90281021e0438807026e04cc49b4085897605ec2d2836f0dba1a8437082c903aa021404384fb034d02161b786dd0d4212ec370858906aa174c29985390a7a0b4c4bc88b9010a038a1aac17b0b4a069a0eac1d51256257409b899085933dec7b98f711eea1b6c7bb41f7944e29044ec89fb140e0f2c0fb41a7834e29242c4858713b204dc50341a789d220f442288430b1a1f1c44c870f05920d5425281a714821cbc50344a5926a1cbc4864355966604dc52e42c9967624bc0d38a3083d719f438c89090d2d068e8f286210e3218ec25d867d0d2e48840f58593034507ae8f286210e3218ec25d836f0cfa484c1d383d902ca19d40f58a4d1a5900f6310867d007a17ea0f5c5d91251068e2df890902f500f631087190cfa1a5c01e87090e061ac42c0403da4420e9c1bb867d0e321a5c310863b007a13e48f284bb06de1b8452785930dfa254c2c182ef240a0bd41c7838b02ca19d417582e105da0e8450181570746034c0d18fdd09f21d4c164813702661b744a7867b03d5068e27c8a030b06155c33e87190d2e48841b786210dc20d5440382c902f61b742d2867b0c06068c1e7892d132222c44c789990e9612a42998140879f045c49542c98a62154416443a38b2616f42b943a1944215541ba91330b8205ea1aac5831406034c0ab8f291ef2403c7fc829112f62d1408b89f085930d5409b813312b6255c49b82c912cd0d5640383550b6604c4496898d131e26643a584a502810d565408a7f151a0b262d784a50e9a050201ed1e50c421c6431d84bb0cfa1a5c910836f149e155c2c9803d115606ec0bd85bf0b8216ec3818953222e1b74350867b0dc61b0434f86030d6e0b1c17082ed01a60ddc37082f5071e064c0b981d503460b2408b8a3313ee288c50289d1079e203c0fb42c99306264c4b881eb83d61c520d1cf991f4e3f0c7d986db1f7100f68f286210e3218ec25d867d244200f41fd83a70cf21c0c32885fa807b)) (q (ReplayFast.packedGroup 6 0x58c96d417f896605fa426c413082e2c742a584509097043c28b801f038201121bac68d02220dd2424c10f22fd15162a585450b05211e2eb85d909ed13560878027008a172c2e087ce810302040ae44b18d0a180c2588a1709aa103c4e74845821e007c02246e98b321ba20b7c17102de17641f881c69087007421a484186fe430241ec4f10cfe1352418c01900b9208e2a186e4889b111c20940f3802e113407980588b3f19fc65c859f1839204e2358412901f13b4237480b888e1052403c44d02f51abe14786ae83ab39c47d38f531ff205840ea427386fe1d6413991ce835f111c224802702f60e6429081c1035e05522d1c1b50b4648523fec4f100711fe623687e08fdf1a240bd81bb0a2e13723f5c9bb04821fa61d9820087bf187c31e82bb07b60f7c33447cf8d76146c2fb916486eb181c26c837509b91f363028a170a320dd426c47c98a062e523e3d1870ede1cb227ec4cf09fa48323d4c10b0f3f01c42694797802a004471b466d8ace042c1bf809318a220d439290ff247219b21d3c30b074e0c1a357c32b180634c4357479586560f5a2d6c5fd0b591e4e10a821702c9090e086834104851dc607687708e3719f438d869885a3105497e8412844b0d944ac82dd07b625a411282c300f60b423bdc815106a21ea1f2c1b5051a0f9237fc50110a50a7614e82ad009a1bfc3ed47798b8e2e5a3b9c383075e09323b5c29b0ebf0e0c0b2437580520dd230ec8330c3a21ca3a9c3090616475c1b183ef06411d461c1807b110605923a7c06f231d07261f881c88e9b11cc522474b836a2c3a397c3150ca5030e004805d00ae030c16f87948e5b32445dc883085db086c1764715947a372c21d470f82122bda37ec4850fde204a36ec47f09411b5e0da88da8d9349bc1cd84f911c91b0601088fa8d6f11ac20845818b020c1a35ac01f01ad1ac61b586fe8d3f0d941b5886a8a4f151429345e187e6178229ac06d051a1da2052c0a5014e095429a466589060a4464d4653a49a227419881648c8f06d4474462b86fe272a30cc5670816212c3754613821a3f7a308c4490a1610e22f5c0131c9d179e0098e588bc30ba456f43ff80d60ffa2eec0731e89143e224850e838b2c7c0e285cb0875174e1b8915a8b871f9451545b989062cda2dbc3f1045916d62e184e9093916ce03185a5802a1d922d1c1130329166e87988a48b270a9c0b2458f801a2d722c6ca1b1b111626388879d0249161e2ff8c088a9b1a6434e854d10a1160647d830a8aab009c938815c8a7b002400681588a7304f48bc81f28a6f187c0bd84690ce618e21bac591223a0dd2298c30904924c1a284c0290c0e13ee17d844b09d2224421b44e9877e2fea273c10d0bb9139695d803889c701c430844cd80d627ba260c365115102ee00880ba89771a3442644ad80de3032254c0710b35129e03785a2873f01c41cf44a580d6179a249c34321c50536011814c88f304248fa43e382524aba1ebc1071e810f460848aea879f04248e643cd82161faa1e5c10b0999074e0e981e68793043445d43c780e636ba1d2c3f107c50e8634585b6871b01b41e34375805217aa1b7d2fb15110496080812486bb0084521435594ca1d3a197c36b13d90bbe08588e085db008443442e580da2fe2017c01d005d0b4e03a8236859f17fc62c42cb853631a2164c493132d0b1e2c988aa853316544a840e7821a039a13fc601257109de3018a1e84cf189c5c342618d961714363425d80ea34f20fbc92308e209f452391b70fbe47040e940538982014c92341eba1ee252a0e9c1e3082e104c3c786410c7e187c3ef41d18886084c12e8bc0837f0434012834102b106f64b68412835f002c00680d7019e05a49698dd6834f20cc88085031781064e21e892282d3002c00688f31bd5059e03a8f3082830ac4411413782c2002c07f877f064a321c5da813c825f08b411383651919047e2de92a6822f0fec4a640e589864b52071c2ed250d02de30c80b720ee140c84440b78a0a141c83840b589be00e2059c44d259502c62ab9120807b06ec60d4039807a00e431a84168147171466040a18e1216fc381405f896222ac0bf8906807f0f5402640398e3200e4939841480731c643108639244200f41d7867d0d2e0dbc36b805f02ca1cdc4838039035e105201cd2210cfa1c6434b836f007a188433d86390dae017c5de83af02ca1cdc38180a3120e164c45583d70dfe108c1de86a10dc216942dd8039007e02cc05a80a1016214cc0fb81d10b12038c0728acd171a316c05b8751094e1e7a072c74b0e5a228c45388490f9e1fa42848479094e06fc56440e3974630cc5b7872d0ffa0cba050c53304fe223c2c687c90ef6211c39680e50142073c09b81bf01c61424197847916e102863a689db1596028455940e58e9a2e9450480a1177502d61d7836f02ca0ef41ba8129016a09fc447858d0f921cb46108abf170202dc0df40b596fe2af462583cd183d02ce1d7836f02ca0ef405880b306a602d43968a2d16ee30ec61c83a5065e1fe40e88260816b228445191f90ff20cbc4fa861316e902ce5d48a83168a0f345cf40b182520dd201fc0b1162e2b8c5288137007d02c6058872d1142229c8fc87cf04fe2c845768a550ed62c4c09b83c881632c8c5988b15165a2794299874d0143129c0a04039a44219f438c8697007a) (q (ReplayFast.packedGroup 6 0x26de6628910932326446e149b580e611f432c8cc5224e43c42ad845a936701c40328ee4935f1c040518708935b140c62249a980f625b22cdc59b1805269e90980a3120d1bce238814704e21bcc2028655238122d623e924a831b063445a49a38eda20a492549a1890647b24ccc68901661fe424884eb0f65265e23e88c88f871a2401386bb0a3615bc26c83dd008a48ac1f887c2830317fc570417982f227340c08a92932b141c1958b0e831301ac0c4417f8c0605fa3c5d14b031f474c4664189851a06243c584d3031e34f2266c4830999012e13884711246012c335499396fa468c6c4497b88fa25ec32c4991a24e1962445c44b0826222c5fe498393063f0a4c7c8d30fb12636469872c930f1a2c68349838dc63f1a4c0c3ff070228424bfc6e31f7d22fe45f872c91270074449497ba24e492a0c8c44b1245062e1088a9083130a340c89181017e06240c58c9a83231f744108191192105e60c48179141d25e60858565176506460c8919292ef1d3c39649758796137c20b897188ba0f324b6c68b08a925a634186031a0d259e1bb89638cfa13922f9c68b09ca445c38c91e5071e0e142f992da92bf0c8c14341838aae06440c581830e161c246f781b1138d2576008926c92b314048b3478b80da0a343c5488380da220a263c4850dfa231c26349578dc63f7a4a8d0410dc640f24a7c01d00323f624a4cecb002a3e2a3cbc7971c26004c74f494580223b3a4a1d1111fb924ee3718e5c926f00547c449359f1e1b8c7c5408989f206cc044492f821624663b68918925b084c72b492b9d8600547c149299d8a00547c2472d8fb21f8c396491f82860ffa331c0710cc5045e482811701f519663f187d9051e1964876491d998a20e444d49199076206c085889b9136239a3cac5070f29245e280868e865b01ac196491580e24b043ec92be92270194038806b1d25243603d82b11b6d2426199830691ff0a5425348bfa24e464a3f7c47102911fae088801d005e2ff422584eb0976118c1ad869f246d1f6e08788ea8f67043c3f7460f89e22ff21bdc4f900f60dec945833305ee1ecc3ed804d04a50dee00f830b02b20dec1b682f687d701ec888439d8a020e721cdc29517a10a7603d82f7053a1582058d26f01620e6a130ca370ff624e43f542478b0602c4955403b8d0e0d0c307801b041e083401d8261054e0fac12389c5060a296424985d90e89183e1a186870972002c978820d04c20dcc11644b986864c1c45f860f082a105c25c855108a116ae1a1820d0b560b42104c22d041122862b187c880ab015445042cb80520b2c4f548fd8ba608b235ec0290d7a0aa403d84fb14561ef42f048f388e22c12058c4f9016123c623e8a6309be2fc2474c025021a22a2472c021221123860a28863079d237e009853e91bb11f446848db9a7a229c8f048d784aa0a0c16948d589f226fa467c4f90aae26fa464cb9b185a34f244cc343050d209e086868b004a0d0444c888483b7009431182a900f6436464081da8fc3209c8c9445588aa0a1a2dfc41509e62862258c8070a321a1450b84d909d616fc872417f900e146434286110872485c21d8369037612c43f0817e8b7f16fc1b448538e2a214a460c47104e20d5c0558a4b082d08fe607845b09be208411f8414917f1a1c47f830a917b10f41e7483780ea20dc6b0465986ee196245dc109259122de08888b6917311f425048b789e249bc1cd859f11b922d63ec8c0289f7007427d4807900e0b1a357c7270d5d22c63408404915f01e48ff47158aae1c52415c30d105511561c7845506111c5627c82288de7188413886f306ad0b2e15586010052142438a894b059604ba456c1531b760562401c2bb226d1b2e0fb861f2421149e0ac82111005148e97d82bb2549090e012824285b30d0c3438605005218bc9788509007608b41fc8d2906e6148c18242618c0a1b1c365826111ae0b6448e852703b122ae75d88168e5f477439748a98d0e0d0c2c048a788e6278a451c07b049d147e301844b003a147a418c831114305b416841d18a0607422e7c6030016147e21c84e90a3e0762291c2610b9d0f2629183c8878b00642258bfd07d20b442888a390a9e210c04c821f02aa03241e2489b979e33e23a8c1050a0a0cac90691791b110a7614e825285ef0bdc1c48750901730145e7882e84df09bc12646fb8432006c027803f040d117e22f893901b90746009816103a1173e36383d90df6173c98042c788be20f460e8611058e10ea403c5190a26142c278859f101605ea3e6c1110d1a146c01388bf0d75153643582490ac1130618d868125fe15341d2834109820eb418446f98d0a1f32277c56d09dd113e22788068d4f46c437c836885db0e3c353832f0609030e010910905da087414b816525120db4061489991f60c1a2a5cb4923c1118e23180588437153c2a5805881eb03d400d821b00ad135e28d810f09ad225e2858398912b172439f489188e22b421eec3dd02a9223e2218d21177d220e14884d290e71414005800d22020c94879842108e60452434c26d0fb5214603a823a8f9f03542c88a6702b91b3e8178fd70d7640aa362c26d03a50da636283690d9d1b964e188d4891f009c087851b164e10d43e785f7088e170437284d886cf146c0878027010105c60bb817106ce21221dcc48f237106c61dc81b082c7) (ReplayFast.packedGroup 6 0x27741cb832302ba269c8284463827a413c0478f3709060a540c780010d16016c06683c909163f74817891f0e59023e0c7805b019a44b4047418f8d1604f482780cd08c63cdc037849f205e18a44b68287071e060e03c83232446452c0c1818e893f120c0c44463819a26a48178075027a03344d4902f0d16048482742d59cae0044764413d80b6161c828405ba07607a402d904f05aa18244c2902f08c604f216ac47d019a0b54000848b08c640ba245c9a9050e3cdc1918345052a29e40fe4463800211f434580cd07cb19644db899085ab033409e902f13520a1c79b8345052a2d847ee413d8d16033403a8121a466197a02dc6e320a640ec066813d1fba016c0908259a05e25b403c808e82431a2c81d80cd05aa23ac047c9371d91016e81d86e320a604f47ee92330d16033402d902f135225b4143838f1e6e01e4191808f1d9210f42218aaf1cae0844272883080b71a2c6b480cd00ea463c003876d0fb21cb43be881b1e6e007c4758ec907ca395c8288f89033a04840f880b30422096427c805a84b31a2c272871900720c3c48581c109ce1a6202dcec9000e450c4179051087a17cc4f1805a8243067403a80070f32463c3f18323113a46ec186837702421e7c8cb82390e0a0a142af82590f050f9610984430f7e2f04023832309f2057c1a9c53d222104f606692c31cae04f40018353205e26a479b847f072b06d44ca43538d1603347c480151d92443416ac98d1e6d04f6083850706561ddc79b910b002e01848c78b99105e1f640af843d0b190336066813d05aa40e4822925b1f0e043400980151caa3b1c5fe851f0896137c82581670c8e3cd216ac13d208a033407f8f87002a3b1c16a87ef20910b56371904b04c711c44918417087a137c4ac416f89162fea09ec13d019a05bc5aa8ca10026222c1a9416f827a05bc131888b03d20b844f289691f1d098e09e816f0ec60334009888b019a1e5c3f78e5a82df04f406691cb0026005472b81911d9104f6066800104c604f416a856502de184c45a847d13b220848b487d910ca44041be841d0d06186c748810d071e13947f0416f8aca1b8c1be850122d22154622847308fe20d4748827904ce05ba1bec10d1fc50d4e0868e4885ab0334131813d0a06033400085650f9244841a982d507ca24d4000801506fa1b8c1ca43e58aca140c195899310aa18741e7437d8a06000489089490f923ce4281812901fe0df482b43959d9e1f2479e8503025203fc82e837d8b7e10f44ff8815102e458c8a9845915f613221a9c013258624d216ace291cb2273c49d413d9f0a25c449480131ca604f482086e30fde40fa09ec565025203fc5ac832b13ca439c1088833064a33f409e81b502be29bc7994263819a00048e58d691aca2d5481d80151d920f94827847d13b21f643f1886502ea207c817417580020a3c8a690ed257e07cc326839505aa098c1be835302e90f9606691cb002a3b240098e57021a1b8c829850708c640bc1f2905088c71b8c82980ff001a0e3c8e485d505061b5c79b43e58a0e0cac00580ff001a0f9479b85bf087a1d5420f8211102a43fc46b43d1882e259405340cd819a3e1c82280ff001a496c24f8e5507a240e43b1851f208e412c0c68283051e472481643d19f0e127c72a925b021a1b4482586e3208e2a5c79a83d100e2019481688f31d8d0f467c3800b01fe001c1e89143087a104c20a904908ba059c2798ec708c6067493546d1a4b603fc0068795031a3cd4141887323922294038902c893f496c10981d10ea240e482587631002411c48a902c82cf002c4e840cd819a059c4ab8b5482df043478f416782de03340b386d10aca01cc29f87e701fe3ccc8b6895082cf03fc79b806f0e9e1db40b3416f819a05bc24f895792ae1b444b8495780e603fc3b688290aca245c45a810d12ae3f8a4b8c10d1fb1127e0b780cd0fce127c368c97107d1127e81f83cd08ba105c27a8ad10be505be06680ff16aa01cc406918f02cf1d9440d88290fb244d4039800d02ce40ec28f876320a6413c601828f1415059e00580ff1222413c37190530da23622066c1e9093e03340b38e571c5203fc037876d1052043472487e70406394c72d85871cb1059e0b7821313de07443a8897302ce3cf43b18a0d20b1059e40085cf087a321c3bf88a500de059a4b9cf33141a2542066c1e9019a127e71b82e11f1203fc650807313ca1f9c8c78f8f1f0a1f643718801177e3e2c1478f82819b033472b810d1c921594039853f0fce397472985cf04ee396c22383cd061e311a066c0cd02df25d45aa40cd93de0584094821303d2089c00580ff001a1594039918f000e1f643be8bbf190e0104141843d01b2033424f841302de0e8c4b949ef842603fc039918f000e1f643be8d89190e2f14829843d0b9e40ea2c7c0ed0b1d235e076855307e20fe456f88d70b4101060b0804093db151422849e980ee44424f2c5051b12468c42a48f384e223ca3f7c6210fdd278e06c8daa93c30e3c4b149df804647ba4edc10916a127666629127122127463e98a188da30d7c56286d0922311f44888dc2939f21cc4198b7c822b141442a8b37106611cc19290f302291f9e28180ff0fce2f3c50049cd821a31824e3c1090a06202a4e1ce81137e197a4e0cfc316be403a4dfce41020239324dec1050cbd26e608281091ee5)))) (q (q (ReplayFast.packedGroup 6 0x12f60da85690ee900be088802f17fa12ec04c44b78ade15b4275817b088e11ac52284b711e912d675580111c8512c675080111c710b1e34285190c060b1c258800b0a1e485c21d85fb0b920da2040c171010111962328e0f00263a32232c0150022389a226ce290863004c78a442b8026005470843f59c6a004474e43dd87ba388c00a8e4687bb00440098eae81ef03dc72280151c4103de00880131d5902e672e80131f1d021625a808101ee02e4088808500563cb2042c0b907ba0f04094808503d20e5e25a839687bb01cc07b84b502221a3404280b908be12442a6878f026a0f747b5865f1ea90f760808f1c837b1f643f18dec81ef02e407b81bd078314643018689022208a42c1802b09d61a9a0dec1bd01ee02e404281e90f060e5e12682eb8d12341c08881f7092201f427580dd086210ac965803c849b04443fd8287071e0c4c1a683db0ce107b60f2930503cd06f60c080f78dee044405c802b010a02e425a81110d1a020424884bb01321a3408884910a9a1e3c07b8135202e405480c84a51ff904d6311826d037a480c31d82eb167903de2a6830d0d1a044409a80f702023f3a07bc49109be13ac037876d0eca20a43ce80f71f9a0494743413580de0cac0f681011f96120c14a914b03fa1f543eb813510be1aa4356860b0c9907b6195806f0e9e488c3ec872d1b12084490182131ce503de8b689a10aae117422684da8133007422583e910b6003c25e809901ed060e1e0839704aa0ddc0f1830b074a475a040c027021e146c01781850bee1374040849082e317fc0b8413994ea2edc29a40b987ba02e409c808507ba02e408883f51e721a243318f310c521fec1438a3700121ac410087191e7504e63c18f1e81730fd41ee80b902721e0c7ef413981720f740e580850d12131420c8483031204e47eb86cf1092155c191878a82bf474c8a54139822201bc3448629050e0e3c0c18a36817302141ee811100de0fd408381b50e9e1d843ae87d90ffe0c9437c815f0a32069435883230012007409c896d1cb240c414680b903d9057e04283dd036a01bc08387610ffe1be43ae83250e9e1f6408883f50d124164396832b18063624818813905060844314838f146e057c126800900f2455423246f980de120c62b43f583020f7608883f507b91bde301811109610f761ee88b71e750f7645b83dc89170cac24546418202197a245c10124450f7682e808509160f7425ac68d08c1122e0f487eb0d1a13542728fe108cb01bc19581070e9e488c3ec87bf1cb10f7682b905f094a40ca1dcc67f08c107260348e8e830b146c5098b27093a17642e5802f06cd05c628d80270772009c087851b005e18441ee8171039205da042c1850c0e201c04242cf8f261bd2042c085030a1a3406541eb86620cec2f887e902c902160c280290d1a181c08885810676021443a81eb00fa03720f5ca47236e04be18b8792810b0b3c0c28607096a13ec014868d0c0e04442c0833b06ea144c28587cd0df204bc5a681eb17f6136c329817b08ca0214237864114be122c14044b5830a181c444412f893a33a487e84b5025d1aee93e8165062e0e0c2b045c387f6170a167c18500520dd428581110d1a0b3c2eec4db0ca6021420b4185830a1aec0888a170aae177428c85830fe213ac37b803d1a7a111c3a646bb830a1e0c0c287fd0e0e1aec3828fee8e0f1aec0c281110c521fec14382010e320614314838f02220a1c8eb83db0ff61aec10083b30ce226ea382d06b1e96207484646bb8bfe36e40c2441188d210420c2c4d50dee061232dc2910959135628d85830d1a1aec872802f09a906160c287cd0d1a1aec28d858321ca1c1c26a802d022200ac3824185822206141fac603096106161fa865b07ea04440c2875487eb22242fa870707ea22dc76e90951f3a3fbc2b484451e951c1e0888707085230f4812465b9c12463c3b688651052196c369c45f1e95196e30185ff0f8641ac84990950da642320c2c18500563d2a0c2c68d100e1dac849906b094a4252040c18509d6123c04045c98b92196c24e47e58ffa3d2a3e1c5ff00de307422e89a1212211623ccc26d0956480c676862305d62d5a3cac45d03791e0e087802f0f851dae230908c8eab201c8124707a4de4092382c02f1cd51bde08381031ee11296252829109f21fb425345dd80de1772176c68b05d90f8608683e08dcb4bec37b418d821206322f0c1092485135628d84d48b3f13c42cf45d785ba1782298c6870a6115c6084857088cb175c23246d7821e266214ec62305390896372856083eb07d411246d1854e1daa329c4eb11f117c68ee86528977044425d44c3898617c2358c68511891a0e30288a88c8f188c434450f8c06143a30ec62124b117ce30288e887630ec46d3459585ba1ac22c6c605256d0f8601283e08abf01bc4ee41cf839e1c1a0a4c621029114f603984e78ad234f2272c5ff2319129624184a510ce272a097c12f0fca0b0416d8924825f252c09783fb05c624920f5c7df03d511962ca84652555129637388610da5127e14884a689170b8c16d820a88c7120c4e542598bfe304a0c7c0730216268a09ec97500b502360468238817f1cc481a408f864646ea02dc0cd031e09642319053027a413c0478f3709060a540c780010d16016c066872d117e050c8938557017e06cc2528fdd004e) (q (ReplayFast.packedGroup 6 0x8fe039823e85cb234c2ef87e30cde0b9482882550c390f46238807701da1dc41e8460d8ffe460440a88210f5510be03a842f10c637da305c01324d90976008825c8bdf019c76345df88fa234c43292248bbb395445c8e5c8baf0d442f745cd80263e422e1c41516561a6a2dbc011072d15b682790531e6e15b482a433186620c2a2d3c41902f916967c48e570026167e9198071010916462428295199915de08391908adb1214315439b890a0e6a25cc605097115467c788f71d9d152e9148f3c8a3743fc3bd451989d600f2285c0650b4905f681c817d0912411480f8731209614047c3850b065614643ec8877161607c2285d0491f0e4114398904b0a023f6c28d843d0886248c72a8ec70a1647fa28dd0451f0e04142808cf922ce205c26f915300720d44267451990723314082889a8a2718546c4450b80c2136a031c06309b513be41c872c89b7041400a880a89ab3e3c8308ecf091e131e2b388f6896f0054766448f86fe418221cc01515390f3e817832d88be40ca0bed01f091e40e41969047051e13141e78e55087205f492d80cd0ef6413487f875882fb443476384b70d1619640be8f86896f41341a8837f11ee3e1a21cc3cf1caa0a3c117810b1e6a121426a8fdb24b647fc00c807d04c6412c073834506ee131a1e7c2130b522452196d02d208e131421c8e55065a3cd403d80df22223e1c92d80cd06a20de41e7843d2092104c2df92530c1a11a47638aa7113e067451a432d887239540858485052a13547ed88af1d8e3e1c00a832d0c2a12da21cc4391e6a01ec26d81d11f0d136e8888fda89af0c8c7638015244513562818818896f12140358df6896b0044033865e891f4114244c45f209111be0838942888f1dfc5e24439890a0a54447442d9e7e1c9c79e4397888620ba1bac45f20490da66b083678ac6137c3c48416851301bc0ebc54b1a79068e2b187270bde229c3f04183828e3b220bfd1ad017905a6147811881cb02cc02fc59909e6017c38c830f086a16ec4d7408187fa037a03fcc130f76473a017c02f004601fc08781830102003c03f851b005e032424784eb0bbd020603f810f0a3600bc011815506ce21142d384d680ff00bc011807f0c06146421c8b0713ce09dc34280e5179a1544403808081cb00bc011817e81030da404086de80ff00bc01183970d1a044403f849101ca17fc2a684eb005e13b41cc802302d2136c32981bb086a1e3c20792db0346074a0b4c44725950396017802302de194c461407f822200bc01191090d1a0dd423781690bfe1224219877907160e1403f840105020af4072856f0ada0a240bd84eb03ad0a260178289123503962fa802f255608a4329842d01c90b3e1098e1282d305a416740e581ca034a244c111005e008c49c84f109de49bc0eb88970a2610a4968893e88df0444346802f00461844403816f0866136c0dd85c286eb044401780230d1a181c1ba861102de1772232c07500d23b4a21dc19d0f0d10ae2e69064884b15a4208c37f11ed0f0620082bc87734bec19d86ba876f15a41bf8d0a872f01ec06e42cf82221a342e18432858f008c15085d712950a2e1db841682e3041c1bf9219111a05c20c2d245112a10ea0b4c02f0c1e05a44034183805e112c5fe83e909da13ac23483990ca6210a0b4c2cf187a10942148c1d107a11b423885770b8205a20c0c25508e905c63938bee82df008c0b7413585061aaa040c3f10e8900be017808108be3d92040c02f010204d422f900a826b05c4040802f0d1a04442a68491061a26c426f8099026a060473f8fbf00d616220c0c17107820b1a09ac17102221a34248854d03021e3c0c184e50269060e0b8811101021a34248854d1362026418b828b005e117c35081110d1a41fc851832b03050606350817102220204346854d062e0a2c1cb4171805e3cd40c2802f0772412c3018519058e06040b882fb1fb63e1c8238e5502020fd6009821306590ee6017818520921a8430783b9059e3954823810f1f0e3f6c009806b09150b3e40384f124de167c2858513085210440bd4185805e0b3c80f417182e20612167c607100e4122126d24525ea1cfa0a1c37f2099045e1bf8926810b0dfc2694083a5da18bc2db8ea6805f1a34230808508be00bc088868d0002045c04084910a9a12ec18b809908ca0d3412682c707ba0a2c167832b05d6120c8a582950fb21f540a1912710be02f44d08bd10276020c71242eb896a004c00a8e1e8517181c01485810dea0cec3c9424d822e153418b808102220f04145824d05d6045a1a6c42b07e90b3e25880151db90a2e8ee82ce822f021401787970a121faa017c1110d1a00bc2ff880f092213ac24485c90ca6045a017c4b70d9600ba03fc34d00fd00be017828b0d1a117c25b82c70222135423782290b06164487285db0866254c2e1807908e224122e1c33107a60d341fc8390886704443468752822f160c1148591005e044434688c308660024207811711e913760098f6e88df144c285868d096e0b1c26a81110c161a44237857686630c1c1d3832107e20e42145c45f096e00bc303802901ba01e4365868d02221604198833b0b860c8414544b78222137428c86b1142e160c00484b689bb1e0c088868d09ba08a42c1856f0ada13ac2e4817a89bb142c26e860b89b61726223881289bb1a440dd84470d6d) (ReplayFast.packedGroup 6 0xdac0fd413b80c201ec03c83510216182c1a58ecf002a04ec7c3419383261072348c62b06a2274a342c0111d8d19be02d90448adb016c2b6466ba08a199e02d9020828f11c44918271028e1ccc335466180d2004469e462b88fa121479a45dfa0c2240c825434b8bbe14041a592571e6918767f192571fb5183e23e818e8c171ae429c45df9e7a25e482545dd80ca3b1a2dfc5bf20c2412c79e847d0baf303c2e8c4df095d16fe2808539070241342c8c591203d16367ee8fe31fca22e47ed45398a723cd22b6cfd32041157e2b291208a4f1f1c45f881b10a514560108900896b040c7c043e5a276342a1e7c01b0d050dd618a917c869712145cd42c19cae177472f4033804a0d2c293858c803300640888019006614a482b425d8eda20a44648bf520b5030e223875c803300cc8238019209e184c0df8f390aca04340618e590fce252482b88bd0b7d030e7c5808d802625d200cc033209e40c4823808d04ba413c2b280192046030c79c847f117e34943439058818744344a48975209d006600c904f0aca0d042f990590a02415c5978b950d0245f418c845d1e72030c20982b30f9615ec956408d806640c48238e59011a09764d68fde837f15943e4408d8aca01d40df90590d0e17cc073902306ee023476588eb1e7211fc45f408d8aca042c03a8011101225041e687b70fc602320dfc5650a02245c5ca80111e7223ac76540bd8a0604242b188e0811344045e04035802225d2019c035205a11f401981111d2246148174037a21a24aa019c035079e00cc01a902d08fa01cc08588b50aca34944108829206a44045088fd701ce0ddc3b6888701124482019c035006618ac8174033806a40b423e81bf006a40b472880bd203611f430e88b50aca34940c788212242440427c841d096a00cc01b86671e6102f623e80bd037f3f5c5088175902a458c45a40bd88fa17cc2ef4035806a044401a8175017a1a344da8374817b00d405e825d003624040ba845f00e206fc23e905d1fc23cec94c8c9d052217420dfc47d08be44347c6905d1fc206fc766425d88be1a344388341074e0c841f88401192a030c1604175891200d205ec03500e21a340ba847d136a02f47278f810206004c69e89970ad240a205ec07108fa091c058825d07ca13e4114855723262084414910123021074172879711ca113414880bd07fe00cc72442e5901a0b9490c43e5a1e220543ff916307ca1e5c472844d0522157c37e43e5a202206c406875d05cb040c7b7425d8d1a21c40128341245a15e41d3815906ee0c8427c869f21e24a0440a828321fe21420bace5500e23e1c0818013072e13e4937904882db040433087151a7903d628a817a806b00d423e807501ea03fc0b68d691aca2d548e589d9085e1f643f18865002a09740ba902084bb472c23e80ff085e0054764800b04ba414c1a18605041e0a0c355803120a90976283875720a21fbc82a416d88fa22d46928821220243cc42e8a1106fa04340b68fd50c3610720b6c00b0686181410782830d5600c47f240f5806a09740b680f507ca408207ac07508fa006c341905305ca3f7428381070eae2e6c828905517e21cbc2798f89080205cc00a80f51d910b9600d868308fa3e24919842f002a3b244758f3705ca15b2121c81b10521eaa0dfc01511a105b623e816d116a1594410882522021edc50881bf0d0e25ec7ea80e706ee199479788eb0c1e3b020dfc47d1a4a1594813897b0db61a2c247416d88fa006c0b688b51a4a20848808a110d063f8a0b6c34100361a0c45a8821220211f4692856500ea063c890841d09f210f456b81bf082610540d9816d0f9e221c97e8377091e090c6a8917c8a7322e479f425d806a097429c43e5851e01d423e86ab20aa1a2c1f245399cae11f403a8f892466182a12ec03500ea11f412e85d7116a15940c78821224244048798503083a392429c8fd48ca704140848f6e8baf01d423e88b50aca34940c788212242440487984f9083a12d42eb868701ce25ec1bb86651e5d175e8138e5d0a7300dc95f44b5803e23ac25a834501ce05741bb81b3110d12d64a28e5c84bb00d403a847d04ba22d42b2882122424404281841d088639221c0c50111e1097623e85f304ba22d408585651a4a209479e915319a212ba12ec5f308fa23ac08585651a4a397412e8ece827717cc23e8d251f1d00d6822803502763e1c92d85391e6a01c41c08ec7096a412229cc4850522260225ac503021a16fc21e89ff102e454c04987ef20990e0628184da827704ec030806d22163cd209dd04502763f6c281877b0ffe3e1c26d8ec7221a3cd4242829107fd04ee20c817d209241142f9904b0a020d04340917d074e0c2c7c38377020a1bf479a80c323ba175c82640359caa00d47c3925b00e2004c4e340359caa106425a803500da019c79a8ec7221200840be40359fb6140c084813b203e0a3c4e3877b21fe08ec1bb8759209a46ec1918539006a1eba09dc9c700223b1c09d88e51e6904ee2428291027628441c080bc896b3954331865282870a3c00884b509a61a2c0a1466380da019c79a88eb1d8d194e20c865302f9196600989bc8ca717cc82585011f0e110c0098105105d19363b6881b10522442315d033205a01cc058461d80de01a479888eb1d85185623e842e8c2301a4761460f9a163e022efcd252069))) (q (ReplayFast.packedGroup 6 0x180c0eb412d9c92178472e40dd9f06004c72840b18ac60a2204fcf850026394a025c00902220064025824112da1fec49c89bb135218a41f783fb0ee60ecc16188990401012e01d8009013e00647c58949002601e472c804b01b9027e096809f00763ce423f806f001204447c5810304b9027e01d801900f60024088910b1cb2027c09690231f16051c7ef810100e6030a04fc03b001210641669059208e0aa479c817f00de11fc7ef88d11f1500ee096809f007600040048111003202c4099862904821fec0b6826113760cfc1fd82c30ee504ce01d8009025a044400080b10832027c162824708fa006414e84bb0582072c09984670ad21d5c410882509f2440419290f30f6e13fc20e843d03fa0bdc0d28323066a0ce425e81f11e2a084400a805d00963a3a19cc00300023cbc2d18f80866b3c7c8a58fd485ef15a421983771a2e3cf47f184bd204d07f622681fb097a08fa099c47d00023cfc7f29029036a0a5437c895b03fa1ffc099881521e10b0614e803b001204b408880010162106400c82cd05821d5c7f0850720b90b067c88179002a4994768429d8012027c3468019083214740bf860910e9093622681fb11fe02e20f5cf9102f200544578ed0825b1224004409f8076002400c812d08fa044493380df00f644444d481fb047e05e404f875709f202e40d28335053905e62e68e5e825b0064004811101be064a01dc0090222006420c803b135225b41c787fb0396018403c82c50c5604b44cb8247076205e20b6c019001209043fd8363022225b449c8629113207ac1fd8320825b00240888019007610640be89a90c5625b4030838f113222148258c411fb500ee0b6803b00e601ac79a403b82da0024160803b0c9a12d408381031e2a3e447b782950ad214742538f8e807710640b682c1058a11f4004817f059a093432682470976040c7c88f6f1f1e1c9c28389ab025a00ea160c41902fa002420c82cd05823e1a166c111079e12e2160c16d058218ac82588d11fb50b067c380090a3a05b40bf904d203e3cd4825839b1af221920bfc1110d1a21c41a08579074e44bc4a3845f064105b616080730582002408880b11f1a0b341608009003201ec088910b048e137c23e814702da040c0bf416d9fc605b472e42cd85520b0423e82cd1f223e0404f81471edd0b36160847d11a2051c7f2810309cd0b062d382a980320024122c11124cd072603c81c8847f137472441fb8bd63e020e4c80f08e209c41ab89530155064e2d48e5482ff2e6c4678d3c82eb1ddc2ad8d3c82bf01bc0e4403b915643c2004c009209e00ec309815f1e7206fc823415f807600243098f8b209e006482387e71292004c4798e58807700248278019208e00ec7ef81090a06057c79c847f00de2bdc82d828706461d2a0afc503021200644d4807b2216416c72c808999e20224419403ba08e00640a38f3902be41641a28287021600ea0afc5010dfe02ee40b915310a900ee823806f08fe175c82d40098012003400c8419017600ec162862b02be411479b860d036a0ffc37c8283204247241a88379172a2aac27c850706724a7c829415f8c56140c508813b102a205c79a87ff22a60ffc04982832392413201dc0bb021a003400c815f2396411423e807313b21f640ba902102fe414c01d83510c5215b201dc0ff08b634f44108015002644047648e57083a10f401d417f813e2a546014175a08a01cc1548a152392414c1a885072241057e05d810d001a006420c850302be04ec0be415f8a0610641548a152392177c295835106f22de48b4864b01b711cc621833915dd02ee0868b5519423f6c23e88b5104244040c7841d002a10f44918eb28077059c20a40098032002401d89a912da0a1c3158f3700f20c8c8228ec901b63f740da8107161e02ec2838e5720a60f3c33340db86460d040bf90208077002400c89a912da0a1c31580610646042c01d85030abe2c3c0da8f3480770a1c19189a90076036c1a28fdb1e3e3f540af88b481b718ac06d8d25116a409c0af8f3c81b73cd480f839d209500ee1c78899110a1872004c03b20aa41140ba8fdd01b63cdc00484bd204105fe4c7914a801305d47ee904520aa064c004868302fd064e20c8175052e12e47ee904520aa05fe82985070ead036e822847d20aa006403d910b1cae036c2338ec9104244040c9409f8a0e0cac455809e82eb411423e9055003210640a382c51e6e05d4810829502fe414c16680e706a20de45b482450b2a45644968b0c82ff0d4447f4175a08a11f482a85f320a61c9c1a883790eae30a427c833915ad051e1f5801881b741141a8846f0cc100ee01d850301b604ee0ba90f081b7169c01d801901b6285434840db8076006493385df02120d44305403b80763f947ed847d0ac6042c11f403b81b6006401d8419068a039c1bb835102760024030807b0c5605f40c7855f118e221a09dc34501ce0ddc1669159222218ac2d3818f116a01cc4438821224206cc88084f9083a055c21e922d0829036e01d80190b1a07ec8ac82c105ee18ac0a3813b209641848138f3d1d9e01a42b1829501b605fc466413b8c56140429c84210276205482690291da21ffc034878c85ef006488881fb80c201ec08585be8277140445c85908077006420c813b0c0a00ea09dc58d004a04ec00741dba4ba0aa40ed82f72502) (q (ReplayFast.packedGroup 6 0x45a0d9c0290c0e112c17d85b51699068e0da865a8197190c08b868b019600c20a3c0750bdd04ce0968117006241341bc83511e6a407c303802905b2412c0c2872702663f6c0e281b5158d04ce08687bd06820a9c14d8375209104b60998031022e0d441bc81a30396075c0d981471116023409641d78046072c0f4807b021a23ac1e49159044e075c2fa85f7154e07ac1bb83890e8215443938b2905c207a41138b291476067416741eb821a01ec129825106160c2415683330099075e3cb80730216075a0e5c07b0046072c7f28115036641820e5cf9100e607a4085807b004604341e4915903d6397c20d8c1323c217d42fb837a83470d4403d904d03463f6c0d5904b0367180c49841ab865614140d5809283473e1c0858023021a23ac1e491590f2e3b1c2ee904b1caa067420d883b111a142c347840b0dd61edc27c84df20921c340ca86810d2e06cc5108154826700c408b810b06a2008c0b69029203e01cc8128681111607ec0d18fd502660b020d1c07b025204341e4832506ee188c129825106120c2c1568363009905467c88f3f02f2397c8268137820a054208bc117205e4154018837f026e3cdc14892290fba46040d190530c060f247ee85a511260ffa0d1c463208904de08b902f20aa00c409b9021051e20b43f191270b4a41146a483c6826f008c82a902f06fe01c430382d9030a414c393837906a2142491e8be5050625541c883fb1455045e01881370346045c81b8f312036159c81684bd11fe3f5c1e49034822f04dc0d182bf0062072c162837906a20b341bf8665022e3c52166c28f1e7e06942418203089620845ad90f310ba186a162c031026e068c0e5828f209a0b1478a856704e60e7c7b783c91f1d0b168268031026e068c0e582cd00260b1428f8e54859b0a3c2cf4117820a0a3c0388567105a0dfc25487e30e4a10b43dc88392546065c2058f1f023a045a0e5c07120523cbc1bf8567052248f4139902707923f520d1c1370062068c0e582a99f06222c0468e5083970d4401182cd0252072c15482f70c061024609844b0ede20b40fd82e485ef0cd417b41cba052072c28f81791cbe084c48a41cb80e6072c4458178859b008c16683390c060f246098fd50ede20b219cc37f064a0e7c19acd7703323e3a192cf811faa409c08688eb1a2e0f9476042cd80e6042c7c890291fca04344758ed1002a417c340865e834704dc8168031059a41340d186031f0e407c08b801309f639520d1c2f70346412a17bd02705a7159c15442cd80620b341e48fda859b413480f82c586a20e7c82542c18a7e409a0e5d02920c20a3c2cd41a38a0a1aba09bc0310c0e00a40e5813706a2068c81b8f310582304c74885ed111603720d1c0290c0e068c16c8c130ede0b142a59060858b0aa428285b91e7d04de0e5803106a201cc09b903705823a4416c8509206a037429f42c1821600a43038683206a40cc340858106460d0490785051fad04de1a88031034604a4160800d058e04dc16c80290c0e418460985090ede48e451541378052181c28282a9081221547c8843d1066142409b8e5e85830d4401486070d06304c3dd82c1091e3e3c685912d1d9d0b06039850510aa454c1548f910e22142472f42a986fe11e20d1c10b055204347f282d906fe068c1be42a9821600a434182a91fca3f8c1bf81a2855300a43038c130ede10241a087bd0c5e160414187df0bf21a0442882d306ee09545ab830284c30dfc44141db8052181c1a080830f79072e01881cb209a40b41a8925b06fe0b6423c904a839700a4341904d205a412c1a8837f0e4e12a423c82830f7a3f6a0d5cbdf0dcd00c60258f85207604140d59039006240740ed8565053a3ccc24187750396063c0da8260853b03344d441db809600c480e903903561a2c81d902b0aca076c79984830eea22fc0da897083b7012c0d58031203a0334025903b207206ac018901d205601d47c281db1ca6005c0259109125204f2018c04b207206ac81d8f85006240ac314838f110a08c47ec8f330aca11140da8ec5095a01e43d14031809640e40d5903b00623ccc24182910aca080c332882106ee460444283ff1fb100c60d5804b1f0a0a74086804b207640e40d5803100962d648ce845d029240fa14ec02120721a2c81d88e50d063b142b2903f039f258c01c871906ee137c4858b9d0f6106ae025903b1f0a04146ad904301b640740d5856300e6066481581cf1e66120c0e584bd1a7a09864b88260839f356c7c2819920560aa44ba88f3125106660398563020a0a3c1bf882d09521aac33287e30e561ca423b87b91072065c0cc840b034204742708117039d076e32c8681207d06ae0be80db809640ec8218f85020a40e42b180db1e660b140378483181e137c1bc841708da11c40d58ec5033a28920e5c09f22d9036e81d90432072158c0e5902b142a4104393837900e6076c09483e30a56036c38741db92e2076c7ec41cb8042158c7c282a906fe40fc14e868112e211e4820834325e2238c302820f041a0c54141821d060a1d641d487e30b1e1ee40e542a9813e25d214ec02122121a0c762817f208109864a7853b125105463a7829502a109763fa8416848f084c29a42018aca23da018c0312081072e6858ec4834b05e479f8a0d209905fe685913b1a2d05b630386bc828f3dbc2f08f8e8267) (ReplayFast.packedGroup 6 0x181c08681a586820692113c4f1095d086e23f85d6840740b481b902f11423f5a0fecec7002a3e1a0ebc47f03ad07ae8308fe30a062bda0ebc5010ba2298a0e5c829078d071603581aa8367206c41d889a82eb11fc037817483633c0477e86e31e0506ae3ae87612202458c3d541a98a060e5a0d2c20f115a174c0bb85d90a922042058d04720b602c479c405380a615fa041c0290c0e020c64641898062179c0c4418d8d0a39520c4c0311f1505b603a8610828718045704037806e04ac0a141698062415a0b3c031208d05565af8e7882a306c40d485970e11050e01b81430062157481e414b806240f20a1c04b0c02261c01b413d801240aa09bc0ff10fa159457f41338c4219f401c871901420c3a068c5011f9d032e07f864c806f00dc065835d01a900de06586070d7a00dc065850906ba181c00680210266043416c82c714560a0c2b3803101a240c2099c0cb06ba04b6018905a819700dc06586011aba0bfc2024121971e44c208bc067138d039603a80bc81c3102c8d481ac81a31d64254876f1826034206dc073136503468258727208d00de9338036819700240654037806e0d7406880d58062413a068c03706ba181c01080312062416c7c590470ac60dfc60987bb1a1644b47654037806e032c30088b1207d00de0108683006e40bc01b835120aa0dfc7c48021001e01dc47b8ec8806f0344004902d1aba0d047eb89db006e0372068c071004200241a882b70c023574191923306820cec06880d512de036c5be80bd22a63e442858ed081b722c47f040d5a2121e5c48b84d481a341347c38fdb06fe034472a88f712de3b1a068c1050a0613f2065c0db207902d62f185e909ed029e15d863c8077259495540318c8600c401d805f822200bc294903e808f00bc0be4031808e029c810866f008e029c810864300624154822835100be3cdc25e88ff0169017e02f807b008e4114039923306a20de482a80a71f12190c01880cb2216112c08684150826059c22e8ec9078e005489f40cb804601cc81086431cae004c3ae8d3d21e611cc1138213177e0a0c32480d101c62c92053c05f0c8600c43038985008e190c018805f02da3cdc7c4904506a248cc05381b31cad02d682983c91fb9029e009916c808f190c01880b51116190c018801d00be011c91980a7053a3cd47c3806b019a0a1c29d84d6816b017c0239233014e0a7434580b50aca032c3cb844d00f21dd422a81b5021a08fa065c0730eba28348798e29019a257c3df40b59e6a3e1c1fa8e54814f017c02386430062032c44580a70c86017c02392330c521a2c01880b51a2607ea05ac56500e645b405a40cba03e02e63038984816b3cbc79a860705b2209c2b28f3d0a7e3c7a053c64300be011c314868b071e00c40f582311faa200480f80730aca222c0fd82c0808f02d4321923306a2029c0968031111607a40a88047049a0f240fe404780e6063c1e591e10ec2001c3ae83cd090211dc24184df0a6609e43be90f30b0a335c78a8cd31c52105442782130f7e2efc21e87ad190e1c4c02380e1032902d63219233014e04b402f8031209a3e1c79a83f51caa112c06a904b03563f6c45784151d8e137c8a085b2814f190c09980311116190c0998073025a00c40d280a7021a25d40fd844d047e0b64241870f0a0a02e2053c643026604b4919835100be00c405381fb0f2e00a429d40a780e6236c5068f2e80bf190c08b80cb0cd6190c01880a7016a035422580cb022e1a2c02f901b019a188420a841301ca02642a782d080bf190c01880b51116017a072c44b003a039202fc6430062045c34580cb016a029c06a805f08963cd47c3806d020a033432f801512463b1a06ac44b003a180c17d84e9131210da02fc44b003a188405984150826017c81240b58196190c08b866b014e02d479880dd141a40b205ac643006202d41e486530196029c08b80d5024204f422680cd09061a2c2b288be8243032c0538643022e03543458f351f0e395403680cd0cb1035679780d5203d02d605380cb016a04dc0908f8920423cdc7ee90531cae01b4009848a826f3e0c80d8f31206a03747eb902d00de122a090c0b50ca6032c0538643022e048409b813d01721134266823e827b01d434580cd0cbd04de09e8121a03e3cd47c38fdb209639540368ce4816b029c06580b51f1240bc8108f37208a395c2418013031102d605380cb016a3e0c80d8f311ca2037409b902c816b190c065810d014e045c34580b500ea04f4090810d089a1cb48938202827b3cbc06ac1fb141902d6086901f1f0e39543318658814f190c01880a712d2045a053c0cb0c86045c33586430062029c06580b502862ff426f888b203e3f6c0b4904a814f032c32181170cd602d406580a71f06406c81a8e511fae084c3a840a78c8600c40e285f5022e035449187ef00ee11c42248429082e13dc2ce871d014e130c31c40d58c86045c06580d5016a1e5c4ba901f1fb60a3c0c640d5a04e412c05c813c816b190c06581170cd6190c018810d022e1a2c0e285f5016a442c22583e917fa16640aa82d10732210c29080d5061e26bc0798695029622720aac023133a086c28880c102a902d632180310046043488480cb016a050e154902c816b190c08b810d24661e5c03881430d16197c1e580b52049050e80f8e5502863b1a0e2c643130e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc2ff8f15020a13ec226807303690466747815f0525037603f80dd1e66012c79881191e6a189403a808515363cf428080391e2a137c0828959180a10f400a89231d1d046600480dd02fa01fc78a8105010a3cc479f80dd1e66012c03a856303863cf428091e1002a098c74740dd81ba01fc04280310b0e3ce206ec07f1e623cfc0188f151e7204142ff8f3500ea13ec22681b4810b3cec03fc08500fe04a406e902f207603540c2905081bb01fc0428129207603542ff80dd1b72415206ec07f010a04a4004902101aa40ec2ff90451f1213ec72b8013026a48cc3a740858252002404280dd203a00c481186250bfe20fc81240dd80120214094901d205200c4811901f00de17fc7c0810509f607ec0da4085825201fc004817501ba021408c89e1205504667c290390072137c33e8105019a1cb441c864e810b410c042817d0ac6052c3138975013e24a454d88af20823f645ac832b10fe0e4a042d04302fa40ac1468f85020a052c3408085125211c439884172082137c08c8d6112e213ba042d02b051a01b4082808481bb05d403f80dd025a00c40df89e1206106fe01890471f16041433e80cd0e5a449c3a7818907d2117443e412d81ba059c037812d11160622096c0311f1604140da812c81bb03740c28174836b1db4414883b06d1061634084e481bb17fc0ba8c09030a01fc06e904d205a0a341a8810b22520dfc3d487e30f7220e40cb840b023a3e1a06ec07f06a206142ff81b509f605e406e828d225209cc3b7823f004e304a0dac10b031b1db441d882915fe11620bac129207e05a43b1905f02d241240ba818d036a042c8198471082e137c6b0883521fe44a20dac5ff20663b3427d8e5b00223e34082824682eb417c0c690490ac605d482b829511fe233482e88210a3e43cc5df8e5a82eb41240c6862702ea3b342ff84fb006a396a0c6d03f025301fc0048129204219bc810841902fa3e24919905508fe012c4698135205e3c4c1a89053072a2ecc7ee801500263b244578e56826b1f8c8944129826a00240c681b50252012c3128a9b204e3e0408281d6836b06340048129009640a436e90270bfa37fc202418d826a01fc094818d036a042c4f0867d03ae40d4066898c836b01fc09a8129031a012c3128a9b026906360c6810b08fe06d4037847f0bae41820dac35112790696037821a82531064094418d8386012a09ac13500fe00243358009026a169c23f804b0dc6349482e418580da01bc816417580f211c41ab8271082e02ac31f859d07561c8a09ac1350e62012a09ac009083201fc0be905d20a21b7482f407f88be01fc017903e825300240be407f801201fc02382270d1a04440e48ecd1f1a0054081817480ff002403f804700aa0444364903280ff407c08886c92049015623f81110d1a149a004c0090106015434382d91e6615f402540098106015416c807f0012052a03fc08300aa1814789825101060154343923506861814036807f01fe002c978820d041e46c414182b50cba0d44363929f0a8e0dcc27c85ab02ca0c544e28377075a08ec34e87e309be1ee441c91cf09922d52041c02f057e02c203fc3430d0e0e9c1858f13246a18141c883f107e60ad446589c880ab020c02a8f371e6a157479f807f1e6604d47988075017a04a209ac2531e3e01cc05e407f80aa3cd40418f370aba3cfc2b1850905963cc403a807f02533c7c086834104fe0d841ba8f3a80ff38a479e84310a7d015604180550c0204fa02ac07f00aa4104041860100d6042c825847f0aba41840f580250682094c10781352069015603f80830c0204a42ae818d00360614086834104fe0d84106820f06ea0154456418d810601fc094855d0c020614086802506820d84106820f045a0dc445641859fb23f9436e8fda825301fc0418129030a063410e806b034a06fc101829d20990696815829d208506360c2807f025214ac1f180830c020d441bc81b5157234441f883f3067608220c2c55d010501fe041860100fe04fe458905080ff04fc28480830052180403f8fe306fa069203fc083027e412c2b28287206a18040148185091e01fa0c2c763010504fe0418509021600a43008231027e3f6c11f8565051104fe0358287027e037414e876302f104fe035853f0aba0d42041c083017300c479c40838162142404140b18096052a041c0b1045e076c0418323027e00c40c480b8827f00c406a8fdf0a0a416205cc3d71fbd02c602580b10a12052a058c04b029604fc05885b108e6308c56b80b9205e40b481a87d11fad02e63038874816313e4058902f206216e481640b18052181c05c824d006203540c48653016104fe0258681027e142481f413f8d02012c81f813f0d160de41a886810bee00a40c285b1084e308c36c8ad71fc206d45638ac320ba1a8c55c413f8d02012c81f868121de1a2c92284f906f20d4409f8c8d010636ec126905d252e2b1c54386a5158504fe01486810bee0c8c1a082ff1fc204fc29d9032827f041c1eb81b505aa063409f87a718250afe346857c84130ad410442b787aa1b441c842a9820e139a14ec37f053509be083900e843b006c4f592630556189c19d821d070609ba14dc50505ad0a1e16c855d0595094e012834113d509464589032849b00a430387bd021a0d0414d88ad0c5e142447e41db8c0e13ec0ed42318052) (q (ReplayFast.packedGroup 6 0x22e02880d10056126c68e810d0422036c04581130236429c7d28ee51fee159c00a857082370144068802b09363474108808b0226036c086811b037200547d780bd21f106e602880d10056126c68e8211011625d4089411b9dde02f475b411381b603fc0068fa71dce42ac16b909f166a067409687690ad2111415487b705063d4c2398bdd0329022e068831b03ce095406d8d1d042200ac07f808b022606e47e0811b1a9906e6068802b021a0c6c0f38255011603fc68e821101b6044c0f88f031d72046e28d81ac8227014477d81f11f71022e068831b03ce095406d805106f200ac07f81130236090404589ad1bf5022e2b184e30372022c12942419d620394560411b82260c6c0f382551a3a0844015810d01fe07c44d68ebf035a2c0c3f141138636079c12a802b01fe01440898ea91f922d3c2b481b902ea022c27141138636079c12a8d1d042200ac07f805103e23c2c5798569037205d4271845d0226046c209857b131507c600a92c5231e43cc3f18df303e1034606890a300a203448548fab03eb072c77541cd80a242a2068c05101a2433c06d810b1dfe3ef486b819d025a159c1bf869281a307340d081f51f96311439880d083eb07340fa868712663c34870822d8aca10420fac1cb035e3c3a0e5c01512e906860288fc500a2068478340f1802a03c20d0c42521bd067e4ba8c4505d6140439883dc831716247de417b891a0b82028c22d00a21534186868d0222124426f88d9005e3edc1468ef680ab09d495e40518a9a0c4c18b868d00a201541c781f50481015611680510a9a0c3434681110922137c46c832503163eac0e680551f9605ec78e418b845a236434681110922137c2a6830d064a0a3477581cd00aa3c340bd8e9a81eb153418983170d1a044424884eb09da1acc0b282bb012a470423480f482f718842a68313062e1a34088849109d613b40bd867308d2123405383df05b105ee088817b0376171c24a873907420b840b240f18026386a028c0510a9a0c4c18b88d90d1a09b431188750d8a2d5c04a8b3d0caa05941c4867080a31534186868d0222124426f88d9045a0c2411688d90d1a044424884df0a9a0c3419284eb09da01447d58055039a3c747e584050e623f3c07880b302f60bec2e3818b06460cac17f8f7c81e323642a6868d022212443c784eb09da00bc0f483151c8a11a4961817b10960b92028c22d01b6236434681110922137c2a6830d064a15a43c78313062e13ac276802f02060a347758cbf19760dfc02a81cd1d363c3420287311e1e072c059817b05f6171c028845d081e06e41e380f104aa2084412882902ca078c87987b709fe1dbc1de8211032e1bb43ac81f10342067c38b8285064e1b32028c0170826074c96d843d04aa0aec25f81ad01a61f7402891010f960d7c75e41cb9c420c5420d845d03950c967de828d1dfd062e2a6831311b20ccc192845d03720f1c12a818a864b104c0e9843d04aa0aec0d6833d06490cce3468111092213ac27680b302f6171c2a6831711b20c2c1c883d50572034c199845d0c6a0f1c0c5c1e303162082199c41303a610f4028825525be06b4192cf7d0fba44041af431588262fb496d43099fa20a3478842ff8a2e4a0a17dc49109da077429642f785d6073414a8e3a851b0a3409641f590ea480c338829f03e908a60b282bb2599049e0328103025a20bc3ce84f9033a040c2c1822909be155c093882b11ed0b960888f7d25fe0c6c2b083d307220fec1fc83a904560f0a170c2a50f8a034a116c0ad0459089e11386ca85b30e2c185428987220fe4144416b80e205aa144c391062e0a2201dd231007508b611686ca85730ae424a873d0cd106fe41b882909be311c0df42d79f4e005477342d59f7a3f3c0e686e31f950b1e16782d5002a3bec78581cd058d0b567dc8fc9039a0b2a167cef3002a3eca14dcfa3002a3b8a126c001049906c637081b1002a0a6a166cfb1002a3bc2165c2c7002a260a163cf090dc63c12162cef5002a3ed2160c45d03a50afe00980111d510ad6034864c853b1db4414881b2136428c85886e3122242b214dc97f1f750a5600980111d450a363ce914885130fec1d48a98850f0e243af42778cf22cf42f192e51b7d09ce85f8e8320224b0c86e41b986fe15a40dc42538216464207ac0f50079094615d81e2849b461c3b78dec848f21f457d888084633bac01a8e74845b07a4113c47104fa291c6cf91c1012a08aa077c07708d603ba10ec07500ce3bea10dc4af2496137c4129153110108260f881ef06460a0c1f3420380e201cc81641eb9176432a0b7c2770046180c287816f02f5076e896910d08a1075e18392d70611075605e90b2839b01d40de847d198a449c3c841c9802206d20dfc5632261045e0088116835f1404622418580e208e2035c06b053505d6038857682bf0864260414b88ca10aa020c013008104d601792f2825b040c2854129802e1f4a08cc75b001103768108037806e002205cc0d303a9021622581ae80ff021403f80b908be3cda05cc08500fe02e4799804b02323cd406e862915361bcc2b28f3d1e2a3a3c0af8501039902e603f8119010a037433e84e5017104660048129083205f4094808501ba01fc0188f390c4e3c540828f3f15363cf42808cf1106620ec8808cf9087a248c08c412980fe3cfc0188f351e72) (ReplayFast.packedGroup 6 0xaec04a81e30c76029c16e871d0de211a433481dd25c6055c2e5849880070f740d081f1000606cc8c387bf1c890016000808b0d16341c310805103d200140fb821d008a038c30483e917fa112c00e845d08da137c42392fd0a9e016410f80d911660e2c2b987090c6e079c1868f071f8a452400a819d11de1e6a022c051000a07dc10e811d008a03fc6f390da808b014400281f7043a0004045868b1a0e18840f4876701ce055417782ad02ca0aec3048095004e05dc31d800f0e3a01f404282d1082a144402280c9086905560fb808b00a20474345865f21b50016045868b0c4201443218461000a023c07f899f02a201c409c838b0e761c2c38185570f8215cc2ec88470b8216f41688417087a117431b863103c60ae43348211050605547ac82cf0a69055607f82090ed21f641658cc5224e0d7c89889cc8273038c11482bb070a0c5c38f83ba811f038c34586210ece08a41c5873b074246ec38187c107b615cc42385bd082e18c433440058002023c0868004811f0144045868b08c242fc045868b01ce0144000808f02063f12047c051219e01440f48227043a022c345811d085e25dc0028473055a023c7b440e7862614bc183408f81161d9c31081650576025415281e30c7619a410886f1011e2b6a002c05101161a2c23082728003022c4b480012136022c02889690e6207dc09c80012152042c0028fa51f523a8c17b82b4800b036c35082e10539000604581390e6207dc4b480050216000406d80e702aa379c8614155859a068414d40e7821a042c045873102721a840738de703a20b52073c1f705d609340e6834c8003022c3b382c50a620c4c0b280950576078c10886210c761a2c0dc8139000a1cc40fb89690002036c32f8adb064646ec378831109f2202c861400181161d9c16285310626059404a82bb238211740f182110e6207dc34589691a0e0004175824d051e4afc41487d521fe08ec1bb80e723761afc3da855722620b3407882d9088638fa09cc0e30166046c09c831703720bc417a82290e6e1ed418887c1044504e60f382af0575046e0718767058a08a2002c73103ee014410e808b12d21a8437082c7000a03fc0868de70eba046c13b90bd088e0602002c08b12d21a84028873103ee1b841638767058a14c41898165057602540f191c10422117409c815501ce0ddc002810303010556028821d01161a2c1378285138605540de413981160b1429883130576078c108873103ee05dc0288969043a1a8437082c702722b6c6f3875d1ece0c8c8668e81217a06043bf8397051213e497142e18026243a0e8d01503a23a12134c31704d248ba144c64d05110a6e14d8e3c85b30b341a681c90a06206c20f42c587160cfc8dd42bf9f5a279487c42af8d160e2c19f8304855b0e2c19e885882271724089429b80220bdc7524289978a403a0aad12702aa370c4e04285a13e3ee48669009043a190213bc11d1ce226fc740821d1bcd047615f811d1c810976081876122c60f1a045c25d063612ac045425d81160974132c62304da099407181e7062e2d5c114827707120abc338425d811607a43cc42598bd205ca07dc079238e09ac6ef8d9107ee1684174816507124b3c15689d701f6178c4d24241877e125a0bbc99d02ed08d689c8525082908c60828231123a0a6c7718a9d1e9d08c677684391ead088626f825501c107c671e80111d49073640d883b10f5072612682ea837f097420941b99bb627520d0c0150026388208ec2bf002a3872071c3131b31022e02881e90116038c08e81752132425c4ba86cb053505d668e831b03ce0b8c34081750055047607190a3023a068444586cb023a038c11841a181c6022c84d411d839a038e045805103d20684071802b0d02347418d80ff021a01c40f3825505c606e408e8175850a1a6431b83e9025104768008fb1217642d40ba80e1023a138a0dcc31b03ce1a040df82410d9634740df82210636079c12a8211005604340dc90071df20bcc4f290c50386432a0dcc31b03ce0aec12a81b925f2097c26f80e0837300ac07f831b03860cfc32283771b0a08d414782c482530c6c0dc81ec81c7038c0d086cb1f7a435c77f837f098d038e07181a1011604a43658051021a47fc1e28fb700a204348ff83c5219208b477b419984f21edc41a8825048d04a607181a101161b2c09481991c8a00d4756419985b2009c0688c8b1c420edc0cc87bb04b23a12094cfb72192034473d4113803a13ec2258bfd0bfe0b4442381290a86127421a40e38d9607c40d080510392044c00e84fb08960fa45fe85f50bfe0b4426f899d14720d6c10f80e30442200c1f78b53168e095407090d68227072486b80db1f7a03c48058e7d06fe044a0e4c1f10342222c1448fd100ea39140e481091ef907260e48eac85130a2416cc0751d1633d4154c83b1052091a144c10500ea03447108015036907c6365808b2172022c0d08fb703963bda0d0c08b034201c436581f0850b0dcc6a085cf25f107c618d81e704aa00ac07f868100a206fc0f882418a3e0fa45fe86370f4907c616788411b0906fe68e831b03ce0b8c0f4822b03730fc429782890c89068636581a082ab3ecc0aa9002834301440d090ce83033f1c3988fc28237404c398900e82270404388875d1b0a1e743bf818081171b2c04540d1820a01d40098cf5037d))) (q (ReplayFast.packedGroup 6 0x3fc08681e703da02dc12a836506e61914176825f06ee137c2658833106a440487f8bc1030a3982094c12920ea42547ce90931cd60414044c501011104a601583fd0251023e06685ff0bfa180404780e325f204fc83c907506360bf412f81e70442418a09fc6010bfe023c093c0c520e9023e30085fd019a023c085812705fa0992093c0c308ca04fc05e81271fce0434015906a827f3b847d08015138e3fcc086802b2129049e05e81271fe204fc84941278a0233c40a2883508ba43fc0e982550359023e30080c3024e033428086010bee17d40628edd011e01a407f815102720e2c39d870b0aae1f042f2845d037d049e30085fd019a3e7c0618edf002a01a44e380051fe1033630080cd024e051c00a80dd01863b620a3c0cd0c023e62093c601019a049c83380dd0bfe41c41368f9920f6243408181c51e8d049e30080cd01ba17f42ff8f990bee01c40819087024e04fe086802a824f41c405b8397105e399c21e90870826105418d87a50c6e079a066c00100fe049c7c480cd205e0ac42ea835106ee23dc0c14127800219ba090c0012055041e037913f134103b683a803920f1029607680770ad20dfc05240c180ae030406680010062411c079c88b031225d2068c00102d1033602b85ff018222c40009049019a01d4000807f05921cc4000807f089641744f48f8d1cb633947f040cd8002412400081470ec6000403f82c908961e5c7c6905f020a06d2060c00100ae00bc06a8057000217fc017813e8123041c0818f7480b7000403f4057800201fc0608057000202c4086800b001a016c81d90391fb20454398904080b70004066800d01fe043402d800103d205f400080b1021a31145ac8731033d016e0008071208a016c1a880f320aa0dfc04880ed014b02940cd819709c61edc12a88250241024604880d080b7000402d40c18182015c00081e9024e23ac88680d10ca605f403a81b104c63e147298ce51fb10346000904500ea0342093c0010182015c0f481810d0205e4093817d0aca064c76281cf1f09064e00081af0aca259c2a841278002051c1a881271d8a3e1481c9043076e0dfc3db897d104a0d9a093c001028e064c09341b1800206cc72e419fa0963f8c07290608303030402b8001028e07a40bc817d207e15940008181122e41720c0c0010301064e00081fd030306bc0de41798002411402d80f282af159448b4127922e25d482540f380023e248228ec9084a4152068c00120a63e2481d8fdd19b2395a048c00101621b8c0f4809101e603440ab89c681a300047ed8f6f1fca034472440f382f208fc0728192812300047c490451fba395c03a80908183000439880b080af0444294819f000201c40c08017221a06c40e4805701e63b340608f8c81e7000481f40c182061a3456d8127042210f424886d70976017202bc001221a442c00b868d064621ac1d3830d06421a7c1b680f300ae0174060843d0a8a4b7c0dd803d255613e426f81cd1f1e0cac7b741cd82060a344178ec48393000488681a0837b3e3c00a8ece834312dc7c64181800201c40d081810fb61e5c81f8f8d1d9a06e62218126836700048208f8f01223f8a0d8c0011f1a417c82484251d9906060008181207d06860008e5a833f0d6400080b0830300047c68fe10122396a0abc07502f9055623e88b5104220948809153083a2f3c44040f986e20782078c01500ca3602074c45d0d890326039825c80a7291c13e86cb08e2248c31080528187291c13e82270d9611c44918621160a014a048c0130202030a045c19d002a01d4898915f0122156412b80e880a3004c00a8e18800307a4028808b0d1618840628001071e09a413683fd0c8e19c48dd81e307b60d9416e829f05850316345831b0e321a644b1838b03ca0dcc2064003821a000a02cc1650cea029a002c0e3021a0ab43b3822880070c4c484400181161a2c683805103d200040018005016603240fb860907d22ff4225801d108e4bf42a7805d00b2076421a821f042203e4062910b2152428c0fa82be81930014001800101161884345805108c2023c07f899f02a2036c09c838b0e761c2c38187c10ae606fc2de86370c62078c33482b904220a0c84d81ef0ed21f6416b891d04623eb2022c29505c238ea002c1e9044e000c02890a91f5607d485140038002022c3458d070c4201440f480050006038c059804503ee18241f48bfd0896007442392fd0a9e076410f843511660e8c1c587090c6e079c1868bfd09be222c192404581161a2c31080510c86118404780ff133e0544038813907161cec38587030aae1f042b988470b7a105c22e86370c62078c3348211050607bc3ec9187224e463c89881b103660b32001c0050216000c002804500e2379c4ba90d2808b07a41138003000a011407883291c8901160e482a8800707a411380050002022c3458461008a0434001815501fe01c4230810d00061db441d875d2202190c48c887b033e4032001c3dd00060cac1a6404581161a2c002800101ce022c345846102160114064815592ea42e2064c071008a463c3ec891901161d9c345862121aa10bc23980c923760c8c56d81f304220a0c0f182bb0e761c0c3198668819318841bb838b09a6059415d8283012a18ec3788668808b07a4113808b0d1605dc3b384610c420f740018323065646ec1a6838b02ca) (q (ReplayFast.packedGroup 6 0x124418684df00920a3476e40498a9a0c5c088807904d60fdc07d853b009216820f6cf9d210e228c0ba81ed002a081476e41ed92f2078680f81ed20f6078483f41ed822214a483f41e19f2e0414262831b03ce09540618ed7033a031484182fd2116138c83241dd83ba41bc241907283bb121423f907c839b012c80e41bd87e20f0204dc0010136399a0c2d2fb0c0a1a1c1a1930703ca0c14005823303cd05fe18b831b0d0e124c0e6830a82870c6c30284930546083a092c01b043207fc97d810d06824acc37d830a8197002409281f503fa05fc117814301963d640f681dd1ec248ec18d891303ce0954129417f828607f409281e10012032c7ad8f4f063a08143118185037a3a5478c8f61216a0ddc0bf867b1ebd07f60928009024e07e64aa81ef867619120afd2ff02be0cec29140cb819604940048127069218140f7800b041e0f5432241ef824a00ac00440cb80120724004805303f207840048125063a07d4340802b0636126c07f810d03ce071419d864507aa083c05c92f903de170c34c84df0c6e104c21e8ab71e560d3406541f98012014c48941f5824a002410c8d1c83df3a5c7178f631ea2045c793414180a601840f74119a412013c08c827502820aec00d8009043207fc19d8857030507ce203855483df093c48941ed9c5a002400880531d29078609f812483bb0024062812482eb05d4029807e82eb3d14703807f03ba3d347a58f450da63d1c0ba802b1e86043405e8f2083bb07747a5417583ba3cbc18d84ab02e9077636980c51e5d0746081847d0a79073e3c9825082870494004811102860ee497f41438286073c02d86d2839f044433f800925fe0c6c1b7833b256a1a643908390824b04940818f1c824b3cec02981cf1ed23d9474d8069024a3cec0008f4b258e2c741aa8f5d0c0a3dac1c08f6c824b3cec74d8e3300223d9403480011e9638cc0e78f6903a23cb4452876522021dfc3ce812503ca08440d48f5d0aea10f46438f1c824b00047a58e33061a3c74092847509be0cbc20a86f5087a27fc7ae41d180023d2c97d81cf1ed200941a085f3021a1b947b6831712320f843038f5c839f04443468f3b1e3a073c248854d1d36137c186828c807f153497d8183009e0864940803f0449073e79d81430d95060e97d82190036060c02741cd85460f643c989c88287050c01787fd1eb9050e0a181cd0ffa3daa0e6c1cd0012014c3fe81cf1e3a3a6c03480150196040c4cb41cf8ffa3d920a1c143039b016c3f24185a4fa06140de4181a5f6060412841c9a5f606f493e8286838b07940f3827b0f2506f693e81bd0ce22cfc2c941c18242418a087c10f0f66143409441bd855619c20aec0370c0224820a9c10b02063e6207cc15302ba36341b680f8836700945b3827f02ca0cdc300827f0f2608320d8c0631b7106be0168013096106b623987490a59067e08885d500c60c042fd4193806e091400441898062408a0c2c3871335060e2a9915504b220120c0c21505761e4c38f8b4682f314bc1a382ba82972c7401b4145a5f60aec027414188461bea094c6890a32136205cc31d0636347405c91e90f26103438d864506864be205cc13f0636079c12a92091a3a2584340831d02524be412f869903ee049c25584f30c5a18dc06d811d12d60e9468985fb082619140fc845106ee23b41df8d85017104a624d83430c0a04a209fc601116104a6322820f07520ada093c31d0576078c0f3831f0f25033601b901a8127018c6044081800201fc0a680c1206d018e04080630072000406685ff0bfa18040be809300ae40d42b281050a02133c419910119f210f40008203122e311420984711255024e01c800100fe175430085ff02fa020403180cd0bfa0e3c1a880730126418405e83eb1fc5024e000807f00e60414280893d122e2154239883504f2024c1318796810300e42ff8081011f000402b8f82810303340318039000201fc7c385d5071e3e4403980bd07d63dba031c039000217fc7c28063019a00e400085ff0bfa01fc8209039002e0304815807b23fe04547ec40638072000406685ff0bfa01fc8208e5304261d447ec89e90bfe00e400080cd1ca6084c2fe90410ea23f6404f9039020a17dc762806915b60c8c086830b06ee080201cc0cd011e180403185fd204e140403f80810bee17d480f8f81020a409401c84f50e3213cc26f85370142239c1bb8565106620d488082791782342c72788911d81024e13380de811f17fc30080632039020603185ff0c02407403180cd0bfa1804040902720521404049883322022f04727408180c617f43009027019a042c06685010102018c300807f20521284239902501d6023c1e88ec0811f33c441a827900fe005c03480bd028a3f5422e84131f02113c1db81c10282406a040c0630c02407a031c0cd0bfa18040478127027e420409485010d963b5c0318e650b6e0184127814a80c7023c300813f019a049c2fe90810d963b5c2808f970102018c7a24081811e180409f80cd024e17f484090830d963b5c7cb850101024194845816981260dfc2b5413f8c02023c062907e825304147cb4127811e17fc300906e81770ddc099408f8c0217f42ff80cd011e04a4093808f0c0217f42ff80cd027e180473585fd0c02110c8498501017633e209fc13f0251051e0398918827f00ac18d8d1d001a) (ReplayFast.packedGroup 6 0x1f9c00a80a4811b0154054856503c101ae0548111211601ac02a80a9021a0784051819d014e02ac0468eb48157015405481e101ca021a053c08701520434053406b810e0154054810d03c201ac053c0a71fe501ae03880ff06fe01ac0cb40a382220de405481e1010e010c02a810d1efe02b47d085030d0e0c041bf852b17ad021e021805501523e54043907901720782043c0a900863e540868fe90156015408886e10d1606c4839814903e6078476a81510aca056c0ce80eb010e000c18780ec810f04440a481b10152010c0868fe9001600342ec80a30b8216ec06b80cf05be06f415e817307b6021a051c0030266241c39a80a3016e28ba075c1491b4609042de81308157010c02a80a901563e540f080b90c4241e205cc1f3045a3b52055c5f9015202ac0f080ad81523dfc02a8503022204ec01c8f9a81570154054810d014e02ac75a81e1011b02340568fd4811b023472540ab814e02a408681e10bf217d4683861f1fe63fb42338d7d076d029e02a850300e202a407f81e10aca179442a845d106621b420940a580aa140c0548111017a04ec77081b11db5022e03186088087010c02a80a903c2036c2b2808b014a02ac0538f9e8157147c0918974814b022c0548043014a02ac0b780eb000502ae05480550086078406d808b0396159476f80a79116048c29f40a580aa02a408881e10aca05d42228ed302b63b6c01c86811db9022e05481e100aa01ac08680a91efe010c75a8fe700aa04440f08565076e342c7f9837712c6000a035c2790f6e20d4412813680870644021406586fe01aa021c0a903c20154054810d00ca010c0618fd48087010c0618f8080cb030c727404380e603fc006801302c21d741e6877f08ba104c20b843d09be010c5f1808a80ab02a405580b90222037408a8211022201c47cc810d1fd603fc02a8e6700ca004c0f391b70eba095476c877f01e20674643845d07da022a02ac11100e23e640868feb01fe030c76c819d002a04b4053879d0f6e11740528054822b044481081111a3a421a05cc0b9015503660888127006d02e60888037021a03fc05c80d9028605ac1088219022905ae088803725f6002c0f181e504aa0bc4106820700c6013415980cb071a436a0a1c14301fe04340888037017242fa0a1c0d901fe0434088803701724b1c37a8211022b3a0c086811101fe3f14808801302d6321a06cc111006e4bec07f810d017210f420a85751a72027408890bf08863a0a05fc1850686050a055c11101fe02a4833810d006e02e485440a981820004088800b001a01fc0188e91205e40c48168115017d010605480ab01b2066c02084570f0d07ce061901c83e3117c83a4039807210120f6c97503c106fe3c7825b255506e606e802f203906be0108008834b00bc01b827b0a12181c01481790c5e085c0f941a380b6046a042c0950c6a0212091c4b1035e048a0a4c5e308d206fc0498148800b18840a48413000a058a028c05103e102d605a884c832b01d492741878e3a18dc0df4131920e000a091c0151c29046e22f800281f7393c1cb901c814f3e640a980f104aa492400140a588ba104c1f4843d20e220bc6fb8131032a114c0f0408b82c230943884065861a3e642c484df0f0e019476c81531f32004c3ae877f0eca1e743b0916308ea105c12a826b08ba07848339131030e3612032c065087502160f18d9f0455019e33485ad244d01568bb81228007000c84680670362000c846902500ce1b8c84980a520ea0154735804920d6365c6c986d703c23e74061811b1fde01d476e8507002a1d843bb882f17361e148b1843d087e110423d841308ba022a033c04903c240943658edd212a41ac1bf85691f3a040c685819d0f6e138c4128255058244c202ad025005a089c76e801103c2021408d80a520ea4094001908d005a089c05381e11dba0044024906b00ce1db412181750222153434680e709223e74186831700aa059426f8397251a162427c88451fdd029e76e8011009241ac03380a7210e06e47ce40a780064234371892f21250296001908d0bfe13ec7359025044e3b7400881e1005e02164ba90868007000c81240058e3a06fa001c643014a03ec83a802f210e01247ce896903ee424c76e801500063fbc0f0804920d601c401790870aca14fa001c6210d16001408682ad0006009c3b3800f02ca0254053845d08da078403e8177180e02145e5415b834605d208dc1031f3903ee07d8e6b0832029432181a5210e044408d860902b5069607d8e6b014a078423e88b51042440450880051fdd044e30781e081f7012483581e11f3a11f40d240a5809241ac84a80fb02ea044c843802f20ea078423e80a51cd63e740d2c013020610ba052c04920d6078403a802f20ea119c1bf8569104a1edc7ce81031a16029476e4113809241ac0f090951f3a190c0fb837f04023b7207dc0fb0226042c843411381f603fc84a804920d607840898377094a15e48498f9d068a04047f74113805e41d4024906b0cca118c37e855711aa424a07dd09501f6421c0f0804920d600bc83a848505221aaa07dd095009241ac0898e6b01f60982089d095009241ac0f08563034a127c83a851f212503ee321801103ee3b72024d025009241d401781ed022603ea0f6cf9d1dba012483a802f210e072c0f040499f3a07b434681110a9a)))) (q (q (ReplayFast.packedGroup 6 0x106370802b0f31001e1028007019201a4003812b0082026c0ba8105019207840378079002a041c734409b97fa02640718d3880f300ac76e4041800e032408d806900de009c0a88e14804f009c020800e80df03243ca406983c2004c3ca83cc808300ac08440078236001c76c801503c201a40649085025603a40ba876d10521e544d040078192046c84281e100f209ac04d811701d2003c0098175004e01bc0038feb0efa041c22e804081d3046c0a940c9829a046c0318bd509f604740ac804301d203240f041598d1613920a6c10517aa046c03184fb024613940f0814d02ea01bc0da868b0085055e0f0811b20e23e540f981cb1da9054600a83cd03c1052603d800e800b00140d24143800a075a09fc005252903e600280f88137001404d413b800a05fa09bc005035904ce002815e826300141984129800a04a2073c00501cd04b600281da825700144ef4033800a00ca093c00511c902660028098822f00148914115800a26a2088c00523750436002910a821300141e240ff800a0e9a01ec005007903ce00285f081e300141d040ed800a1e82075c0050dc90396002849081c3001414b40df800a493206cc00522590356002823c81a300144fc40cf800a1d9a062c005183502fe00280de817b00148ee40bb800a056205cc0052211003e002800e816f00141854043808640a2047c419011d02b608481a8815701cc0ab40598c3e0162054c1dd1e91029e03d88c0813b040404e40a580d632aa049c45f0125028e0d9815c811b00040f04087800a47f2038c005060501ae057807e80cb17d40b14043a12a00ae002802a807300bc0f8400da0760004838400b88a20b42002c00507fa002c08880d5001a0012005c03900d61a04032800b00860622035c00100721a04032816701e602c2032c00502220156031918c80870ff400240398016000c000800501a20036313819f00fd002e00281110016003401b927d25f6100c8e3816507120cec15386d5060a077c12540058222010c01b800b017e00140868039010e405a01cc111008600dc97d803900aa0bc418b808c80ab00e40888043038a00da01cc04306760fcc0328087022200dc00580a901460be401c8055255a083c0ef85f5168e06dc89b40558222010c01b810d000a0194365808700aa01ac14182b303060d3403887e30eb24062038c0712581028e05280430676021c02a800500d601c40058111006e04340f3830504aa17dc1078283014608da052c043010e0154002806b00e2044401b810d06ee0bd40f382550472028e3f18b032015021e002806b00e2010c0888037021a03fc06c831b03de48240f3923b06ee09541a68d8480cb04440218037010e01940f780d880cb0194088810d000a06c402a9015200a495c805408d80161e4c0b281e305b6081a043c111006e4bec17a838b081901960958042800b01ac0388111008600dc07f8087000a181c96386f50aea084421e80a3013a01944c38e8a80cb023402180050aea10f408880370dea084407f806b00e2028c04e92c7010e015416980651d0a28fc06540a380aa023402180050c0e021c03580a31f960b4c4c38fd0814701540468005010e01ac021855d147e032c0328fd0813b0d3c643408d808600142ba843d022200dc37a8211258e181c043800b017e015486a8c130f023f3c6438e88800b021c0058043022200dc05f8055000a2084419808d048e4352046c0051066208404380551176091c85c84df00aa1414043806b00e2044402180370016043430b8eff022e136c72292090432060c0a282f10566081a002c08700d601c40218111006e4bec02a810d2202023428280a3000a0d7c43d89c7087a069c209841508ba137c69c8c07013a391400a89231c35001608881b10d16015468390b910de0012051c055011a021c0358043022200dc0518fb7014a1b2c77b40a58a0a43242b3816881470154043806b00e20444021803725f6043407f835f10f6246421e81a70826105422e84df1a72301c04e8e45002a1b2c70d408d810e002c0218111006e02fc86380870016010c0888037017e4bec02a810d13fe10f420a8d39013a140c5e08e88810f002c0218111006e02fc97d92f900d601c402a868101b20c6c043825f0d320cec8f481e709be18dc2a0825501c2104c3ee87e3087a440441c89ff03d501ae0058043022200dc05f92fb00aa4be403590a521461a0409f831b04be0314850869909be429c3868618810f04440218087006d01ae021810d011a04fc7fe80550086044401b800b017e01cc2b2806b011a04fc97d92f901463eaa046c0550aca01ac04680730016010c0888037017e4bec97c80a31f463eb4963853f03ee0112051c00b0086044401b80bf00aa028c84d90b1258e237c73a40a38222010c01b80550d02036418d825f03de1a648f484df06ee255438691f7213902360218111006e04347fa8ffd010f07e406c406b8016010c0888037017e0154086806b010e3ffc92b8ffa810f159403985030fce44847d4801503ee3ba2035c04300e60154086855d027e07547fe404380aa02a40868111008601ac7f390630a060784039813b20d206c405e906c80d702a4088806b0362021c3f78002810f01ac345808701520784056808d022206c40388055021a028c75a8fed116a20940a487b7000602ec68540a380aa) (q (ReplayFast.packedGroup 6 0xac00690c9076e3eda00bc017023101ae97d80bd019e073a027c553012e013a034c053000207ca006c00d0056426a02fc31701d50176060800d0241016601590b8801b00340038001007a01fc0358d571ab640e482180311f0a01ec2b1810d013e0f341e58b11031e161425184e10b5e121a006c009000e07a400640578012015c02c8037203a002402c80370116015c0048037204a22c4025405980ae011c02c8017005639ea02cc059002e00ac73e4059802e01640158e8880b3002402b800700b2005c28092571a4a11cc0158e751d0a157430f80630cda3a2a02cc00900ae01647338009006e00ac0048e82802f002400b803680b30164015805c802f038c00b805e80bb038c00b805d00bf08646b5814500ce4ab202ec009210d016600480dc80af002400080c100a240bc0288009000202fc72b405180a2015c02c807b0002043472a405980a20164280856521ce4674419845d220245cc67c405980a2015c03d810d0002394a02bc0c100ae0f4473689e91372098a02bc0c1000207a401781c1015640b2028c0c100a20f44086806100f64294017810b0aca0632028c0011cb9012600080478056000a022c009006e1bd42ba8211087a0272020c0010102416a01fc009006e0d0c09d8184807b045402d403b8012052a01cc02b215100be000892a8033034c06b807701f9002622f80190182002402e800280131a3401d8047007200241a0802510e203fc2bc805106261bec1c881770f95002634680390afa002400c802f0076011c02484df00ae00f401f80db061a01640208045051a3f3c7e58fd102e23df202cc0390012015c01f80f680af020c01c40518d1a00ec023813080931a3407240459cfa062c80540419dfe3c3c7868ebd11ba3ab201cc0190182046a004c03b0d96002402b4019805e1a3401d804708be00e42be80190d9600fc02290b3215a3eac0e890a2807f051401f821900360acc95640398236011c000832c805f01240174009801206bc05c402f805e00ec3658039035e002405c802f807200bc041803d8ac200ec023886b06760e441d481e6805f00bc01e8319062e40fa01ec03908be017401d8047037e02148d9803d00124b64140806905420fcc173928100be4b6c069811f026900f602391b304aa00bc02c81950d1a4bec15d833b00820ddc37d83d500a24a040488d850079021601d81bf005e011c34680850afa013c0288087124202440f18793067601041bb86c10196426c44190c2810f17d45a380950c75021604386010109021e0d78d290641021601d81bf168e10041904069835e00241058d2900cd0176480834310f204ec0d74059805e011c346803b212e42ec1bf8059019615f47d882cd216e040c4414059805e145481c81332171007e00f80e0807b011c017909a807700f43448d07005e00ec2fe80b080771a24683845f007a0164042806900761004079845f00af011c017903300ae409201dc6891a0e117c01e8059010a01a40438377080200ec26287f90c42011c017830d06da026404d80a100fe029c087805d014a248c14087970c760a6437892a9026a137c3348283011e40ac02b81b8811f023c081828d0f3e3b0a02ec6891a0e117c01e8059010a01a434f84010c42011c1e8801701ca0174140840f0c79029e23480ef050218f2052c02f13d9028601e802f0161026e344803d005e026a04cc03d005e02c434486730252026422f803d00b219cc3448d070c0202843108047005e17642b787010c6202940e0805720e902963448d070c0200f402381a3082604b406d80a5011f023c7c040a5882604b421e812909f2117c08181a1105d028632887f6810b188406f83850e3e03fc1d780a10e0618ec35f874680d3117c01e80590d12341c017832102ca158443580850d8601a404dc57d0161026641180e4810b1a24683845f018a04a414c84690cee4b6a034c45f007a0c84435856100b205943fc86210d12050c08785db08d219dc31c82990e8603140a7803d0d12341c017860902f601fa02cc68907de0fc405e82ad0d660c840a1403d8ff2188434480e500d213ac01e8139016606ec078403d81ea026434480e7019e03942758d07005e1824042803d08d219cc209805909660e2c1ef8110810b1a246838099005e03d430480e7019e039431084d101e20aec02c816503c611a4374808501aa0b742e2866881331a24683857d00f1007e10c801e80f302f40c0401f803e078c6a281e502f2081c03380c7027d01be030800f0042244a034c94d076a3382029c12700a5019e15082b302c9017e2e381c68093000402f4047800e000401780b1000e0004017804708be40fa023c007000201fc0538007000201fc03d810d0f2e1a3422f804700e604541ac905d1f1a040c8c7875d026e1f6402491011fc2144c1af4049856201ec35a801f0b16019a023c007000207a40234041867602da013c4230491001e01381c9000d009e0c98007800e046c06e802b0091001e0038419004e07344518027000e1064054817504360782013c02700fe243403f807b021a393c0f08271006a3b02013c00703c209b4486817508fe086a003c157004e001c0524027800e052403f400782ae046c095800717fa026407180271a71001e0ab812b02ea001c08d81e1040a01047cc8123141901060ab80410086001c08d81b11f35) (ReplayFast.packedGroup 5 0x3df408281ab2015002e004803700220084005800d0c5e085c646800f00cd002e00480370026002420c80111aba00dc09380210016090497d803f003a003c11a82150036019c1a9820f0bee02dc5cb80d30032371c32b401d8012004401b80eb25f6078c10381ff009a0f5405b401b8af648ac20a400b8012176c2ec800a801f002402f8036800b002401b80250022003c002827b0146006c00e846908da007c20a80d108a1007e00480250022211c3fa84f703b2153c05d401d801200dc209841700ca02d200dc009030e18b431b86330515003e004803703ce367c00783b301460f8403c8b5303a5003e0048007006e078c10a8025002203e4007807d1aba031c5a3820e802f01f407640158012004c01b4011801200dc19d80108027049497d801b0432005c02780e080234bec02e4007845e000e00880030256016c00340118006001c000807f001a000c00880150c46001c00090490012001c00e803d0002012c1a892330baa0ac41bb8f8d001201cc0318013083634f444684730ddd0076003803d0002417a00ac00d000e0004340804b00120152008c00300ae1a1c003800d000224cc02540038012000c01c902e800700440008015008e0044001802b2145000e001802b0021000e0088003001a032c7d580530282090c08282931dd5005600480110002042c00e8063002a41a4001800d002200040aa81e0802b0024085801d00c6000c00681270c0a01bc013801f1dca429400a8918803f0024001800d00c600443028027024e042c0148eed215e005423e895d0fe639dc00f8ffe8053002403180110006003492b802b2159009e7d48fa524ae3eb200ec011003a009c01d8068804f0124008401d8022000400e801303da000c0068443024e01bc0568919072e1d7427c877f12ea3fdc01990a4803b00047c98127052a25d47d240118012000c0068037019a01fc09e80631f0636e4082817d206e1cc481a808900a1000e0048003019a01fc0188023017240c48168f83005e05b408281b503620102001c02b0002000c00886070dea009c10b802b1ffa01641a083e100e10046008801d0052003c03092c7006a39bc0228fa5006b004400e92c7006a014c014800f00c2385c0228ea2806b00d4034c02b1ce90076000817501b20784769888b006a3982008c069000201ac00880c31da50046000801d1cc200440f6406b80d202bc00780c300f901a60148053001e02bc03e40278dea085c10a80290c0e255401388fb0819017615d81c5025e078a02cc341062e01c2006c00900ba003401b901c801b0034034802b1ded0036000800d005641d2006c059001200ac85f819900d6))) (q (ReplayFast.packedGroup 3 0x30400080052049001e0038001800200140234007801248cc003400b8182000a003c41900fe001c0168056800f000c00280c1000e07ec00180c1000a030c0914007800603040028007001e00440058113211d00460048003000a421430a81e0801f003c0048003000a03040159086801f002400180050182018c6dc8043001e1d843b6916310760da4046400f8006001403a808c801700140a3808c800f000c00480c10832001406e90270a02078403a80fa800b002401b802b002a0024003800b006e014c00280cb01ee003c00b800c801f000c004806d001e404400881ab02023f12008c009219d003e001806d138e) (q (ReplayFast.packedGroup 1 0x70c0018001000a00c400380c12045001e00480030002003c003800d00fe008c05c800500c6024c00580dd1d823e040f0902918261eec1db400f8006) (ReplayFast.packedGroup 0 0x80030182001481280050312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39187 : (runProg 6 (evenMask 217) (s39187,get4 s39187 0) p39187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h13 h50 h52 h66 h74 h77 h89 h98 h101 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7362 u101 101),(R u1 Z4 1)⟩,⟨Z980,Z5122,Z980,Z980⟩,⟨(R u96 Z1652 96),Z5778,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2614 113),Z6698,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z258,Z3863,(R Z7610 u101 101),Z258⟩,⟨Z1142,Z5250,Z1142,Z1142⟩,⟨Z1991,(R Z6000 u101 101),Z1991,Z1991⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6865,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4821,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u89 Z1299 89),Z5378,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2203,(R (R Z6178 u18 18) u74 74),Z2203,Z2203⟩,⟨Z3152,(R Z7014 u101 101),Z3152,Z3152⟩⟩,⟨⟨(R u13 Z624 13),Z4972,(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R Z1488 u25 25),Z5576,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2351 48),Z6404,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,(R (R Z7202 u18 18) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7494 u18 18),(R u65 Z126 65)⟩,⟨Z1029,Z5164,Z1029,Z1029⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5827,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6728 u58 58),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z289,Z3882,(R Z7663 u101 101),Z289⟩,⟨Z1180,Z5268,Z1180,Z1180⟩,⟨(R Z2029 u101 101),Z6040,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2999,(R Z6904 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z480,Z4878,Z480,Z480⟩,⟨(R Z1359 u74 74),Z5406,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2233,(R Z6228 u74 74),Z2233,Z2233⟩,⟨(R u118 Z3202 118),Z7055,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u13 Z678 13),Z5015,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),Z6458,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3425,(R Z7226 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3710,(R Z7537 u18 18),(R Z162 u3 3)⟩,⟨Z1076,Z5192,Z1076,Z1076⟩,⟨(R u52 Z1826 52),Z5855,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6757 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z328,Z4754,Z7781,Z328⟩,⟨Z1198,Z5303,Z1198,Z1198⟩,⟨(R u112 Z2074 112),(R Z6092 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,(R Z6946 u18 18),Z3044,Z3044⟩⟩,⟨⟨Z541,Z4911,Z541,Z541⟩,⟨(R u89 Z1400 89),Z5522,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2261 48),Z6280,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3259,Z7095,Z3259,Z3259⟩⟩,⟨⟨Z768,Z5059,Z768,Z768⟩,⟨(R u32 Z1574 32),Z5713,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),Z6574,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R (R Z7271 u74 74) u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3822,(R Z7566 u18 18),Z194⟩,⟨(R (R Z1120 u18 18) u54 54),Z5223,(R (R Z1120 u18 18) u54 54),(R (R Z1120 u18 18) u54 54)⟩,⟨Z1933,(R Z5899 u18 18),Z1933,Z1933⟩,⟨Z2832,Z6806,Z2832,Z2832⟩⟩,⟨⟨Z360,Z4778,(R Z7850 u58 58),Z360⟩,⟨(R u96 Z1236 96),Z5353,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2140,Z6124,Z2140,Z2140⟩,⟨Z3105,Z6970,Z3105,Z3105⟩⟩,⟨⟨Z567,Z4932,Z567,Z567⟩,⟨(R u32 Z1432 32),Z5550,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2311 13),(R (R Z6371 u18 18) u101 101),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3321,Z7144,Z3321,Z3321⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5082,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),Z5744,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),(R Z6622 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3522,(R (R Z7317 u18 18) u58 58),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7370 u101 101),(R u65 Z24 65)⟩,⟨(R Z984 u81 81),Z5137,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1656 96),Z5784,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2626 u116 116),(R Z6706 u58 58),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z263,Z3870,Z7616,Z263⟩,⟨Z1154,Z5254,Z1154,Z1154⟩,⟨Z2009,(R Z6018 u58 58),Z2009,Z2009⟩,⟨(R u113 Z2936 113),(R Z6881 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4842,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5390,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2214,(R Z6186 u74 74),Z2214,Z2214⟩,⟨Z3156,Z7020,Z3156,Z3156⟩⟩,⟨⟨(R u13 Z630 13),Z4985,(R u13 Z630 13),(R u13 Z630 13)⟩,⟨(R u89 Z1503 89),Z5583,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2361 48),(R Z6420 u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,(R (R Z7208 u18 18) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7500 u18 18),(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),Z5172,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1799,Z5831,Z1799,Z1799⟩,⟨(R u113 Z2725 113),(R Z6734 u18 18),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3886,(R Z7670 u58 58),(R Z296 u66 66)⟩,⟨Z1186,Z5285,Z1186,Z1186⟩,⟨(R u48 Z2039 48),Z6054,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R Z6910 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4882,Z512,Z512⟩,⟨Z1377,Z5411,Z1377,Z1377⟩,⟨Z2238,(R Z6240 u18 18),Z2238,Z2238⟩,⟨Z3225,Z7061,Z3225,Z3225⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5034,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1547 96),Z5692,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),Z6466,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z7234 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R (R (R Z7543 u18 18) u58 58) u101 101),Z173⟩,⟨Z1088,Z5196,Z1088,Z1088⟩,⟨(R u98 Z1846 98),Z5861,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2797,(R Z6765 u18 18),Z2797,Z2797⟩⟩,⟨⟨Z341,Z4760,(R Z7795 u58 58),Z341⟩,⟨(R u32 Z1203 32),Z5308,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2105 u33 33),Z6100,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3048,(R Z6952 u18 18),Z3048,Z3048⟩⟩,⟨⟨Z547,Z4920,Z547,Z547⟩,⟨Z1404,Z5529,Z1404,Z1404⟩,⟨(R u112 Z2275 112),Z6288,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,Z7103,Z3264,Z3264⟩⟩,⟨⟨(R Z774 u77 77),Z5063,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1578 32),Z5724,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R Z6590 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R Z7277 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,Z7574,(R u1 Z201 1)⟩,⟨Z1126,Z5227,Z1126,Z1126⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5956,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2837,Z6814,Z2837,Z2837⟩⟩,⟨⟨Z378,Z4788,Z378,Z378⟩,⟨(R u96 Z1244 96),Z5359,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6140 u101 101),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3121,Z6978,Z3121,Z3121⟩⟩,⟨⟨Z590,Z4936,Z590,Z590⟩,⟨(R u96 Z1446 96),Z5561,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2315 13),(R Z6375 u18 18),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3325,(R Z7155 u58 58),Z3325,Z3325⟩⟩,⟨⟨Z936,Z5096,Z936,Z936⟩,⟨(R u32 Z1629 32),Z5748,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z6638,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3530,Z7323,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7380 u58 58),(R u1 Z36 1)⟩,⟨Z989,Z5141,Z989,Z989⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5813,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6715,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨Z269,Z3874,Z7629,Z269⟩,⟨Z1164,Z5259,Z1164,Z1164⟩,⟨Z2021,Z6024,Z2021,Z2021⟩,⟨Z2985,Z6888,Z2985,Z2985⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4854,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5394,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2224,(R (R Z6203 u74 74) u101 101),Z2224,Z2224⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7035 u58 58),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u13 Z637 13),Z4995,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R Z1516 u77 77),Z5638,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2375 112),Z6436,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,(R (R Z7214 u18 18) u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z153,Z3684,(R Z7508 u18 18),Z153⟩,⟨Z1044,Z5181,Z1044,Z1044⟩,⟨Z1811,Z5836,Z1811,Z1811⟩,⟨(R u118 Z2774 118),Z6744,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z308,Z4739,(R Z7685 u58 58),Z308⟩,⟨Z1190,Z5290,Z1190,Z1190⟩,⟨(R u112 Z2058 112),(R Z6072 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3030,(R Z6916 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z519,Z4900,Z519,Z519⟩,⟨(R u89 Z1388 89),Z5417,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3236,(R Z7083 u18 18),Z3236,Z3236⟩⟩,⟨⟨(R Z723 u74 74),Z5042,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1557 96),Z5697,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R Z6482 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3441,(R (R Z7257 u74 74) u101 101),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z185,Z3759,(R (R Z7549 u18 18) u58 58),Z185⟩,⟨(R Z1093 u81 81),Z5201,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1869 u116 116),Z5865,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2818,(R Z6794 u18 18),Z2818,Z2818⟩⟩,⟨⟨Z349,Z4768,(R Z7802 u101 101),Z349⟩,⟨(R u32 Z1212 32),Z5330,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z6108,Z2110,Z2110⟩,⟨Z3052,(R Z6958 u18 18),Z3052,Z3052⟩⟩,⟨⟨Z558,Z4924,Z558,Z558⟩,⟨(R u32 Z1414 32),Z5538,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),(R Z6352 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7110 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5730,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2463 48),Z6598,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3467,(R (R Z7291 u58 58) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z211 1) 13),Z3853,Z7598,(R u13 (R u1 Z211 1) 13)⟩,⟨(R u118 Z1131 118),Z5231,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5966,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R Z2864 u54 54),Z6822,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z385,Z4796,Z385,Z385⟩,⟨(R u89 Z1283 89),Z5364,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u98 Z2170 98),Z6156,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3135,(R Z7001 u101 101),Z3135,Z3135⟩⟩,⟨⟨(R Z613 u74 74),Z4946,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1456 96),Z5565,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2342 u101 101),(R (R Z6390 u18 18) u58 58),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3331,(R Z7175 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5103,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5764,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),Z6646,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3543,Z7330,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3649,(R Z7396 u58 58),(R u65 Z116 65)⟩,⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R u52 Z2646 52),Z6722,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z277,Z3878,Z7653,Z277⟩,⟨Z1173,Z5264,Z1173,Z1173⟩,⟨(R Z2025 u101 101),(R Z6034 u74 74),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2994 u114 114),Z6897,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z475,Z4866,Z475,Z475⟩,⟨(R u89 Z1340 89),Z5402,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2229,(R Z6218 u74 74),Z2229,Z2229⟩,⟨(R u118 Z3189 118),(R Z7044 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u13 Z644 13),Z5000,(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R u32 Z1523 32),Z5661,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R Z6440 u58 58),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3412,(R Z7220 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R (R Z7531 u18 18) u101 101),Z158⟩,⟨(R (R Z1067 u17 17) u53 53),Z5185,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1815 u97 97),Z5849,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6751 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z321 u3 3),Z4745,(R (R Z7773 u58 58) u101 101),(R Z321 u3 3)⟩,⟨Z1194,Z5298,Z1194,Z1194⟩,⟨(R u112 Z2067 112),Z6088,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R Z6924 u101 101),Z3035,Z3035⟩⟩,⟨⟨(R Z533 u3 3),Z4905,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨Z1395,Z5488,Z1395,Z1395⟩,⟨(R u48 Z2253 48),(R Z6264 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3251,(R Z7091 u18 18),Z3251,Z3251⟩⟩,⟨⟨(R u13 Z738 13),Z5053,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1561 96),Z5702,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),Z6490,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,(R (R Z7265 u74 74) u101 101),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3763,(R Z7562 u18 18),(R Z189 u66 66)⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R (R Z1896 u33 33) u53 53),Z5870,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2823,(R Z6802 u18 18),Z2823,Z2823⟩⟩,⟨⟨Z353,Z4774,(R Z7817 u101 101),Z353⟩,⟨(R u32 Z1221 32),Z5336,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2133 u97 97),(R Z6116 u18 18),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3099 u116 116),Z6964,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z562,Z4928,Z562,Z562⟩,⟨(R u32 Z1425 32),Z5545,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u13 Z2304 13),(R Z6366 u18 18),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7138,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5739,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z6614 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,(R Z7311 u18 18),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3857,Z7604,(R u65 Z226 65)⟩,⟨Z1138,Z5241,Z1138,Z1138⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R Z2891 u116 116),Z6849,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z403,Z4817,Z403,Z403⟩,⟨(R u89 Z1290 89),Z5372,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨Z3145,Z7008,Z3145,Z3145⟩⟩,⟨⟨(R u13 Z619 13),Z4960,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u13 Z1474 13),Z5572,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6396 u18 18),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3339,(R Z7181 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z969,Z5111,Z969,Z969⟩,⟨(R u96 Z1648 96),Z5774,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R Z6690 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7363,(R u1 Z5 1)⟩,⟨Z981,Z5127,Z981,Z981⟩,⟨(R u96 Z1653 96),Z5779,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2615 113),Z6700,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z260,Z3866,(R Z7611 u101 101),Z260⟩,⟨Z1148,Z5251,Z1148,Z1148⟩,⟨Z1993,Z6002,Z1993,Z1993⟩,⟨(R u113 Z2930 113),(R Z6866 u58 58),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4822,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5379,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2204,(R (R Z6180 u18 18) u74 74),Z2204,Z2204⟩,⟨Z3153,(R Z7015 u101 101),Z3153,Z3153⟩⟩,⟨⟨(R u13 Z625 13),Z4973,(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R u89 Z1497 89),Z5579,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2352 48),Z6414,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,(R (R Z7203 u18 18) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7497 u18 18),(R u65 Z127 65)⟩,⟨Z1036,Z5166,Z1036,Z1036⟩,⟨Z1796,Z5828,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6729,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z293,Z3883,(R (R Z7664 u58 58) u101 101),Z293⟩,⟨Z1181,Z5269,Z1181,Z1181⟩,⟨(R u48 Z2032 48),(R Z6046 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,(R Z6905 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z481,Z4879,Z481,Z481⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨Z2235,(R Z6230 u74 74),Z2235,Z2235⟩,⟨Z3207,Z7056,Z3207,Z3207⟩⟩,⟨⟨(R u13 Z680 13),Z5030,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1534 32),Z5685,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),Z6460,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3427,(R Z7229 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3713,(R Z7538 u18 18),(R Z163 u3 3)⟩,⟨Z1077,Z5193,Z1077,Z1077⟩,⟨(R u52 Z1828 52),Z5856,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2787,(R Z6760 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z329,Z4755,(R Z7791 u58 58),Z329⟩,⟨Z1199,Z5304,Z1199,Z1199⟩,⟨(R u112 Z2076 112),Z6094,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,(R Z6947 u18 18),Z3045,Z3045⟩⟩,⟨⟨Z542,Z4913,Z542,Z542⟩,⟨(R u89 Z1401 89),Z5524,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2269 112),(R Z6282 u58 58),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7098,Z3260,Z3260⟩⟩,⟨⟨(R Z771 u77 77),Z5060,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1575 32),Z5714,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),Z6576,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z7274 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3823,Z7569,(R u1 Z195 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5224,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5903,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2834,Z6809,Z2834,Z2834⟩⟩,⟨⟨Z374,Z4779,Z374,Z374⟩,⟨(R u96 Z1238 96),Z5356,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2143,Z6134,Z2143,Z2143⟩,⟨Z3108,Z6973,Z3108,Z3108⟩⟩,⟨⟨Z579,Z4933,Z579,Z579⟩,⟨(R u96 Z1440 96),Z5551,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R (R Z6372 u18 18) u101 101),Z2312,Z2312⟩,⟨Z3322,(R Z7145 u101 101),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5083,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1607 96),Z5745,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R Z6624 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R Z7318 u18 18),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7374 u58 58) u101 101),(R u65 Z25 65)⟩,⟨(R Z985 u81 81),Z5138,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1657 96),Z5785,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z6708 u58 58),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨Z265,Z3871,Z7617,Z265⟩,⟨Z1159,Z5255,Z1159,Z1159⟩,⟨Z2010,(R Z6019 u58 58),Z2010,Z2010⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6882 u58 58),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4843,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5391,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2217,(R Z6188 u74 74),Z2217,Z2217⟩,⟨Z3157,Z7021,Z3157,Z3157⟩⟩,⟨⟨(R u13 Z631 13),Z4986,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u89 Z1505 89),Z5585,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2362 48),Z6422,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R (R Z7211 u18 18) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7503 u18 18),Z139⟩,⟨(R Z1040 u116 116),Z5173,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1801,Z5832,Z1801,Z1801⟩,⟨(R u118 Z2764 118),Z6735,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4733,Z7672,(R Z298 u66 66)⟩,⟨Z1187,Z5287,Z1187,Z1187⟩,⟨(R u48 Z2045 48),Z6056,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6913 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z513,Z4888,Z513,Z513⟩,⟨Z1380,Z5413,Z1380,Z1380⟩,⟨Z2239,Z6242,Z2239,Z2239⟩,⟨Z3226,Z7064,Z3226,Z3226⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5035,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),Z5693,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),Z6468,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7235 u58 58) u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z174,Z3733,(R (R Z7544 u18 18) u101 101),Z174⟩,⟨(R Z1089 u81 81),Z5197,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1848 98),Z5862,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2807,Z6766,Z2807,Z2807⟩⟩,⟨⟨Z342,Z4761,Z7796,Z342⟩,⟨(R u32 Z1206 32),Z5309,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6102 u74 74),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3049,(R Z6955 u18 18),Z3049,Z3049⟩⟩,⟨⟨Z548,Z4921,Z548,Z548⟩,⟨Z1406,Z5531,Z1406,Z1406⟩,⟨(R u112 Z2279 112),Z6290,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7104 u58 58),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z775,Z5064,Z775,Z775⟩,⟨(R u32 Z1579 32),Z5726,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R Z6592 u58 58),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,(R (R Z7287 u58 58) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3829,(R Z7575 u58 58),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1127,Z5228,Z1127,Z1127⟩,⟨(R u98 Z1963 98),Z5958,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2838,(R Z6815 u58 58),Z2838,Z2838⟩⟩,⟨⟨Z379,Z4789,Z379,Z379⟩,⟨(R u96 Z1245 96),Z5360,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2164 98),Z6142,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6979 u58 58),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4940,Z591,Z591⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2316,(R Z6376 u18 18),Z2316,Z2316⟩,⟨Z3326,(R Z7167 u58 58),Z3326,Z3326⟩⟩,⟨⟨Z941,Z5097,Z941,Z941⟩,⟨(R u32 Z1636 32),Z5749,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),Z6640,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,Z7325,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,Z7381,(R u1 Z37 1)⟩,⟨(R u52 Z999 52),Z5143,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5815,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u52 (R u50 Z2643 50) 52),(R Z6717 u18 18),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨Z270,Z3875,(R Z7630 u58 58),Z270⟩,⟨Z1165,Z5260,Z1165,Z1165⟩,⟨Z2022,Z6026,Z2022,Z2022⟩,⟨Z2988,Z6889,Z2988,Z2988⟩⟩,⟨⟨Z470,Z4860,Z470,Z470⟩,⟨(R u89 Z1335 89),Z5395,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2226,(R (R Z6204 u74 74) u101 101),Z2226,Z2226⟩,⟨(R Z3181 u58 58),Z7036,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u13 Z639 13),Z4996,(R u13 Z639 13),(R u13 Z639 13)⟩,⟨(R u32 Z1520 32),Z5642,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2376 112),(R Z6437 u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,(R Z7215 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3699,(R (R Z7509 u18 18) u58 58),Z154⟩,⟨(R Z1063 u17 17),Z5182,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z1812 u97 97),Z5837,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6745 u58 58),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z309,Z4740,(R Z7686 u58 58),Z309⟩,⟨Z1191,Z5291,Z1191,Z1191⟩,⟨(R u112 Z2061 112),Z6074,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3032,(R Z6918 u18 18),Z3032,Z3032⟩⟩,⟨⟨Z522,Z4902,Z522,Z522⟩,⟨(R u89 Z1389 89),Z5452,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2243 48),Z6258,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3248,(R Z7086 u18 18),Z3248,Z3248⟩⟩,⟨⟨Z724,Z5043,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5698,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),(R Z6484 u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,(R Z7258 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z186,Z3760,(R Z7550 u18 18),Z186⟩,⟨(R Z1094 u81 81),Z5202,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨Z2819,(R Z6797 u18 18),Z2819,Z2819⟩⟩,⟨⟨Z350,Z4769,(R (R Z7812 u58 58) u101 101),Z350⟩,⟨(R u32 Z1215 32),Z5332,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z6113 u18 18),Z2116,Z2116⟩,⟨(R u52 Z3061 52),Z6959,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨Z559,Z4925,Z559,Z559⟩,⟨(R u32 Z1418 32),Z5540,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R Z6354 u18 18),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7111,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5731,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2465 48),Z6600,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3500,(R Z7292 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3854,Z7601,(R u13 (R u1 Z212 1) 13)⟩,⟨Z1133,Z5234,Z1133,Z1133⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u118 Z2869 118),Z6825,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z386,Z4799,Z386,Z386⟩,⟨(R u89 Z1284 89),Z5368,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u98 Z2176 98),(R Z6158 u58 58),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3138,Z7002,Z3138,Z3138⟩⟩,⟨⟨(R Z614 u74 74),Z4947,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1457 96),Z5566,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6392 u18 18) u58 58),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3333,(R Z7176 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5107,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5765,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z6648,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,Z7331,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3651,(R Z7489 u18 18),(R u65 Z117 65)⟩,⟨Z1021,Z5147,Z1021,Z1021⟩,⟨(R (R Z1786 u33 33) u51 51),Z5824,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u52 Z2647 52),(R Z6723 u101 101),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z281,Z3879,(R Z7657 u58 58),Z281⟩,⟨Z1175,Z5265,Z1175,Z1175⟩,⟨(R Z2026 u101 101),(R Z6035 u74 74),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2996 u114 114),(R Z6898 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z476,Z4867,Z476,Z476⟩,⟨(R u89 Z1342 89),Z5403,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2230,(R (R Z6222 u58 58) u74 74),Z2230,Z2230⟩,⟨Z3191,(R (R Z7045 u74 74) u101 101),Z3191,Z3191⟩⟩,⟨⟨Z671,Z5001,Z671,Z671⟩,⟨(R u32 Z1530 32),Z5668,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),Z6442,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3415,(R Z7223 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3706,(R Z7532 u18 18),Z159⟩,⟨(R (R Z1068 u17 17) u53 53),Z5186,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1817 u97 97),Z5852,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6752 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z322 u3 3),Z4746,(R Z7775 u101 101),(R Z322 u3 3)⟩,⟨Z1195,Z5299,Z1195,Z1195⟩,⟨(R u112 Z2070 112),(R Z6089 u58 58),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,Z6925,Z3041,Z3041⟩⟩,⟨⟨(R Z534 u3 3),Z4907,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u89 Z1397 89),Z5497,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2254 48),Z6266,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3252,(R (R Z7092 u18 18) u58 58),Z3252,Z3252⟩⟩,⟨⟨(R u13 Z739 13),Z5055,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1570,Z5704,Z1570,Z1570⟩,⟨(R u112 Z2428 112),Z6492,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R (R Z7268 u74 74) u101 101),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3764,(R Z7563 u18 18),(R Z190 u66 66)⟩,⟨(R Z1116 u18 18),Z5217,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5871,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2827,(R (R Z6803 u18 18) u58 58),Z2827,Z2827⟩⟩,⟨⟨Z354,Z4775,(R Z7827 u58 58),Z354⟩,⟨(R u96 Z1229 96),Z5337,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2134 u97 97),Z6118,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3101,Z6967,Z3101,Z3101⟩⟩,⟨⟨Z563,Z4929,Z563,Z563⟩,⟨(R u32 Z1426 32),Z5546,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u13 Z2305 13),(R Z6367 u18 18),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5741,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R Z6616 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R (R Z7312 u18 18) u101 101),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R Z7605 u101 101),(R u65 Z232 65)⟩,⟨(R u118 Z1139 118),Z5242,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1988,Z5984,Z1988,Z1988⟩,⟨(R u113 Z2921 113),(R Z6853 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z404,Z4818,Z404,Z404⟩,⟨(R u89 Z1292 89),Z5374,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2193,Z6166,Z2193,Z2193⟩,⟨Z3146,(R Z7009 u101 101),Z3146,Z3146⟩⟩,⟨⟨(R u13 Z620 13),Z4967,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u13 Z1476 13),Z5573,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6398 u18 18),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3341,(R Z7184 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z971,Z5113,Z971,Z971⟩,⟨(R u96 Z1649 96),Z5775,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6692 u58 58),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3577,Z7339,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7367 u58 58),(R u1 Z12 1)⟩,⟨Z982,Z5132,Z982,Z982⟩,⟨(R u96 Z1654 96),Z5780,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2616 113),(R Z6702 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z3868,Z7614,Z261⟩,⟨Z1149,Z5252,Z1149,Z1149⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z6878 u58 58),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4825,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5381,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2205,(R Z6182 u74 74),Z2205,Z2205⟩,⟨Z3154,Z7018,Z3154,Z3154⟩⟩,⟨⟨(R u13 Z627 13),Z4974,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u89 Z1499 89),Z5580,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2359 48),Z6416,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R (R Z7206 u18 18) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R (R Z7498 u18 18) u58 58),(R u65 Z128 65)⟩,⟨(R Z1037 u116 116),Z5167,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1797,Z5829,Z1797,Z1797⟩,⟨(R u113 Z2718 113),Z6730,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3884,(R Z7665 u101 101),(R Z294 u66 66)⟩,⟨Z1184,Z5277,Z1184,Z1184⟩,⟨(R u48 Z2035 48),(R Z6048 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R Z6908 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z483,Z4880,Z483,Z483⟩,⟨Z1368,Z5408,Z1368,Z1368⟩,⟨Z2236,(R Z6232 u74 74),Z2236,Z2236⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨(R u13 Z681 13),Z5031,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2401,(R Z6462 u101 101),Z2401,Z2401⟩,⟨Z3428,(R (R Z7230 u74 74) u101 101),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3715,(R (R Z7539 u18 18) u101 101),(R Z164 u3 3)⟩,⟨Z1082,Z5194,Z1082,Z1082⟩,⟨(R Z1840 u34 34),Z5857,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2795,(R (R Z6761 u58 58) u74 74),Z2795,Z2795⟩⟩,⟨⟨Z330,Z4757,Z7793,Z330⟩,⟨Z1200,Z5305,Z1200,Z1200⟩,⟨Z2083,Z6096,Z2083,Z2083⟩,⟨Z3046,(R Z6950 u18 18),Z3046,Z3046⟩⟩,⟨⟨Z544,Z4915,Z544,Z544⟩,⟨(R u89 Z1402 89),Z5525,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2273 112),(R Z6284 u58 58),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,(R Z7099 u101 101),Z3261,Z3261⟩⟩,⟨⟨(R Z772 u77 77),Z5061,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),Z6586,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R Z7275 u58 58) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3824,(R Z7570 u101 101),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1122,Z5225,Z1122,Z1122⟩,⟨(R Z1948 u54 54),Z5907,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2835,(R Z6810 u101 101),Z2835,Z2835⟩⟩,⟨⟨Z375,Z4785,Z375,Z375⟩,⟨(R u96 Z1241 96),Z5357,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u34 34),Z6136,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3109,(R Z6974 u101 101),Z3109,Z3109⟩⟩,⟨⟨Z580,Z4934,Z580,Z580⟩,⟨(R u96 Z1444 96),Z5559,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2313 13),(R Z6373 u18 18),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3323,(R (R Z7149 u58 58) u101 101),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5087,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z5746,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R Z6626 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3525,(R Z7319 u18 18),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7375 u101 101),(R u65 Z28 65)⟩,⟨(R Z986 u81 81),Z5139,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6712,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨Z267,Z3872,(R Z7627 u58 58),Z267⟩,⟨Z1160,Z5256,Z1160,Z1160⟩,⟨Z2013,(R Z6020 u58 58),Z2013,Z2013⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6884 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4847,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1307,Z5392,Z1307,Z1307⟩,⟨Z2219,(R Z6198 u74 74),Z2219,Z2219⟩,⟨Z3158,(R Z7031 u58 58),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z633 13),Z4992,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨Z1507,Z5586,Z1507,Z1507⟩,⟨(R u48 Z2363 48),Z6424,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,(R (R (R Z7212 u18 18) u58 58) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R (R Z7504 u18 18) u101 101),Z141⟩,⟨(R Z1041 u116 116),Z5177,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1808,Z5833,Z1808,Z1808⟩,⟨(R u118 Z2769 118),Z6739,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4734,(R Z7682 u58 58),(R Z299 u66 66)⟩,⟨Z1188,Z5288,Z1188,Z1188⟩,⟨(R u48 Z2048 48),Z6066,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6914 u58 58) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z515,Z4889,Z515,Z515⟩,⟨(R Z1381 u25 25),Z5414,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2240,Z6244,Z2240,Z2240⟩,⟨Z3234,(R Z7065 u58 58),Z3234,Z3234⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5036,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),Z5694,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),Z6478,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z7236 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3756,(R (R Z7545 u18 18) u101 101),Z177⟩,⟨(R Z1090 u81 81),Z5198,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1857 98),Z5863,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6772,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z347,Z4763,(R Z7799 u101 101),Z347⟩,⟨(R u32 Z1209 32),Z5312,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6104 u74 74),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3050,(R (R Z6956 u18 18) u58 58),Z3050,Z3050⟩⟩,⟨⟨Z551,Z4922,Z551,Z551⟩,⟨Z1411,Z5534,Z1411,Z1411⟩,⟨(R u112 Z2280 112),Z6292,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7106,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5727,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,(R Z7288 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3830,Z7577,(R u1 Z206 1)⟩,⟨(R u118 Z1128 118),Z5229,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5960,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2839,Z6820,Z2839,Z2839⟩⟩,⟨⟨Z380,Z4792,Z380,Z380⟩,⟨(R u96 Z1247 96),Z5361,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2167 98),Z6144,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6980,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z600,Z4941,Z600,Z600⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,(R Z6386 u18 18),Z2327,Z2327⟩,⟨Z3327,(R Z7170 u58 58),Z3327,Z3327⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5100,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1642 32),Z5750,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z6642 u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,Z7328,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7392 u58 58),(R u1 Z40 1)⟩,⟨Z1016,Z5144,Z1016,Z1016⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5816,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u52 (R u50 Z2644 50) 52),Z6718,(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨Z272,Z3876,(R Z7631 u58 58),Z272⟩,⟨Z1167,Z5261,Z1167,Z1167⟩,⟨Z2023,Z6028,Z2023,Z2023⟩,⟨Z2991,Z6892,Z2991,Z2991⟩⟩,⟨⟨Z471,Z4862,Z471,Z471⟩,⟨(R u89 Z1337 89),Z5396,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2227,(R Z6206 u74 74),Z2227,Z2227⟩,⟨(R Z3182 u54 54),(R (R Z7039 u18 18) u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u13 Z640 13),Z4998,(R u13 Z640 13),(R u13 Z640 13)⟩,⟨(R u32 Z1521 32),Z5649,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2377 112),(R Z6438 u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,(R Z7218 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z156,Z3701,(R Z7510 u18 18),Z156⟩,⟨(R (R Z1064 u17 17) u53 53),Z5183,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1813 u97 97),Z5841,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2776 118),(R Z6748 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z310,Z4743,(R Z7769 u101 101),Z310⟩,⟨Z1192,Z5292,Z1192,Z1192⟩,⟨(R u112 Z2064 112),Z6076,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3033,Z6919,Z3033,Z3033⟩⟩,⟨⟨Z525,Z4903,Z525,Z525⟩,⟨(R u89 Z1390 89),Z5459,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2248 48),Z6260,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3249,(R (R Z7087 u18 18) u101 101),Z3249,Z3249⟩⟩,⟨⟨(R u13 Z735 13),Z5045,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1559 96),Z5699,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),Z6486,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R Z7261 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z187,Z3761,(R Z7551 u18 18),Z187⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨(R Z1893 u33 33),Z5867,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2820,(R (R Z6798 u18 18) u101 101),Z2820,Z2820⟩⟩,⟨⟨Z351,Z4770,(R (R Z7815 u58 58) u101 101),Z351⟩,⟨(R u32 Z1216 32),Z5333,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),(R Z6114 u18 18),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3075 u58 58),Z6962,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z560,Z4926,Z560,Z560⟩,⟨(R u32 Z1419 32),Z5541,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z6356 u18 18),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7115 u58 58),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R Z6602 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R Z7307 u18 18),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3855,(R Z7602 u58 58),(R u1 Z213 1)⟩,⟨(R u118 Z1134 118),Z5236,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1978,(R Z5974 u18 18),Z1978,Z1978⟩,⟨(R u118 Z2870 118),(R Z6826 u58 58),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z391,Z4805,Z391,Z391⟩,⟨(R u89 Z1286 89),Z5369,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u98 Z2179 98),(R Z6160 u58 58),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3139,Z7005,Z3139,Z3139⟩⟩,⟨⟨Z616,Z4950,Z616,Z616⟩,⟨(R u96 Z1458 96),Z5570,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2344 u77 77),(R Z6394 u18 18),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3335,(R Z7179 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z967,Z5108,Z967,Z967⟩,⟨(R u96 Z1646 96),Z5767,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2511 113),Z6650,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7334,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3653,(R Z7492 u18 18),(R u65 Z118 65)⟩,⟨Z1023,Z5151,Z1023,Z1023⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5825,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2648 52),Z6724,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z282,Z3880,Z7659,Z282⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨(R Z2027 u101 101),(R Z6036 u74 74),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2997 u114 114),(R Z6901 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z477,Z4868,Z477,Z477⟩,⟨Z1348,Z5404,Z1348,Z1348⟩,⟨Z2231,(R (R Z6224 u58 58) u74 74),Z2231,Z2231⟩,⟨(R u118 Z3192 118),(R (R Z7050 u58 58) u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u13 Z676 13),Z5004,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1531 32),Z5669,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),Z6444,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R (R Z7224 u58 58) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3707,(R Z7535 u18 18),Z160⟩,⟨Z1070,Z5189,Z1070,Z1070⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6755 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z4751,Z7778,(R Z323 u3 3)⟩,⟨Z1196,Z5301,Z1196,Z1196⟩,⟨(R u112 Z2071 112),(R Z6090 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3042,(R Z6929 u58 58),Z3042,Z3042⟩⟩,⟨⟨(R Z536 u3 3),Z4909,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u89 Z1398 89),Z5502,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2255 48),Z6268,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3257,(R Z7093 u18 18),Z3257,Z3257⟩⟩,⟨⟨(R u13 Z740 13),Z5056,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1572,Z5706,Z1572,Z1572⟩,⟨(R u112 Z2429 112),(R Z6570 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R (R Z7269 u58 58) u74 74) u101 101),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3820,(R (R Z7564 u18 18) u58 58),(R Z191 u66 66)⟩,⟨(R (R Z1117 u18 18) u54 54),Z5220,(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨Z2828,(R Z6804 u18 18),Z2828,Z2828⟩⟩,⟨⟨Z356,Z4776,(R Z7830 u58 58),Z356⟩,⟨(R u96 Z1232 96),Z5338,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2135 u97 97),Z6120,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3103 u116 116),(R Z6968 u58 58),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z564,Z4930,Z564,Z564⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2308 13),(R Z6368 u18 18),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3319,(R Z7142 u58 58),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),(R (R Z6618 u58 58) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3519,(R Z7313 u18 18),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z3860,(R Z7608 u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u118 Z1140 118),Z5247,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1989,Z5994,Z1989,Z1989⟩,⟨(R u113 Z2924 113),(R (R Z6860 u58 58) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4819,Z405,Z405⟩,⟨(R u89 Z1293 89),Z5376,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2198,Z6168,Z2198,Z2198⟩,⟨Z3147,(R Z7012 u101 101),Z3147,Z3147⟩⟩,⟨⟨(R u13 Z621 13),Z4968,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u13 Z1480 13),Z5574,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨Z2348,(R Z6400 u18 18),Z2348,Z2348⟩,⟨Z3351,(R (R Z7185 u58 58) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z972,Z5114,Z972,Z972⟩,⟨(R u96 Z1650 96),Z5776,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3579,(R Z7340 u58 58),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3616,Z7369,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R Z983 u81 81),Z5136,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1655 96),Z5782,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2617 113),(R Z6704 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,Z3869,(R Z7615 u58 58),Z262⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨Z2002,Z6016,Z2002,Z2002⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6879,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4839,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5389,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2209,(R Z6184 u74 74),Z2209,Z2209⟩,⟨Z3155,(R Z7019 u58 58),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z628 13),Z4975,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1501,Z5581,Z1501,Z1501⟩,⟨(R u48 Z2360 48),(R Z6418 u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R (R (R Z7207 u18 18) u74 74) u101 101),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R Z7499 u18 18),(R u65 Z129 65)⟩,⟨(R Z1038 u116 116),Z5170,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1798,Z5830,Z1798,Z1798⟩,⟨(R u113 Z2720 113),(R Z6731 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3885,(R Z7666 u101 101),(R Z295 u66 66)⟩,⟨Z1185,Z5280,Z1185,Z1185⟩,⟨(R u48 Z2038 48),Z6050,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,(R (R Z6909 u74 74) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z484,Z4881,Z484,Z484⟩,⟨Z1369,Z5409,Z1369,Z1369⟩,⟨Z2237,(R Z6238 u18 18),Z2237,Z2237⟩,⟨Z3222,(R Z7060 u101 101),Z3222,Z3222⟩⟩,⟨⟨Z697,Z5032,Z697,Z697⟩,⟨(R u96 Z1546 96),Z5687,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R Z6464 u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,(R Z7231 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3716,(R (R Z7542 u18 18) u101 101),(R Z165 u3 3)⟩,⟨Z1083,Z5195,Z1083,Z1083⟩,⟨(R u98 Z1845 98),Z5859,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2796,(R Z6762 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z340,Z4758,(R Z7794 u58 58),Z340⟩,⟨Z1201,Z5306,Z1201,Z1201⟩,⟨Z2084,Z6098,Z2084,Z2084⟩,⟨Z3047,(R (R Z6951 u18 18) u101 101),Z3047,Z3047⟩⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z6286,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3262,Z7100,Z3262,Z3262⟩⟩,⟨⟨(R Z773 u77 77),Z5062,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1577 32),Z5723,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),Z6588,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R Z7276 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3825,Z7571,(R u1 Z200 1)⟩,⟨(R u118 Z1125 118),Z5226,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5954,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2836,Z6811,Z2836,Z2836⟩⟩,⟨⟨Z377,Z4786,Z377,Z377⟩,⟨(R u96 Z1242 96),Z5358,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2159 u58 58),(R Z6138 u101 101),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3115,Z6975,Z3115,Z3115⟩⟩,⟨⟨Z588,Z4935,Z588,Z588⟩,⟨(R u96 Z1445 96),Z5560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2314 13),(R Z6374 u18 18),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3324,Z7154,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5091,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1624,Z5747,Z1624,Z1624⟩,⟨(R u112 Z2480 112),(R Z6628 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,Z7320,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3620,Z7379,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5140,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1749 98),Z5810,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6713,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨Z268,Z3873,Z7628,Z268⟩,⟨Z1161,Z5257,Z1161,Z1161⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨Z2984,(R Z6887 u18 18),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z4851,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1328 u18 18) u25 25),Z5393,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨Z2223,(R (R Z6202 u74 74) u101 101),Z2223,Z2223⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7034 u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u13 Z634 13),Z4994,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u89 Z1510 89),Z5603,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2364 48),Z6434,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R (R Z7213 u18 18) u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3677,(R Z7505 u18 18),Z152⟩,⟨Z1042,Z5178,Z1042,Z1042⟩,⟨Z1810,Z5834,Z1810,Z1810⟩,⟨(R u118 Z2770 118),(R Z6740 u101 101),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z300,Z4737,Z7683,Z300⟩,⟨Z1189,Z5289,Z1189,Z1189⟩,⟨(R u48 Z2050 48),(R Z6070 u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6915 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4892,Z518,Z518⟩,⟨Z1385,Z5416,Z1385,Z1385⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨Z3235,(R Z7082 u18 18),Z3235,Z3235⟩⟩,⟨⟨(R Z721 u77 77),Z5041,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1556 96),Z5695,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),Z6480,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7237 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3758,(R Z7548 u18 18),Z184⟩,⟨(R Z1091 u81 81),Z5199,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u98 Z1859 98),Z5864,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6793 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z348,Z4767,(R (R Z7800 u58 58) u101 101),Z348⟩,⟨(R u32 Z1210 32),Z5317,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6106,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3051,(R Z6957 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z557,Z4923,Z557,Z557⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R u112 Z2281 112),(R Z6350 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7109,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5066,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5728,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R (R Z7290 u58 58) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3852,(R Z7597 u101 101),(R u1 Z207 1)⟩,⟨(R u118 Z1130 118),Z5230,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u98 Z1968 98),(R Z5962 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2840,(R Z6821 u101 101),Z2840,Z2840⟩⟩,⟨⟨Z383,Z4794,Z383,Z383⟩,⟨(R u89 Z1281 89),Z5363,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2168,Z6154,Z2168,Z2168⟩,⟨(R (R Z3131 u53 53) u57 57),Z6981,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4942,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R Z6388 u18 18),Z2333,Z2333⟩,⟨Z3328,(R (R Z7174 u18 18) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5101,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z5751,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z6644 u58 58),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,(R Z7329 u58 58),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7395 u58 58),(R u65 Z115 65)⟩,⟨Z1017,Z5145,Z1017,Z1017⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5817,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u52 Z2645 52),Z6719,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z276,Z3877,(R Z7652 u101 101),Z276⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨(R Z2024 u101 101),Z6030,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2993 u114 114),(R Z6893 u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z472,Z4864,Z472,Z472⟩,⟨(R u89 Z1338 89),Z5397,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2228,(R Z6208 u74 74),Z2228,Z2228⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7041 u74 74),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u13 Z643 13),Z4999,(R u13 Z643 13),(R u13 Z643 13)⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),(R Z6439 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,(R (R Z7219 u74 74) u101 101),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z157,Z3703,(R Z7511 u18 18),Z157⟩,⟨(R (R Z1065 u17 17) u53 53),Z5184,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1814 u97 97),Z5842,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 Z2780 118),(R (R Z6750 u18 18) u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z320,Z4744,(R Z7772 u101 101),Z320⟩,⟨Z1193,Z5293,Z1193,Z1193⟩,⟨(R u112 Z2065 112),Z6086,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3034,Z6920,Z3034,Z3034⟩⟩,⟨⟨Z531,Z4904,Z531,Z531⟩,⟨Z1394,Z5483,Z1394,Z1394⟩,⟨(R u48 Z2249 48),(R Z6262 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3250,(R Z7088 u18 18),Z3250,Z3250⟩⟩,⟨⟨(R u13 Z737 13),Z5046,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1560 96),Z5700,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),Z6488,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R (R Z7262 u58 58) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3762,(R (R Z7561 u18 18) u58 58),(R Z188 u66 66)⟩,⟨Z1098,Z5208,Z1098,Z1098⟩,⟨(R (R Z1894 u33 33) u53 53),Z5869,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2822,(R Z6799 u18 18),Z2822,Z2822⟩⟩,⟨⟨Z352,Z4773,(R (R Z7816 u58 58) u101 101),Z352⟩,⟨(R u32 Z1218 32),Z5334,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),(R Z6115 u18 18),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3081,(R Z6963 u101 101),Z3081,Z3081⟩⟩,⟨⟨Z561,Z4927,Z561,Z561⟩,⟨(R u32 Z1420 32),Z5543,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R Z6365 u18 18),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7116,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R Z6604 u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,(R Z7308 u18 18),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3856,Z7603,(R u65 Z221 65)⟩,⟨(R u118 Z1137 118),Z5239,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1980,Z5978,Z1980,Z1980⟩,⟨(R u118 Z2882 118),Z6827,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z401,Z4816,Z401,Z401⟩,⟨(R u89 Z1287 89),Z5370,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2185 u74 74),Z6162,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3141,(R Z7006 u58 58),Z3141,Z3141⟩⟩,⟨⟨(R Z617 u74 74),Z4951,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1466,Z5571,Z1466,Z1466⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6395 u18 18),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3337,(R (R Z7180 u74 74) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z968,Z5109,Z968,Z968⟩,⟨(R u96 Z1647 96),Z5768,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2512 113),Z6652,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7335 u101 101),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3661,(R (R Z7493 u18 18) u101 101),(R u65 Z125 65)⟩,⟨Z1027,Z5160,Z1027,Z1027⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5826,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6727,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z283,Z3881,(R Z7660 u101 101),Z283⟩,⟨Z1178,Z5267,Z1178,Z1178⟩,⟨Z2028,Z6038,Z2028,Z2028⟩,⟨(R Z2998 u114 114),(R (R Z6903 u18 18) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z478,Z4876,Z478,Z478⟩,⟨Z1351,Z5405,Z1351,Z1351⟩,⟨Z2232,(R Z6226 u74 74),Z2232,Z2232⟩,⟨(R u118 Z3193 118),(R Z7054 u18 18),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u13 Z677 13),Z5007,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1532 32),Z5680,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),Z6448,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R Z7225 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R (R Z7536 u18 18) u58 58),Z161⟩,⟨Z1071,Z5191,Z1071,Z1071⟩,⟨(R u52 Z1824 52),Z5854,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6756 u74 74) u101 101),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z4752,(R Z7779 u58 58),(R Z326 u3 3)⟩,⟨Z1197,Z5302,Z1197,Z1197⟩,⟨(R u112 Z2073 112),(R Z6091 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3043,Z6931,Z3043,Z3043⟩⟩,⟨⟨(R Z538 u3 3),Z4910,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u89 Z1399 89),Z5505,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2259 48),Z6278,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3258,(R Z7094 u18 18),Z3258,Z3258⟩⟩,⟨⟨Z749,Z5058,Z749,Z749⟩,⟨(R u32 Z1573 32),Z5712,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R Z6572 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R Z7270 u74 74) u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3821,(R (R Z7565 u18 18) u58 58),(R Z193 u66 66)⟩,⟨(R Z1119 u54 54),Z5221,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1928,Z5883,Z1928,Z1928⟩,⟨Z2829,(R Z6805 u18 18),Z2829,Z2829⟩⟩,⟨⟨Z359,Z4777,(R Z7831 u58 58),Z359⟩,⟨(R u96 Z1235 96),Z5339,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨(R Z3104 u116 116),Z6969,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z565,Z4931,Z565,Z565⟩,⟨(R u32 Z1431 32),Z5548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2310 13),(R (R Z6370 u18 18) u101 101),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨Z920,Z5080,Z920,Z920⟩,⟨(R u96 Z1605 96),Z5743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),(R (R Z6620 u58 58) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3521,(R Z7316 u18 18),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3861,(R (R Z7609 u58 58) u101 101),Z247⟩,⟨(R u118 Z1141 118),Z5248,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1990,(R Z5998 u101 101),Z1990,Z1990⟩,⟨(R u113 Z2927 113),(R Z6861 u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4820,Z406,Z406⟩,⟨(R u89 Z1296 89),Z5377,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2201,(R Z6170 u74 74),Z2201,Z2201⟩,⟨Z3151,(R (R Z7013 u58 58) u101 101),Z3151,Z3151⟩⟩,⟨⟨(R u13 Z622 13),Z4971,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u13 Z1486 13),Z5575,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u48 Z2350 48),Z6402,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7187 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z979,Z5116,Z979,Z979⟩,⟨(R u96 Z1651 96),Z5777,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,Z7341,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39187 ok39187)
