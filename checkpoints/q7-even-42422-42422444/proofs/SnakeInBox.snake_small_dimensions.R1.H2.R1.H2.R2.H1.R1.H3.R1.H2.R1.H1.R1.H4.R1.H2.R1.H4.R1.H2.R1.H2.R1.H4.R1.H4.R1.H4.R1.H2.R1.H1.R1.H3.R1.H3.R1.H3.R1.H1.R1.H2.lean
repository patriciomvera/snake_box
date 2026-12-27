import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s42517 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 1062926485658894348) (lf 1106053)) (node (lf 125905692565637) (lf 9298239962830412316700) (lf 9076843027138708570180) (lf 125905692565637)) (node (lf 1459212463857270853) (lf 9150512912042392404040) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925351) (lf 1157540564095877158) (lf 1925351) (lf 1925351))) (node (node (lf 3020038157) (lf 3482023) (lf 891795197779296278) (lf 3020038157)) (node (lf 128655344107691) (lf 783718702595293224) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314800843) (lf 1080981566769725526) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057627309) (lf 141300801159242) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626117) (lf 8043492064049366286352) (lf 7748398213060121411620) (lf 99516339626117)) (node (lf 16174686377) (lf 8043699245025388494892) (lf 16174686377) (lf 16174686377)) (node (lf 117661972979906) (lf 1157515273583230988) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905775308983) (lf 8781388844198808289288) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250970779) (lf 927825094578389016) (lf 891803993872318502) (lf 119859250970779)) (node (lf 855787295844155546) (lf 927840487741177908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 1071945232067444758) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 747678910191550484) (lf 10134560903)) (node (lf 127005338443943) (lf 6862972508620426952734) (lf 945864781586907206) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 1080973870188331080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 945849391041364010) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3441021) (lf 8560027925209495666714) (lf 112711552966797)) (node (lf 97318390243469) (lf 7527172394363048755240) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 141300532297761) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 1157560359734657128) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1252047977422454807) (lf 918813497277120528) (lf 8560181053094384680996) (lf 1252047977422454807)) (node (lf 12685058197) (lf 810743598894448686) (lf 12685058197) (lf 12685058197)) (node (lf 120960574963908) (lf 1157555955514064908) (lf 120960574963908) (lf 120960574963908)) (node (lf 113643749955258445145505848) (lf 8781415865796572561416) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730843) (lf 8855148809891132719132) (lf 1071947978564812838) (lf 121508719730843)) (node (lf 16980091061) (lf 900819989488533558) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1157533966220705818) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 8560027917512914272268) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989886728896521) (lf 3391829) (lf 909808496777183252) (lf 1188989886728896521)) (node (lf 31338833158153) (lf 8855274911780210950174) (lf 1071967770176766026) (lf 31338833158153)) (node (lf 127008023109831) (lf 1080976069211586636) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474212521) (lf 1157552660737228868) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95668115996806) (lf 107214598553654) (lf 882790197547794458) (lf 95668115996806)) (node (lf 61027123585067) (lf 927833890671411240) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806795) (lf 1157515273314795528) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192107185) (lf 135250735743094) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386419851398) (lf 6198817661073102192664) (lf 945846089889234980) (lf 963870386419851398)) (node (lf 12282290327) (lf 918829989951537198) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631495) (lf 891801246838079508) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084797) (lf 945830696323792904) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10551960982613844549654) (lf 6862999529118679597084) (lf 9076689890457726533674) (lf 10551960982613844549654)) (node (lf 12819226783) (lf 8855337977568157040698) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 141297579933722) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 8781388851895389683734) (lf 110512261177481)) (node (lf 128104447385737) (lf 9150566932148176764958) (lf 1062977063193772136) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1080977168723214414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 108862456627270) (lf 15772246187) (lf 15772246187))) (node (node (lf 792721505079361672) (lf 7526956208386795044880) (lf 1062934182240288794) (lf 792721505079361672)) (node (lf 3288719405) (lf 1116985075021316136) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1157554855733985288) (lf 5436465229) (lf 5436465229)) (node (lf 8389566549) (lf 666607519828967432) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 7379517368183718068248) (lf 7453250308979743342630) (lf 32437673631771)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1157515274254319638) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 7822320292945868685340) (lf 1062942978735964202) (lf 1319057)) (node (lf 1548449) (lf 9298122885732774887482) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1071946882073083940) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 891789699818504204) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9463472261) (lf 3408193) (lf 9076870017950147264524) (lf 9463472261)) (node (lf 1026915284316102788) (lf 6715371534432717832222) (lf 1062957272387125316) (lf 1026915284316102788)) (node (lf 117111747322053) (lf 9150539933640156676168) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1157555957258895398) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3375481) (lf 8707809041183276679190) (lf 42333143965709)) (node (lf 59926403964965) (lf 7379517376979811090472) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053962173398212802) (lf 9150666044325327929434) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9298240007368016167084) (lf 115459526393938) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733705035423876) (lf 7379508356586416799760) (lf 765702104391434276) (lf 810733705035423876)) (node (lf 1491124) (lf 918828890439909420) (lf 1491124) (lf 1491124)) (node (lf 64327135158341) (lf 882794047046451212) (lf 64327135158341) (lf 64327135158341)) (node (lf 136356019486902) (lf 6272640657369000624136) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 51129237069845) (lf 963853891597418520) (lf 909818392381833254) (lf 51129237069845)) (node (lf 4094074925) (lf 8855419039062914973748) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 1157560354231730198) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7305604284502109274124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3342663) (lf 765693308298412052) (lf 1368199)) (node (lf 127005875364007) (lf 6862999530218191224862) (lf 1107994367904088134) (lf 127005875364007)) (node (lf 47834058006599) (lf 9150512914241415659596) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1157554858015686698) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453732493) (lf 3359103) (lf 738675009471676442) (lf 918828892453732493)) (node (lf 130304812884133) (lf 8043681228427855724584) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 141303216980001) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796814) (lf 129753177555052) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 100615985504407) (lf 1080943083862753296) (lf 891802894360690724) (lf 100615985504407)) (node (lf 1499191) (lf 7379535394676855488558) (lf 1499191) (lf 1499191)) (node (lf 120960574849172) (lf 88520082276364) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153058410315186360) (lf 7748515291257270468616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939732) (lf 6862945485923151052828) (lf 1107976775986495526) (lf 8117414157133615939732)) (node (lf 8523341883) (lf 927841587252805686) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 1157540563290570778) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 738667312890281996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 945837293796212756) (lf 110510650499207)) (node (lf 97318121824421) (lf 7896107270340352737310) (lf 1044950570056351826) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 8855392031758801862734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 141300398456900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113261375897734) (lf 112163273293900) (lf 891797396399898650) (lf 113261375897734)) (node (lf 11879702699) (lf 8855401018067335692328) (lf 11879702699) (lf 11879702699)) (node (lf 61029271330891) (lf 1157518571849728008) (lf 61029271330891) (lf 61029271330891)) (node (lf 1153054011731837104) (lf 6051162634893771505672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84628054252200188107210772) (lf 6641584554839210524696) (lf 1044925281691566116) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 8855364992568851546158) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1157540562887917588) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 1044909888126124040) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579355) (lf 6863008536317934354460) (lf 9076707904856236048426) (lf 14966579355)) (node (lf 499769) (lf 8855355991966666555450) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1157518573728776228) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 765688910251900940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7748380190965030502422) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 1080950780444147742) (lf 1071986461874438252) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 963886876946251860) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 108862456676422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 684626316653428752) (lf 1107970178648277018) (lf 46732801155093)) (node (lf 7583703085) (lf 9297942734051098345516) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 141296371925000) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 7305604282303086018568) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959676955) (lf 8043618169236979400728) (lf 765703203903062054) (lf 3959676955)) (node (lf 16711622837) (lf 1080959576537169966) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157518572789252118) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 8707529812508821061644) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681447624741) (lf 900805695837372444) (lf 93466676592682) (lf 1315079681447624741)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 1157560355171254308) (lf 1056857) (lf 1056857)) (node (lf 3195179) (lf 909804098328018956) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 10000375941) (lf 3522881) (lf 1107962482335334412) (lf 10000375941)) (node (lf 30239724216359) (lf 7895963155152276619294) (lf 1107993268392460356) (lf 30239724216359)) (node (lf 117111478853765) (lf 9150548940839411433544) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1157560355305472038) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3473785) (lf 1044917584707518486) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 819747499614322728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 1117012562812010586) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007367613317292) (lf 1157560358258262098) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 819734305474789392) (lf 7748515306650433257508) (lf 954862087519248516)) (node (lf 64324987297813) (lf 927836089694666796) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 909815644810723340) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 747672312719130632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127537679366701088780) (lf 6346391615862070296604) (lf 945847188998209574) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 1080962875072053300) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253801626) (lf 1157515274522755098) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440913) (lf 9076491715581447454732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 7748515297854340235284) (lf 13356032135)) (node (lf 1035927981531652230) (lf 8043600158137004769310) (lf 9076743951245441122378) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 954875279644983372) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642281) (lf 1157560355573907498) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745239175) (lf 3506559) (lf 7305676349792728727578) (lf 11745239175)) (node (lf 8707709976289488486564) (lf 900812292907139112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 725156514947497992) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080995317645164718) (lf 141303082860652) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782161559) (lf 6198808653873847435288) (lf 909817292467552292) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 9150422825756193669166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 52232641470487) (lf 738678859507204116) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979451) (lf 882780301943144456) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870935) (lf 6862963500321660567580) (lf 8781532978078582079530) (lf 34636696870935)) (node (lf 4228243487) (lf 963870384271835190) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1157554856941944858) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 7453232280287582666764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432581) (lf 3359067) (lf 1062930884108058644) (lf 84122371432581)) (node (lf 97318121824393) (lf 9298077834343338311710) (lf 9076861049233799479378) (lf 97318121824393)) (node (lf 57729259987013) (lf 9298122896727891165262) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 909835987185123398) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389081661512712200) (lf 119859854688346) (lf 8560235090792355086362) (lf 10035389081661512712200)) (node (lf 11745452199) (lf 8855419032465845207080) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1157533965012746248) (lf 13893198023) (lf 13893198023)) (node (lf 1007733) (lf 7748263089678137262088) (lf 1007733) (lf 1007733))) (node (node (lf 101715094462601) (lf 8043537104443686584344) (lf 1071946879053185060) (lf 101715094462601)) (node (lf 8120639543) (lf 8855392014166615818286) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553951430) (lf 1157554856539291668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754468700348) (lf 1062924287038291976) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1318945) (lf 7379535384781250838556) (lf 9076743933653255077930) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 8855364999165921312826) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 1157533966891794468) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 7453367388276404027404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 221197) (lf 3342701) (lf 7748398205363540017174) (lf 221197)) (node (lf 1400875) (lf 6862972514117985091624) (lf 1108016358136643694) (lf 1400875)) (node (lf 1044945627757707400) (lf 1117009264277127252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399271468) (lf 1044946175029739594) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1243039680132481045) (lf 7379400270195359711248) (lf 7231871364596804927524) (lf 1243039680132481045)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 141296371974152) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 693629117593239560) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008792731) (lf 8043681219631762702360) (lf 7748515307749944885286) (lf 102815008792731)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 909815645481811990) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 6051207673089068548108) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 8043708243428550230044) (lf 909834884653596740) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 1080966173606936634) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1157518573862993958) (lf 2105567) (lf 2105567)) (node (lf 3457325) (lf 8707809035685718540300) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221666949) (lf 3227973) (lf 8781388850795878055956) (lf 13221666949)) (node (lf 161631833489447) (lf 6862963501421172195358) (lf 9076707920249398837318) (lf 161631833489447)) (node (lf 125907840311429) (lf 9150566955237920948296) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 891806195512819754) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3219847) (lf 1107967979625021462) (lf 112711552868493)) (node (lf 103915460059301) (lf 8855274917277769089064) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344237589254090412032012) (lf 1135043453995942008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 1157554862176436328) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 7822320286348798918672) (lf 882795694703280164) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 9298239971626505338924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 1044923633632083980) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 7453250292487068925960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 7600770212876601507868) (lf 1044926380800540710) (lf 86322065875085)) (node (lf 12685107357) (lf 8855274924974350483510) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1157518573057687578) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 7231862344203410636812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 891794097865015316) (lf 40134926016521)) (node (lf 26940786663433) (lf 7600896314765679738910) (lf 1044946172412493898) (lf 26940786663433)) (node (lf 113812943986823) (lf 9298140910026889052236) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361843598065704) (lf 1157533969039278148) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 11745353863) (lf 878304192522305566) (lf 9076563780872066908186) (lf 11745353863)) (node (lf 61026184060971) (lf 7896134297435675148328) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097464460) (lf 725162012505718792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111225898279995991998988336) (lf 141303217078382) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 819742003801809030) (lf 7379400274593406222360) (lf 8707809048879858073636) (lf 819742003801809030)) (node (lf 16577405111) (lf 8855337970971087274030) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907527) (lf 765700457271476244) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523833435) (lf 909801899304763400) (lf 8523833435) (lf 8523833435))) (node (node (lf 10551816850933027127318) (lf 9297933718055750565916) (lf 8560181056392919564330) (lf 10551816850933027127318)) (node (lf 12819325103) (lf 1116992771602710582) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 141297579884570) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 9076545758776975998988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370117) (lf 3408225) (lf 81372048687124) (lf 110511187370117)) (node (lf 97318121808009) (lf 954849990877544478) (lf 1071972168223277138) (lf 97318121808009)) (node (lf 48933166964745) (lf 9298140911126400680014) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 1157552660871446598) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 138551552360572) (lf 8707908122574102265882) (lf 9731940489)) (node (lf 12819226791) (lf 9150666016837537234984) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1157540562082611208) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 6272559592575707807752) (lf 1007699) (lf 1007699))) (node (node (lf 828750302635278472) (lf 7379481339386699038744) (lf 90168141709348) (lf 828750302635278472)) (node (lf 8120639529) (lf 9150548926545760272430) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553853078) (lf 1107974028952256532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186634747998) (lf 74774978920456) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270353) (lf 9150422815860589019164) (lf 9076843012845057409066) (lf 270353)) (node (lf 1564833) (lf 8043735281518988918842) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1044925284308811812) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 882782500966400012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 614427) (lf 3375473) (lf 7748515298953851863062) (lf 614427)) (node (lf 129205167038635) (lf 8043564134837543878696) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 9298140915524447191126) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900154029) (lf 111061479882826) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525703317) (lf 6641539514444890226704) (lf 747687706284572708) (lf 117108525703317)) (node (lf 11879686313) (lf 7896107278036934131756) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 1157507577001721868) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 7453223270889304653832) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102265185861787) (lf 8855355973274968883224) (lf 882796794617561126) (lf 102265185861787)) (node (lf 12685107355) (lf 900818889976905780) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357961290) (lf 1157540563022135318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 7748308127873434304524) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 8855419025868775440412) (lf 945863681672626244) (lf 125906229469349)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (node (lf 140752388325536) (lf 1157533967026012198) (lf 140752388325536) (lf 140752388325536)) (node (lf 3424565) (lf 945832895749701644) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1597573) (lf 3359035) (lf 9076861010750892507148) (lf 1597573)) (node (lf 125906229436549) (lf 1080949680932519964) (lf 1044942873877610564) (lf 125906229436549)) (node (lf 178125984563269) (lf 9298086864632337252424) (lf 178125984563269) (lf 178125984563269)) (node (lf 1892547) (lf 1044926383820439590) (lf 1892547) (lf 1892547))) (node (node (lf 5167521805) (lf 3506545) (lf 909809595886157846) (lf 5167521805)) (node (lf 128655344124075) (lf 7379508369780556333096) (lf 128655344124075) (lf 128655344124075)) (node (lf 981897982156300482) (lf 9298276023513268551766) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307497500845) (lf 1157552661676752978) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 7379454313390888255504) (lf 8560054952304818077732) (lf 117108525670533)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 119860996235458) (lf 747686058225090572) (lf 119860996235458) (lf 119860996235458)) (node (lf 135805189939383) (lf 738665113464373256) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 8043735262827291246616) (lf 7748542329347709157414) (lf 1286173)) (node (lf 4094124077) (lf 9298113875234985246772) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 1157555956185153558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 7305676346494193844244) (lf 11208302727)) (node (lf 100616656707719) (lf 8043564129339985739806) (lf 1044943972986585158) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 1117002667207360584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1157540564364312618) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 3473789) (lf 8781388854094412939290) (lf 774704907479523460)) (node (lf 130304007577765) (lf 7600959370658021179432) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 141300800765985) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 127554154348648) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1252047979033067543) (lf 927820696531877904) (lf 8707755005684329529380) (lf 1252047979033067543)) (node (lf 12148056213) (lf 7896026214343152943150) (lf 12148056213) (lf 12148056213)) (node (lf 990909030104334484) (lf 88520082227212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955257345633878072) (lf 765686711228645384) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572181645) (lf 9297870667660967264284) (lf 1071947978967466022) (lf 121506572181645)) (node (lf 12684992669) (lf 9298077847537477845046) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 909815645750247450) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8781388846397831544844) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989886728962057) (lf 3424597) (lf 8707809040083765051412) (lf 1188989886728962057)) (node (lf 57727112224777) (lf 9150422816960100646942) (lf 1107996566927343690) (lf 57727112224777)) (node (lf 127008023044231) (lf 9298276018015710412876) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803273) (lf 1157554859760517188) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113260302041222) (lf 981891933633462330) (lf 8560181047596826542106) (lf 113260302041222)) (node (lf 61027123585063) (lf 8855392010868080934952) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806791) (lf 747686057956655112) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192074417) (lf 141303753949302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 8781695104366632828964) (lf 1253401)) (node (lf 16577388711) (lf 7822347324439237607470) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 1157533965818052628) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366109) (lf 9076743914961557405704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671579287) (lf 7379508363183486566428) (lf 891806192895574058) (lf 10671579287)) (node (lf 516157) (lf 9150485882748046737466) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 747687708901818404) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 7748398199865981878284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 9076536757075279380502) (lf 110512261243017)) (node (lf 128104984289417) (lf 9298140884738121613342) (lf 9076861061328427384936) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 1117005965742243918) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071986469458493610) (lf 141300532674630) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 7822104113566684741648) (lf 1062934182642941978) (lf 1220629)) (node (lf 3288719377) (lf 1134999473530830888) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1071945231127920648) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 6051207670890045292552) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 819738703521300504) (lf 7748398214159633039398) (lf 50029859676187)) (node (lf 16711622839) (lf 981880384734838830) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 747686058896179222) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 7305577262904345001996) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 7896107269240841109532) (lf 1071950177588068394) (lf 1351717)) (node (lf 2105533) (lf 963872583295090746) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 1157555957124677668) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 9076689873965052117004) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 10000343173) (lf 3440961) (lf 1071933685316304908) (lf 10000343173)) (node (lf 1026919682362613892) (lf 6862945487022662680606) (lf 1071964471239229508) (lf 1026919682362613892)) (node (lf 125907840344261) (lf 954873080621727816) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 91270270582822) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3408249) (lf 8781596017478249103382) (lf 42334217707533)) (node (lf 59926403964941) (lf 7896026211044618059816) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 9298239996915272777818) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 115457378910290) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848893111279748) (lf 7822230214356251344912) (lf 9076563786369625047076) (lf 954848893111279748)) (node (lf 1523892) (lf 8855364991469339918380) (lf 1523892) (lf 1523892)) (node (lf 46734814781461) (lf 1157532865769537548) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 7231871349203642138632) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 33537051025421) (lf 1080947481909264408) (lf 8560235097389424853030) (lf 33537051025421)) (node (lf 4094074909) (lf 981883683269722164) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867210) (lf 88520753365014) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7748326142271943819276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3408201) (lf 9076563777573532024852) (lf 1630343)) (node (lf 819750800968704134) (lf 8043591150937750011934) (lf 108859839381574) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 9298086866831360507980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9076870068535266164902) (lf 1157555957527330858) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 3383707) (lf 8707610884998695272474) (lf 918828892453707908)) (node (lf 130303739076749) (lf 8855337967672552390696) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 17247928353) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 141303082811500) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 1116971880881782800) (lf 7748542328248197529636) (lf 118208171548823)) (node (lf 31339772698647) (lf 7600896323561772761134) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 141296640409612) (lf 1761367) (lf 1761367)) (node (lf 140754200363192) (lf 8560172030501967134728) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8117414157133615939724) (lf 7379454319987958022172) (lf 7305793452179133595690) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 954863185017077814) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1044923634571608090) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 6272640659568023879692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 1044916485195890708) (lf 92919001325703)) (node (lf 101716168335525) (lf 8043681222930297585694) (lf 1044950570459005010) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 8043744299713359953998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1157560357318737988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 963883583041880142) (lf 891797396802551834) (lf 1187857)) (node (lf 131403519221931) (lf 9150548923247225389096) (lf 131403519221931) (lf 131403519221931)) (node (lf 61029271330887) (lf 882794046778015752) (lf 61029271330887) (lf 61029271330887)) (node (lf 1153054011731804336) (lf 6272523563778688778248) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 84628054252200188107210760) (lf 6715371531134182948888) (lf 1062939679798427684) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 9150512897748741242926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1044923634168954900) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 1044909888528777224) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12819095703) (lf 7379517370382741323804) (lf 909820591405088810) (lf 12819095703)) (node (lf 499761) (lf 918836587021303866) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 882795697723179044) (lf 8523604047) (lf 8523604047)) (node (lf 3195173) (lf 9076563773175485513740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379454317793297612932) (lf 3342697) (lf 747680009300525078) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 1116979577463177246) (lf 1108015258625015916) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 981901275455766612) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 141300532723782) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 5829873768000938803216) (lf 84670583570458) (lf 46732801187861)) (node (lf 3288670225) (lf 783720901618548780) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 1107974028146950152) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 7748326140072920563720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107160603) (lf 8855274908481676066840) (lf 9076563787469136674854) (lf 6107160603)) (node (lf 12416524441) (lf 1116988373556199470) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 882794047717539862) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 666609718449569804) (lf 2105597) (lf 2105597))) (node (node (lf 160531650773029) (lf 7822338307344378200092) (lf 1107978975009751082) (lf 160531650773029)) (node (lf 1450145) (lf 981886981804605498) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 90170759004196) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 9076707888363561631756) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 11074117765) (lf 3547567) (lf 6051225691885624573972) (lf 11074117765)) (node (lf 1324087980348211239) (lf 8043537107742221467678) (lf 107760327753796) (lf 1324087980348211239)) (node (lf 125907571875973) (lf 9298122893429356281928) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 91270270631974) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3506553) (lf 1062931983217033238) (lf 112709673787525)) (node (lf 97318390292645) (lf 7379535391378320605224) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 9298276037806919712880) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 115459526443090) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 7379535378184181071888) (lf 8560172045895129923620) (lf 7822230220957885309060)) (node (lf 11363464596172608667668) (lf 8855392013067104190508) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762089264516544363790356) (lf 1157536164304470028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393817) (lf 747672313121783816) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736280084) (lf 6862900449926877265948) (lf 9076743931454231822374) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 1116991672091082804) (lf 8389107741) (lf 8389107741)) (node (lf 990912328639266970) (lf 747686059164614682) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457297) (lf 693631316616495116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3539273) (lf 882786898610257940) (lf 1122313)) (node (lf 1384489) (lf 819742002056183838) (lf 945866980610162762) (lf 1384489)) (node (lf 179226167328839) (lf 8855401037858544992332) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129453998121) (lf 93469293887530) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892722823) (lf 3539327) (lf 8560054946807259938842) (lf 13892722823)) (node (lf 8707709976289488486540) (lf 8855355982071061905448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 1157502079175065608) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1076488969238724782) (lf 141303217029230) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171532423) (lf 6346382606463792283672) (lf 9076707901557701165092) (lf 118208171532423)) (node (lf 11437512784544570728470) (lf 9297996778346138517550) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003847) (lf 1157515274120101908) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 891787500795248648) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915351) (lf 7379472334386467536924) (lf 882798993238163498) (lf 52228882915351)) (node (lf 8523341871) (lf 981884782781349942) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1071945232335880218) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 7748380185467472363532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 1071938082960162836) (lf 92918464454789)) (node (lf 128104984289447) (lf 918821193858514974) (lf 1062964968968519762) (lf 128104984289447)) (node (lf 40136939708425) (lf 963883578411368526) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579047833768) (lf 1157536168196784198) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10035389090458612408332) (lf 1135039060579942512) (lf 945840591928442906) (lf 10035389090458612408332)) (node (lf 131403384971431) (lf 9150566937645734903848) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491851) (lf 909815644542287880) (lf 131406606491851) (lf 131406606491851)) (node (lf 958547) (lf 8707493781512778776584) (lf 958547) (lf 958547))) (node (node (lf 101715094446217) (lf 8855193843688383250456) (lf 9076870031144286797860) (lf 101715094446217)) (node (lf 3825639449) (lf 954858786970566702) (lf 3825639449) (lf 3825639449)) (node (lf 999917328870719638) (lf 1071945231933227028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060608667254972) (lf 1071931485890396168) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 270367) (lf 7527109337371195686940) (lf 945849388424118314) (lf 270367)) (node (lf 1564861) (lf 9150512904345811009594) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 909817295487451172) (lf 14967070927) (lf 14967070927)) (node (lf 3326245) (lf 7748515293456293724172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 352269) (lf 3244399) (lf 765694407810039830) (lf 352269)) (node (lf 3154485291) (lf 7379481348182792060968) (lf 130850071937134) (lf 3154485291)) (node (lf 127556839325832) (lf 1135023662786642004) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057873101) (lf 1157552661139882058) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039680132513813) (lf 7822122127965194256400) (lf 7748380198661611896868) (lf 1243039680132513813)) (node (lf 11879702697) (lf 8855274919476792344620) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 725160913262510092) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 9298059816646293913624) (lf 8560172046994641551398) (lf 120407194837147)) (node (lf 67623924883483) (lf 8855274923874838855732) (lf 67623924883483) (lf 67623924883483)) (node (lf 50033349713947) (lf 1157536164975558678) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 6124994649384040972300) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552453) (lf 927827293601644572) (lf 9076707919149887209540) (lf 95119098552453)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 1826977) (lf 882796797234806822) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 8781596011980690964492) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3293509) (lf 9076536755975767752724) (lf 13221798021)) (node (lf 161631833538599) (lf 8043555122140730982430) (lf 909835984567877702) (lf 161631833538599)) (node (lf 125908377182341) (lf 981894678385999944) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 1157533967294447658) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3375485) (lf 82471560314902) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150422822457658785832) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 141296371245064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 1157555961688080488) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 7896107262643771342864) (lf 9076680879959936892964) (lf 47832447000599)) (node (lf 12416622757) (lf 1080958477025542188) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785941) (lf 1157552656979132428) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305946681) (lf 7748398197666958622728) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 7822131141761518780444) (lf 1044926381203193894) (lf 103914386186389)) (node (lf 16980091067) (lf 837769594705231926) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 882794047985975322) (lf 8389369947) (lf 8389369947)) (node (lf 3195157) (lf 7305649320498383061004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 891794098267668500) (lf 40134926082057)) (node (lf 57727649128487) (lf 7822257243650597011486) (lf 1062960570519355466) (lf 57727649128487)) (node (lf 127008023060679) (lf 981896877409255500) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1157536168062566468) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892837511) (lf 981891931754414110) (lf 765696607235948570) (lf 13892837511)) (node (lf 61026184060967) (lf 8855364989270316662824) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097415308) (lf 1157507576733286408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111225898279995991730552880) (lf 141303753916532) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963857191877664902) (lf 7526974227183351070744) (lf 8781596025174830497828) (lf 963857191877664902)) (node (lf 12819292327) (lf 9150485876150976970798) (lf 12819292327) (lf 12819292327)) (node (lf 65426780905495) (lf 1157518572655034388) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523833403) (lf 9076707886164538376200) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960966121102983190) (lf 6862972507520915324956) (lf 8707755008982864412714) (lf 10551960966121102983190)) (node (lf 12819325087) (lf 1135007170112225334) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1107974029354909722) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 747674512145039372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111941) (lf 3440993) (lf 1107966880381845524) (lf 110512261111941)) (node (lf 128104984289445) (lf 8043744273325080887326) (lf 1108000964973854802) (lf 128104984289445)) (node (lf 57729259986953) (lf 981897976920883278) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1157554859894734918) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879456909) (lf 5756068777307456864272) (lf 1044919783730774042) (lf 11879456909)) (node (lf 16040452263) (lf 9298239969427482083368) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1044923633363648520) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 7453151213295266594824) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635262088) (lf 9297942723055982067736) (lf 1107975676474867748) (lf 828750302635262088)) (node (lf 8120639513) (lf 9298122879135705120814) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 88520619147284) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 1107960283312078856) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 9297996768450533867548) (lf 1044928580226449450) (lf 1319071)) (node (lf 2105535) (lf 8043744288718243676218) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 1157552658589745188) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 7748524300655548481548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614443) (lf 3408241) (lf 9076680872263355498518) (lf 614443)) (node (lf 129205167055019) (lf 8855220874082240544808) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486237360290627659) (lf 981902374967394390) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057823917) (lf 141300801110090) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 6862900443329807499280) (lf 7231889378995314442276) (lf 99516071190661)) (node (lf 11879686289) (lf 9150485875051465343020) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 725164211797442572) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523800663) (lf 7748371176069194350600) (lf 8523800663) (lf 8523800663))) (node (node (lf 119857371906203) (lf 9298077831044803428376) (lf 7748524314949199642662) (lf 119857371906203)) (node (lf 12819325099) (lf 7822338320538517733428) (lf 12819325099) (lf 12819325099)) (node (lf 104575551798932480008470554) (lf 1157552657650221078) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3449251) (lf 8707538819708075819020) (lf 3449251) (lf 3449251))) (node (node (lf 125905424130181) (lf 9150566931048665137180) (lf 9076743947946906239044) (lf 125905424130181)) (node (lf 1613893) (lf 9298077857433082495048) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 909818394999078950) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 1044912087149379596) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1597575) (lf 3350935) (lf 1062926486061547532) (lf 1597575)) (node (lf 810742502202318980) (lf 1116978477951549468) (lf 1062957271984472132) (lf 810742502202318980)) (node (lf 178126521434181) (lf 927851482857455688) (lf 178126521434181) (lf 178126521434181)) (node (lf 1925315) (lf 1157552658723962918) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 3539313) (lf 9076707893861119770646) (lf 5167620109)) (node (lf 1417261) (lf 7822230227550390878248) (lf 1417261) (lf 1417261)) (node (lf 1053955576194228418) (lf 1117010363788755030) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 139104127393965) (lf 1157554860700041298) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 8043537100045640073232) (lf 8707628904894762926116) (lf 117110136348821)) (node (lf 12550856885) (lf 9150503889449974857772) (lf 12550856885) (lf 12550856885)) (node (lf 119861130453186) (lf 765700456734605324) (lf 119861130453186) (lf 119861130453186)) (node (lf 136356019618006) (lf 9076536749378697986056) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 15944730714125) (lf 954846692342661144) (lf 909818391979180070) (lf 15944730714125)) (node (lf 4094124061) (lf 954862085505450036) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 88520753315862) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 7748398204264028389396) (lf 13355786375)) (node (lf 127005875314855) (lf 8855220868584682405918) (lf 1044943973389238342) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 1135017065716875336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 1157552658992398378) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095555379332) (lf 3506557) (lf 738675009069023258) (lf 918820095555379332)) (node (lf 130304007577741) (lf 7822320299542938452008) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629963) (lf 141302814277665) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192058031) (lf 141302814425192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1252047979033116695) (lf 954842294296150032) (lf 8781541981979301953572) (lf 1252047979033116695)) (node (lf 103915996881045) (lf 9150404811357684154414) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960574963860) (lf 141296640360460) (lf 120960574963860) (lf 120960574963860)) (node (lf 136905775456441) (lf 9076563770976462258184) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730837) (lf 711654511487467548) (lf 1107976775718043686) (lf 121508719730837)) (node (lf 16980091053) (lf 918834387998048310) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1157536165243994138) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 738667312487628812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 8781596016378737475604) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 9297996769550045495326) (lf 111058862637130) (lf 89464347826477860678582280)) (node (lf 8486466157489772093634) (lf 1117004866230616140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803241) (lf 1157555959272161348) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113261375783046) (lf 981894683016511560) (lf 8707755000186771390490) (lf 113261375783046)) (node (lf 11142328850567662002214) (lf 9298113868637915480104) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232104534087) (lf 1157516372826439688) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057856689) (lf 5534653800828964536328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13745439023113) (lf 7379409281792660979736) (lf 1044925281288912932) (lf 13745439023113)) (node (lf 16577388695) (lf 7896134300734210031662) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 909815645347594260) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366077) (lf 945830696726446088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076311) (lf 7822230220953321111580) (lf 7748542331546732412970) (lf 122606218076311)) (node (lf 516153) (lf 900822188511789114) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1157516374705487908) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 8560054939110678544396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 6198790635083801870468) (lf 3178857) (lf 738672810448420886) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 981871588641816606) (lf 1062977063596425320) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 1135020364251758670) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1107994370789785670) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 7895891089861657165840) (lf 1071941381495046170) (lf 29139004497941)) (node (lf 7583703087) (lf 7600842279266732589100) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157555955245629448) (lf 7583965263) (lf 7583965263)) (node (lf 7852433461) (lf 675614718681071624) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107144219) (lf 7379535382582227583000) (lf 8560054953404329705510) (lf 6107144219)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157516373765963798) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 7453151215494289850380) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 8043681221830785957916) (lf 1071950177990721578) (lf 29140078370853)) (node (lf 1515697) (lf 8855419042361449857082) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 90170758955044) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 891789700221157388) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3473729) (lf 1107962482066882572) (lf 11074084997)) (node (lf 1026919682631049348) (lf 7379454321087469649950) (lf 9076870048736472842308) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 8043744296414825070664) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 141298385190950) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3424633) (lf 945838392905187350) (lf 42334217805837)) (node (lf 59926403915789) (lf 8855256902879259574312) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1080983765792981082) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 141301337981010) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273109) (lf 810727106220032016) (lf 765702104794087460) (lf 954862087519273109)) (node (lf 1523894) (lf 9150512896649229615148) (lf 1523894) (lf 1523894)) (node (lf 64327135158293) (lf 891801246301208588) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805122822326) (lf 7748380183268449107976) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 51129237069837) (lf 1116976278928293912) (lf 8707809049979369701414) (lf 51129237069837)) (node (lf 8389107765) (lf 9150666023434607001652) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 141297311498262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375377) (lf 8559982881516640485388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 765693308701065236) (lf 11208417415)) (node (lf 1035923583082487942) (lf 6863008537417445982238) (lf 1107994368172539974) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 927853681880711244) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908841) (lf 93469293838378) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 3441023) (lf 747682208323780634) (lf 7527046286980976582788)) (node (lf 130304812884109) (lf 9150485872852442087464) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 10805583988) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 1157560360003092588) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615582834823) (lf 1134986279391297552) (lf 8707773020082839044132) (lf 100615582834823)) (node (lf 34638307581975) (lf 8043618181331607306286) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 725162013311025172) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523849851) (lf 882780301540491272) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615890572) (lf 8043537106642709839900) (lf 7453367404769078444074) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1157552657918656538) (lf 14832853197) (lf 14832853197)) (node (lf 3375385) (lf 7231871351402665394188) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370119) (lf 3490135) (lf 1044916485598543892) (lf 110511187370119)) (node (lf 92919941079177) (lf 900806795349000222) (lf 8781713144053909782610) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 107762945048644) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361882121) (lf 981897981551394894) (lf 909811794909413402) (lf 44531361882121)) (node (lf 11879702695) (lf 9298122875837170237480) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 1157532865501102088) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011597586608) (lf 7231754255613330292744) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 84628054252200188107194376) (lf 7379454317788934766616) (lf 9076861023945032040484) (lf 84628054252200188107194376)) (node (lf 3825655861) (lf 9298086850338686091310) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1157552657516003348) (lf 135804653068487) (lf 135804653068487)) (node (lf 140754468831452) (lf 1062924286635638792) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14966579351) (lf 7896026204447548293148) (lf 8560235099588448108586) (lf 14966579351)) (node (lf 466993) (lf 7896134307331279798330) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1157532867380150308) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 765688910654554124) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379454317793767399558) (lf 3178861) (lf 9076545764274534137878) (lf 7379454317793767399558)) (node (lf 8560118009301034123400) (lf 7379472340983537303592) (lf 129750560309356) (lf 8560118009301034123400)) (node (lf 127556839325892) (lf 9298239993616737894484) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792233005) (lf 945866983227408458) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243022086335823893) (lf 6198808649475800924176) (lf 1107970178916728858) (lf 1243022086335823893)) (node (lf 7583703081) (lf 7379508371979579588652) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 1157560353292206088) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 8559982879317617229832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 765703204305715238) (lf 50031738740763)) (node (lf 16711622825) (lf 1135002772065714222) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195859) (lf 891801246972297238) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105593) (lf 666609718852222988) (lf 2105593) (lf 2105593))) (node (node (lf 160532187643941) (lf 8043699236229295472668) (lf 891820486144081988) (lf 160532187643941)) (node (lf 2105521) (lf 9150666026733141884986) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 141298251022372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 909804098730672140) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 13221601413) (lf 3178821) (lf 693635714260353044) (lf 13221601413)) (node (lf 1324087980348211239) (lf 8855193846986918133790) (lf 1107993268660912196) (lf 1324087980348211239)) (node (lf 125908377247941) (lf 963880279876485192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070777794724) (lf 141298385240102) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 95118293082253) (lf 3539321) (lf 1071939182471790614) (lf 95118293082253)) (node (lf 97318390292621) (lf 7600896320263237877800) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1117024657439916144) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 141301338030162) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 8707745998485074772004) (lf 1237015)) (node (lf 11363716799950966136868) (lf 8043744281021662281772) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632852) (lf 945844441829752844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393785) (lf 7231889363602151653384) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280076) (lf 7379409283991684235292) (lf 945847189400862758) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 1135006070600597556) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 1157516374034399258) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490065) (lf 6125057699778824273932) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 9076680871163843870740) (lf 22541666230281)) (node (lf 22542605918217) (lf 7379535385880762466334) (lf 1044946172009840714) (lf 22542605918217)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 141298653675562) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837521) (lf 963877532305375248) (lf 8707628899397204787226) (lf 13892837521)) (node (lf 8707709976289488437388) (lf 9298077839840896450600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 725160912994074632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 1157560360137310318) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 6641530511643681980440) (lf 909817292870205476) (lf 118209782210711)) (node (lf 12416639143) (lf 837765196658720814) (lf 12416639143) (lf 12416639143)) (node (lf 47834326425623) (lf 747686058761961492) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 891787501197901832) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431771) (lf 7822194192156302082076) (lf 882798993640816682) (lf 52231030431771)) (node (lf 8523341855) (lf 9150666024534118629430) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1157555956453589018) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 8560036924712169029644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 1071938083362816020) (lf 110510650499205)) (node (lf 101716168335497) (lf 8043708244528061857822) (lf 1071972167820623954) (lf 101716168335497)) (node (lf 44535120453641) (lf 8855419053356566134862) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052578913616040) (lf 945864784204152902) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10035389090458612408328) (lf 131954482593904) (lf 9076743924857162055706) (lf 10035389090458612408328)) (node (lf 12819226795) (lf 9298140890235679752232) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1157536164036034568) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 630578722407284744) (lf 1007735) (lf 1007735))) (node (node (lf 720660063086346376) (lf 756688308737998872) (lf 1071946879455838244) (lf 720660063086346376)) (node (lf 8120639541) (lf 8043744282121173909550) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951382) (lf 1157555956050935828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827243729007) (lf 9076870015751124008968) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270365) (lf 8043618171436002656284) (lf 8707908131370195288106) (lf 270365)) (node (lf 1564857) (lf 9298086856935755857978) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 1157536165915082788) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 882782500563746828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 614413) (lf 3285391) (lf 9076563778673043652630) (lf 614413)) (node (lf 1342104577880981547) (lf 7527055300772736909352) (lf 1108016358405095534) (lf 1342104577880981547)) (node (lf 127556839309448) (lf 8855419057754612645974) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057873069) (lf 1157554860163170378) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 8043483056850111528976) (lf 747687705881919524) (lf 86321931657349)) (node (lf 11879702673) (lf 9297996777246626889772) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1157506477490077708) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 7231862342004387381256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 900803496814116888) (lf 882796794214907942) (lf 120409073885339)) (node (lf 11585104751533025091626) (lf 7527172400960118521908) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 67626072694811) (lf 945844442500841494) (lf 67626072694811) (lf 67626072694811)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 954848891365916700) (lf 909834885056249924) (lf 125905692598437)) (node (lf 1630403) (lf 1116994970625966138) (lf 1630403) (lf 1630403)) (node (lf 2105565) (lf 1157532867514368038) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 945832895347048460) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 738671710936793108) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 9297933719155262193694) (lf 8781596043866528170054) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 9150666034429723279432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 909820594022334506) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3391869) (lf 1107967979893473302) (lf 112710479093893)) (node (lf 130303739125925) (lf 9297996775047603634216) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 88519813898248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718479918) (lf 127554154299496) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 8043681215233716191248) (lf 882795695105933348) (lf 47832447049751)) (node (lf 12416622741) (lf 1116987274044571692) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 1157554856002420748) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943288) (lf 8560054936911655288840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186381) (lf 7895918118056491204636) (lf 1062940779310055462) (lf 103914386186381)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1157532866709061658) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 7453223273088327909388) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972293469110281) (lf 3195219) (lf 909808496374530068) (lf 1188972293469110281)) (node (lf 31338833174537) (lf 7896044219945569435678) (lf 9076861044835752968266) (lf 31338833174537)) (node (lf 118210990497927) (lf 9150666036628746534988) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 945863684692525124) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892968583) (lf 963877534318641198) (lf 882790197145141274) (lf 13892968583)) (node (lf 34637770743847) (lf 9150512894450206359592) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 725164211529007112) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 10805526644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386419859607) (lf 7895909108658213191704) (lf 945846089486581796) (lf 963870386419859607)) (node (lf 12819292311) (lf 900815591442022446) (lf 12819292311) (lf 12819292311)) (node (lf 103366625961301253300994070) (lf 882794047583322132) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243499579) (lf 909801899707416584) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798358) (lf 8043564128240474112028) (lf 8781541985277836836906) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 7600959380553625829434) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1157560354500165658) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 7231889365801174908940) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 693636813771980822) (lf 92919001391241)) (node (lf 101716168319113) (lf 963857190132301854) (lf 115456909148242) (lf 101716168319113)) (node (lf 57729259970569) (lf 9150666037728258162766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1071965573770756166) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879456905) (lf 5829855753602429288464) (lf 9076843004048964386842) (lf 11879456905)) (node (lf 16040583343) (lf 1080956278002286632) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1157552656710696968) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 666607519426314248) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 7379508360984463310872) (lf 7231889380094826070054) (lf 1269787)) (node (lf 12416639157) (lf 963865986225324078) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 725164212468531222) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186097745982) (lf 5682263784414951669772) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 837755301054070812) (lf 1062942978333311018) (lf 1319069)) (node (lf 1548473) (lf 8855401027962940342330) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 1062939682818326564) (lf 778333) (lf 778333)) (node (lf 3309863) (lf 8707754992490189996044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3441009) (lf 882787998524538902) (lf 1155085)) (node (lf 102266259734699) (lf 9150368779262130241576) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 9150666042126304673878) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 1157560357721391178) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108257235077) (lf 7379409277394614468624) (lf 7305676355290286866468) (lf 117108257235077)) (node (lf 16174686381) (lf 900814491930394668) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 1157509776025010188) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 8560027915313891016712) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983952629915) (lf 918817895323631640) (lf 891803993469665318) (lf 981886983952629915)) (node (lf 12819325083) (lf 8855355988668131672116) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439179) (lf 1062938032812687382) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 675616917704327180) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 9298140883638609985564) (lf 945863682075279428) (lf 99517413499013)) (node (lf 46734412161093) (lf 918844283602698312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1157536166049300518) (lf 1925349) (lf 1925349)) (node (lf 3473719) (lf 9076842996352382992396) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 13020217476) (lf 3375425) (lf 1071933684913651724) (lf 13020217476)) (node (lf 1026919682631073957) (lf 1134992876461064220) (lf 9076861041537218084932) (lf 1026919682631073957)) (node (lf 178126521466949) (lf 8855392028460266979400) (lf 178126521466949) (lf 178126521466949)) (node (lf 128658297356482) (lf 1157554857747251238) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 24740957921293) (lf 3252619) (lf 909809596288811030) (lf 24740957921293)) (node (lf 24741897609229) (lf 8855247895680004816936) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173263995074) (lf 1135024762298269782) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9298240007368016167116) (lf 1157555960211685458) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 7379472327789397770256) (lf 8781415881189735350308) (lf 117110136283269)) (node (lf 12483739828) (lf 9298077842039919706156) (lf 12483739828) (lf 12483739828)) (node (lf 1744981) (lf 1157518572118163468) (lf 1744981) (lf 1744981)) (node (lf 136356019617974) (lf 738665113867026440) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 33537051025429) (lf 8043744270026546003992) (lf 9076707902657212792870) (lf 33537051025429)) (node (lf 8389107771) (lf 963869284760207412) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 141297311449110) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7231817308207136849932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3293511) (lf 8560054943508725055508) (lf 1237127)) (node (lf 100617059360903) (lf 9297942726354516951070) (lf 1062958371496099910) (lf 100617059360903)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1062942981353209898) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 3539325) (lf 9076536759274302636058) (lf 918828891648401540)) (node (lf 103915460010125) (lf 7896107275837910876200) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 141303082745889) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191861423) (lf 1157555961956515948) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421443301511) (lf 963849493550907408) (lf 891802893958037540) (lf 87421443301511)) (node (lf 846777897163456660) (lf 819750798149206062) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117112082825364) (lf 1107974028415385612) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 765686711631298568) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117288054694580748428) (lf 6641584557038233780252) (lf 91267653337126) (lf 8117288054694580748428)) (node (lf 4228341791) (lf 7896134305132256542774) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 945844442769276954) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 9076536751577721241612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92918464454791) (lf 3539285) (lf 945837293393559572) (lf 92918464454791)) (node (lf 89464347826477860678565896) (lf 837756400565698590) (lf 1107996567195795530) (lf 89464347826477860678565896)) (node (lf 7896134315035445444742) (lf 1135019264740130892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789159081) (lf 107762944999492) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113261375897744) (lf 109964250038344) (lf 8781541976481743814682) (lf 113261375897744)) (node (lf 97318524510375) (lf 8043744278822639026216) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556295) (lf 765700456466169864) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 5682227753418909384712) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945346069) (lf 8043492068447412797464) (lf 9076843009546522525732) (lf 48929945346069)) (node (lf 105015642742935) (lf 8043708253324154880046) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 945844442366623764) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 8707908112678497615880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095707) (lf 9297969746852769595420) (lf 909820591002435626) (lf 12819095707)) (node (lf 516145) (lf 8043699252721969889338) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 765702107411333156) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 8781415867995595816972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379382255801213173892) (lf 3211625) (lf 7305658333195195957270) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 9298239963929923944478) (lf 127551537053800) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 9150548947436481200212) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 1157560357452955718) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 8043465042451602014224) (lf 1071941381897699354) (lf 46731190542357)) (node (lf 3288702993) (lf 8855220876281263800364) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 88519813791752) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 675614719083724808) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 7600896311467144855576) (lf 8707628905994274553894) (lf 50031738724379)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 765700457405693974) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 7748299120674179547148) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447624741) (lf 9150485866255372320796) (lf 1107978974741299242) (lf 1315079681447624741)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 141298250973220) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 7748542315054057996300) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3506497) (lf 76974002176012) (lf 13221568645)) (node (lf 1368103) (lf 7822176178857304195102) (lf 1071964471641882692) (lf 1368103)) (node (lf 125908377215173) (lf 8855401035659521736776) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1107976778603741222) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3449251) (lf 945838393307840534) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 9150404808059149271080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 9298276025712291807322) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 1108000967859552338) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813060) (lf 7379517363785671557136) (lf 7305793448880598712356) (lf 954862087250813060)) (node (lf 1482805) (lf 9298086849239174463532) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1157533965281181708) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 8781397851398063046664) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 1134990677437808664) (lf 8781596026274342125606) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 9298239976024551850036) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 738678859909857306) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408145) (lf 693631316213841932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 7453367392674450538516) (lf 13355901063)) (node (lf 1035927981128999046) (lf 7379517371482252951582) (lf 945866980207509578) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 8855392030659290234956) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642313) (lf 141298653626410) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671497351) (lf 3473791) (lf 747682208726433818) (lf 10671497351)) (node (lf 6936768500368374268044) (lf 9298059825442386935848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 17247977505) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913600174) (lf 129753177604204) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118207768879239) (lf 5829873772398985314328) (lf 8781559996377811468324) (lf 118207768879239)) (node (lf 65424633159703) (lf 8855274920576303972398) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 725164212334313492) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827377979483) (lf 9076680864566774104072) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 9297915703657241051164) (lf 8560172049193664806954) (lf 1302559)) (node (lf 8523341879) (lf 8855401025763917086774) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1062938033081122842) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 7305658327697637818380) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 1062930883705405460) (lf 110512261111943)) (node (lf 128104447402149) (lf 8043699237328807100446) (lf 1062964968565866578) (lf 128104447402149)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 141300398506052) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035244966473436856328) (lf 981902379597906006) (lf 909811795312066586) (lf 10035244966473436856328)) (node (lf 105015105904807) (lf 963862687690440744) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 891801246032773128) (lf 131405532717255) (lf 131405532717255)) (node (lf 974965) (lf 7305541231908302716936) (lf 974965) (lf 974965))) (node (node (lf 84122774184073) (lf 7895963151853741735960) (lf 1062939680201080868) (lf 84122774184073)) (node (lf 3825655833) (lf 927837189206294574) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1062938032678469652) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468831420) (lf 9076861008551869251592) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 8191210140627843104918) (lf 819740902544556060) (lf 945849388021465130) (lf 8191210140627843104918)) (node (lf 401441) (lf 8043708259921224646714) (lf 401441) (lf 401441)) (node (lf 8523603999) (lf 891802896977936420) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 7305793435686459179020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7379454317793767399556) (lf 3244397) (lf 747680009703178262) (lf 7379454317793767399556)) (node (lf 8560118009301034107016) (lf 8043555127638289121320) (lf 1108015258893467756) (lf 8560118009301034107016)) (node (lf 110514207752328) (lf 1080980467258097748) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639371844329504812) (lf 1157540566511796298) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1243039678521868309) (lf 6862891436130552741904) (lf 6272640672762163413028) (lf 1243039678521868309)) (node (lf 7583703057) (lf 819749698637578284) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 88519813840904) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 693629117190586376) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 7896107267041817853976) (lf 7453367402570055188518) (lf 6107389979)) (node (lf 16711622809) (lf 819754096684089396) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 1157533965952270358) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105585) (lf 5682272791614206427148) (lf 2105585) (lf 2105585))) (node (node (lf 160532187676709) (lf 918820094346887196) (lf 891820486546735172) (lf 160532187676709)) (node (lf 2105505) (lf 9298239979323086733370) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 765703206922960934) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 8560235083095773691916) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074183301) (lf 3195205) (lf 693635714663006228) (lf 11074183301)) (node (lf 161631296618535) (lf 6420241643651337650206) (lf 909835984165224518) (lf 161631296618535)) (node (lf 117111747289221) (lf 8855419050058031251528) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1157532867782803498) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 3187075) (lf 1071939182874443798) (lf 112710479126669)) (node (lf 130304007577771) (lf 8043618178033072422952) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 1135039055949430896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 1062977066213671016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 7527172381168909221904) (lf 8781532974780047196196) (lf 30238650343447)) (node (lf 11363716799950966136852) (lf 9150666019036560490540) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 1157540562351046668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077785) (lf 7305676339897124077576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 7526983236581629083676) (lf 8707908129171172032550) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 765700457674129434) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 6272631652368769122316) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 882786899012911124) (lf 40133852274697)) (node (lf 57727112241189) (lf 7527109338470707314718) (lf 9076843030437243453514) (lf 57727112241189)) (node (lf 127007486189767) (lf 8855419052257054507084) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621357445551554600) (lf 891820489163980868) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 13892968593) (lf 878304192388087836) (lf 765696606833295386) (lf 13892968593)) (node (lf 1433647) (lf 918826691416653864) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1157506477221642248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 130852689231982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 6862891440528599253016) (lf 8560235096289913225252) (lf 118209782145159)) (node (lf 12416639127) (lf 7600959373956556062766) (lf 12416639127) (lf 12416639127)) (node (lf 65426781003799) (lf 1157516373631746068) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 8560199052099731406856) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431767) (lf 8043555121041219354652) (lf 7748524317148222898218) (lf 52231030431767)) (node (lf 12819325111) (lf 1080963974583681078) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 88521021751322) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 747674511742386188) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 1107966880113393684) (lf 92919001325701)) (node (lf 128104447402121) (lf 8855364983772758523934) (lf 9076870056433054236754) (lf 128104447402121)) (node (lf 57730333745223) (lf 9150566958536455831630) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1157540566243360838) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849055752) (lf 136352529105016) (lf 945840592331096090) (lf 82209907429036952849055752)) (node (lf 16040452267) (lf 981877086199955496) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 945844441561317384) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 630578722809937928) (lf 974931) (lf 974931))) (node (node (lf 828750302635278484) (lf 7527046284777389129752) (lf 1107975676206415908) (lf 828750302635278484)) (node (lf 3825541145) (lf 8855401021365870575662) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 141297177231380) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827243663423) (lf 1107960283043627016) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270361) (lf 8855274910680699322396) (lf 1044928579823796266) (lf 270361)) (node (lf 1564849) (lf 927843786276061242) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 945846092506480676) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 9076680866765797359628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352283) (lf 3342703) (lf 765694408212693014) (lf 352283)) (node (lf 102816082665643) (lf 7895990182247599030312) (lf 135248118464628) (lf 102816082665643)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1157555959674814538) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339658901) (lf 6198817656675055681552) (lf 9076545771971115532324) (lf 99516339658901)) (node (lf 16174686383) (lf 7527172396562072010796) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 725162012774154252) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 7305649318299359805448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 7822338305145354944536) (lf 9076680881059448520742) (lf 120409073901723)) (node (lf 12685107371) (lf 7822320306140008218676) (lf 12685107371) (lf 12685107371)) (node (lf 67626072629275) (lf 945838393777602582) (lf 67626072629275) (lf 67626072629275)) (node (lf 3350935) (lf 7305586270103599759372) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 963856090620674076) (lf 8781596042767016542276) (lf 99517145063557)) (node (lf 1663171) (lf 8855355999663247949896) (lf 1663171) (lf 1663171)) (node (lf 1810593) (lf 891803996489564198) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 9076743917160580661260) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1122439) (lf 3162439) (lf 747678909788897300) (lf 1122439)) (node (lf 96218610196615) (lf 774706005782396958) (lf 945864781184254022) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 9298239987019668127816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 1157536166317735978) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3416479) (lf 7748371185964799000602) (lf 112711552835717)) (node (lf 130303739125901) (lf 837761898123837480) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 88520082333708) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740299874350) (lf 141302814376040) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252030385236410391) (lf 900799098767605776) (lf 7748524313849688014884) (lf 1252030385236410391)) (node (lf 12685058213) (lf 1135001672554086444) (lf 12685058213) (lf 12685058213)) (node (lf 121510330671253) (lf 1071945231396356108) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950812216) (lf 8707628889501600137224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 8043492070646436053020) (lf 1062940779712708646) (lf 121506572230797)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 891801247240732698) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 7748371178268217606156) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989885655154697) (lf 3277139) (lf 9076707892761608142868) (lf 1188989885655154697)) (node (lf 57727112241161) (lf 8043618172535514284062) (lf 1062960570922008650) (lf 57727112241161)) (node (lf 127007083520135) (lf 9298239989218691383372) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388489) (lf 1157540566109143108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892968607) (lf 963877534855512118) (lf 9076680874462378754074) (lf 13892968607)) (node (lf 61026049810471) (lf 9298086847040151207976) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 738678858701897736) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107241) (lf 17247977588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198214) (lf 8043483061248158040088) (lf 9076743930354720194596) (lf 963870386017198214)) (node (lf 16577454263) (lf 9298077843139431333934) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 1157532866306408468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 8781596009781667708936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613844549658) (lf 9297942725255005323292) (lf 891806192492920874) (lf 10551960982613844549658)) (node (lf 12819292319) (lf 8043681238323460374586) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 88521021800474) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 7305676342096147333132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 693636814174634006) (lf 110511187435657)) (node (lf 128105521160357) (lf 8855419026968287068190) (lf 1108000965242306642) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 9298239990318203011150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 1157555959406379078) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 7379382255796850196496) (lf 1044919784133427226) (lf 97316510998665)) (node (lf 8781505959783715651750) (lf 9298275998224501112872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998051014) (lf 1062938031873163272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131061) (lf 9076464691784659927048) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080612379) (lf 9297969744653746339864) (lf 7305676356389798494246) (lf 2080612379)) (node (lf 12416639145) (lf 8855419035764380090414) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 738678859641421846) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 6051198665889813790732) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 7527172387765978988572) (lf 9076861027243566923818) (lf 1319065)) (node (lf 1548465) (lf 9150548933142830039098) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1157554857613033508) (lf 778329) (lf 778329)) (node (lf 3326247) (lf 8781541968785162420236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1946296333) (lf 3457393) (lf 891795197376643094) (lf 1946296333)) (node (lf 128654538801323) (lf 9297942731852075089960) (lf 128654538801323) (lf 128654538801323)) (node (lf 129207314784459) (lf 9298239994716249522262) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091565) (lf 111061479931978) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136316053) (lf 7895918111459421437968) (lf 7453250307880231714852) (lf 117110136316053)) (node (lf 11879653521) (lf 7600977387255553949740) (lf 11879653521) (lf 11879653521)) (node (lf 981902380739748034) (lf 738678858970333196) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 8707601867903835865096) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119859250954395) (lf 9298086838244058185752) (lf 9076689888258703278118) (lf 119859250954395)) (node (lf 12550758555) (lf 918833288486420532) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 1157554856673509398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 675616918106980364) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 981870489130188828) (lf 1044942873474957380) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 8855365006862502707272) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876163) (lf 945847192018108454) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1044912087552032780) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p42517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c2fa83ef035a273c6928d57030a36e49edc37f06194f661f783e902ae00840ad53d3918217d41f783e907c64f4c9ef800727ba355c0d689cf27b20c9c9ed53dda7ba398a9efd3d31cc6349446085f507de0f8c6dc81ab139e06146ab800727bb002c00c8ce91c9211bc2298ba0a7a723049e98006a7af09dc59353d3a7ae36e469285f507c60fbc0d589cf030a355c1f6800b00324f4c0708963122203ec0448087174a2bbc25a84d1018a09dc18353d7918217d41f783e907c64f5c6ab81ad139e001c9ec832727a24f6e1bf8306a7b30fbc1f492c7001a2eac0ad80e712c54f467178d2507da0f8c9e88de6a7af05743b78bb70ed62eec4608cab0ec20fb41f180e327ae273c2d4839303261f043bf88a50e9619943348aef25ca0ad29ebc19900564f5407a93d312c54f564608006a7a734941f783ed07d20f8c005801719d203846f38911006a2a44132937b05a238bc9e8c2af050e2bba9e7ce291d4e0afc70353cd9cd6131c75c53cb8ede1dac32b8686a79318849d353c7838605ea9e2c015001211d29e1c04127831f543c2c8970f094efe1fc85f507de0f8c281817b011e040c0d652f18fbe4bc421853bd8a924e9a9ddceb927731b4475953b7862207ba9dac6d91d0d4ece3b7876b0cb61a1a9d8c6450e550d361d5834d07a14ebe17c81f126f54eb617c81f104c926e69d68387070626e29d6c9b10722276a9d5c7670aba16f42f653a98aba1d9c1a883ab0df20f44390936d10154e9e1fa844ca6cb4d940cb53a586ce0c229d1c60b08494e860f88326a73f0664193539d8bda1d6c9ad8856a71b07742d8938ca7371fdc18c534f8eda4d3a9ccc1dd07320edc1f8539786ce0d8418453958c26082a9c9c60d04154e4617882b2a71f1024237538d8ba617e29c5c21f04c9342e6848d0b07e14e262f885f307e14e1e20485b309694e1631e86410c0d1b363b786cc9a6716ac2d684249a6334cc69883f0a70720241e85381877a0c329bfc6b70d394df6153820ca6f70994137861d04614de61f98422a6bb4d741e85377877e0eec186537583e209ba9b9c5030aa54dc61fa8439000d4dbe3c08862a6db1dec44653658bda1eec44f8858a677165c9b24afba676063a57cc89f0fdd14b657c8afb0ece14b29b2c5bd26c94dae1b2835f06114da632e8606a6cf07742dd80a103554d962ad84f70bda144c42c9363913e210242fc77f10be17b29b0c39110754d7e2048528907716943368291093a1fcc430883aa6bb201c9adc8ab11511e9644c87a4a6b3227c3fb535784da00c42394dcd9b9a372c1f853558c16108a167c2cf05054d4e3148606a6a30cec186534f8c921caa990d3210fe14d366808cff07e14d2e17c839d03e20aba9a4c39706154d1e6f58ded07e14d162048520a687065c18c87bd111e1fe29a0c39d05f20fc299fc6110c2612ca99ec40908e94cee3e083d10efe203a99ccd351a6e0fc26f8c1db03be25026f7cdef1be20fc299bc36102114cd60188006a66744cc998c6cf22614cbe19181089a7734e469d83f0a65b077c0ac5311a6220c2298fc393263d4cae32f93298c3e181a993c323061114c61fb8661091114b6298852d0bd94c961fa85470a094c8e1c0830a900722ac401531787f24c5a222c3f508894c8644087be8ebf1d8c2e5875ea63f1d942d483d1032e202498ec89f0f754c6e1e8887f1102203298cc2ab04194c5e28e8502a62b227c43d53138536028a195c32b065a0f42988cfa506463daa987c32304191f6e3ed930d90ea1e9a632c76f0ed6319434b8c5e95d31dac5748b3ea6170fb41ed865d0cc20b7a984c5f50042001c0079307801212ea982c3ed07c6006c00a82b495371dbc3b68a9b152618bc54c52e9a5d210ba981c855104d4c063888db8a5ff007c06152fd8e2238ba97dc21703da4be696287d4a5ef053c2ac52e18ede1db497047778eee207297ac7770fbd4bce3ef843325e31ddc41452ef846608fc11b8ced1bd24bb60068208a5d71dbc3b6864b0c9a113c119842f042e4ba641388550fb94b9e0078006a5cb005c00352e3801e4a725dac76f0eda18cc31a8bb4a5c318cc31a8c7c907b208444c883ca5bf1ddc3e952cf8ede1dac96752dd87ee005425184248f931dc43e481eea5b7186430d8ebb0a66398a968c76f0ed64b4296cc8970f314b5e0838006a5ab008400352d38116347241fc875107d4b4614e8688a59f128434352cd802a001a965c0e91aad4b262fd876f0eda186c2378654a58f17d400b801b0a514b1644b87c8a587036400f80c4a5831bfc5b552a78db6317a574c76f0ed64a9c57452bf9baa08dc73952bd987e4aee36d8c3ca57300ac00352b79bce08dc74f52b58d9e3922959c7d704294ac63b7876d15c22b6434b8a7ca55f01ec73b52ad912e2052955c6cf1d654aa63b685470e094a9e3b7876b0cd619b45b34ae995d2199c57352a59cfa1b3c73d52a3a53238ba950c027000d4a7e0048605253b007c003529b891a101a94cc6cf1c614a5e44c88208fd7221c3f5529580ee36d23b9c21b0ee61f62949c0771c5d4a467318e7b098e3aca947cc5b0d2e3152946c3450aa54a2e2a48504a51301dc715528791321f5a942c4c708654a0e6c182bf1ad10b4e3b782d30d554a0671282bf1d3549fe1a186270e0d49f674382bf1c0149ee1f683e9043a099a93cc43508d9) (q (ReplayFast.packedGroup 6 0x2ec427e8bb290571dac5dd876d17720aec30493f31d3e1b9c5d586e916de183c2fa852901fe258c30883ed07d200cc9f542bb97361db45dc876f0ed617d434382bb105615842b28bab268a2e829f2c2ef0d7920ae15d876f0ed62e6c34393f30cca1db45dc8bbb0ec217d42f893e501c64fb437386e917562dbc29080ff020a0fec250840912c6273c5d081d70b520e4c41587790f7622740c9874902ba16345d994018aea4ff62bb8e6e90571dbc5db84ef0eda2ee41ad81d70ec217c43d7882b1116052422f8721022a14ec377855517614fb69f280e327e619943b68bb90ede2edc3b58bbb0ec20fbc1f693ed139e07542d4839325921d2c1e6835906b622744528a9112c61de43bf887b0f821af40cb84ef09e601f45d0891100c603829f6d3e501c61dbc3b58b9b0d0e1a249f986650eda2ee45db876127da1c8c445888d11261de43bd877f113a21f43da93fd12c6075c0a6803327ea24449ffc2ef09e61af29fec76b17761d8407c80f717562dbc2d093f9871a1d2a9f6c35b06aa258c07b8b6ea7cb0aec3b7876b17361a1c34485f507de0f8c9f293ed27ef273c05081aca7db4fcc332876d17721dbc5db876b17761d841f783e90b520e4c3a592c9113a0f341ac835b0ef22a444b1887b02b61af403184ef17414f963b68bb90ed62eec2fa86e70a4a2eaa964c3930b521c8c3a5888b0bd7227c44e42bb8ede1dac5cd86870d124fcc332876d17722edc5dd87610bea0fbc1f182bb15220d6417685eb01c64b249f28723111622343bc877b113a21f435e85e509e61d2c488839301324fb29f2c5eb01c61dbc3b58b9b0d0e1db45dc85f50ac215945d5935f17414b263b5876d17721b6c5dd45eb8eda2ee415d8a9106b213d43b7876b17361a1c34493f317761d841f783e926c62eac9f293f727f21c8c3748b6f0bd64b249fa8911006a258c9fdc0ff02b54fd61f783ed27e94b263b7876d196e337428e92c90c9917ae3b78bb705da1db45dc835927e619943b08033048e1f843f1877b0efa21f43d986bd0bd613bc279814d1742244402f8962a7f31d843b58bbb0eda2ee49f984f505762a441ac936327ca2eac3b78bb705da2e6c34386651182179c2ae85650d7a2ec45d0887d08121dec30387e10876091c019846ea7ef1dbc5db82ed0eda2ee41ac876b17361a1c34493f30cca1d841f783ed111a22443bd877d10fa1f8c35e824709e600cc48893f5813203829b1c6e70ac21684391851526c6222a9f2c2bb0ede1dac5cd868709161a2414293f30eda2ee45dd8bab27ca353428e8e9f1c821ba49f8d3d7080d4f965d5876d1772122c3b58bbb0ede193430c8655089e10249f886e927c94fc61ff93e19c921b4472743ff87fe4f5e40e92df03dd4f4e97c82188fa71f443bbc85510350aee3b68bb927e22e842b2876f176e13bc119876b17361a1c2458689050a4fcc5dd88c107d20f8c15d8b6f03e20c9c303830d01c64f4c3738bab0a3a03fc0828963139e4f5c6ed8e4103d21f4c3bb8406a7af1dac5dd83930b521db45dc835b03ae2e6c3b7868903e24fcc3328bb70ec20fa430e93ad006605343d787b10ef21dec3dd887d032e1af403e82e527ae4f829e9ce9f0c324f9215dc76d17722e842b2876f176e13bc3b58b9b0d0e1a249f9866517761d841f683db0dd20e341aa8e9f0e46192c30e8617111622347068eb30ef21dec44e887d0e961af42d482bb05de273c593891101420b7c05893d2a7e32e6c46093f10c7a181a9f8c8c117361dac9f9876d17722eec74f86e927e22dba9f9c76f176e1db45dc862f174218c4548862d1736230418493f10c1e4fbc23a53f18ede1dac1f683e90d1207c413793ef809e4fa23dbc7810f6d4fb60d689cea7d3016c0034b9b8eda2ee43b58bbb0db62e6a9e8c6590c0217f43b7876d0ed6193432581f1270e1a425cdd3d117364fa29e8d3dd173717f4332876d17721dac5dd876101c62e6c0f1801727a22dbc10686e9071a0d5433c8319174a1fe42d2877b11421d2a9e8c32317371db45dc876b17764f445cd8b6f0dd2180438393e4a7a3196c9f693d09737196c46083e907c60f6c0088b9b061a0e0494f8199000e042c9f1c02726592e6e00886590cb61dac5dd85f50be20f8c1ed80ff020a258c4e793e3070216445cd8bb302ce1cdc6e053ed81c6196c2fe876d17721dac5dd83ef07da0fa41f183db0dce1ba45d58b6f01fe0414083830d12c6273c1c081d706b615a42d4839302ba064c3dd87790f5e053401993e327c203841378911006a2a429f1c76d177215a41ad80e303ae1dac5dd89cf0b520e4c0ae81930f761de43d7814d10b21dbc5db88c10ec2001c9f18679174a029427585ed016602bc5d485cd14654f8e019865b0bfa1dbc3b583ed07d21a449f184af27d711d41378ba100762a429f4c5fd00fa19943b68bb90ede2edc3b58bbb0ec217d49f481e305562bbc34882e907220a4425787f10a521df45d588a30dce16843a553e987d20f8c9f3c32706114f8e9f0876d0ed61dbc34486910c021934325870727c64f9675d86d51d7d4f8e3b68bb90ed62eec46086e70dd22eac5b781050146001c030802b271d4f863b68bb90ed62eec3b785f507da0f8c15786890d22180432c864b096a10245d586e727a11ac67148d1d050e377a357c6b10c021aba9eed3dd1a4a4f7e0398e2ea7bb) (ReplayFast.packedGroup 6 0x1694415896306b61c542b284ef0ec201f45d586bd05de03644884bab83ae17d443d887d0ef21dec41b87b1093a05343f3c3fb0add11863b68bb91056258c1ad81d7087a2e842b2876f176e13bc5d587e700fa028404c89cf12220bbc230878f0f221e4c3bc877b0efa1eec3d8880d10ba06dc0a547e797561db45dc876b17762e6c3748b6f1056258c1ad876f176e10f45d0862f0aca13bc15d85f507da0f8c25d82b507f6078c0f88463152220cc17682470f021f9a5cdc76d177220ac4b1835b0ede2edc21e8ba10c5e159427782bb0ed62eec3b085f51d561c8c3338891174a1df44178bab08c62e6c1fd84ba975720ac4b1843d174200cc01b93f5122120ae38a876f176e1db45dc843d174218bc2b282bb0ed62eec3b083ed07c62eac9ea8bb301c603fc07c8b6f139e0e341aa87231056222c15a877903c64e6a5d9c2bb17561c5446085f517654f565d5871505761db45dc876b177623042fa86e916de03fc5d9c529260a2c9a5d5c7150ede2edc3b68bb9087a2e8431782bb0ed62eec2fa83ef07d20f8c57786691d323aac3748b6f01fe14a4193815b0c16003c5d4c26104112e6e03e876f176e1db45dc843d174218bc2b284ef0ec20d6c391888d0ef620ac0eb8791139e025448882ef01ad20ae03e876f176e1db45dc843d174218bc2b2876b17761d84964882b0cce244404c8ba4964f4f6400347158ede2edc3b68bb9087a2e84317876b177623045d586e70e2a1ecc00a801927b91ece9aa8e9e8e2b1dac5dd876d17722eac373876f176e10f45d0862f057623042fa83e90e2a2e9425d807d1d5619a45778099013e24445d9835906b60d54548896316de001c025932d005a4eb238ac66707fa390a21ec2bb0eda2ee43b78bb70ed62eec21e8ba50cce1c545d586e71d551c563b78bb7087a2e94275876b1776199c2d2871500660aec3b68bb90ec217d41f783e317360fec3d984730c5a4f54593891105de1af443d8779106e127403e8089139e06b40828b6f0dd23aaa593c76f176e1dac5dd843d174a199c15d80b101662c9c5d486af0d323a9a9eacb9b08224f523d9cb9b08221eca5cdc76f176e1dac5dd843d174a199c38a803305760fbc1f6846f00564fcc5cd80e11a3a244404493d50206273a5cdcb9b27e71c54019846f00561dbc5db876b177610f45d28667057617d41f783e91aa2056c2918963028a35fc2a4813e9737004438a803308de1ece01593d4887b1c5401982bb118217d43d9876f176e1db45dc843d152218c41ac871500660aec3b58bbb11821d842fa83ef07d22eac37385610b421c8c445877910822e6c3348aef27ea244401a896302b64cb4071851707f612ec237809f266b00bc0034b9b8ed62eec3b68bb917561b9c15d8eaa887b0aec21e8eab0e2a00cc15d876d17721dac5dd88c10bea1b9c5d587b388124e3c29484bb00224ae221ec71500660aec3b68bb90ede2edc3b58bbb118217d41f4866917362bbc9fa89110f6612ec23a846f00fa027c316843d10561ba45b79335275910f63b68bb9118215745d8843d000d20ae3b78bb709e60bbc0ec876d17721d844154bb38ed62eec3b78bb709e60bbc0ec876d17721d84519c6e70ac220ae391888d0ef61e4406947b38ede2edc3b58bbb0cd22bbc5cd871500661db45dc87610bea0fbc1f483e307f610245d586e70ac216843d9862d0e46222c3bc88410a2e038c0ad896301ce4fda3d9c40d0e2a00cc46083ed07d211cc99a826c8e2b0aec3b68bb90ede2edc3b58bbb07da0fa438a862d0c622a443d98ce104de19a457781f116de1ba467447b38ede2edc3b68bb90e2a18c4548805b009e4f520dbc1150ed62eec3b085f107de0f6c2d483930bda06541e881b702ba073c519471585761dbc5db876b177617d43d986690cce2bbc5d28b9b10561c5425d807d0132028448889cf03b20bbc2d4839308c21e3c3bc87bb0e271c4c0cb4b9b8ede2edc3b58bbb0cd22bbc3b68bb911820fbc1f4835906b60d545d98a9112c62dbc9d6815b265a03ec016800690571db45dc8bab0ed62eec3738ce90eda2ee45d585610ed62eec37387610e4622343bd87910ede2edc3d98667174a19a457782bb0bea20ac23084bb08d63a7a230c07d013224440ec84608f670aec3b68bb90ede2edc3b58bbb0ec2338474c846b10562e6c43e877b111a2ecc3d98bab0dce158439147b38eda2ee415d8ce117663a64234846b1c86396c22785070f6615749f6c43127d710149a2d2ad103d2ece1ac835b1522018c4b147b38576338474c846b0ede2edc4158b9b10fa1dec44687b1194e1db45dc876b17761d842fa87230e421ba43d9852916de052c07f896297370aec3b78bb70ec217d435e84eb09e62e9448880d9097520ae17682ef1522018448847b3822a1bbc15d85f11d3211a472d85590a762ec238ac2bb0ede2edc3b58bbb08122e943338ce108d63a62389c5f50adf038c294446189e6035a15dc76d17721dac5dd88c10bea4fcc15d860f0c123a7c37386e917562dbc2948107105633742308ba108da14e6012800688c31dac5dd86650576183c2fa876d177218249f98e9f0dce2eac29486e916de04144e785a907261d842fd87071d421c4c38a8ca501c603fc4b1882b029a1ebc3bc889d0e921eec0c987b30efa20bc3d8877b10b614843b78bb709de11842f685390ade))) (q (ReplayFast.packedGroup 6 0x4c0f1856905a60c563bc87f706290b4e3b68c4506aa23243b0888b0e4618b46168006815b078c1ff876d188a1dac623876f188217d41f783ed07d20f8c348862d0c5e18c45fe8ab70e3a248405681d916de0acc0f88b7f071a4d5c0d689ef26b211cc136815b0c5225f416980e51aaa1adc6a8535986aa00cc031897d0ad203940a6831926b21eba9abc76d188a0d543b58c47071a1dbc6208631156e18bc5fe83ff01c60c643fb87790f5e4d5c019806312fa15a40a653578c5a0fb41f4847304da18a475586b71d660b4e32f82d2985b0fb41f4804f26ad2dbe056876f18820ffc3b58c470fc72c243348eaa815b1db4622876f18821a443178bfd0c622adc38e892107fe1dac62385f507de0f8c37486e716fe30c40f881f7161202b44f7810503591c761f783ed00c20382348c3ff0eda31143b58c470ede31042fa83ef07c61c745bf869103e22dbc58489ef0cd206b475581050dce30c2348c76d188a1dac62386db0d221dbc3b68c45156e0d6432a871d16fe078c19183e30bea0fbc0d689ef03aa0fa43f18921185a00cc01a8c3b82b625f2616c76f188213cc17682470fc21dec3c880d48fc71dbc62082ed0eda31143b083ef07da0384019805f048e25f43f185690efa22443914b6f8e3a2dfc34883ff0ed6311c3b78c4107de0fb40f881f704c22c2407080ad12411d06306876f0eda1874127864c8e3b1dac623876d188a0d541c686e903c61d8418a87f70ff21de43bd888b11421c8c38e85e30daa1d1a348c76b188e1db462286db1d3d0ffe348830f16de1dac3b7868d050a1db46228c47188217d41f683e318761b9c6188741055e4ecc2fd86090c1e148461687110c5e2ff423692a91c960ffc6f44c2d9bb64fc472047418eda31143b58c470dce30c43488b6f0ede1a343328c410ec2078c0f8829d03fe2adc34393cb06b20bb431893d11c4a329474d8ea50e824f7401982470fc21dec405887d07a21af416084e509e62d0461680b712414f765b786910ede1dac34681ff0d0e4f443b68c45188207c455b863107de0fb41f480e119ba248401a93fb12f930ee3488b6f0ed61dbc346876d188a310461d81f103fe2adc34386310c02193474f469196de1a443b5876f0d1a23243b68c45188e31045bf86e918760a7430893cb11824f567598e2f07da0f6c16f8e0d057e2d0261dc76b0ede1a3414283ed07c60abc6f393b30c12183c74f8e490c5e18c45e5c40317571f4c0f54b6f80fa1dac3b7868d05562dbc0198bb717561a44464876d188a310474f862f0c622ff455b8bb9809e001a5dbc76d188a1dac62383e907c61ba43738b7f18620c9c071810501fe27bc4be81d50b520e4c0cb856906b605345d0c7bb113e1eba5b7c76d188a1dac623876f18822edc3748b7f16de2e843188ab6976f1dac3b7868d05561db46228c4107da0fa45d5826f156e18c474f4bab8ed61dbc346829f00fa199462087610c5a18243438659175627bc04a892103b20bbc27986bd11061dfc3ca80d297571dac62387610bea17c41f183db03aa16a41c9874b114a1dfc3e0819502ba0e042c88bcb02ce30ea5d2c77d10fd2e863b5876f0d1a0aac03e86910cca23243b68c45188e31043b083e907c61b9c1938c3101c6041407f89ef12fa07542d48393032e15a41ad87bb0ef21ebc43d814d16de2adc17680350d7a24842728c2d173702cc0034b6f8ed60fa43b7868d0d2223249d688c18052001a348c76b0ede1a341f483e311820044348800916de2dfc00983268d231db4622876f188218b431793c517f91a3634885fd0d192dbe3b68c4506aa1dac62386e90cca1d841f783e91182026c00889ef02b64b242b4897c918319943b68c450ed6311c3b78c410ec217d41f783e907c6230400681fd03e6005c5bf8ab702b606b437483550c6225f44f7856925912306332876d188a1dac623876f18820fb41f182af2766182430788c116fe1ba474f862f0c622ff455b805b08e923063b68c450ed6311c3b78c410ec20fa41f1832701f6041c005810112fa30c423a89ef0ad20d6c37388c117f92bbe1f683e3000e07f4548c009056902b60c182850cd2021c0568d1c939f0fa41f686030c3218746768265198a0cbc00992a11975195632a85fb0ca5258e3b7876b0c0218a43448ead065e381a488ccd1199a114466e482f910220ba460c62f259120ae1f9876f07da0fa431688c10c5e18d44158adc918318b41f9876f0eda0fb41f48c950c662b84415c43d0052001c38ac01b08c3003c137443d87da0fa4133826d0577003494e41b78ede1db43b587610bea2eec5db8bb9087a2e8427785650c5e1c54415896303ae0d6c2308aef05d219a435e887d0ef61ec441681b7029a1f9c23141b7836e01f44158963087a2e841f783ed006600dc0708910836f1dbc5db843d174213bc3b68bb90c5e1dac5dd846115de19a43b082e90d7a21fc3be885d101a21f43bd87b110f61de43f787bb05763aac3748b6f072220ac4b1835b03ae1c542b283e907c60a440f1832701c604140a481b7139d118641589630e2a1dbc5db876d177210f45d0862f05761dac5dd88c107da0fa41f18b9b0dd22dbc2308ba50cce3a645d98327056a041c5d58007006600ec548939b80524eb25d9c76f0eda07fc0f8865497570aec3b78bb70ed62eec3338ce10eda2ee421e8ba10c5e) (q (ReplayFast.packedGroup 6 0xc5623a876d0ed623246708667193230944c78ae30c5e0c52670c4750eda3a647218ce108ba311461153579c96123473e4c458c622ac2620c4750ede1db44c5898d13de25d2618c03919b92dfe3b5876d19321dbc64b8475184a18bc01b8cdc96831db43b58c990df2321a55bc5ed0e464db442d4a538cd62c7a519c76b0ede325c1f783ed07c6038415a892d163e022c3358d1c85a71dbc16949ef8c5e2444720897d88a63962490c76f0eda11bc32a8c23131a2b8401d891091931dbc3b68655192a262c56e8c210c6a0c5601d8cdc85a7199c3368b1a83cb1dbc3b683ed07d20994237861d0c9502b60f288c90eda311400380ad06b24d5c55b40ad8ede31043b58c47062a19a45848c9b015a025449084f305de07644be807d05a618b43b68c450ec24f745198c30815b0794056876f18821dac62388c912fa001c0718c9b00fa1db4622876113de02940ea85a90726065c3dd80470ef22adc40482ed016202bc5a08a5307620d641e8497da6b202b43b58c4703ca23243b68c450bea0fa41f18327164e14945bf897d18624b2e37492caa6b302b41ff876f18821dac62383150cd22c241f183ed05620794169862d11921db462287610bea0fbc1f4800726b2182c212851d27b20c9c4be8b7f061615a41ad837f27aa06a407289eea6b307943b788c9000e326c169876d188a17d49f98ab70caa0d649ac8c310a524f740528049005611ba9eec0e305a618b43b68c450ed6311c3b093dca7e70794056876b188e23240038c9b05a618b43b68c450ec217d49ab9359186214a40718047014a4f7607c810512fa2dfc2b493d4808f0fb41f48047005209929eac6e9071a0c5c9e8c7230fee227c445535983ca02b43b58c471192001c27a82d30c5a1db4622876107d20f8c9b180e327b20c9c4be80e916fd4d5e3b68c4507d20d6c1a8897d036e012c096932ca68730ec201531588d610826efc40718771f4c0f64bb78ede1db430e82570c990c565db81e506292ede5db802907fe33840568ddf07da0fa461d4bb7993601f405683ff00662edc7554c9b83ca2324003801f03ca02b41ff876f18821dac62383e307da0ad458486691192001c6ef83e919c200a461dc2651c0e08d455b47e3a53a03820f2c2d3015a0ffc3b58c470ede31043b685f507de0fb41f181e50fc60ad458486691a3a338400581ad13de021c4908bfd80a6015432a47e383ca0b4c31680ad07fe1db4622876b188e1dbc620876107de0fa403e800900222edc6708c9b02b619a44be8b090ad20d6c04887231242225417784f301ae1a463c0879683cb02b41ff876b188e1dbc62083ef07d20f8c01987e30022056c4be81e5124202440478b0913de19a46a880e5064e2dfa0f2c76d188a0fbc1f480330fc600440ad897d06b615a400a807d05a6079431683ff0ed6311c3b78c4105de13cc01b86911612026c4f78bfd16fe1ba40728d5697fb0f8c05683e9064d1a463b086690d221af4721887d08061dec40d888d0eea1c8c3e886e903d91f8e01983e907da02b40f28ab704ca00041ff876b188e1dbc62085f507de0f8c15a80e11612248433486b11a3a021c4f781ab05a209f40b880c083cb00cc05683ff0ed6311c3b78c4107de0fb41f483e30fc60ad40708b09124219a401a8ddf1a3a25f40f2808702b62dfc08089ee8fc71db4622835900660b4c31680ad0ed6311c3b78c410ec20fbc1f483e30022056c4be8569006a24841938091011e2dfc58489ef0dd219a496442d3815a0ffc3b68c450ede31041f683e305a60ad43f18ab70c6230ec9e2800901222ff466e8039124130ee98a876d188a1dbc62087e3156e18c46a680ad1bb623240038b2712fa4d0c6bd814518754d0e010802d19ba08d47025315815a1db4622876f18821f8c55b86311bb60ffc16983e307da0ad44648011000e00a470282351877007c66e47ef806a33723f1c0ad07da0b4c1f4826f04ce008c1ff83e307da02b415a8009062b232400342d3815a0ffc464876d188a1dac623876f18820fb41f48b090cd23a64317863117fa2adc61693e904dd02b61ff876d188a1dac623876f188202b400982d3156e18c418a8b09041219a43068e98862b1db4622876b188e1b6c18a81ff015a0a6c3b68c450ede31041698ab70c623a7c3a0864d0c2e4f5218ac76d188a1dbc62082d3156e18c405680130ed6311c5bf820b0dd2183474f42d3815a01f40f1876d188a1dac623876f18821d841698bfd0aca13bc3178691161207c45bf86e9071a0d54391831511151a46174866907220a4435e93150fdd0b4e056807d03c61dac623876f18821a4401980611242076417784f301ae1e3c3bc87ef05a62dfc0f88b090cd20e4414842d38d22018c4be876d188a1dac62386e905a51a46056801307fe23243b68c450ed6311c3b78c4107de0fa434886e90dce2dfc61881f1161219a467080ab020a056c6a8897d028a001c0138d7e8d2302b4009807d03c61db4622876b188e0fbc1f4869112421f8c4f780ab0b520e4c0f88b7f06aa2dbc07180e518752dbe0ea93428fc702b41ff876b188e1dbc62080950fc51a461ff876b188e1dbc620869103e21f8a348c76f188213cc17781d9015a01f40f1876d188a1dac62383ef07d22dfc1c6835505a625f40ad80e306321fdc3bc878f01a50b4e3b68c4506aa1dac623838d015a) (ReplayFast.packedGroup 6 0x1d841e78ca1194632a435e84c718c10b86068862d0c1e00641fd83f30ede1db43b585f50be20fbc1f684f7271e1474056868d0d0e4f2c9d985a50c02196426f864d0b161dd424b877910b221ec17080e10556011c00342e18aba1dbc3b082e10b8a17b40ec83cf0d7a24a2170cc5b1246076417044978eea16943b08837113a0ff43b8849d092e01f423c934b17011dd63b784eb09c231823b8c76f191a2e2c275934b00fa127227bc52b07e61dbc3b085f50be20fbc1f68c6f25ee128425780e1124a076427982ef0d7a21fc3be885d05c231ac280858a87fb1ba49fc42e18b364eaa0dec97d122238e422d8e4081a306f427b86e701a20b84237876f07da0fa46748e491cc6114c61083fd0ee22ac4137860903c91dc63b7876d046618c432a8e9e87fb231c97242e181a213dc37381bd07fa002c170846d1d3e39247318451118e001a170c6090016122c7248e6305c2180c00342e1976e3834655862d0ede1db4325864d089e08cc1308de70806205440d87710eea1f5440f87d10432085c21881ed03d60b841c693a892430c8c08748d78ede235c3178ce091af1dbc6228c208fdf0fb41f493748adb18c43f740d1800213dc37381bd07fa141c071876f0eda17d41f783ed07d2009c00f802908de4cb4085810f01a212d407086590ada4eb4464865513de247c558863119ba00d4620456d88de1dbc3b583ed07d214b4344826d0c2223246748e0d1bce27bc11a8ab081a30fb41f4932d08de01f405080970a5a310413688c913de247c27980d08a5b1dbc3b6876b0c12192c300868881a307642b086e70ede0d6c29680d101a600dc1778c208a5b07642d0876d0ec217c43c787910f261de43bd877d108222743d8885d0a2a1d2c0a6814909ea0e4401b85530a5913de0de85070ede1db446b856d09ee0004087801f00524f8c2378921087a17f4300864aa80f17b4069933b10b94f8e3b688d70ede1dac1f4801f0052248421e93ad0c121a2227bc4f700161db446b8006a6e71ec4447885a89ef1db44c6876f07fa1dac2fa83ef07da11bc4908c2326e612d40708659125600dc48886090d1207946748bb309ed4dce3b688d7140b0044003456d8eda235c2b686ed172603ec5028006a6771df43c94b1d87d2049c535c01f265928161f4801f27c515b63b681bd140a235c2838a6b01f615b2535c76d1c92398c088800b08de33a42298c22940b1db446b80f501ee2e4c376856d800e398c724856d009a11ba2b6c76f0eda308c229845119d23a7c025865489ef1bb45c941bd87fa141c3b683ef07da0fcc00c860f095e108ca0381bd03ae07644c6892b00be03820dec76d280e00641f985070c1e108c1fe84af07d213dc2ef85e70ab6158c642898d0ada05740de932d009a001a43cc7c3037d06f63b6876f192a1d841f783ed022a053c098812b01c211cc0db8a6b125618b41d681bc8adb501c3b684f70ab632142b1898d0bce177c00c83f30a0e183c21183fd095e12842fa85f107de0f8c0d58a050b221db42f88c9126e61db43b78c950ec20fbc1f68115029e04c409580e108e606dc535892b0c5a0eb40b181bd85de1af40de88790a2722ac3e144f7a80e0ff4250801907f60fcc2d080e30ec22c7427b856d0a2617b22b6c3fd07e60fec00c84a1280e141c3078423095e17d41f783e30bc24cec0d5856ca6771db43b785f126763244a098a6b0b9a318c26f8657000e02f400f86ab0c2e11caa09c3e902e6001c085940b809a049c996533b8eda16fc2e18c6314d602ec003456d8eda17d42f8856d0b2232422b6c50701c61db43b085f107de0f6c99d85c3190a29ac0e7812b0215144ea05800689ef1684071876d0ec217d42f8885710b2216c3c187790ef61f0c3dd8841113a1ec428b85130e921bb427a8b930b16324439b85750ae213dc2b68bf5032636946428a0502e2154c07b8a6b022a26340de83c502912c763b685a10ec217c41f183c307260e1c1c88a0517ea2c749b3815d02ea05c40038c9114d6170ca0585ed2676215c42c8c850f061de43e18841037a144c08a84f50aa5502e3b6876f192a13942798c63016624aaa03c3fd095e12843738e7b00ea34921fec50707fa50161f992f687fb501c05683ed07d2502c2ff86110c1211b4a0286e71c923a7c1fe86311562099c13794118046503e0058006a80b5014370c6e11c91502e3b5876f0d1a02b43b685f10d0e4f2c9d986010c0a196426f940b0dce1bb46318b93281e501471c8e45098e38eaa07c76f0eda1934325934b281b11bc0048bb8a81717c426f8e631c923acc7178e7b07fa131c602846d08de2edc70682bf25d5501e05685070ede1db41f683db11aa325437392f71c920ff4610846d08de18245db93cb276638347598e2f05be0afc5b452f78c1e5022653c76b0eda3264639856111b213ac7558ca701c61d842f88e4307fa14246128e8508da11bc3168033280e19042808ae305da0d6435e887d0ef61ec4446814d0e42263c37792f6a80f002c3b58c2511b2501aa04c0190849501e3b7876d0be2001c02780210a02193430c8558a74700649d154058eda0fec1fe846d1845500e0a68ba1032d4fde3b6854f0e0925f6488845d12f9294e72d8e850a663ab2169c76f0ed60b4c5298c96a7e70fb41f182b505a628ca0f3c1e727bb1f4c202535981c224a2670c63515b9)))) (q (q (ReplayFast.packedGroup 6 0x1db464a856d13160d6c2b4807d0ed6325c2fa890d006e308448880a71aae1b9c9af8c6e922300cc1f483ed0ede00d456e802904ca078c01b8c21185a18b43b68c9506b615a43b58c970ec224449d68b910dd24f4418c49118ed61dbc64b83e9071a4e6c5c847b58ede15b43b58c970f6a16a42d085a5140631bc0568097100224a2486c1d7029a035c3d8888f0f2120063b5876f192e1db464a810517221ba44c5802b003e4e3c610803719d11ed63b6876f192a15b44c5835b0ad21d84013802b003e00a4451862d0f6a1c84377887f10011ed6071876d0ede32542b6898b06b615a40eb807d0ed6325c3b085f107de0f6c44588930ef21dfc3dd87b509ee05245018199039e29a408c8c810aa613d49b193d5118f31bc0828b9091470fb41f4826d08e6232243fc76f0be20fa41ed85590696320408d81b6908b15dc646481b8efe2112400c0e30eda1dbc64a856d13160d6c2b481d700fa1dac64b8d8702921b9c37487af18de2e443bc81050f7613dc501456d8ada009c096876f0f03235400347178ed61dbc64b876d192a1b9c3748c6f01fe2e422f1c781100104b61f783e9002200240ad40f98ed61dbc64b876d192a4f6407c8c6f0dce04b22b6c3e90ada4cb2096c76d0ede3254096812f036e1c2464086f91d7515b6004876f11aa4a72296ce631b0e1dbc2f88e8d0aa6139629a8c80869b21843da431388a2392c2998e3e85db0b9435e42e986920b8422892811c090b866fc8e1b057e397a068c0e30ede1db43b5876107da0fa41ed82e108de034431686090c96195429686010c06185c30e861903ca0a7434393ad03c6005c16f93f505d20bb464a892b17262dac27781d905de0e3435e887b10fe1de43be87f7101a0d340db834b06260d4c4c683ff825a001a176c46f0c2e187417483db07da0b7c1ff856505da2c841a48453198a339415f8cc88693385c72282bf1be90bb6316876106aa4f52174c3db07da0b7c3b68c2316f22cf43748e2f1c1a0afc75940d185c211bc06880e30ede1db41f783ed037a231c6108c2318160d246528e9f0dd22de408280ff020e27a4620835b05d22ac4176856d123e038403e931f000e02bc0588a4d07622cf2174c2e1037a11bc3b68c2306923a7c3748b790ede1dac1f683e904de1fbc30882e90d110d26170846f037a1db461188c707da0fa446b826f04da005c46042e981a20b842378c0b0eda308c2f886570cb2137c60282e916f21ba494842e983c61dbc61080e30ed617d408281f113d21a3457e81d50b520e4c25a82e900fa0a4499084f685c30fcc00c860f05c211cc21084af06920fa41f6876d0ede32542398c2307de038449584c515c2230413644c58c6630c21a4c60f00320fcc17084730846147421084af094217c41f683e90692137c32b84e504da235c1f483ed09ca09b41f780e108e61dbc66e8e9f0dd21314610891f15622de42b680ff12e913963b7862305b61aaa262c76f098a187c35580bd000d13167418e590be21544750853309890d261f683ef07e6183c00c82e108e6108425780e1084614743b785f107d20d2432b86a90c3e188c2a8826d11ae396466e8e831d4214cc60a84c5924e00e4567434985c211cc307801907e6108c1f683ef084212bc07085e309421dbc3b683e9069209b438d881b1842247c0ec82ef098a1a6459e8221043a13942638e630e221c1c73344e58eda39ec38887071cf913163b78c2109ca1d847598e5f1cee1ae43748717098a21fc5bc877d020a21744f485a90bd9206e3b7862f1252228c22d881b19c9228e3b78e6319a21ba401b8b9101fe262a40dc45b098e335238dce591ce6131c74d45e38ede301463089230c5e337474f80370dd2260407f8b80869311cc46b8e5919ba39cc74d84c7180a2b0401c892285c3183c00c83f30ede1db42f883ed07d20f6c170842126aa192c32a852d0942147430086170c3a186426f8265275a154496882df06920ffc24b85e30e361a64610842919011c6e6298b810dd24b6c74645e39d663a1c75a86e90a662e1a24bcb3d169e10a45ae43ff87b60fb416f8e631cbe37e470d86e9057e2c821a4c76f0eda32546118c63190a2dac21486991cbd0b86307801907e603443b7876d0ed617d42f883ed07b60b8464a8c71271e1474056868727964ecc32c84df0b16318c64884791cee1a645b588c105bd0b8631680d10ede1d841f783ed07d20b841a483ff095e4e3c0708c6f18d224940ec84f305de1af443d887d10fe1de43bd877d113a1ec4446880d079e2e1424b871b0bc60d6c1a88985036e1dc6098932c8bc7038c3b085f10e421bbc2ac81150292178c4c2471b8ec20fa42b4871b130a4cb42f1c0f7025604c44fa8a59036e0e4c1d683d0892f1d841e78b850bc61d2c1e483930e4627d42b484968bc71d842f185a90e4627d41ad849781ee26121e7c6e906aa0ff42f18722869318b430783fb07e61dbc3b6876b0bea17c41f783ed07c6122c34693a30d0e4f2c9d9851d0c02196426f864d0b161dd424b877910f60f3c1a480e1055e4d2c3a087710dd2398c73d8e2f1d66383415f84c725d51dc63b78761121a4f945c843498ed61dbc245868d0b4a038c3b687610be20fb41f4807d0556127413288390efa1efc45183fd09ee1dc42a9855106921c1a3b8cb87020a27da27bc393032d0f3e2f884df0ede) (q (ReplayFast.packedGroup 6 0x12663b7805d0ef2070463783ed07de02c40708929113a1eec3b58c97072616a43b083e90e8e1d2c332849901c6056c4c580e51722172402f8475081202b4044871385a632cc0f8803515b917263b783ef07d2038c0ad898b01ca2e441f680b101c224a461088c9037607c40438b1a89331dbc1f683ef01620384494876b192e0e4c2d481d50bea17c427b81930112057464d84bb081230841a8851d0b1e3a342ba8c8c86a31dbc1f683ef0162038449483e902b632dc01b898a83831dbc1f683ef01620384494889d10821eec3b58c97072616a40ea876d192a1d842fa86e70ac21d2c332806309ee145c04483fb0976326a031c76f07de0fa407180e700c506ee3b783ed07de02c407089290ed6325c1c985a903aa0fa40cb8cb301c600dc031c15b1315017e3b783ed07de02c4070892900ba1de441b87bb0ed6325c1c985a903aa17d42f8805f07f61024056808909da065424c815d08ee34ac2c8884480bf18343b783ed07de02c4070892900ba1de444e87bb0ed6325c1c985a90eda32543b085f508de186c326805f010e022458d8c9b03e212ec5c8866507f9017e0ea871280bb1dac3b78c9707260754058876d192a17d41f783ed0f5e248c5c8805d131615a41ad814b029200cc07180e701c231bc4948035006e2b74610805f03c607c458d80870a520b9c1fd8409015a13b441d405f87d20f8c193405d87de0fa402e81570e2e361a02ec88b01621db43b78c950ec20fbc1f68063190215740e0892901c2249c0a7805d00be2b7432a83591a3635343908185037507063b6876f192a018c64087c503aa20241e28351036e04a453485c903812026445876f12462e443b68c9500c632042ae892510121dac64b839303aa1d841e8892b0e2e1c7c37c81b7025229a41d3897d860a2fc2495c3ef07d20f8c0ad892b001a0c9a495c76f11aa2c9a492c76f11aa0fbc1f483cd05d60b9c56e8b1b124a056c02b8b26924b1db43b78c950ec21c5c0a789250e45018e3b789231722222c404876b192e0e4c0ea80b10eda32543b083ef07da04ac098812f14d206dc1a883ad07a2018c38b814f01fe038463789290ac20bac173872315ba2c6c492c62d0fdd018e3b787c503aa02c43b68c9507de0fa40ad8063124a24a402e89270caa353468d8185037124963b788d505d62b7402b800680c71dbc02f806312520bac56e49238f8a1ebc3b5876f192e07543b68c950dd2248c4c589250bbe15746408d87025604c453481b7075a0702492c76f0eda32543b58c970dd202c44928d24924f017402f88d6924b0fbc1f4876f0eda32543d7892313162494071815706aa1dac64b86e90ec2222c38f87c503aa06140dd8c81025604c453481b7075a06e20ddc7c50ede07543b68c950df206dc0948a690b9206ea492c76d0ede32541aa876b192e1ba43b0888b0e461ebc491898b1aae24943b5876f192e1db464a86e91b0e18b43b6876f192a0c3c0c180b111aa0fbc1f683e9029e038449480891936249c46b826d04de00b4972492788ea00642048110924b18b43b6876f192a0d543b58c970dd20e4c2d480b107da0fa467a8cf916de053c0f18cb304de090c56e492386aa07542b480e5029124460eb85a901ca13da405c76d24fd1f0e1a187068f6b075ca014793911e1ec22b6c80b07a102c63b7856d01621e022b6c76f0ada262c3b58c970eda32542fa83e907c6004c00880150a520c9c63792cb17211df6305864a8b9b002400340b18ede23543be802b004e00a405880b316d2318435785cd1ade35946c19283098e35cc330827f013212122e6c76f0efa15b44c580af14d202cc63085cd01622da41d8802b003e00a4451862d004e1ed43b68c9506b615a40eb807d0ed6325c3b085f507de0f8c43f81170dde06dc390888911161e0c3bc87c30f7606fc0ae81a9140616a40b084f717e203941828b908efb007c491876f125215b44c5802b0efa308401b879290f31dbc3b683ed07d2185c32585fd0c1a4e2c35547938ede23543b683ed07d2009c014843d1976099443f860d0c32192a3bec92312221dbc49487b50eda32542b6898b06b615a40eb876b192e1d842fa83ef07d20f8c616862d004e00a43c98c6109ce249c5b480b914d217343be83c705ce2c6c9d68b910dd203943918a03111206a43c1815d10f11df63b6876f192a15b44c5835b0ad2075c03e876107d20f6c06987910efa1dec1d68924924f1db43b78c950ada262c1ad856903ae01f43b083e907b60b8c06987910efa1dec1d58925911a06dc39086ef06951e4e0148923185a18b43b7856d131624a401589110eda32541ad856903ae01f43b58c970ec202ec05e8a6916d20ec4171877d01a6033c2f084ed028a02b40e0938f0f8631bc3c186e711121c8a3bec76d0ede32541ad856903ae1dac64b876107d21e443c9877b0efa2234406872307a21ba41c88b91275a2c6a491c76f125215b44c581d700fa2b7401a82eb003e2324491877b0f22033a491c2eb006a1db43b78c9506b615a40eb87610f621f84446814b022a00ac239862d048a1c8410786ef10fd24463b789290f6a15b44c58911124613b427384f1015a3184610892715ba00d4492492780021dbc9b887b50ed6325c3b68c95009e4e3c63786e71aad24463da876f0ada262c1738b1b1222249600f8cb692471dbc49487b50002) (ReplayFast.packedGroup 6 0x7541ad80e7009b05345d0819280971db43b78c95019a31bc2b0876b192e1b9c0dd805d02ba0e4c2d481d5030623543b080e30016064c003810b0f76012c026877915ba235c44583590e4503360dd805d0ede033464685890bea14843b781c191aa4b8a0ddc76f00ba05740e081bb18dd07063b6876f192a0fb41f48049022a4cb44c5835b0ad20fbc05880e112521dac64b83930b5207543b086e701ce07040c987790f7a1ebc445877b029a1c8c42180370c5a145c61083fb08e906ee3b783ed07d2012408a932d13160fbc05880e1125201740668c8d0b1223542f881bb000e139429e803515ba30b4015863d0aa61eb4640811914d114f63b783ed07de02c40708929196600ac044938f193513963b783ed07d20454996898b07de02c407089290be2308401b802b19b2154c2728cd083771dbc1f683e900920454996898b07de02c4070892900ba033464685890376308401b8cf10db233620ddc5f508221482066c05d009204543b5876f192e0e4c0c188d50eda32543b085f107d215ac06685df0b7e170c2de8c6114d2320405d84d10aa61564377817f000e140c40581bb265a262c451835b0c5a1864390870711160c143bc8b910fee1ba40728316837717d4005800f0a5103362b5805d030605fc2b5805d02ba012408a80b10ede23542fa83ef07d206ec0ab80cd131603940738b9118de0c140db811b190214f42438775094214a22bdc2af0d1114f63b685f50be2180432c87070ab2134401584830892001c20884ba837715ac02e818302f60dfc0ae847700921dac3b78c97072616a40ea80b111aa17d41f683e301c6064c3dc87c10f061dfc42888a50af613d429e82b316361dd430087ad000e005c00c84bb03751eb62f881150ede1db458e802b0052262c2a9870510fd1dd602e818302f602c43b788d50bea121c24484bb0176018c003453d8ed61dbc64b83930b5223543b68c950ec217d433286590e96121c37384a10a4231ba068c66501a10336024811501621dbc1f783e902ae33d4066898a80bb012408a80b10ede17c41f783db039e29a402e8c8d02c6170c67e853d1316045c0db80cd01ca2e446e0876b0ede325c39b897c819b1db43b78c9506b615a43b58c97072616a40ea80b10ec20fbc1f681930f761de43d78859029a17b401980cd26b114f63b783db0be2012408a83ef039e29a40b183e90ee9017602481150ede0fbc1f4805d0a7a262c3bac1570e2e36e229ec76f0eda325402e876b192e138c63786e71b71138e3b783db0be2012408a83ef039e29a42fa8119190213f42c7449989fa14821a8c4fd0a45018e3b78019001e103420b8c2118de018c1a841bb87c60fb4157876f0ed602b434682d30d61041e306805f8c32181a02ec76f07b617c4024811507de073c0af8a6880931dac3b78c97072616a40ea88d50eda32543b085f507d20f8c02e87790f76227402f8775037619941fe874b0e922e44373832718de038c38b81070326262c2b4835b02921eb43d887830ef6212442d8499163619e434180070fc64b3c29084f5101211f427e8c61190217142f6853d09ce138c21389291842012406848098eea1dac3b78c97072601743bc889d0b521d840dd86650e920fa402f876d192a0ff45c883e30e960c9c3738c6f03aa1eec07181930fc6041c46a84991636001c33c8c8d0912058c05d8a688fc70574058876f0bea17c425a85910a3a500464644998ed61dbc64b85a903aa01743bc87bb07d2017c3b0876d192a22740dd866507fa2e441f183930e960c9c07184f70dce31bc08380b111aa0fbc1f68087093106ee3ba805d0ef21eec058876f11aa17d425d87e319f24c240e081bb18de102461047e390121dbc05883e307da017c15a8b1b0eea23541f78087051a24a43f18d6090131dbc05883e307da017c15a8b1b0eea23541f78d7f1a3a021c49487e3a61203823bac05f01621dbc1f683e3015a1dd415a8b1b05a6023468e4775815a017c02e8779113a1eec3b5876f192e0e4c2d481d5016223543b68c950ec20fbc1f683e907c619941fe874b17221b9c1938c6f01c6041c27b808909331f8c494405f80ba1de444e88370ed61dbc64b83930b5223543b68c950ec217d42f8805f001a126441d86650c220ff43a58b910dce31bc42080ad0d0e4f2c32c83230a520fec23384df0eea202424e48418ede1dac64b876d192a0e4c02e8779113a16a43b0883b0cca1d2c3738c6f07fa2e4424c85f508120c8c294483b8932017c02e877910821dac3b78c970b5202c446a876d192a17d41f783e9107612ec1fd840918de1b9c2b0851701c6039c4c5930902ad20ee02f8499015a0034058876f11aa20ec96a8cf890771dbc46a8809811224a402480068f8b184c21147138972172616980ac8933126402f800d0ede23543b68c9511ae195496a8d7a8933017c12682610ede235421e43198dd20d5418c405f80ba1de43dd876b0ede325c2d481d501621db464a83ef07da038449481c118de12643748b910b9213dc0438b1b03e2017c61088c901fe0d4202fc0b10ede0fb41f780e112521dac64b85a903aa01743bc87bb09321db464a86e91722172427b808919360704637805f267917263b781c118de0fb41f780b101c224a441b87bb0ed6325c2d485f507d2038c2e4815b0a52262c1fd8409015a022427687130939))) (q (ReplayFast.packedGroup 6 0xf6c28b832906961864326864b0e2e08cc227852b124e24a44928d65028a3312494cd6f028a3342493cd371a8624969788218918f0fbc1f48027003e056401485bf113a182c3b7876d0be20fb41ed851706961864326871704ca154c191851d021d145e3b583ef07d2009c00f8159131e16fc44e876d1776145c3b685f10ab21f0630c87068b7f1dac3b68c9911b2012446385bf0c5e18c46128ae327de11ca2dfc8c70ed623642df8d4d0032001c3b583ef07da0fa400f8029004e3374239826d02b23094571803b131d16fe3b585bf118e236407187c100361f140038923803e11ca2dfc76b11b2248c2df87c11a9a006c003801f004e4f6466e8d7b028a263a2dfc8c7124639643b588d90be2006428e80071d06009c6bd85530b7d248e463876b0eda326446c80490c5e18c46128ae308e610445dc4423883e108c30784b8918f1dac46c802b000e003c00d88c692430b4414148d598e6039c50348c986820c22463c76b0eda326446c804907da0fa41378ae30c621f04451c019000d22763b7876d0c361df6232877c91172eac202487f855e12d434648798ed60fbc2fa83e907c60c9c0ad87bb0a522e544c78d5701d231ca3e0ce9f1bb61dac1f483e30f81214646c940e9093196c422c61125a1210600680069077189495448338026001a3cbc76b07de0fa40ad898f0eda326402480370f2e33a43c18cb69013185c32644c588de1dbc3b6876b0bea131432a81e50c1212ec5198c469003128c05247978ad213cc17781d90c5e00dc06b84630f2e204c41947f98ed60fbc2fa83e907c6038c0d68327140e03945ca47f78ed6311c024876f050a19ac3468eab1c86329c3c18d508fc7039c2d187b48f833534193831117291e0e3b585f507f614443c147bb8ed61db464c85f507d20f8c19385290f5f2e543758c728f5b19949ff47838a5231ca3c0c76f0eda21e432a477f90c21e523bdc2ef09e6034a3bcc3ef07da007c07047758ed6236400347178eda186438247139af614d4741463d8ed611d4612802b037916fe29a8c868a2f1c2428b45bd81f6001a262c0490ed60fb41f4826f08e62b8c2628c248a7b152409d40cd8ede1dac06680ac8a5b0fd400784670841145e3b58b410a2e321a226c3f5089a111c30d84748a2f046c6c444e58cc2181a271c1c306950c6620b84ba816302c44ff89dd02da2692058c0b1148e058c5f542d39b6a1adc6d641c180aa03820ddc4090975064e1fa928a82274c6c35e40f980921db45fa8631153d02c60b3816114c9018e02486b70d3236c47588e750aee316a02ec76f0c421aa2025c37316690126025801f07c602c42fa83ef0ede012450181ad0096002c3c0404b80961dbc1f683ef0162038449481930bea0f8c0248a03035606b446a8ce900ba262c01b8c2100c6000400c84b5097611bc32c84d1091205cc06140638ede0fb41f780b101c224a40c98ce90bea0f8c0248a0300ba262c01a8add009606b446a83e9000e00a4400892104c90176058876f0092280c1f185f507de06b446a83e900b9012e3b783ed07de02c40708929032617d41f18049140606b446a83e919d2012c56e80351316017699680f501f2001a025c3e3016217d41f7876f0092280c0d6819307da0384494804b0ed6325c0318c210226034402e419387c602c42fa83ef0ede012450181ad0ed6325c3b68c950dce1ba446341138ede0fb41f780b101c224a42fa83e30092280c0d688d519d200dc4c580f52571018e3b783ed07de02c4070892900960f8c2fa8049140606b43b58c9711aa1db464a806317221ba402e80d10056001c00c801708ea0abc32093b280bb17d405883e307de1dbc0248a03035a349405688d507da3aac15a8495002e07d47248007084a147401580270a59012e05680b10ede1dac58d868d05a64b4a024c0b10ed61dbc64b876d192a0fbc1f683e90092045402e80e1265a24a44c5804b015a02246598037006a308456e8d250dd22e4403180cd8d1a0b4c68e406387da0f8c3f781f126961904026d3b30569012e3b6876f192a0fb41f183e90092045402e932d13160d6c2b483ef01620384494804b0ed6325c1c985a900c61b9c3748c6f172203349c38c21119200dc659804d010e038c9d08b1a80c702c402585f5096a018c25c86650eda1dbc64a83ed07d2012408a805d265a262c1ad856907de038449481830ed6325c3b08ce9259234940a28037006a18b40438d5718422b7458d93870fde044a02ec76b0ede325c2d483930066017463780cd0326262c3b68c950ad20d6c02680e30bea0704294404d83aa01320c9c0cd0096012408a876b0ede325c1c985a903aa02c43b68c950ec217d41f783ed07d20f8c0ab871701fe038c5c881930f7a1f043bd877f0ff2229418c874b03c6199415a8712819b012c024811501621dbc2fa85f107de0fa41ed815d039e29a40b18c8d0b1a138c4c581570e2e14746928e491cf612d424780ac80bb012c02481150ede17d42f883ef07b601740ae81cf14d2058c2c88c8c80bb1db43b78c950ac21dac64b86e70096012408a83930b52075405887610bea0fbc1f484e51316055c07181930f7a1f043bd877f1086229428b874b07f612d405684951a49012e02481150ed61dbc64b83930b521db464a83ef07d201740ae81bb0066033463784e51316012c0ab44e58ac2) (q (ReplayFast.packedGroup 6 0x2b6c31a8c1e95cf180c23692e308e52b9636a8ae38da23aea56ec73d0e6e0132560c3e907b6138e18684e30301296614285fb1d320a2c1448d1b1bb6281e00982088e771cec39a804c930b1b5475048798bea17c41f683e307b60e042c88a0710f238d470f8d990aee26147158ac10c52189416f8a591c612b067158e1f0ed617c470d84df098e27d65018c5b131b1cc462c49858c3e29a243cc5f50be216441f183db07021dac4c6807b1d0236941b98ac11ce621e44c289f490f339dc1f683db05be0884313887901f12b0673b83ed07b6187430c82df14b239f254fcea7098e396a52cc75513e9281e2fa85f10b220f8c1ed8381140e38d470f8d990aee28cc7158929153e29645e74a9f8be2137c3128a698daa38c252cc92918ca1cc462d4a338c3e4a8a503c3e307b60e044c6807b0bea17c42c88e811b4a39dc1b982bf125237f44c78a038ed62f3c5eb872f17a927fe3968be893ef1b546de498d80f626324fac04d16c61cdc59a49ef9d0227763688e7a939f2b9c34a8ae4934b1b5475a498f8be2188c31484de931b187c952498b9ce639f435b80490de22c5a4c2cb2d0e5e2cca4bec451080524b61268208925734842488ea692531a6c34c8048924f36d42bb8eb891b336d41b98eb891ab3b0c463c6cf1d7d223636a8e7c90f31d5473e48519c6a1b4471747f98db2388a3fbcc39186e19a458047bb815a1dbc3b58c270f631a5457f8669185501be59b8c050d2e2ffa036c06f000201b23d7c1d501ce0d5c0a647ad964a4b045ac47978b5a17e235dc7690d750b9617286b88f2b16d43a8478383ba06b23c0c2fb05651dd61c987488c7b003c3059314826304c41b081568b7f183c21045a78c1e109228bc5ef097113162eb85f886ab009c06041f380164a7204bc1d90112169c0cb405d86b615a42f69373029101361f183e90bea0fbc3b588d90a2e013402e898f06aa14a404b81f318e606b450380eb172a0c9c0068b2686ab1dac026801f10a10176026801f0ed6236402e940f03e7013400f85170ed623646ab8007001a1eea02ec5170ed60fbc2fa83e301c614a404b8354809b145c3b5876d19320fbc2fa83ed07c618f4070892d03b2013408a805d131e0d6c2b481f3111e1ec40a480e30a520d560d688d480bb145c02e84750c5a0134013876b07da0fbc31e80e1125a1db464c88d900921d842fa83e902b616f45ca800706aa03d407e8a0718e615843758d250e4602244468c47111e12ec43e87ac80bb0134013876b07da0fbc31e80e1125a017428b876d19322364024876f07d2309431785bf131e056c2de8b95000e005c07e84c518e61bac74f80270caa099430d82d1089604ac06045bf8ed61db464c8565009a04541f683ef0c7a038449681d906b607cc01b888f0f62052a026c76b07da0fbc31e80e1125a076428b876d19321d841f48159131e0d6c2b48b7f0c5a07cc447888d0f621c8c0268c25006e33340a680e30f0501363b583ef07d205644c781f3111e1ec41f6863d01c224b428b8b7f0eda32642b4835b03b21dbc237861b009a2b8c32680350c1a1fe40a6404d8ed60fb41f7863d01c224b428b83e902b2263c5bf846f00561db464c87610ad20d6c31681f3111e2234391805d11b2190402685bf000d013601583ed07de03842fa85f107d20f8c1ed826505a2030406281cf09a20dfc25a804d04f916fe3b5876d193207dc96387ae83e71dac1f683ef0c7a0384496851716fe18b402484f305de07643b085f50f2221f406a93ff006e00d43328c2515c612ec2378c470b7e00ac9f981f30ee918f63b588d90f2a001c04b879500ba145c3b5876f0eda0fb41f4802b005211bc61281bd0caa0994306829b261d017628b876f0eda1dac1f683e907b6017431e801f005600a4013846f184a06f432a878104ca0b7c3068b6d0c960d24170861908a60d2c4e78bba8c7b01743ca8774812f1e543b588d9253a1dac28b85f50a5231cc3ca88d907de0fa40ad898f012e281c07380071a7e32dc015846f1a86114c61240978ed6145c2fa852918e61db464c88c70dd62e5443c879500fa2364003802b0c7a11bc6128bb30f2e2c7c49680970fed231e3b583ef07d2056c4c7879511b233a46ab81452542361a3cac5170012004c008887880bb145c3b583ed07c601743ca800d00160abc3dd8b1f1bce34941438e2e8f2b017400f87748af73a6c15f8e0480bb145c3b5876d193201243b783ef07da0f8c070892d00ba311c2df82b3055e15ec30884750d0e309432c862f1ce639042478d1a8b7f1dac6238b1f011603322bdc62d0ed6017462383ed07de038449681d90a2e01243b7876107c60f6c332868d0c124ffc15786872796220c3a0865910c20b7c3ca8b6d0ef60d242478e1f1bfa0afc73b405d87da0fbc07085170ed623643b785f507c60f6c25a84bb0cb216fc01584d1018a017416f8629089211d430487410af516fe33280490ed60fb41f780e1125a13cc17781d90a2e1db464c876f0ec20f6c23784c5184a184431781bd0c964ffc3a0861711060b7c4308b6d0f2a0d24170845301a9145e28b876b0eda32641f785f507da0fa41f1800f002a006c00c81ad01c20c9c0ad8a07125a2e544c780e51aae32dc375803718e6104461245178ed6236400388c70ed60fbc1f48027003e05644c780290b7e2274305876f0eda) (ReplayFast.packedGroup 6 0x186421e8ae701e60ca41a2870316b2296407a93b50f32125c540c6d91cad125e4b5876f14fe29e425e8429092e1a5459c4a7f9aca14d47004a7984361f743ef8855100a209c43b842f0d3a18bc31992b092d71dbc3b6896a8f331dbc3b58e591af63a0c29a8b5d16ae2d6c34a87310f3103d67358d8d01ea14d474a4a5996921b6493e40f38c322b9c301843d07da0f6c16f86010ede1db42f88709061a0c24567852b06e2154c2c48489090e140c25e80f501e605643cc87e916622d923f4c6310c662cea3ccc6010bf61dbc3b58e590866208444c87e904ea0a143448a58830738245a58e9a82b31dac5408a7f0e5e29e2079c507097a0c3c30183ed07d20f8c1ed857b05c2056415f8433103e225c3cc88151682001c05d817b0306041407993389683122c20b8b410691056617084bd15ce180c21e83ef07d238246c18b4b0866207c44b881516d2001c05d801f02f60564672810508b635545b5c14512992da624584171c8a2d06174840281eb1dbc3b68eb9169239ac75280f50ee629ee5b28a7b166318d459c47ad87da0f6c51982df009621e430183ef0be20fa43d6834b0386009c1aa8007166215445ca813a966316249df47ad87da0f6c51982df009621e42f88b31159e15645a087ad170e2d6630185890a092cc62f88b491d861eb42ac8acf8386009c5b483549533070c0a04a778eda01246428631159d29c623e86868ee718042fd876f0ed61a5435b84331d62207c34384a1112e122c727881512f903d675286010bf61dbc3b6876b00922dac35b862f1d621dcc59e404f81ea06b2025ca3310f20f8c1ed83810096013c314862716de29dc5ac83730ede1db454c830d045208945988b2f0c6229c254cc6290c5a1dbc3b6830d044a03e434b8bed153218d45738bc096b318b430085fb0ede1db43b58dbd1b421d5402486b71b621a1c250846d1b3a11449808c2294ef189c314862d0eda17c472f8eb511b22b9c1868341044a15646c180f9153614ec53b863117bd2ca636b8e8694ef1dbc3b685f117da1bdc37a8b9917ba0d042ac496b96b229dc3188b568ee72db4343404f809618b41f183db070228cc301876f0eda0fb41f482df16de1cec3b98b31165e18c43178a711652099c136804f10811dce519804b0ee618945b783e307b60e04186873b0be20fbc1a281cf0e0621e4301876f07d20b845bf82bf16f2359434b8bdd148214d408c8e0112d614040ab80ff06152dfe704862d0c0610f4573830b16962a6a5bcc62d0eda01245fa8b790d6e18bc9e78bc516db12842364b3392521dbc5e8869717ad1dce1f683db14660b7c025862d10f218ac0e0c6030c020fbc2fa85f107da0f6c268802b0912121406280c90b1e073c2a48007088e024c0e0404b809618743138b7e8097012c30c8b6c80970fb41ed8a3305be0f8c1c08879173e2e9c30d8b9d16661dcc7048d95009638423b9c4bd17560c341948773166a1d54955477391b21d5434f877310e52eae03b8dbc96670f8c1ed83810c060fbc2fa85f116662eac7048d950eaa0dcc5bc847d17d615d470085050a060c341858559026e04d496b81a901612eae15f9294974f3a6c6d6857b1d42012e3aa804a973f3ae470a8ec31d4a2d2430d8e6b173a12f4186832904361f743ef8855100a209c43b84330df61a7a5cec6030c021dbc3b683ef07da0fa41ed8485061a0d2c01380c5000e024c5fe80e096f3012402686010bf61dbc3b58687015a199c9e74a339466187c43c86030c02135c2448b790b122e4a5cac12d00a301440704b93970a2e4636a8b878db23a42547c76f0eda2a3c5da8b9d0c622e7a5c2cec30dae3a525bfc9851d492de630f8b6f00ee27da5b7c0771b812db603b8dac960337a40068cec951f1dbc3b68a8d151e18bc5444abb801e4b524c7c00d25a921e63b68879160238d470f8a331c562aec30e86290c4e263c7128e1b1c62131c3aa92fd18c52aee7158e1f0c061dbc3b685f107da0f6c16f8b6d0c3218947128e1b09be131c21e8ae715762cda5b6ce2b0c0618042fd876f0ed617d41f683e31c621d540248b6d0c3600ac71286b71c521a1c3448007013e12d400d82ae96db38c41f683db05be0fa41f18def1c56387c2f88e1b09be131c5a78d690ab20d2c197853b174d2da6301800707de0fa4184813901f601440ad4b0190f201ec7408b010c4e2232580cb011cee180c3b7876d07da0f6c16f8dfd057e2da430c86251ce610f45738b1d14e629ec3178a7c96d32c0473b8dfd057e0fb41ed82df1d02180c3b68e7d0eaa01245b58b690c3639cc318843d15012da62f883e907b6137c5a7855906961eb255dcb690d2e2aec62e863517fd2a8e55d8abd0c5e2a8a570c76d11ae2b825a5c3ef07d208dc11f8de319ca0c8c00f800d02ae01aa5a4ceb9057e38523d6c76d0f592cde3b7876d16962d243178b36959b1dac56692e118252da63b688d718c52d8e2f885590ede3ae47618e6b279a363429d8b2398a61a5c62647ad8f5a2d8c37b86f516452d8e3b687ad036e1be45ae4b4f804e070c0644b418daa2cce75a82bf1c212c9e979821a964b03240bb8b1a964318bc5654b1f98f21cc463d4b1b8c060fbc2fa83e907c60f6c185830d0696009c0e180071636030a58ece730c064afc11f82bb19a92c6e0bc808f020206b2580c61f15ff2b9446a4afd9926))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc5474183850a186430f8e9b11ae10cc40f8897102a21b40c18ea70e5a19c20c1c6010bf64b3c5ad409581f62bfc30185050e060c24186854b0a561864573843d0c3e18042fd876f0ed617c426f8095056e09dc344818313d21c6c46b869516921cbc56549e98ed610cc411888710e6293434f41838ede1dac73b81831d4e249c5688ad50cd229ba04acaff0c3e17c426f83db07de03ec30185050a96073c38183090c322b9c21e860104fe03240638b9d0ef2025453f806f13d2131c0ac8b1d1bf929fe73b8183124e2aa207dc0fb092f2a0473540fb8be217d42c78aff0c32180c3b6843d092e385474a8dc101f614ac29a8709068a363207dc61f1d7218647528ae70c0618042f887130e06154c1848027000e01e4740848700e234ac254809f01f609fa389c8d70eda1c2411083290d2e1a5459344978c322b9c301843d0c3e18042fd876f0ed617c424b87030aa60c341848027000e1c4c13b868901f629fc38d88d7276a131c34a8e6f1b4a15d45a440fb8c06009c003860107de0fa42988487017e4c2409c80fb02b529fe2f884df168e1dac46b8a4d8e721cb462c47138c06180413f81fd0e26121c04f876d16da29fc52681590fd229ea53fcdad00e2346a526c8d7151e1a5c0798b491c0215d46ca47138c0217ec3b7876b07de17d42f883ed07c6137c062809101c20ad400784b50d0d125e30c8ae70c0610f430f86010eda1c241948345092e14c424384bd149a0a0c09682b714fe1c4c5ca8b25159e2b743178b78949b1db438483450652186430f86010bf61dbc3b58305157a29fc57e8713149a0adc13b821b0d121f7c40288770d3a1adc36c8e84949b0f6c2f883ef039e18041f1827f14f24d9c3b68a4d159a1a5c02688d719222b1c5c54acd8ede1db43b58c8b16922e246448ac78dd23a7a526ca0111ae36b42ba8e8294031dbc3b586970e5e2b2c5338acd140127a63b789e9182e1a5c60d49e9958e235c4f48a4d159b058c6d64ac78ede1dac34b872f183d2af63b687090652186430f86010bf61dbc3b58b99157a25ac15b82770d122c9c7028e070d6e08824b5c76f12d636b4741857516aa31ec34b8c74957b3a1c6da8e9b0aea4b84563449787b617c41f781cf09be2b3453f8afd092e0adc5bf821b0fbe201443b876d172a2d1c34e862f0c662af224bc5f109be2e74037871b1252125a037c76f00dd2b362f884df17322e7c38d8acd11ae4b843978ac6973f1dac6288c530e5e312a5cec6030c0217ec13f80c9018e000400f93f5084206f25ccc76b182a30343978c12972b4ba410d412d8ed604b456e8be30e5e2f825c3ce950da63afa5bfc4c71cde14d46b9498d8ed61a7c5018add13192bf674385351b0527ce57e84328fef221c43945c98ae6312a066c3ef0bea0f8c0d584b90fee17243aa84c7162227cc066808d01592c7e3b78eb51cfa3a442638571163d2de63198ad2863317d418c405780ae056a5b7d287102d2db66da80711a412da61bf859096bb199c05645c99cfa39d43aa85c88fef17d42f885910ede1dac7538e77124e24ac3fb4b5b880e39125abce6b0daa399a5a3cdad00f239ca58fd28f168d04b63b58b1f17b5014609683ef07da0142027c12d07de17d41f1804e96931dbc3b68c17191218d45684a7b8ede1db453d4b418e762c9259dc0110a512c96301876d087a2b9c54d8acf0c6618c45e14a99804e2a6257ec8230eaa221c439869e94b329645928e6694b32bf452c4b238ede2c8c5a24b318bea14943b68e9b1cbe3a1c6aa8eb315fa14343888c66965318a43cc8341044a25ac57e8b259cae14dc6b7496b91ae25ac34b822095fb14cc29d8d7884431dbc11047998c061e62570c6d71d052b265948eb4946701ec73948798c0600a400383ef0be20fb41f483db019203140e78341061208ac0fb805326f503d6301802b000e186c1f785f107b6032406281cf0a9214042238055082211d2025c3ed07b621e4519804b159218a416f80f503812b2671a8e2b0eda0fb41f483e307b6386c95186190c4e389416f8def15921c2419483451ad22b8471185350c061dbc573843d092e235c34b822095c3180c1f183db16b22b9c21e838111ae2b3c34a869714f12b3e46b876f0eda2b2c3988a9b17da18d45e04acb8ede1db43b58afc9593189c30c86030c021db42f883e307b614ac381830d07022b3c2a98ae7087a162446b8a8f091212f42198823110e21cc07981ad82b21fa434e40f38ede1dac108869715b61cbc568404b946621e42f8804b01e618743148627035a0d04112855916b22b9c3d68ae11349296674885351b111eb62f885590ede3ae47358ea51d86363446b853b0ee6088656492e1181d06b607986270c5218740258a3310f2180c184802915ce001c3d68221035a2d6454c8a5915962b864c28a7794ee235c3aa8e911b1214d473348d78eda012446b8ae10c66308a53bca770e5a2b32565c76d1cbe3a6c75a8e87151e14cc53b86f715964b846084a598c4e18a430e876f0eda3ae47358ea51d862a3c74a853314ee1dcc37b8c7c835b0fbc2fa85f107c615442ac8589038604e40bd80fb025a06b23d6c60300521e66003830907da0fa41f1822b03ee4dec005832681e7012c519887907da0f6c16f80f301eb1894301860109a200ac592848881e70fb41ed8a3305be012c43c86030f5a) (q (ReplayFast.packedGroup 6 0x1c1a08225039e1eb406093f5001602547508a771d6902563cc83410c4e18a42f885510c4618745988b291309014604a86250c36012c30186010bea17c41f483db01ea0b0c195859100a21b5470a802b087a13440e08007090a124c301802b000e186c75286010bf61dbc3b583ef0bea17c41ed830d061209dc3448457039e3634061832f01262a3c20684ba80a303d42fa85f1009602541958591075e0b0c312861b0c0618041f483db1c2200ac21e84d10382001c242805109270d2c2a48501088e105c21d847480a3180c01580070c4a186c75086010bf61dbc3b583ef0be20f6c186830904ee1a249778ead08ae1adc0e78d89151a2854061811700a2254a21dc00b0a510ebe025809501ea0b0c312861b0c42180c30085f50be20fa41ed8e091d3600ac003832b0b2213440e08485056e122c1d78329069615242808447082e113c722844d0806003440b8de3113208dc95943af8c06025401580070c36012c30085fb0ede1dac186830904ee1a2422b83af08764f1418c850088af180c1f783e90a9204fc98493fb0a010cae301802b000e189430083e907b60dfc141830d16360d2c22080bf0276013c0bc42c38c4a17d42f8858f0b160dfc2688b1a81eb0254312861b0096180c1f483db04760b0c282843b08861524003834b061a0c2422b80f51c2a3a94761832b1b1903d604a86030a0a10ec2a483af0c4a0fa41ed834b0c021104244861b009617ec23d8ea11b7a39f46c480f5151e15dc13b8b490d6e258a23dc755036e235c702832f1af5115e1f683e903ee099a1d7c0950c4a0fa41ed834b0c3618843018e091d6a3a6c6c1843d06570cbc54742c3812a18945c280950c4a2e4211dc37f158106b60d693fd1b5106b62ba85711b49060e3b68049192218c456b41598c663062079c76f0ed60124645873117c9025602586030c021dac2f88aff0c3e186404a837f050610f457380f31cbe39ac72c88d7164a2b3c39886950476137c05f8183030103ce0258aff012a0dfc1868703068a0ca43008283056e18645738603087a0a0430f85fb01e638547528eb91b1a086c38987dd0a6a215474a883516b21414740856b279a11ec5ca848b08a24ecc0ac8e4e81e7012c57f809506fe0c3438183290c020a0c15b861915ce187c07981ad1c0a086c3ee87df10aa201441a887705862d6436c8e828587180414182b7050217ec2f884df0e3639cc4c6856b08f6122c9d981591d32123472041ad86fe0c34381861915ce180c21e86010506187c3b585f111ae2c9456787310d2a08ec26f80bf035a060211dcabf0c66300a04ac09503cf03ec735418395ce180c21e8e5911ae37e430085fb0ede1dac5928acf0e621a5435b8e5b0d0e211423e8dd1046e2afa07dc6d11cc502560258aff0c3203ec5738603087a13d430f86ef0ede1d841f785f107b602546578e151d4a3ae446b81830a561c0c2a5830d151e073c6c683af03ce11dc3b98acb05862d2427e869f1d623afc3a2874309260adc2bc84c309961d6c45488ab10ae201c2f6832b08ae08ec555457988661a743fb882289272b2c3b78a7b04224ac43738ac28587166c2e085790eb6214c43088b083cf370403c8e808307187c75c86191d4a2b9c30186010eda0fbc2fa85f107b61c24282850106520d142c88507039e079c75886b703060a041418285056e086c3ef880510e221dc337869d091612f424241838c323a9430f8eb91d621adc56587130eda1c241a28d8d0a5e235c2e386ef0bf61dbc1f683e907c60f6c1828ebf0e86060c13b8207268e08dc54386df15b1060e7528eb10d6e235c65786010ede1d8413f8a7b12520b0c0c1875b08fa22a40ac88ab1c9e215c22885ed09262fda0f3c6191d4a18042fd876f0ed60fb41f483e307b61a2442292cf0d3e0a149a38e4f061608dc228830f03cd025602580fb15fe18641f785f50be20f6c04a859101e61de4381854b061a073c34f886d15ce180c21e89bf937e235a34fc6010bf61dbc3b586870d120a7c23e82770d3d1de63b683ef0be20f6c3848345039e06b430c886c8d3f03243bc80c6835b18645738603087a235c34f81ad14022b3c34a89e8940318042fd876f0ed609dc70686891c0e1adc39f8aca93d32b9c301843d11ae18042fd876f0ed62c9456787310d6e381c34392cf08fa37d42288c02835b18645738603087a235c30085fb0ede1dac70681ad14f61a5435b8b3714e2381a0d6cae70c0610f446b86010bf61dbc3b589290d2e2b2c39f8e07035a1a1a34fc61915ce180c21e88d70c0217ec3b7876b0d3e2d0413b8689137f100435b88738da23aaa34fc8d70eda1c24194869f14f61a5453c469f91ae1a5c200c72d159506b623e8183973a01ba0acc6030bf64c1421040f395fe187c9dc409595fe186407d8ae70c0610f430f86010bf61dbc3b585050a0614ac381854b0a0e0c3404a8531090e12f424580f3056e09dc05e8689000e105c18c8009037a10ac40f8823112e221c40a887316b61004720937f1c8503ce3018601090e122c29884bd07b617c41f781cf0c321db41f1827f26ce060c0798e050866208c4438873035a235c34b8a01169103ce1f186030c02121c13f93670a6212f43b6876b0866208c443887301e6056434f869d0fd236b44df872d16c126fe39789bf02c6289a079c0f310db1b4474f40f391ae) (ReplayFast.packedGroup 6 0x233c2818505142a14ac495871b02b2131c73e8755087a235a0acc5f50be216443b68e77124e10f42498b490c620562495c20f0866209c42a87dd168e1dcc1198a6f043223461948308919f2a3410780630bfe17d42f88591035a233c38d80cd098e39f43aa843d0305233e2f88a8d09be1dac3efca4d18b513961fb84e48257280c56e812a8aef1b6473740cd951a4ed2031c0cd151a012c3b7876d0ed617c43838705068a154c1fc86070cb6198426f80631d023ae47528eb1279a1adc62e8c5f09c71b6c75f406381f61db4066804b0e0e0ca41a287050a5617c42a983f90c0e018c1bf830b119e2a3433084df0cb6138c38d8e9914fa1f7c63244e38eda0334025870706520d14382852b0be2154c1fc860700c60dfc18588cf0cc22a3426f84e30eda012c382852b0e0e0ca42bb48cf8cc22a3432d820f0bea397c74d8e77087a233c00f929f000e24ac25c800d001e378c2368e45046e114455048cf9d36397c2398ce516961d1622d89248aef1dbc3b68433104e21543ee82190e7608cc3a28bd080c72a342f8804b019a1db43828707068a154c1fc86070cc2137c32d876f0bea164418a80631cb2368472989630aee3154079892904f62d7a031c5f109be018a466c8d70d2a2b3a031c4e314fa018c6328e990fbf1cfc74f44e3898e2772031c5f50be216443b78a7d18ca018c34b872f18a90c5654693b882571dac4fa40cd951a17c4095866109be196c3ef80cd0ede1db41bf83151d023ae47618ea51d624f3435b8c5d0e223afa18aca8d0be2137c3b7876b134a0c547508e7d1d5a131c35b804917a21cc462f43158be2137c3aa898500921db435b8e75098e318c3888eaa8257138c1fc8aa8819b138c1fc8a8d00961dbc2fa85f10c0e196c33084df0b221414281852b0ab20334186830b065204dc09a812b1b823a0475c8ea51d624f3435b8bd118aa05b452b412b951a196c3ef85f50be219842c8820f07de0f8c09582b704362c9c96b843d0fba1c6c0d48855104e10c44fb844f01622b3c34a89a4825717c454684df0191033646a804b09c60fe4303827904f617c42fa86610b2214142ac8a8d0cb61f7c26f87130bea17c42c8820f0ede10f401380070192031409580cd1b7a3a849778e7d1d5a15dc35b8ad0819b1d54066929f259a024c18a80ac8e272a344d244e3841e17d42f884e30cc2162c11d8a8d09c6196c38987df9cbe399c72c8e6b12c61d5402447138bea17c427186610b16196c2a88a8d170a06b43ef812d01e6025438986b714a51f7e2718661151a2e140d685f109be17d42c5865b0aa209ec58f87df0a6623163688e8c8fbf115c5aa89290fbd138e1078aa907e611b41fb8a8d0bea17c41f483db0b1623141bf84e2918b17d42f883f70b16231472f8e671cd61d540d688d0918b17d42f883f70b16137c2a88b85035a23144668429119d2aa602586069547070c01381790276013c003409b87da0f8c05e80bf08fa001c0bc93b3013607f415a42218bea0fa41f183db030205fc05c81c3000e0d2c04d8221060d06de0db8697175d2a56206846e951f00849f44a8d80961dbc32f82d70d552a1e219842f0626116c55d8cec9503181c53fc3e907c60f6c306860b061a0c2c193865314f60d2a53ec04b0eda1c1c38283290a562c9a329c04b0ede1db41f683e904ca11bc3294a7b80164b5253cc3ed07d22804984826494ef4b54239841e94e314ec2194a6f87da0fa40fc8266942b103c2364a0180961dbc3b686530c9a1824305930908dd27a613681fb25a90cae1958b26931f102c236498d9c3638942288e1692c7397c35b8e5a92a7008c97348a9a5ae0c9a3b9c76f0ee622a431a863117fd22a63b7876d18ba18cc60046ff91ae17c41f483db0ab20d2c37f805090f308fc10c48778b121222438c5f5108a0a6c25d4853800e03f409d46ff8dfe2a3a41ac86d1d491fa65708ea08a73003429c47df8eda1dac75a8e9b1d663a9c3888c830e7e3ae23d6c023000d1e663b7876d0ed62f346268c53189e314455c86310e623a9204ac0951d691de62f885f50b1e15443b7876d056e115c0e081ad18ae315462d86f50d2e3ad222bcb2308ae3ae2261c76d09851dce3b7876d15451d1654a863117a5070673581c11d850b0e1618e108e27396475085331d05124e3b684928d3f08fc11b8ce5131e378a261ca7b0fd229f43178a7289272d24569862f1551115e3b585f50be2314c6288b9f0e62163c1bf8bcc858737e42998e0080a31db402882c2882f1cfc02643af8e7e398a195c32f0dae35e2110c1010f0507062998e9481eb38541978d8c812b397c2998e8680a31db411092e11641012e04a80510c4e18a4311804b0c0618042fd83ef0be20fb41f183db05a200a413f8283000e0dfc43c84df01ea11f49d981c1068215640e7850101824b1c04882b4858708846088631154d070630183e9061208ac57793ae81eb014431185f10c52012c168860105060dfc43c84df0c060254014800704fe189c2fa83e90a0a140c24385590a0e105c245809f068212ec184822b108a0c3c9d78233006603d436a8b011bbe392a07ac3ed07d20f8c1ed93471bbe393a04ac051009618042fa85f1012a163c1bf828304520c3204ac0510c4e18a42f885510c46187402586030c020fbc1ed82d1005209fc141837f10f2137c243879915ce))) (q (ReplayFast.packedGroup 6 0x181402b8741176e0b4401481e5018a4b3438e40578be215442fa809b0cc2162c54684df0bfa08ec02b809501f6018c34f84c70199026e189805100960fbc1f6812b07ee026c07ac2d100520c54490827f045a06b412b800701820244070409b82560fdc2f88051009617d404d84890b1e0dfc540409b82560fdc2f8855100a2012c3b7876d0bea12f4096809b0b1e2e4424381c108ae3854761876f07d20f6c1a580f5036e0caa04dc3f700a20fa41ed837f15460a0c1408a7f0696088404d830688af009c500800708ae192c306860914f1115e5478a94825b2a34564412b951a012c2f884df02560c54490812d035b0fbc2f883db0b9104ae2fa85f10b162a3426f855100ae04ac0e08e81012a4f341bf845711960884140412b8bea17c42c58a8d09be15443b580fb0d3e131c095837f035a1f7a34fce7d0a6639ba066ca8d0be2137c028804b0ef24baa02bca8d019a3ae2028c05700a237e4405805716ad17261bf8341039d04b616880290191015e02b8051101604b470a415986fe0a0a096c05100d71b44706405780a2015c70a806b0cc20fdc0ac40958be2137c74093cd025901ae02880571c2a2a342f884df1d863a0403593cd012a0c341a085591b1a2d8c29d8b45043a1e62035c05700a201ac70a412d8be217d42c685511d023a540e085c91b8101ae2f88551151a137c1688e8103824f3422b40578e2601ac096866100ae0fe40acc04b02b2181a23dc76d0092318c3178c0482b3012c1688029050608b41bf8158825b198402883ed07d23814708875500921adc703884504ce235c236860f259d01ae02880570e262a342f884df00d60fe404a812c8587196c14f828080d71db47028e111bfa1d54263806b18c507a69a2843082b3012c1f785f107da0fa41ed82d100520c5413f8007068207d40e7826f00a60302096c04b07de0fb41688029018a09f411680070122014c070409587f2012c2fa85f106fe164428281590ab1018e2fa85f10b1615441618dfd098e2e7a02bc0570cc202540f48062812b17d42f886610b16196c2a88a8d0ede1dac74380951d4e39dc096857104f231d463c86691629015e2f8855100960fbc1f480cd00c607a41fb847b14b200b41a0813f045e001c18485bd00ad11ee02580cd00c607a41fb86070be2154449083f70bea17c41f683e306fe163c243898f05a200a44b5827f03ea1a0c214c2b50803027c003431585a200a411841e98be21544546804b09be03ec52c8159805a0d04168823081f717d42f8858b173e04b4263837f1cfa06b43aa8c7a80c717c42a880511c0a3844161806300d71c4470640638eda1dac2fa85f119063214398872f17be31dc1bf858e80a30144735805100c617f4546804b0eda0fb41f483e307b603ec3838705065214ac75c8ea502b222643e5806b06160a0418781ff050a4d1c11b81e880d70c5402880630bfa03ec3b6804b0e0e2a3475c820f1d4a17fc3b7830500d629f425e8485131e10f446b8ebf0d2a2b2c100c6db0dc62e32035c05100c617f407d876d00961c1438383290a562a3475c83130a9636341078ea50bfe0fb41f483e307b60adc494827f08662094413843d10ea21543d387dd024608640a18237047e4d1c67886130402007c236806a862b03ec107806300a217f454683131d4a17fc2fa85f109be3a049e68a7d056e10f4141877306fe11b420785910a050c4e3b6804b0e0a1c1c2f8928c81f7014476188c700a303ec028886c82b320843eb84331252086a028c76d00c6012c02887070e0a14ac19485ff0bfa083c18a8159062610c422886d11c9210f430789be8627209c42a87dd04321b4411992b7108a26fa0acc76d00961c1429587070652113c23689250c261b4495b405188022614107806308f60c4c0ac8a8d00a213f421489a511ae1d5457144298bfe11b44c7841314ed0146107806308f60c4c2ff876f0a02285446b80510d3e1d5440a84290d2a2aac0138237047e2c0400348158a0e17fc013800708362054725469f91ae17fc546876d1d6a1bd446684290d3e2ab2466c5070bfe2a3401380070836391440ac4510fd34fac217447b8bfe0fb41f489e904cd100618980630bfe083c54685f107d20f6c2ac834b0a020c2450a8a6f08023a6c23d8ea088031bfc571415982b2018c2ff85fd041e2a3429884870a06141425e848b131e141c20a852b087a10cc40f8897102a101c7208e4b1c8a1d5446b431380c617fc10785f107d20f6c2a8831306fe0c34551834a862717c42a8815900c617fc2fe820f151a17d42c78531090e12f4245898f0fd2100404a8a59004e10f400388d708321d541898e4b150e124e9a28402880310cc5cc882925ea17f410783ed07d24b84028821704ce0adc0fa827e82b303ec031876d0096124c382852b0e0e0ca454685fd041e05641bf828306160adc5378a7d04361c6c3ee8855104e10c4227873b159e18cc54d415980c61db402584930e0a17c438383450aa614ac54684df0bfe083c2fa85910a062854495871b02b210f446b86950801124e03185ff0bfa083c1f483e307b6124c467830d06160d2c53788cd050207fc01381c3000e05e4493c101064d233654685f109be018c2ff820f0bea164409585030e3628544668158919f083c2fa85f10b1608ec4674493951a17c426f80630bfe083c2fa837f0b22) (q (ReplayFast.packedGroup 6 0x1694568878f0052007c4818ad28f1f012c1168ad30f1e240a569cdc51bb6378c6e482bf09852b4602580d9016608b44818cc11b8a08fc6ed49039206337411b8cc4920708d41218e04900f012c3b786570d5513ae028876f0ed6122c346866507da0f8c1fb84770cb21a1c30882af0b4a13ac0488b9a89d701f423684eb037a007c3c7c00900d116961f683e904de099c01185cc89d71dbc3b58aab155e240c27585a50ea2126c403878e8eaf0c9c18547198cae1aa235cc6590909075617784f3072616a40ea88a511061d243a586b90d7a1c643ab83d0834f069c0d5839f021d2b362db839903552b262d58590958f006c2104ac185ee1b1a55fc03104612af600a9378957703240618ab985ea0382556c5eb27052a8e191830a953714ac54ac5070a012a3e30b8606951b12f42194a87839e0322540c39d05e20fc253fc621089129e668b8d1507e129de6d48da707e129be17e86c694b31874127822c94af4d743ae4a5388ba223a526c36504d92856295844a92d711ac4b54a0386c6115a500c60b08ca10824fbc51b0a0527d600a842093d34b144c249bf81b6028a4d2c6b70c6d263e129822c931b05ec0ee819f0bf1261611a81ea92d7003c38948cf8c36233a495c7a50249233e232844a919b193c32588cb86da115a455c3f30c16181a44fc45b0861215e3098856913309241164897895a1092447c48d0805221e144886e9103114c2184875891a142c203486f848607aa433c2db0459219615b86b50d59218e40c88010ce121860a7810a90bb217c458485b8c26109242cc6130036109242bc01b041921560cc817e909b0fd499a484b88ce00940334845974a1f7a421c1d526c920e60ea8afa8dff1bbc37f442387e6108a02ec1d700b90ba602882e88fc7158c3f143cf8ece0f3a3d9c3f30f6520de0ea931e9063012c975482d80a226323d7c5630f5d0b963b482e48eeb1d943ba43fd8ece0ff2170c05105c10bb63b482ec89ef075427b40d181a20132413c76d276120861b293408e471d9c39147218ece1c820cac1d50329063e0ea818e832307540c8419783aa065a3adc7630eb51d763b1875c8eb31d8c3ac40cf83b2033a38fc7670e3d035e0ec80d681a7076406946bd8ed21af20a6c1d7029905260eb81488297075c0a547478eca1d1a3a5c7650e951d263b287488d731da435c481590c22132402c86110611f1e43087c68f5720143d547a1900a1e823c5c8050f151ea642a87a88f3f21543cf478990aa1e22409c88110711fc644087f09023223c425480f911e210a406c88f1059201e44f88368f3b21d43ce4801910e21ba3fac89910cd1e1e44c87868fc3225c43245ed90c617b23efc85d0bd91f5e42d85ec8f8b21642f647a790ae17b21e8c80f07a11e6640683d08f2b1dbc02586a883a70fcc96641bf83a606fa0dcc1d3037103560ec80d48ef71dac3ca4779802a20023a9c01b0f8916fe1f985be8b4f0fcc2d3475183b21dea3a7c76927fd1d361f994088e5700bc9de472980964fda393c3f31a651c761b293ac8e2f004c989471387e64d52365c92918c903860f080e0835307740d4442187e610820d3c1dd034d06ae0ee81aa890b0fdc24241cf83b6073a364c76f0d951b1e3b786c88d3f1dbc363441f87e6107a212c3f3084914061fc850089ff0fe427f441d87e61072225c3f50895111e1fa844688930fd4224450387f2140a282c3f90a0912261fb848882b7077c0ad415583be05520abc1df02ad120e1fb8482890f0fdc243463d8cb24b3a2e4c76d0e55125e3b6872888af1db4393443b8ed61d4a1f7c76b0ea10ebe3b5874e86571dac3a6423b87e618f2098c1df026108860288e1a83cb223c3f041c187a217b49b78810836f201c1e841ad87a2204c40840fb8386030a04ac02b274d01ae06c80a680af070c0c0405183ce025440580510096015c04a83f901f61984303860b0c1a194c94e804b07f21984303860b0c1218342fa83ed07c6002415a84bb04fe121415b84bd14fa01aa07dc09510161db404a804b0e0e0ca402887170a561dbc07d85fd0c9619342278233124a01aa07dc057009601441fc86070c1a182c32981f301f504b61fc800681f70fe42fa85f107d20f8c29483270a062da418540cd8e82012c3b7876d0c9a2edc0f2409580a20334025802905a208b412b83150e82015c1fc876f0eda17c41a080070ab2025428085fd0c9610440f240cd80ae0fe40288a8d0096033472f8e6b1cce1d54026812b0c0e198407d412b8c120ebc72d40cd819a198402b83f900a2012c303860d0c12182c329929d0cc20fe42fa83ed07d20f8c00580090a520c9c15a84bb0a020c2413f84850a560ca415b84bd164e01ae0358e14819b033407dc05700961db4028876f0bfa193432583f90bea17c41f683e907b603ec2c8837f06160c341a58027151e001c0fb826481f7012c3b680510ede17f4326864b00ae0fe42f885050a0615640138a8f000e104423740f591561fd2066c05707f2014402585f50be2181c306860b14fe194c1bf801f0b22001c21d850281374a5c3e5409580960fbc1f680f480af015c24b4063891a38e202bca8d0be2026c33084df00961db4028876f0bfa1934325860500ae1c143838553026a04dc54780c3000e11bc00a871c80af2a342f8809b0cc2137c025876d00a21dbc2fe864d0c96) (ReplayFast.packedGroup 6 0x18b457f8b1100a2212458a850d0e521c1c93d80f310f51ca6588850d15562bfc58a88490c5a0344025876d1d7e1c1c93d80f28a1b2c4432d8aab15fe014441d88490c5a0344025876f0eda1dac2fa82770d1a1a2430787070e5212d4290927b060a21f458d875f0fde1434724475f80a20fd41f48011021e001c012932c8a1b1d7c71f850d1a7d2c6e3b7876d18122a943188c06962b014441d85f50be2162a588caff1556034415b804b0eda0fb41ed880b05be2a743838719065212f42618e53172a37f2585c4bd164d2c062fa85f109fa162a56ed2f510d51c66025876f0e312b56194830f061103e632b860681e703cc07c4a9d81a2012c3b783ed07b60b7c32b84db0d51060e1fa92b881f303e456e818290fb01441fa865b155603443b7876b0bea09dc3468689081611d443e84b481e71dbc3b6876b01e62b743978bef17e618c454e40f38ed603cc580863115aa1cc454b4b018eda1dac647873117cd2bee307876f0ed60fb41f1868d158e16fc00a82ae8dff1bfc7154aef8cb6181a555cafb15de2aac7614aef81a21964577805110162bf6025876f07da0f6c16f84d70d512aae3678aaa95f71b445554aef915e2aaa575c3f70bea0f8c2c4817b0a06001c081878295cf17d400585290a012b860038ad980aa030a56bd3d708052b4e26885a495572aac2688aab097a3afc73180d1056e1b543e18ebb14fa3832555cebf15561b54568c6d91d7620ec74647c380961db436a87c31d752aae2d28d2500a24f7a554c80b1bdd29d611b8218893317d424c4a73804a112a534c025281d273e32d829f04fd240e3698e82915f1b4443d487f87ea21f601285cc90f71b3c3698ec310763a52428c8c71d8620ec5c3483580aa0382403c5eb0f8920160bc808f01811fe6534883b0ff103460688aff1076201440345778aee3a02403cebf0db23a32402c6d10da63a523a9c69516cd11862fa83ed07d21d4c23084228fdf1d7c746850b1aad1d7e28485111a9115ee2bd8b2a8e731dbc5a98b510d2a2d0a2bdc76f0af62cd237fce350eaa38c22bdc695165d0ba6018826481a3201c06882e889df01ec71540d180a20344261c07b10a111ee03a8d06887b0fb41f483e307b620c403d8dee85cb10bc0f3c78b105103461f1805103ce034417283ed087a0abc30488070be2137c23d8dfd019a12fe01481d288f71db43b7804b0c9a0fb41f4820f2586099221ec1e701a20b946ea80511c3e1db43b7804b0c12193432588070be2137c3b5868d0d1218141a482871a2612bca0643498ede273a172c0511c3e1db43b7804b0c121934325876b04c211bc1a4868d095e0b921a4c2ab05cb01cc68940d183ce27bc40380d11d36397c0288e2b087a0fcc2f881e709be19943b7847b003e0d24013802908e6339426186ff1c12240c3b988d708b60af455584bf0ebe0b945d288ae88f7201c21e860f0be2079c26f847b258600542578473084111ee40385f103ce137c06283f307da4b9c070442b849a13aa068c43d100e17c40f384df01a201bc23983cf801e0fcc94e42ed80f638d2160c051057103460f388070be2137c028844f0e66131c0688b37057301ec71240d18e66131c21e83fb100e17c40f384df00a2012c2158e250af600a4116847b00a2389415c82c1194a1b2c332876d0ec20fa4277869705da318c441888510f621f42b288050bd64db423183cf00662e0406887ef02b62c444c0839106b606b223dcea500921d544058ea08857201c2f881e709be1b2c39984c7089e0144215845b08f61a5c396876f07da0f8c71a8cf1057e3854961824d1a560abc6f6828716151cce03d8220887b201c2f881e709be11b421e806f0e6639cc72984511c751cce23688070be2079c26f843d00de01ec416463d8e661ce4026443d900e0ba60288e2b03ce4aba170c76f0ed617d41f683e310fd079e028880700961dbc3b583ed07c60ba417081e7087a18442d282af0d1a122c41a8e9b1bc618f411b8243046638242758ce4906b0f8c02883ed055e11b43b7806f105a20d45398287139f1bcc4e78aea94e70fb41f483e307b6376c6e684511ba120d61f683e907c60f6c68d8d0f08a2342a379c9290ede2c2c34b8b108c7b01447158e451cbe3a6c6f18d21050e11445e545a58cb212a424244eb804608b2215c4c312521dca037c76f00de24a459c869516790b86174865900a2012c3b7876d0ed60fb41f186090c961a24343864d08de12a413082ae83cf12f417484eb05c208cc21e861103ce20d49f0845100961db42018817252e1fd421586390a561c143798403103a4b7c6f48ebb0dbe07b221ec3f70cb22aa21a4c02908790ba6307863c85c313ac40384bd00a2012c2d2822d05c229cc1748e250af60d2453a42e988da1dbc26188d705d21a5c5554a739c8a397c74d849388a2124a3c7d345085d0b86028865908da16943c784eb009608b425e82e106911e3e403876f0ed60fb41f1868d0d0e18441578ad10f1d0d2671284a900e6346a170c46d00a2201c26182e906920b84249c493085d169623684eb100e19641fb8051009600a400f81bd0b4a2b4c536c6110c0d240e6728e9b047e38222d2c8070ede0fb41f181e312062a845398ab1155612a434b82af1a4238ac1438a6c89d7201c32c83f700a21dbc3b583ed07c6122c34686870c22183c157846d09d6)))) (q (q (ReplayFast.packedGroup 6 0x20ec1a58031089206f42ff8ae0837b17f42ff83ed01861214003809301c101be2fe85ff10ee09c43ca88d907da0f6c2de8841003e194c0de806f044e0b7a329c76f0eda183432982230ca9210600f846e8b7b17f406685f50b7a17fc1f483e3000e1bfe0098011064d15ee07985f107b617f42ff8877039e1e5406685f507da22742bd86ff04e20b7c01480c3090a12ec04980068dff22742bd80f30be20f6c2fe85ff10ee073c3ca80cd0ede17d41f686ff00a2088416f8e170052030c24284bb01b211bc664845304062f0237fc04b005611242ff892d0c1a210423a44179c6a1bfc20b8e2e925b00ac41d92a3085317fc2fe80cd07da0f8c1408429090922762fe85ff10ee1e5427a8eb91b6a1cac36a889c8e570144944457b966615ea101cbbd0d2a2f12079c5fd07b617fc079887707c6012c39580510702080c242830d004e0d040038afd01260312101c2030bfa03cc06685f50b7b12ec24242038bfa0f6c2ff80f310ee0f8c025872b00a20e042fa83e90c2603f40d5830b064e009c00c851d0b7a042a07ec4a3090903ce07e854b01e6080a399cb3b063103f62ff804b0eda1c1428080f3000e106c2ff804b0eda1c1407980070a0203342fa8529258e2b9c07e8615027e13441a0865281e700bc0794203925a1ccc4968549040524b62a480510bfa17fc1f183db06160c241c081350b122bac0bd8007013a121a101c5ff125a080c003492d80a217f42ff80cd0bea0fa41f183db064e18544968341061a0e042c48a050976121a496c5ff14f6194a481c5ff000d1cce2ff83e907c6184c451832681e701442f883e907c60f6c014802706961564282858907020c32031c6b70d2617d423b80f30e66131c496933f0c26018c481492d84420144066876f0eda1dac1f683e3056237441448b190db62c5a399c69308ee17c426f86b70e65118606686cf0da6118246ac76d0ed62c3436d8b0e913b3ad441d8e8690e723544f7805100f61b4471a44ef8db62c12079c8d5113a27bc06685f50be2137c07984b9087b10f448184911a1d10f602888d709dd03ce2f884df11aa10f44f7889d00a203cc316876f0e8211cc496887309dd24b6066876f0eda1dac4b18c1f0db63072481c0cd0ede1db43b5896325791cce3b7876d0e65235e3b7876d0d6e131c399c73318b9235646a89ee90e71adc2638bfe887b03cc44e85f5019a12cc316846d13de014446a843d0da2143221ec0cd0ede1db43b583ed07c62fdc5fd8bf910e61ba43188af7087a2dd246ac05111a701ec717489d819a223675580cd0da23ac2439c76f0ed62fdc3348bfa887b10f455042ed90162232079c2ed01e62142424c031089520c614d8a06905b1bc43ad482b819a0fb41f483e307b63ac49a382891c691ac6358882b1b920a2c680482b85120a3468347f98de23aea3e1c07b1c511d0600f81d28e671dbc3b592a685db014407982ed1d011c56006892c8c7b1b74636450d9d02123472740f381e6012439680f30ede1dac2fa85f10c7a162c286463d81e618b42278acb15ca1dac3b788d30096181c31e873b17dd18f63b6804b0e0e20ec02880cd07da0fa41f1880b060a099c136800d041a4a7c159450d8c7a322a23dc72d009103ce06680f310e6199c06685f50e5a02b441584b288c33a1441d8eac81e72774317844f08f603cc15cc0cd10e503ce3b6876b0c5a033402585f50572310c25980f30c7a2b946478b010e090ae6245848d08c20ae421044618da2392221ec1f105610ae61f683e90e2903ce1f98abd08c1033655580cd1d022aac06689dc81a31b443e140cd887a033403d87f91c690336066860f087a012c1fa8aee819b10f415c884901a20b44079850d019a0fb41f4826708f6113c46b87198e5a2142319c237042d143621e80f310f90b861a08138857310f4066802b15560fd407980070a1a0b84004863305711436079800d0e3214347124719819a18ce03d8e1708ba332223dc44f0eda1dac56586330c5e2b7a21ec07b00a203cc066844f105a2bec257847a8583006c00340f3819a113c025876f0eda182432540cd81a20adc3b7876b07da0f8c1ed80cd0c1e03cc44e805105821a2434384af055e1d0416f8719097a20c421e8732906303441f680cd01e6227402883db07c61dbc3b5860f05821a2434384af055e1d0416f8719097a2aac15b8dfd1062394a394c31103d90b063b6804b0ede033430780f30c9a03441f6889d00a20f6c32b82df043a1c1c572876d00961dbc066860f01e6193406883ed113a01441ed865705be087438388d481e703cc74f8aab01e639cc16080f30fdd033607980cd0e5221f674f87ef8d9e1b4c750883b1d051ca607980cd1556034415b85f11cb21fbc74f887d09be0b6c7028a7d0e5121f607980cd0fde3a7c236876d0ed6300436d8c028fdf2aac25e87190e3514365558a32819b143406882b700961dbc3b6876b07da0f6c304864d0c9608cc3f780cd08de0b7c13086570e324f2c34484bd09160a1443e8bcb1b8a20c46e8487d819a38e44188df48fdf1db43b7804b0c121934068850d153a087455587070fde4a64555807b0d9e39f23f7ce2f00f639ea286caab0ede1dac2fa865b0a1a18243f786888a1b03cc2868e9e8fdf1a1c3afc29f09691436079850d0e531b3c750450d81e6014441d890281e72aac068804b0eda) (q (ReplayFast.packedGroup 6 0x1dbc3b685f50e0a20ec21a852118ba309c624848d0dce39222bbc66700de17d406684b30e3202b22b0c06f0ac220ec2bb456180de4a92264c4c9009215842bdc72d1d7d15862b8812b0e7e21ea100c76f0eda0802264c60b025615c49dd86b710f911e623c84bd0256012c01584490826060a260c1d31a3511e6066806308f2185224cc289160511e603785f5019a12cc31a812b0ae2018c9dd876f0eda18b432a846908f2194c03785f5019a12cc26084c9125212f41f683e907c60f6c24c8dcd1bce12342bd449980de17d406684b30ede158424c8ab3158612343704561809201bc2fa80cd09661dbc3b68561091a30f42bd86308ac3392439f8e4e893303343b783ed07c612646178739091a19b46668b13046a0ac41688df489331dbc3b687610b421b842468c3d08f60d642b08cab156d11e625e804b0ede1db43b5804d0d2a00ac6498c3f274e123423c8e491916126431e46538d2a2d7231ac06f025616f673d82ed8da61b3c737883b1cf908860288e1f098e08820decdd5098e3742095c06307c60fb40668051056201bc2f884df0ae24eec1ed812b1baa387c740828906920bb416f412b80c60f8c1f680cd00a20ac42b893bb0ede1dac0de84c7279a08846e882890256013434a8b18825701bc2b893bb025616f438d41bd80c60f8c1f680cd00a20ac403785f109be15c49dd85f5037a1bcc365882b0cda1cfc3dd84b30832102c20a87730f6506f602883ed07d20f8c1ed807b037a088453e8aa88ae303340378e75085310a402887c288c314242024429819a11847554063819a01bc309860d00c63aac23080cd1d3239d42f884df08da2a7c3b9406380de17d499f860d0c264eec3b7876d00c639ec73986b7085215c433686db0dc62c5c0ff8b8c8ae339cc73d8e3b0ede1db43b585f519262b2c388846d1cfa20ec73785210a1231b2214c76f0eda4aec21440638c1a184c9dd80630a1b3a7c720848d0fde01bc2fa933f0c1a3a7c3b6876b0be2137c38d8c2b0db630a2031c61300de1dbc3b6876b0bea17c435b8635091a3924031850d19261c449ab883b1c7e393c2c585711915143624686131c9201bc39f850c8c6b1adc024806f0bea4cfc306861300961dbc3b68761085230f455983590c6a2fdc236857b195618c461785610b421bc475d871f0e0a224c93c8c270b96130442f46318bea148441d87f88af71dbc3b692ba88f71dbc3b68c3d0dce30ba214c76f0eda1dac61f8ab50c62310a18cc19901550ba61f683e9004a0ba2169c66908f503ce026876f0ed61d4c5a6406f80de03cc16988c4862700440cc811085a71b64079c0f300de2e4a079c06f10a20c4a037c0cd00de2232050c01f025901be2fe80cd0bea02840d780f300dd089e11a892480df10a403786b7019a21043b583ed07c60f6c1c0822705a60c64158857b1b323644144872b1b7115ee36892928633183443642d390e23702113c0a10e7615ea037c0a1035e10a4420806f07c60f6c113838105a611f418c873b035e089c2bdc1691b810c6602480cd0ede1db43b583ed07c62fbc5f68bc90cda2bcc15881f50c2618340ff8b730dd23afc74f8755159e3aec41d846c85a706bc11385030bfa0f6c42083e3070201bc2ff80cd0bea0fb4243841509760c2c294832300224b5c08282b10166028a113c5fd019a17d4079c5890af605ec28184150ca612ea050c06f01e617f406685f50be20f6c113879501420b4c0e780bb0b1215ec096850308321cca169c841085201bc25e80f30bfa1dbc3b585f114ce0b4c2c48a5f0a0a13443978559101639ac6c68e351c2a0afc44e42d38ede1dac53383e307b60e046e0873114810286113884108521a4c066876b07da0f8c18c80a11b823664169860d1b720ac46c8873f05122872050c79508521a5c18c884100de03cc2fe80cd0ed617d42f885890af605ec282850309a2156420a880b09762bf40508a270cd2285a18cc06f01e617fc2fe80cd0bea17c41ed81cf0176162418c857a8f2b089c42084290d2601bc2ff80cd0bea01240268667015a11f43ca80bb063304b428184190632281429447958092013433380ad0cd203341f683e3143e0ac415980a10c1a05ec1694227908203cc06685f107da0f8c1ed815d039e0e041138049009a19a43ca8a1e844f21040798226913b1dbc512857915fa14ec4058ec2844f0f6c1f1815d070217c40e7876b10e222741ed83e307021dac1138a450e7e38ba44ec3730e5a2912438c0771c69210602888510daa014441d8ae28b7b1adc23d442980de17f4214857b09a2135c2de4795856207fc185457b8b12121a214c06f01e6012c3b685f1091611f421485050a0614ac283841509a2135c2bd85591c8a1c1c1948795035e101c49588168f2b17d40668415097605ec329c1990a5110a621486530b791cae39f8af48ca7135c03745bd8e5636d22bdc4d71b0510a6268806e882f1cbc523406f81e617f42ff83e307b621dc0378381090a01442f883db039e17fc06685f50056001c20c84bb0126030a037c5ff07d20f8c037861306160c9c00c800701e60f8c1f485f50bfa17fc43b806f01fa06ac309830b064e006428e8a6b021501be2fe857b00de089c0288281090a21c40158428844f1cec71a41bd819a105c714406f8af603cc2f883db0bfa17fc43b81cf00960fa4185830d00de) (ReplayFast.packedGroup 6 0x27a43ea463b8032042a31ac1dd03be042a2dcc6890d160e842dc83ee8c631a9c17b86c88bf3114431b842f0beb4c0c43445f18c5211222dec125086616863d588288af70eec2ea8177039d15de943929708621be410c43a3874606a22b8c0e105ea09fa2b2c7011405158627e85548abb0e749a4450d8a9614021b9c36d269d06562d485eb263a2be43a4819506e60a3a277c661050609fc1cb82fb056913a625086b889c70dbc0ad408d89c60224046890689c726cc04588f089930c0c07044c5847e18e456e82188983130426186070c761a9436444c38cea1a8c36344c18cf618fc36644998022042223dcba1029111e64a48a8501ce269a22fc60d040d10f625789f4885309fc1dc82808817185c35f86ac87e316b42d9850287db068c28d81118222042c1f4c3672659011e0238a8087c7011c4c643db808e1e5a1acc04709890d26023938c85db011c41042e9808e4e62169c0470bf10ae602383f0852f0a5c13f40f3808e09fc1168231052e0d7c1f840cd891612f4242406f809a298a031cb8312be039c4e3404b82c6276a023c0630eda012c572870706521cec36c86d100de0fdc023880b0c0e4c2c32e866105723a347178e0d1d6620ec15f8e63043629f43ec84bd0fd603cc169827480c7018c75280cd1d6201bc1fb804700961dbc3b6876b118e3b0c40586071c2a4c2c32e86611d7238d435b82bf16ce138c5b24063808e012c3b7876d0c9a192c119844f10a239ac4638ec310161c1438380631c290b0661d840484431344244421f8b9e0ed49ce42018b9e0ed40e041fb933a045c49e41f993da293c0b08bc683eb264450d8167143106f606c806680df01bc4288872825716a40cb40d1a6761efa056c01b041101be439806f10762b92037c6d9118901ae1f982c080c714ac194892480b728245458119129501461198216809f1ddc202404d97d205844fe404780de27bc2fe876f0096011c35582d7098501261a593e6808f011c0268641009230b40fd89028093011c0268641081603341f683e907c609bc02d806100a20ac402480a70d610126023804d0c820f8c1f680cd00a20ac41f4826f0816013c023804d0c82012403785f109be0f8c1f680cd00a20ac41f482670816012c3b6806306920874383806b1cea3aac54f88d480d7018c2f884df07c60fb406682b10ede1db40de898b0922346c69288d71a1d018e2f884df019a39dc7538e9b087a3aca024c3ed019a011c02683e90c8201241374051808e01341f483ed0c8209bc06680510093119c30a4047809a01bc06683ed07c6011c02481f5056216f40284049809201440238560809301bc06680471cea39dc02680490c1a07e473d8e730d6e04aa024c06f008e012470f404f801201aa024c0cd00de011c73a8dd5051201341198e7b03d61f343f582ed00de39dc2f884df0de609d439d8e80808f0134119806f019a17d42f883ed07c60f6c024860b0c1a12cc21484790562018c0278001008e0ba405384df0d620d2410f82de80c70f8c1f680cd05621db43b58eb31bc63914715848d05122c1c22f8b04809f012430683e307da033423c82b1085201bc2fa860b0966012c031848d037a1124469848d0c1a0f8c1f680cd056201bc2fa860b0966034403785f5019a182c25980ad0c1a0f8c1f682b1009a012c3b6876b07b61ac4100869706b219a457482df017e02dc10e8a510152029c3838ba3009e1bdc09c897b022e36220dec0ad0ede1dac2f884df0f761ec40de84990441018e024860d07c60fb40668479056210a4037860b0be20fa41ed8dcd1c92385c144806309be38e426388d488f310a4024860b00a24eec031805100de17d4066860b0966123405684791d7e1d545684479915e0142100c06f0bea033430584b30c1a17fc3b7876b07d20f8c1008c3f115211ea214c0cd0851117e37486e71bbd03463b6876b09de2c1a024c0cd01a2184c024850d1d310d663b6876b188619a458242018ede1db43b58c3f187a1ba45be4049809a03440fc806f0bea4cfc30980cd0ede1dac9dd82011d56392435b848d009215ec61f4201819a1b4409586b71d6104ae3b7876d0ed608045c786df1925034602683ed07d2099c1378023019a18540078902809b15c422f804d27761adc095863510fa12343058063915e3922026d3bb0992013422f86970ae21adc23c812b00c6012c3b6876b0982102c6158b3f156a310c21a80bf06b21c1461a8a510dea15742e383b51bd23a843908469111233b49ad82350eb60344708440b80de03342fa840b096513063b7876d0caa4eec2b8845f0d6e21f4095445f899211e409584270ae201bc025876f0eda1dac6498c5f15b60d6401584c10dde1c1421a8655183e2b2c2b28e730e422244417845f0b4230fa22fc4e9091a117a260c76b0ede132423c8c5f025615c4031802b00de03343b7876b07da0f8c2d08c3f0aee130403e8491056a37541468b188aef1dac3b6876f1926013403780cd0c2a4d5c32a86f5086a31fa260c02b0ed61dbc56d876d19260134305857708ce10d463f84c10dea37a41218cec8aef182c01585768b4301bc06685f5097212cc205807d0c1615de56584c0899311e4095857100c601bc066876f0eda17d426484b30c6a185432a8577009216843188c3d184e10d461986f50db63aea318c06f091a4ad49ab45a18096))) (q (ReplayFast.packedGroup 6 0x42f982e10d720d0c69388390ac209041da89749073077c4b7844b0a763432120c1df000634244b68a2503c2077c46f8215105e25840ed89451436256410e894d05d601b465883e703ba0f841f583d919e6005c086934d060a09044b2816119e6005c64f81db03ba0f841f58cfb107205e41bf838b071e0c141578aec905f085400085f303c2076c0ef8329027233dc417823300da08bc65886270c52349c2ac8d0d0a76239401a896e905f00040ef81db065204e467b8a17042a000c6848a33049a005c0fb8cb119e60514021895d0f0e03ac4174a338002077c0ed8329027233dc10a80031a120f9c1f083eb07b24d345198cb1001633cc523894512e204744b7835112da03ac0f687cb252e10b2523c0e701ca0b02519c0031a120f641f583e707c24d3400081df03b60ca409c8cf7042a00cc00e8a27252e1e1c021811b085b00040f081db018618fc25e8d05085a01ec68684d11a21289e0ee81df0f96205c5134a1783b6077c5068117129908560018d0900020f9c0f081db07c20fac1ec81df1a0608540368cb1142e33cc00b934d046a28344a68a1b1466084c1948117027233da519c1dd03be1f743ea8777258a289e20281ed0a0e0c3c0864a1b800228660f081db1435285e0ef80031a1217dc0718a19142d28962888d2286a317dc1a8497183be076c4a281dd02f625c40b18cfa943308540f081df00da32c4681800301c6286400081db0bee039c0a28cf7027614ac5128035154a249429185491a1928960f085f7143f14a448c4a1d83c2077c5448961006a243a50cc0e30006342400081db0bee077c194813919ee051450bc5291a4614444b642159a060f9c1f08a1719e60854194830903ee0c9a10ac233000207840ed8a19042a286e15b80c0842b000c68483e707c20fac1ec8a1b196200349a682150fba1f543bb92c5080a03ac0f64a1b80864f041094a198466000c684800107ce076c1f085f707d60f640ef80e701ca0b049a6800d03ee32c45bb81450a4233dc09d852b0a9224946864a1787ce0fac00b800b04c9282601980031a120f9c0f081dd07d6077c4788939006a26ac4fa82b7140e0ca410e82651a06005c0fb821319e6270c3ee80e9009d281e0ef81dd1272076c4ca80010272272c08b8cf693eb076c0f089dd80020302001c00107ce07840ed81dd07d6077c00d800f002a00646798cb1000623c449c8145006a33dc4d5813904ca08741aa4003801e005465883d907d60f9c1f0801b269a277411982350006340a4eec00f002a32c400c8cf313ea0514000801519ee003c1fd82e113b927d60078015003600042f983e703c2076c0ee83eb03be25344a2826505c233dc0af8cfb0186030431f817b043a34144b0807b023a34444b789ef8902162423e89070aa5000e00a83d907d60f9c1f0801b269a006410780030002077c4f782431a321874305864f045a08bc4fa83431a4e181c3518d1f12ea1d5469449f599e627b600089ec93df33cc0ef894d13db051435c49dd80020f9c0ed81dd07c20fac1ec81df13ba006c00a8019269a09946798cb11a0608d44d58a0d129a057c0a280e519f633dc5418179060a04e24eec00107ce076c0ee83e10bee0fac1ec81df1a1637cc66580130022372c1328d3d046a26ac506894d02be05140738d9b1ad62a940bd8351027502160f081dd0106021447849db88ba114466749c786c208ba4d9c36506ba08ba4d3c51108ba1c4420289290c7126460099318931b0de415c498b82f225ee2d8878291ff11a4012844891cb23fc08b88e492c70c241ca830c92bf1824547494b87ca0f741ae820b040a1844159493d86be0bcc10e826c855300840a042a385520a8c15c492d85420a9c15c492b87421dea494c77710d1241e2688484920711d42f848678052188c43348d98c3a193a46bc65d09ae12121a3c02d068e08c246ac7a11039234e00984a90556029a463c24d001a008c306861d14b2082c38a822f077a0d7402348c58b5e10ea457c00103ee08b23d5c61d049e18341b483630f56082a420c29b04fe0a04214884091530a6c14e84ba913b19841de83b70505208600d86130cc22084106820905020e54428485b8cc2216c24248918ba20b4a42dc01b10b6121c2e9888d8b560b4a444c661090a14c49d3887d8ba20f6a43dc6b70cdd21ce14e86110d1d2106009829b10621fe4420820c90e30adc13f4841872a2102436c65f04fd214633086f904fe0ee4420c2f3057120ee2dd8782905f205c202482b8b6e1e0a410c20d06ca0822405c00d04ba082a3fcc29b002620c41b2820c8fdf156428245f1806217c23ecc00d049a1eca3e1c0290c460b6c11847bb8b660b4a3d9c209073a082a3d8c54f027d1eae000822e8f2f00c49d347958b921c1a3b9c78b10391dbe22984028edb008c12a822a8ed718a455f4761828a010a3a9c5d30bae141239dc283072e09fa39cc5a102451cce12b84ea8e570d8c2e4471f853e0b0c05480a7073205d400881a88e3709fc1db835f0ded1c6614186f704fd1be633082808def0be41cb82b88de7144420246e1849e187432846cb805218fa336c1e103be008c33646b99a060b8467b46b19b26061469a466d801a19b2170c1db03be0b82344c1db03ba0dfc0bc466d849a0192329c1e103b618fa320c01703ba077c997463f85a2030231ec235042e) (q (ReplayFast.packedGroup 6 0x76c0ee821300ee01cc29e877901d611ec28982b7050a0aac00980a5091611f4061801f0056126c08cc1191b4d126e03b85891b7e366c6d7849b080620643f5880104ea1cd4338453d87ce0f841f583d914f2162467d451383c207741f083eb0ef211ec15884a90cb20294483800908de000c2898d9b0b1238f2289c49b0b1239542298cd68937367c2298cbc88f707840ed81dd014602a4000847d01850a3e229800284530a3c114442d997208d46af435183b6077c29e41bf8be617dc0df859086630cc470e80771b450cc603c807b1b2d0a3e03d80731a2108a668280751c3906fe0df8689042738cc3688e2c837f01ec73f86d11cf1064670c8453198d04662c48e930da23a22075c1e103b6077406080c7000211f405240d187ce0fac137802304cd000e0f081dd0bee077c00182130022034447888df01d6039c50f40eb81a2084c00880eb0231063e3c9856c828f0f0c1e2847b032d04660f081db11fa0774478817b123a058c69740eb83ba078406888f10006084c008800101d60d4448c85a303b623f40af81910f72144c48f85cf076a06fa075c1e103b623f40ef88df0276246c08c8d2c81a3084c00480110026000c00083e707c20fac1ec80eb196a34f46988147006a08a414785e50b3a168c160888b07160b9c198815f01a603440c74331996a00d41f383eb03b628341988a4a851f000410980130022002407581470452076c0ee842d051e05ec52581651a5d10b600082130026004400480eb028e08a40ed81dd051e05ec0af8d2e845332d401a83e703b607741f581df132a26ac1328229043a04e44e581171a590a3e1098011001203ac65a8147006a0f9c00983eb000600040ed828f141a0cc613285f307ce07840ed83e107d60f640ef8229043a04e45178d2d02362924061863f1a7601dc03d8d2f13de3512147cd3d07c20f9c1f583d91a6207840ed81dd0bee057c6978191018603040bc87bf0fe2204c1988bcb050a0e3c17380a908fa12cc6a2866500f60a3a198c3e703c207741f083eb07b2122c27680a904ee34ec158807b0cca126a0a3c1db03ba077c49c894502be051a196c1e10bee12a438f414783be077449c83e1042600441f3801307d60f640758d31001232d4001800103b634bc0bd81470b12351419885a306590cc669e83e707c20fac1ec8405102e1e1c021807b046a34e43299338865b084c008801307ce0f842fb81df065a0c9c1f7895d0dda25ca196c0eb03be077449c81910f7e4cec3de880f0f72144c0a384f503b6251428a85df0bce06fc1e380d2848311f4054421587261d1a0a3c0eb042600446a386d91ab503ae0a380030426004c00881df03ba24e42fb821501d614a44b6421587ce0f840ef832712b906e62f986270c5215620a3c2130012004400980030002076c0ef81471996051401a8d6b027604e419482e10a56332c0a28d6b07ce07742fb83eb1be6099449289ab1c6e039c2a485231549051e00082130026002410a81e103b607740ef81b9006a051c07380e5080a205c40e928725be07bc14280a9048232e409c832914320cb410d8cc28483084c0f081dd0002004c0048215028e03940738405103a4b7c0f78285015206e401a824119860cb60f081db03ba030c31f8cc700ee01ec65e8cd308fa05ea120c1470002084c0098009042a03940738405103a4b7c0f7838f102e4a1c0dc82eb006a0d5c50c8c9d03a2033c3bf83d1065a086a0a3c0010426004c008800903720bac01a8357042a000c1f381db03ba0f644ca8241085a32e41988119028e330c1a589e3046e1bbc38089e7019e1c849b68790885b09040ed81dd0bee077c09d852b085a0c144e180e913c2101429188170a924a5c2188cce885b076c0ee899502f227440b48cbc866307740ed89950be6078465c811913c6030c31f8cc700ee01ec65e8cd313de05ea120c1dd03b626540ef81391396045c65c41b9842a0f9c0ed81dd07d6077c523899513560994137820f0c3a08a410e81391396045c1a783ad06621ffc3e383151ace01dc0dc422983b60784060421587ce07840ed81dd07d6077c65f8145006a357c09c8215045226aa10ac1df03b632fc0a28d5f027200d41f381e107d6039410a8a830453099410e80c0842b077c0ed813907ce07741f582e1060a09940bc8a93141a05846c7421383c2076c10988fd03ba265410a882f145e08a42b08a0d043a2772109c1db03ba084c1b8817902d233ea109c241045207840ee821311e2244c41780e51072243a109c2410452000c68483e707c20fac1ec8a1b0ac210b46818215140e28241948cb1042600343ea88e5269910b611485610482000c68483e703c20f841f583d903be10b4658866d00da4d3452389f5043a281a216c20f048227b41144241848208a40008cf3001632c45048215041e1ae408c842c90730c1448442418452000c68481e103ba077c40f92ad107208cc2b0806d11e232c410a882f0482083c50e891313da33cc2028507060a043241cd297103e08a40018d0900020f9c1f083eb07b220e467988e5269a00346588a09028a33dc170821491cb4ab4962840501d207b241cc3e707c20fac1ec8017144e4d322b0c1e103be08cc01a806d196108a60ef81dd045224e2120c1db03ba0dc40b0817919f508a610a882f03be25840ed8945143625641148971041e) (ReplayFast.packedGroup 6 0x27f20c7c03505d6063c0a643a783b607744cf83a7127e0e1c23589fb06b615a43b281dd03c223d40ed899f138607441f58eaf0162173c391862d0d9a27e417786b714ad1c8e0ed81dd133e173c3b281e111ea074440889f905de13cc0d681c1112a1d0c391481183b607744cf85cf0eca078447a81d107d61b1c349875d115a22c4459936d035a1c8c1718743137a217c35384e713e111ae49f83e70b92270c75781dd03c223d40ed881113f2199c33481f9136e11ac6778037006a279432489ac88d707842fb81df003e279c324846b260e01924f3c1e107c20fac0ef806d00ce0984548481183ba078447a81df1396190c4d6806d006a33ba3ebc7d7102214fa4f1c1e103b623ec1778a4093b3076c0ee8a4302c62762025c1db03ba012a49bc1db03ba077c49b8163128527863a881850291276e4fd816114c1251e0b085a914c524fe0ed81dd03be251c0b0893e93970fac32286cc9387076c0ee80b10bee0f8421d898912ea27fa4c4c1db03ba1cf4398806e92eb076c0ee872f0097012c522497383c207741f083eb056a0054052497186ba0d2a4b7c2f1056925b62d881a8874716c41d1496586f20c2a4b0c3770615257614381ea92b30d9c07f815a929b0b4411649458cbe1ab209ac1350bb2073a49cc6610909247e1b485c892370bec07049138942121a487c65f05ae0a0a484c87d279123c618f830a91bf003c20f489788ba090c437863710b31fd43e5483f88ce29ca41ec37f154520661bf86f8901f162428247ff85aa0b2415c47eb802a225a3e7c30b06ba0c323dcc4a309051e761f883590a091d5e32e84888e6b0cfc186463f8f3a1f3a2b5c009253913ee27485d3090d046630c88aa810b17dc2f9811909ea02142c544818c361194305864e885b07840ee83e10bee0fac25980a90c7e0ac2042c56b023210b423e8481010a17dc0ee81e109ea1cd43ab84fa8e6b1de405280110a4513ee28384bd0e6a33dc29a84fa8e6b12f427d81db03be14ac299813d068a349a042c11903c20774042877911fa10b423e808510b2120408c807100e61cd40008019001e1ee447884f5084e17cc2a983e703c2076c1f581df0d9609943448d8f1b2634bc65e8d5d046a14d40a2894e8f73109c27a85f303b6077c09d8139068a154239ac42d08fa021442c8481084e169c20f8425089e182c2398073084e12f41f381e103b60fac00f87b9085e08cc133881f0d964b146e38e270c6b0a340f540858ad60464216847d09021cd425e81e103b607740ef86350a5614d404280a519ee1f1e013813a810b109c0ed81df000204ec67b8d6b001211bc65c8453010918d631a8909084e23f4008800908de02142298cb50a1613ee219883d09f518d60f081dd014a34242198825107e18d427d850b19e51d5e08c873589ea203c03981190db21a24719463f83c2077400980a4890310b423e8481120e046423dc6d91cd110b60f081db0186009c01480c7056e080c2f388df090a122c08c81dd121e1fac3ff87350ef21c5c23d82850c7e276c2018817252e10c429a8d63085a1f1a39ac7ff121e046427a85e70be607840ed80c3004e154c1f5820311be1d5c1f3802904da11cc39a8913197a357422d85351031244e48786890fd51ffe48787eb03c2076c06180290406179c46f848509161d5c6fb87ff0e6a1a246cf47ff8bce333c0f081dd0ef21c5c23d8e371b9e0a144ed849a8fd7046427a85e70be607840ed80c3004e0fac10188df0eae0f9c014826d08e607742fb87ff0ef21fac2c747ff89ea17cc2a987ff122614d440c845b196201cc66349139c3201cc686481983c207740ef891b12de278c553807f0ac11fae08c84f50bce17cc0f081db0186009c2a983eb0406237c3ab83e7005209b423987eb1c6e37cc6658d6b0a6a116c11f8aa68fd7080c46f85e7090a122c08c89db080620643f586d31226246669180731c59244e0f081db03ba05e41b880c7056e11ec14282751c59243e46f875702321b6475149098db2393247ec6d91a5123c636c8e3291bf198432e883983c2076c1f583d9018e030c01482de810b021400147ff99ee01cc6b347578eae1ffa417c1db03be2ec452e81171311203e2f985f70b1d1ffe08c86d70db23b023f8c02701851d5e24283f7023213d41f381dd07c217dc0ef86191156181c19685210c1a18243f880eb08f609dc04f810b0ead1fc61f083eb056211ea3e3cd6b1796357a196c5f71156181c30484ba840707840ed92fe8233080c08c8071037f348c3688d28823306fc1968119037d02160f081dd010a245c03f89de8f7307840ef806500da003c236473580e2340c6868d1907ce076c0ee83eb196209b4239823f08b626ac0af8a0c8bcf07840ed853d80561344061432d8b12084e6df86d11b6d080e0df8213065a07840ee87170ef219841fb81db01d611ec15b82d105ae0a1413b853d091611f404f80c3253a00ac31f82031bee179c667420388de0a1410186b999de1b4467342038406384c3688e0a8407114c24d8ddd1bc237ac2018819100219bc3388735040514f60f081dd0ef201f405289070022002423780030a7a18fe6658dcb0c7a37ca29ec53d08a637dc2f3c63d1b9d168e97c81ea8a7b0f842fb843b07ce07740ef8cdf19de32fc65a83270a52339c39f831100c5144e229849b846a2f2a109c1bf03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a4026866501ae24343bf856911060f0c35e862d123d1786578804d0cee2dc40f0891503be25a446183e707d600cc01a8037152e2efc0f8938504dd044e17784f3022515b627988450e9d125e0ed81dd13f2058452f441783b607740be80b107ce125c49f804d03c2077c35f86450c8601b42b68417006a00ec48e456d83b607744d68161142513de01a835701ae062c0d6441799de33ac3aa8ce2878f195c99443c382fa0f0c5f3406f82fa076c0ee806e8787076c0ee89da874f05f40ed81dd172e28b40b189c886eb185c45543539b761b546df434d8cae257a123c4d70ead05f60ed81dd02fa084a122c3eb07b21a94364861d05bd06e61fc830d0c0e14141a081b8843f19642548486842b17dc1fb83f3096506f60ee81e10ef2077c2f3801f037a0194130846c83ab11bc00141bb8db229da026c1dd03b605f40268212831f1b5c6dd40bd817a1cdc3988a64817b105c51f404d817a05bc02640bd809a270c0f081db03a207741f085f707d624dc0c7899311f606ec05e89d906b607542f084f309ce290451c86c70d4e10ec34980b11442012c1d982e30726295a0eac04d126e02f44ec856906b606ec0ed81dd031e264c2ce81e111f6270c0e883eb0162170442f85ed11621a443db81d50d8e1a4c3ae83c70e8604ac51a80351022282a0eac04d126e02f44ec856903a2076c0ee818f132616740dd80b10b82217c452889311620d6c4e183e10bee08540ea86930eba1d6421d83c30e221d1c02542158de21c820eac1db03c2063c47d804d126e07744c980bd13b215a40dd859d03a202c42e08a4110be270c1f085f70876076c0ee80b10096075435b8eb682571edc3488722817b06ec0ed818f009a07741a680bd025607962e080b08377076c0c783e10bee1d9410f40bd83b6063c0ee804d126e270c1f385630abe159c51d8a3d146a02c40dd85c9042a278c0ed8a41069a078447d85f307c20fac1ec81df0c5a1924505803506ae035c3c8877f03ca220c12282470d76083c0f186930d2e1a545108a3905be10d405e84df0cc21be424382b519de027c03241bb83b6078447d81dd132617dc03e8089037628da10ac3eb04290d360ed81e111f60fac27984f1148228d410ac6430d9904ae02681db03ba063c4c9859d03c223ec49b81d107d6217c3e285ed114a1f9498e86910f6e04ac52086cd1396190c5058a3505d60d5c3a1412b809a076c0ee818f132616740f088fb126e270c1f383e10bee1ad417782150876172422b804b0c5a18643ba86670cd228dc0fa834d147604ac514835312221d0c03e81bb146904ae0ed81dd13260e4c0f088fb07ce0f841ba807d0256035c0718035064e07c4505437587c217dc1f582b5097618340f884090c9d0d360ed81e111f607744c983e107d6039c37684f7145201f415a81e303e2282c01a8357048d08560ed81dd13260f842fb8215043f10ec522418f82d601360ed81dd031e28fc44a81dd031e27540ed8a3f07d60d345f286c706ea01341c985a90d26077c4b4821f17ce15a41ad856d03c224544e181d10162173c3ae88b11166217c0d684e705c62f3c3538b2c869b077c0c78969043e2f9c2b681dd13aa078448a81db147e07441f085f710060176177856906b60e4c02e81b503660f443bf834d13c101761c985a909e60bbc2b4835b038217b40d886910ea2061402e421f8ada063c0ef896903ba27540f0891503b628fc4e183e703a20f842fb83a706ae2a5c4e58be5016213cc21d845706e601343778bbf0b52159c10f456d831e076c51f81dd07c217dc3b28802874f063c456885d074e077c4b481dd13aa078448a81db147e270c1f381d107c217dc1f583d1270615b43bf85cb0bd607945df85e9152e00d421d85c9009a18b432185a90eea091c5f281e309e619a406b8af100fa0ad22f4c18f115a21741d385e8915b076c51f81dd112b0ed4058485d83ba063c4ea81db147e0f842fb8393100710ec02645e983be25a40ee89d503c224540e883d10b960dcc5df45cb869a1dfc2b38742874f078448a82eb05de2a5c4e58be4831f270c0f081db03a2077449f83a702c20e14480818f0bbe17a42b38569149629840db80b1078a11ac0d682eb05de284c4088a5e88d7076c1ab837314250f161f388b30eb61bbc22b41b783b607742e5418f83b60e9c0b089c303ba06dc50980b1127e0d5c0f081db02c224041758035070a07441f587630752063c0d683d1030a22cc3bf80d70bc213cc3ae8a5f0d261b1a0dbc1db074e05840f08901127e270c0e881dd07c217dc23581b7078a0d3c1ad8a3114c2272c52f84f30162280c377870114b6171c3ad88b110be10ec4a341b783b607740db85cb875202c21bac3e10bee10ea0dbc3a702c211ac0f081db1202270c0e881dd07c217dc1f581b705c60bbc5118a5f0d8e204434986a71496295405884f10b9610ec3ae894710b906de1d3816108d607840ed8901070a24fc0e8856d07a21e4c3bf8743149606dc1b98a60836f0e9c0b081db127e078448081d108d60e142b6879307a21dfc3a18a4b1022297c0db8803035a229c1f085f708760e9c1c281611386076c0ee83e107d6251c53187750e8e1ba43348a2b03ea07c4158827106e920461f586470d991d0e01b84f10e4705340c280d688d7076c3b4876714be272c53043a783ba0f842fb83a70876) (q (ReplayFast.packedGroup 6 0x35c4e9867d029205ac025414d82d207840ee88ef126e0d6c2b4866507ce0f841f5867f00960ff44e081f1064e038c0a68033006e09bc32389d081af07840ee88ef05ce022c06b849d006600dc1fd89d10c8e11d20a4c1690cca0774340867d13721d24025412b80ba05f4073816303ba07844778097126e0d6c3b3804d03b613b44e9868113620b9c05883b5029204aa0a5c04d02fa01740b1816903c2077447785c3012e24dc1ad85690ece076c0e8816109da274c33e804b029605ae39780b08297058c0ee81e111de074449b85c302d2058427689d30cfa012c34089b9006a0bac332812b0e9206c44508793029505a60ee859b0b32012c33e89d282c300d417581478bda1a4406a412b83c20774477866503a2179427689d30d0219f44dc804b035a229c3a440e7812e05f402e893706b615a402681e103b607742fb88fb132616740958a0b006a02c4073814909da13cc51b8a410d0207d41c780871a521f8c3da84af0ade28ea095c1db03c223ec0be804d03ba04ac4f182e703ea1a0451b84ed01cd04ae02e81db03ba264c2ce81e111f6025c0be893706b615a43b3804d0cca074405885c1025628d40a3814901ce13b427984e7146e290451c86810cfa18c40fa804b14420e3c3a483b31559039e0be805d03b6077405881490b82264c2ce8097126e15a43b3804d0cca07441f085f710be2294073414987c217dc1f78974828f076c0f088fb03a218b43238146825700dc278812b0bd9051e2b68a4081cf1dd405ec3ef0095025e02e817d009a19941f381e103b607440ee81df012e058c2ce816711f6250c52180e706e617244138a350c5a02f452085670ed21d3c44181e510bd039e02e817d012e058c0ed8167141605f402e809702ce077c0ed81631286078447d803505d6290c45c804d0cca0f9c0ee84570b92186405e80e701ae01f4043808903ea28dc33c832c81cf076c0f088fb07ce172405e862d03be250c01a82eb06ae17dc3c8877f0f26203444187af0d7a28ec5208643146a159c23187e7029902f627984f11482190c51a409782fa017404b81db03ba05ac4c9409780ba05bc0be406f88e609b4137862914d901760ee805d13aa05f40ed8169133d01760be805d00de02f40db8096817b07840ed817d00ba0584480804d03ba1da43b2849714c619f433f8a4f0152022464f406f83c2076c0be805d02c224041778497009a077417381f50d02293c044867f00de19ec33a82e3144622ec05e8d2905860914303409783b605f402e8161070a24fc0e881dd07c217dc04b85df0ad2159c1e18a4b08d602c40d683c507de262204bc1db02fa01740b0893f009a19940ee8097069e0d6c51883c301620e2c037894713121dd4452889b26b6039c2e3856514b5039e0f081db02fa01740b0890103a2217c279875b092e1bbc20b409783a201741c2938301ce06b44538799267607840ed817d02c22404026866503ba025c06985dd010e02240fa81f90d0a01bc05e874881cf07840ed817d00ba05844808385009a19940ee84ed09e607e424b867d0d0201bc0fa80870329025e3cc81c126760634069405d83be25a40cb83c30ece078448a81db147e05f40e883e10bee025c5f2805d028d025e0ed8a3f02fa077444a819707861d9c0a480e70316078448a804d0cca07440ee81b3035a025c4538af1010e348c054867d00de16a43a541b383be25a40cb83c30ad21d9c073818b03c224540ed8a3f02fa013433281d103ba0b9c578838b0d0201bc5e380b10b521d2c27685cf100d065e0a480e70316078448a81df12d205f4026866507ce07444568cad0b9218b40898be5104e190c54b806d006a339a0a4c1df12d20d6c1e18357152e0f341f383e10bee209c5f283ef072601ba073c3e10bee039c0a3c3ef17d1039e0f0891501ce2bc404382e703be25a40ed8a3f02fa16a40cb83c30ad20d6c0a480e3106e06c40a34149832e0f0c3738bd90dd22dc40ef896906b605240f0891501ce2bc404382e7031605f4026866507ce0f842fb83270a52078c2048291177e172c3f9419783c224540738af105ce0e4c5f287650316077c4b4817d07ce07442e488ad104e190c54b8bbf06ae172c1e8414983c224540738af105ce0e4c5f2808703be25a41f381dd178e02a40a483c30b92209c3218561152d05260f0891509da039c578808705ce062c0ef896903b628fc0be83e707c217dc37486e70ad20d6c5b88bd90292038c193852903c60fec9b041498b521d9441b81b51085039e0c581e1122a077c4b481db147e05f402683e707c20e2c03787650b52025c1e682eb05de2a5c5f288270d020f0c5e386e90ad213b40448b7103e20c9c071819710861ef40d987930291025e1c5806f03c22454026839317ca1a045e384ed0112025c99d80d2812f078448a804d071601bc1c98be50d022f1c04486750cf61d940c581df12d2230c1f381d107c217dc1f587bf012e244407180e716e20c9c5ec829d03e207f415585290a4a341454b842103720d5c2608d030f320af459643938b521d940f0891503be25a40ed8a3f02fa013433283e703a2077402e84f307861724456862d0e9e220c4428ba50efe13dc54b8373177e02c42b385cf0fbd0e2e1f085f707dd062e0be804d07920f2c1c7818b0716061c1c98af116e22fa433f8be50bc2078448a84f303be) (ReplayFast.packedGroup 6 0x1da684786d12119014602882088ecf48cc368922e8ecb12f424589388ebb449c30692228eb717ec2a7870a8eb305144bc43858bf60e1430a47578d9e3d0a3a8c45d0ec11d3e8ee860923ad1d2e03c8077238d1d2642c89a48e8f1364169454d8a9a13649d34743889e222a39ec0d901490e161c282ea8beb136c16d886700c217d4062406189b60b6c43380c500c2112239bc4d10bce22220d2c1a502191cbe2bd80c88e47116c0a2823f00851c8611f82168e37167489546f58e1a1cac38246f18776073a321c6430c16183c93046e1a46a182c8f842c58dc21844304914481eb03d416246eda126182484846e9a33a18248cc46e788a212c2370d14b0c1a498235ed04f0c12412a35dd2350c1248ea353d01300e23d7a352d13d0c1a492234ac6091ff51a162ed81ce8cff436c30490e08c674924304924e8b4708dc2d186328cfb0a349db467785fa1b3233ac50b0a123daa338cf750c1e3dea337c49512f919ae13682048cd31b4482445e588a61792333c42f019a25f2324c70f0c7119162d880aa8c87481430491fe8c7f08dc2fe87d10fba18be0f5832d0c6517d617f85de8bdb036405145eb861e07b22f4c5fd0bf60b4418a81b70e3624822f2c78f0edd17862288efc8bbf08b4118835f04dd177621785f51349172e0338065089e08cc5e543c3878619ba2b7c56f0f95171e31f87288b87488c30492268b83114c37945a988a6142c261459d8da644c22cdc453085d0b9622d82e509e1166636991088b2f17bc26f45958622144407888d5080d164e0ab80648ae34884368921e8adf1e1c27843cd848613c41e687288adb0afc2298b948ad3114c3f445678daa47ea27dc4fb24bd158636890468aa71b4492a44fb8da2496a27bc343062913ce121814508ba044c3b9804289e3116c1218760899f0f040e744cd88a2130e20293450961130622892c5255a1f840f5897d0cd618da258c5350861127619a8230892f17bc2a9446d8146029c2dd81a888d74e242a9446389620b4a21ec5d315910e16018816b04ae13ac11785650709105e0cc810a881717f41bd830d077a0a0a204c377073a0a021fec489090a17442d6858e87db06642c842c188ba090c16043d183ba078405143cd8f121f421e5c4850ba6163a1e4c39d072a1be21e2c1ef0ce20f0e40087cc8767004425881a3834602aa1d8c175074d0eb6266854108990ea61db83b90ed50e9e1cc81a887270e6c1f7439186b212221c7c5ef0a510e361b08156870f14041c385048717077c0ee8108870b10d41c284350caa1a9c36343878b5614a21c2c2f70ca90ab62d7832a854b0ab415282b887072b0432a4373899e1224484848486b70d0c18443578b5616cc243435188a210c2196c28510e10c663ce848885df101c9a2843285d70094234844a85970dfc18542bd8a9e00bc225429188a608d4160426b894e0b4a134c87d09110916996810884030a54165827e81e7196c07941fd876e26320fcc001100904ae308812a837b00340de41f580220fb20f8c35f1295079625084fa8373246c2b841b7805225320dac659122506ce13583e504d106c60088318835b195c205419785e2130a0cac60d0dc106361bf818083170fe443b417d8cc2121a025c611009504d61df813482df00bc1a8416d8c521e5a0b5c61b11fd05a6308899082cf18a442441618cda231a0a6c36f0b91052e307843c8293198414141478c262b1a095c65b053a081c106800d04fe24f4184411388ba1012073c3f526a5035e4d9830881ab0e5419340bd86ee1ffa058c5950bde164a04bc39707ae0dec157406f8a7610c202ec345061101362d783ee8097004c1558208806b076c0ee817d0162025c0be805d006a059c0ed81df03ba05b4497835b0ad207844758767009a19940e8873d0b820ea402589a30b360e1c3a488a5114e217c0d684ed09e60b9c4cb89a10d0207d2025c035075201742e0873d012e05f40b381db03be07740b6892f06b607844758767009a19940e8804b0b32165c4cb899b0cfa1a144d081f505de0e0c08981ad0c5a18bc45989950eba1d6c20486950dea11b44cc84351339012e026817d00ba00d40b3816d00960ea42e0873d012e076c0ef81dd125e15a43b381d10f4e4d6c416404b83ba07840ed88eb09da13cc4cb867d134100d604b817d00ba24dc2b48767009a07840e881dd01ce170c0b188ef01ae275c17784f3017a26c401a81470b361664025868513a500d60ee805d02fa039c0b180bd1362078447780d713ae22dc2e18097126e15a43b3804d0cca0f9c0e883eb006600d401b89a913a2035402586770d0a274c2cc856d0c5a01ba06ac05d02fa039c0b181dd126e07844778035135200cc05e89b101ae275c27982ef0b86025c1ad85690ece013433283e703a20fac2cd856d0bda035431681ad04de0e340f889c0817b05f402e80bd0b360e2c02540bd83c2077402e817d01ce058c47780d713ae13cc177893707c217dc09580bc81ab025c0be805d126e15a40f081dd01ce058c47780d713ae13cc3b385c303a217b4348804d0cca15b4316816113520bbc1d883ad01aa26ec1d38033127904ae04b856903a21d9c1ad817d03b607741c882010161035e0ee805d02fa039c0b185c3012e24dc2b48767009a19940ed81d102d2052c4d4812b0bda1f7c42f86910f6e204c452814d1362))) (q (ReplayFast.packedGroup 6 0xfdc2168085006a09dc0f081db13ba4a722e5cde50da24d1a24dc1e103b61fc2216c47d010a10b223ec19107f617dc3af84b2885b06441fd85f711520a14245842c888736fc36c8da6885b14c425e81e103b6179c36586b9085a17946fb442d885a17946e7442d8936114c73086d11cd1080e121823f1b8506f668c84931a19064604f85f707f612d41f083eb056619e415781db03ba211423e817b0c8214a428189190da6236209bc6250c0d03ae1fb929c813f0644155809f07f606f4216409f832220e41fd82ab085a172c10a809f050a122c2fb80eb12ea04dc46141ff806a17cc0ed83e107b2080a09bc3fb055610b42f983e107b216241c0830b061a07fc0038607070e04dc38184430ab125d6320819081d70fec21680eb09ae2116042848881d70fec21685e70be607840ed85f707d60f6416f835501d600d41f183710c82148c46c899b133a25d415f8df7108a330c2d48d62933b39746718d530b5236024cdc3e707c20fac1ec8e19198e359c2d48d3a92eb09d43f6877700ee32f43b78d9e91b3388403b8da690730fec0c882ab085a027c40146839cca1b3c73045cb8be6076c1f083d908fe00d4101c3e30701064604f819109160f841f582b1095219e4341868111b106461fd85f708ee12cc25a829f0cf21a0c0c880e703c2076c2e5800504060b6c060420388ee17cc10145cb81ce11dc2f986070c46080e26f8838832317dc1fd8477096a12cc14f82ab050a122c0f081db0322080c061802b133a25d20c8c48b0bee0fec23b84b3096a0aac14f809f13360a1426d807b1b8e172c0c8499d80f606424cdc4770be607840ed83eb07b20b7c4ccc0c1018e00ac26f497580f6371a0c8c3e707c20fac1ec8cc71bde064424d45cb850a172a46cc2851ba623642e5c01f03c2077c2e548d99ba625d40738cd307f611bc7288453179608cc12188d91ce125d66698dd307ce0fac1328dfb0936113c22e84531ce225d472849978a3e0b4a3d8c02f0f61201e3068806932b0be4136499388ce119413649918b661492463c15b118d263618d8308844b089418449898b6e0e9a4bcc45127d925d630d864e9177006c45d86f7041925c628285d70ab125a63138343045d25862ac8386844700041118204845f08bc179823092bf094416684ea92b30bfc070494d8c1a2ea22dac5b505a50e861d083ee827f009c09f494b804204e24a3c61104112516179806492870edc1a5493f92260c2a49bc321061524be1bf81590616011c1404925853609f248ec29304b2082248ac5b70a4910ae314842a8f4b1e9408f4105860a140c082817e92270e7c3c14911873e20aa388c71108ba13123b8c3610ee1068e1e882d304d6068a486c2bf042d014600080508d83195c36085b891330b3444c44098bfa10244b0490986720c7418448ff8f121ddc02184050286043e283810e8ea321e411f93c10ea10426084810f0b6e06aa47dd23311eb1b4c92248ef8c36181a3b9c5110ee523ae11a92fa839f0cec1a081ce91cb0cd43b648d58cc20b3e1bd82ce918f00b409c48c38a52140a45dc01b272922e628285450a860d2a1c8c357072121ce32d8872916f198413f48b386360ce4184413d8a1a152c1a2805d0552256409e48ad915a02c2329c335005a22bc18442c7858e194a458c30d12e20c2a274c4bd09d122be19b8367027122b62c785ad1271229e0bc83bf0619194e12486528d0b030434280c4914b0ad432d8282912b16dc0d446538526225430085fd0ca5228601683410455226e1bf827c912b0a4c163827e91271e1411a88e50085065e127860d0416081c000819714b1222605980a4910b051407848838d161a1c1d2877a8633180418c848690ef16ac4484871884a21f4281485f8ba60b4a3ddd3790f76108242ec4a30841188636c900e865b08d44c2832d042d089e22982268beb18842fa46bf8c521afa215c023085513de31384f68a9b00ac2a641e58cb20792425c00f10950bae30d82ea857b189415e42e1805a0b82424c00901b2007c034484583be07740858d3490870fdc95c4837833205e2416c3f7000d0186018862900c1209e02985de902b12ec2414813846e1ef233bc5fd0bf60b5c26b827f0cee2512329c207115e08222f4c0290ca617a2408c3f514d11afe01886be901b196c490480784c22016006820a84d3134401582688d7f05ac234825700161afa401c3f71181025626880948e6f00ac39b47f3a20a1cfc884466788a218bc98187770ccd1f2614287c88fcf114411b89248fcb1f94882866122591f9632d865921fd1f8e32883010d8d1f7e26b81ac8fb3196432e86c68c5f1f443ee862e8f8b18642724791a58a17aa35fc22d016e01a2030c4db00c211d422445f58bea1afc3c847bf828a048a3ded3d303d51dd63ba86d90dae47aa3dbd0ed0dae1dfa1e1c3c303d51ed636991c68cdb0a347fc462f846e18ba134c269274d10ae336842a84d3179c2688269120d1dce22e823f02261dcc3b047af8db21b4c82c47a7853608323cec8150ff51e6636c91548f2f48cc36a92308e2b09ac1698581090510ae3ec842b049a1c54117820b05e20ef44d982b88f27136c0b5479189b60b6c35743738cba0dca2b0c56120911e3e8c986cf2321154e2a992588eff435436a90d68eeb474436a91d28ed7474c36891ce89f713ec36786d524b9) (q (ReplayFast.packedGroup 6 0x391a0ffc07303b607740ff808500ee05ec67d41ff84e202140ff4455997e179c1478dce888300d42f981db03ba17dc0bc858e8717196434742e182fa0e0211ec72d161107560f081dd08f1039600484591371018e00180631b09027e00083d080c7000c1f381e103ba0f84031844119ee075404f8717014a0f44193819101ca35aa04fc0630006110467b809f03ab0f9c1f086fe813f000c0f081dd013e08f46b541d1810a267a0c7c01b031e20e2072c63b08a902263048aee80c7074400181d50bee018c03e838b1a5a14a404480e5096a0b841da847a81cb07740ef8b7b13d603944bb447b800611563698d7485c3000c03180711ab9022600181d51ad60744031838b1a5a17dc29482e103ba0f841ec848f092a02240458d711afa27144da83111abe0a743698d75076a4c8a1c5c0031ad607840ed838b0002002c0618cb9097a11542478d710bce15a46b644558006101c40b92970b3635b42f380751ae1074600181d51ad607740ef85070a2204346964063800607546b581e103ba33dc0e88d2d06aa357c18880630bce35b422a8479814a11660c883d088ab000c67b8d6b00120a3c65c435583c207740098717013d018e0018d7103aa074469685f70a5207741f081df1b160fbc031873f1afa1d7c00181691abe07840ed86cb053e358c1e8800908f232e20eac00303c207740ea8d2d088233dc00a8355014a0f446af848b095e0a141888d7d1b161cfc1e2444180061b4c6ba807500e235c46ae83b58b12267a1aac1dd03c21de438b883885c307840ee81df121623cc07288e2847b1de441c41d580320e2a0e8c011071507060f081dd07c20fac30787790569063e14e8946831301c46d141878a3a14020b7c0031aba14ec6dd4163810a00d201bc5f303c2076c06189b70181000e01b81db03be000c1a2813d129600e64de8cd6800700dc001844f135a1a2401c8dbb19d61fc4004803b80e2349a01cc0370006113c4d686890daa33bc3f880091a521b540388dbe806f000c17089ad0d1217cc0f081db03ba17dc0ef81871b2600dc01c803b0312236c46e816f031e058c6fb86b111ce114c6818df30ef2164201bc2e1030e00dc23e818f80060b840b7863b038100de00183eb05c20f9c019818f04ca07544d68689030e364c3588d0303a200dc1aa41d18006075417089ad0d12364c2f981e103b607742fb81df1282058c4a8858f0b2205bc3bc81c19bee114c6f9418f85c226b434481871b2607840ee871700e2340a0c3c187031e26b4344816f0381063e0c389ad0d12063c0e0c8451b3d063e4d686891b4e000c22782bd031d061e019800303b6077c0c3816f031207440ea81c1006e11ea0eac1e103ba077c4768037126107460ed802f02de0fd417089ad0d1217cc1f381e10bee0fac132826d0c3618342c780350c0e09ec06041c1830e05bc0c481db03be00bc09c803305c226b434485f307ce07842fb83eb0382057c47b826504da078c320861b0c1a163c01a8901060a23e427280e51a8a15cc4e441c183c2076c0ef815f11b9062600189ad0d1217cc0f081db03ba17dc0ef80390076236c46e81630b1e239a0c3c003135a1a242f981e103b607742fb81df0882075401c823d007608fc11c88db11ba058c473858f11d2173c1da81871b9e1c5c32089a2830f1d8c00181d108a6116422a81871376076c09e8d3d1ab6270c3aa8d58830f06240c381c083ab0fac17083e70066126c13289ad03c2077438b884503a9126e1aa800303b607740ef8037126211ee0af8940888300cc00182e107ce07741f581df03c608d4132808506aa00dc498816512a10d5604281e103ba23b40b28904842b4f0c10c41d580e23432001c1d5005e0fd40018355000d07562c68003842a00cc33c8003088211ec1fc92a100fa00540ea447b8be6076c0ef87c68883076c09e847b1ca9000e03e81db03be0fd4017813b000e000c21a849a842b19e42208215000200244548975199d1106220858d8cf234344d6868900e2367a220c84d06ab076c0ef802f027605bc1fa89ad03c217dc24d8355086a110400185e70b1a09dc13d808d0c0e106425a497582de25d210ac9ad03c2077405283d1053e085400392d5005e333a4ddc6410c76372a33cc84505c226ec33c484583b6077c42249c99bae19046a349c3935a18ec6a98d4b1383197c1ba4845804e04ec29581db03be009c422832902711f1e2a887c6937b1b6467749bb804e22a24dcc1e103ba002405249b785ae137a4d8cd9f134735040c28d0c8407268c1018e02933b37dc4ce8cc2935b02144d4c03503b60f640ee83e102f60e024d1c235047e3762422c02703c2076c1aa884501852686307868e851f109c147409f83c207741e8809f01490a3e237828e8fe307840ef87f0922f000c046c1e103ba02344ef8917010e2bda4cfc1db03ba05ea31dc1dd03be147431d45bf894216fa455c61d1155267622d8e0288f30f9c0ee83eb03be083c11a826508f1266e11a82168e271194389458d8be6076c0ee85f70b1a00d2454c1db03be22a24bacceb0dae335a48cc5350a763a3a46cccd3028a351235cc6230d7122a61a28138908b0adc585483983b60774042817b06611fc601080668ebf01ec6b346b98cae29b233cce0f0d9e382a2c6c1790b1911f66ff86d31c1510b62f985f70b2207fa0c8c19108fa) (ReplayFast.packedGroup 6 0xc428419180061bda0c7c003112106260018820830b000c42d40f3800603ca023c003008d05be00183da82cf000c1ac416580060bb20b1c00305a5057600182b882b74424368910c81f3000c2fd93a70ba6223428040d18006128430785a7083a000423281e506e606d416985af0d0e1a3c056c2fd0d91027e1a2830c8133026448d408583922aea035c3450551018e1b0815a8077000c00784670a92111c225803b03260fc442f400383a2000a02dc525084900ee2fd8437084100e630980ac806f104428040358c1e03e2001c03500b61a0c01a83530be617dc01c8591006a000c02d85590a0a018c48c80370072016c2f985f70b2200d4001855907b21414031891906620f9c0f081db03ba077c365834b02ca07ec4e6403787b217cc2fb80390b220cc401a800300b6156403183e703c2076c0ef898714b6045c01b8bac807300d401c81e103ba1de4035803b1b7501ae36a86cf1d79019e00780ea80b7058c01c83f300b6184c04286070036077c0f0884b006a0f9c2fb83eb00ce082422b806b132609b40a3864b0fb219cc36384b90cbe10b2042c03900b6006c1f381df03c2212c31483eb0c3609b41f981dd0bee179c0c788390e2e12e4003843f028d01ae02d803100d600e2033c3e107b209e41c0405b83be00e40f0884b006a000c2f983e707d6019c2aa808504ca016c068809f00c5021604281e103b61b2a02dc5f3000615540ef803903c2212c1f383eb07b20d2c132805b01a30344305846502b903461018cdb197e08dc661408580ce021202dc06303b6077c02d409f813e047408d8df0813f018c0ed81df129e045c508408587c20f641c0844080cf00e431d83e707c20c9c0f0803500060f9c0ed83e107b20c2c1848381006f1b2c1a5403580720fcc1f083d900ce00d422083812656034401c83f300ce0f641f0803508820e049958625088601e4038808502de0f641f0838102ce00dc6888277013d05be01c81e103ba1de447e408580720f9c0f081dd07c20fac1ec8e6d0ef229e201ac06700720f9c1f083d90c76021401a8505070205bc3818309064e0f641f08035070207840ee8717037e01c4109416f806a00e41f9932b01a3181c272827b02cd023630f9368810f128432c868680cf00e41f381e103ba0f84309860b010e03440338779031218ec193830906b60ca400f8191030a05bc0388d9280cf17cc2fb8591031200e4309860b010e0344000860f07ce07840ee83e10c76140c2828327082a103c2a3830906b602944b98067065206440c2808d02de26720c4c0390c16021c1f385c90bf6000c1f083eb07b200ac2358704810f00e41f981891146021a0c4c03907e600541e884010311021e01c860b07ce184c1f583e1064e0c241a1826706520f6403181e103ba077c043884b032206140b78dc31c164ce466186b10622051449a416f87c200e430983e707d60f640b785ca830b00e430583e70c260fac13383e10bee183c21d81dd1d3a3a5c7518dab19b6352c39f8203030a26ba0b7c0390c260f9c1f083270c1e018c0ef8813046e0a340b78d4f1d5205141888948832300e430583e70c260fac13383e1064e018c0ef81ba810f0f841ec8087006a0e040c881a2837733cc68c8d0319fe348c6588311046e05144a441a3807200dc17084191059064601c83f30a06106c00340878072182c30985fd00c617cc1f381e103ba0f842fb83d90b22163c3bc81c10c760c9c185830906b60e04194882d04fe003c20c841b0826245c15b84850a0212f42f3852b133a2c9c68689b1199e35040a2808682df32c41468cde82cf17cc0f081db1331019e0f081df00da0344033403983a200e20aec61b000617cc1f383eb08ae155432882eb02ce0992072c00d1299022e304865907ee017a01cc08b08b205742458063000617cc1f381e103b617dc1ec80850072039425d8cfb0cb201cc2f384891b2e367c25e84d70d9636cc6df84931b5618243e285591b760d2c0b78755105d039601c808b02ba11640c8848b00c617cc0d180e506aa34bc65e8d8f028a16546db403988b201c404581bd01ca05740c883d106aa11540dd85e701c602142fb85290a0600e422c815d0916018c0a2828f0b2a39820dec07700e202140458d050bce14c469484bd0bee057425d808b08b2122c0de41bb80ee01c4042808b02ba11640c8848b0be617dc0dd81a3097634142f385311a5212f40dec1bd0c121f1436a8d26834700440d141bb8116057422c819119e603941e885e7196a0a3c6a0408b8376021404541bb8bee07542f98591118617cc2fb859103fe075422c806303be148c0dd8e7f1a8a368c73688d90aea142c4c141bb87ce0f841f583d900f206ec6df41d58bee057425a8459002207520ffc5f702ba12d40728458811705742f981db0bee0f8c25a408783c207740ef80871266022c46d418983c20774052408783ba077c49d81e103be255c04388e082fb4b7c2f5415d8be607840ed81dd0bee11640c4817d02ba11e441c8591006a08a403c8d1082fb07fc23d83b508f607fc6cb808502f911ee0c4845903b60774042817b010a00d40f081db03ba0cc467d82298152075413b89dc831311e41148075031108a623c807d0d1208a21dac689076a38cc36c8e2088f3021423c42e18be60f842fb83d90882163c170447982fa26a222cce4d0da2)))) (q (q (ReplayFast.packedGroup 6 0x8741c143bb877603024a3c19f09651f8e3f1864a880300c41ad8343080124ae11a847890131b0c404491d8b5a145c2c8426585e60874132490585e20bd423647db82461f6c10d41418b5605023cdc79b061523c612181ec91b7197c46d424986be0922453c37d114d080e30982028beb00a42fa48d986ca2412438c01110e11906369864089c700a4271442b801a10aa170c02105c1034632c80d0810f183c043403b804a00ea046c3f701192266014889890bb005442e48c5801a2472399c37711e1169e26d88d887370e6c462413b8b5a04ea1c9c5af0725153630e8732885b18942a642018cbe08020a3c4af055605a401c801b0c26169c0a3892b0d1a1a3c32b842c928305740ea825b0071079e22d823f03ce227a451c3f3114524ee38684970bb2058a49ac66101f924ce86086d1217924c61468984925f0a247a3430386061b1a496d0030d9e400248cc3030d91245e3698ff68a6f0f7c16f4391872214dc8bf8535232514de29b853b22f5242e1dc8046920b0be49ba490190b63cac11b8f0a888b18942a38444831f16140b14185830a127c0c781670a6123f61a2854b11ed23e61ad83430c4e100247bc3090e121c3430c891e91e717442ac48ef86fe056421d82808aeb0d142ba48ed868200b40e1865303360c341be815d09c60b3417f80c08337066c1bc817891d3002c05048e78c1e12840f288e283bb00ac0ee48e384da1d32470c15d03aa096410248dd86fe11ea46dc2d704fe026406248d9805629fa466c01f01b21a1245dc81d25be205c94388a98432224656a81ec911b11444d2487d8b821f4c394473985e60ef410e82de80df14ec0a2845b0e7201ba43bc0310c5208b22c3c5870f7121c60cc80a2821f1e1496292ad0086050c08744cf8186133c062486387f20f1a42fc6d92239216e77a9113047e43c242cc3bf02b9214611a82371e3911661218459110d213601683411081212e40b929725091e963d28aa2908b08dc23c484188020c2241cc26706a9062e2c185ef0316120c32c84ba902b160c2f7843d0a0a19642eb88148e5718243954231845e08c44d983ea905f182c1aa48218c1a005c0c84499833212623ffc495051a218c20343db87ca115c30085fd07b60c0432847f18a9200bc03147838f063c9a3ecc5050a061f1e2a087bb8a32058a3dbc0190c261e96191879b83220c221d1c0a50746029a3c1c6d11e451dfe3678f228ec7114422ac45506a11d7e184891f0e151d2622a84308e8f4b7425185fd09091c669e3805707321e0a38ac44309091c0e01381d28c93192438546b18f660aca341c32300b90a8634185eb06461ac41858309048a0edc0c8839905d217ec3088249058e081411682a127211bfe78386f78da23c0a358c32311910e2e254838a8d130edc1df81788447075411146879e6a1b44799468386460d6a33cc8b303a919ce0ae81d50c8f096c1044249869609240ae46418db21b5c93b463b8c76484c36c91f88c771b4436991fc8bef47bc36891ec8be723c40ae45eb866a26322f3c31b008d17862ea858f016202fc2d684848b9f2424011835b0c4e0d0c4b4830d07d608c22e5c0010b9318942a385b58a0a1656280858da74e174c2d581628aeb189438642978cb60a5a296c60b05d625ac296816b0b66059a2b9c3f511dd06461db820d04160d7c0c8456988b61d82291c3f312a5138e166822a871b055c1c693a4847712bc11d447b861611ec18644b98afa058a25ac5890946127c28e816309361764407449b830205ec1cc883a891f12543b7447d843e16942e980150c1e1c9c0b1447b86ba052437c889d008d079e0f3804288f34f4c0f643c5892a0a341e2446ba00618247fe446388ba090c0f6845990b218e222ac52b152a1012226c453046a4d0a066d3030eee10bc0668402809f21e426287dd0dd6013a221c0010885099e2c482670a0911062a48440889715fc4fb40f981f214120d3c1a70215099e2fe858904cd07a622881e90cdd110e0cc88888883141401780f8887f14042be8166887b1414133c2670a0510ee18587cf008d0dbe271841b06dd10e600080aa886f1464281442d8602191c364441b804e28121b7c36f2659104e20d841323760a347df441ba2463e6c14590fc883346e48dd86b72379104e14482871fb910462a18504880308c411789b3061a0fae1ca83b902b90f9e146849107c31adc1e1410f800207b4202830f021d0f6e2fe860111990f661218749110d0f4621c8472876b0cbc29d812287533bdc2f08ef48723419c836853320d10dce9ee81ee86b31b4c88043558032147413d416d8ba611320a0c16d0277174c0b140638276018c0a04353804e070c09d4331910a05143d2879a82ef04f42a5809f02ee141218cc07b00e63ec2176c5d50bb21412092c21b0fb60492170c14f02750956128825502b909de2eb827685a7140421e850485731edc36c877e854b114c261427b84f61402151d2f3042d0a3e186830907520e540ae4003800624ba13dc00310e109de00187ba84db000c4cb426b800616d2133c003072108a600183188427000c43b4203800622ea0ffc00308c507f6001871483f7000c42041e180061d1a0efc00304d50776001837283b7000c15240bd800602f20eac0031259074600181fc8383000c15141bf80061ffa0dec00310f906ee00187188347) (q (ReplayFast.packedGroup 6 0x264c2c743578bfa1d4c26f8357087e140a1abc35702c50b2616482d5008e0fac140452785da1bc2271c055037103760ae81bf01b9131609480c081bb007c06e868488c7007c3424263a6d6098a1c2c6d11fe90b0636a900c821f043c2a6804f0cca24442ff87ad001e1852150c0771f25043e0278665122217fc3d6800f070a043a134cfcb045f1b547e6421d9f4e1b547d4410f85b617fc3d6800f009e19944888615004626341a1810f029b05343678916829b19c4806410f804626341a1810f14060872087c5ff0f5a003ca088023131a0d0c4d18055070e156417685d7018503e600b82a0809f1d942ff85fb0bfa29b402780f90da23ea207cc04f0bfe17f42fd900114da3e92027c10f04d219fc02784e3045e3edc26286211fea03e42a380250a023b54283811281e301dc7e4404f809e1f9c02787650c1e043c134862d0cfe05341178fad0bf64c9407c85cb0a8e0094280867b01e21c2c49540f1861e0c44184830b1ec20ce412281751599013e08782690c5a1d9433f814d045e109c369804f08c63de407c8547004a140476285070581013e08782690eca19fc369860f0dda08dc0278643004a03e4078872910223d9a078c02501f21bb4262823703c617ec3e587d1250e1e7c53a8329061a0c241ca830f10223d9c29383270a221bcc078939706ca113c08b844900da02d4507404f898a013c36e81128c871b4c37682370c5a17ec76885470c861f2c9438a750e170ca43af464383da0c3c184872b0c851bb61178fb3005603e2262c817103a4a1c96f8237112229d2231c6ef1ee60d144cb417d898a18e4194886b02fa0c22027c45d009e118a373c6cf1fd119fe33a89a9201919d636786718daa403a160c45d009e0b0225cc30b08d70c34458835d06a30f4c193432d8b0612e20a6c34502990696190851b034909a613483510da60cb21a8c269021e00ac07c86cf08d5043e376867f0dda0d4438589b1021e1d6c4d186710a6a19d41a190030c1e3f5a33ac98d0612008c187867b099b23c404dc09b113d043e4d8870b0dda0d4422889b31fea40344d183431efa263426686e7004619d440f8ed50486043a4d9c70b0dda0d443698ff7068626341848023061e3b4416086dd08c526c638586ed06a23f747f18fdb0c1e0d0c7f08fcf131a0c242848023061e0b04767470b8dda1b3c36b8ff48ddb0d4438586ed136209a47f0900d08a2268c7be853b27da141c28088f30a0526c638589ad8d9e26a636890108e934c0c3bb87488ddb1c2c27186ed0c1e26b246fc02311f11d8e36f86388e170d44375c02911f10d4638583510aed0a5e1bb829702b9190e2fd870486a3190c1a88a750fba4c0c3bb86eb0ec61bac321835114ea1f5496287dd260608dc0f184e30e5226a446f49ad8d9e3f5a4d4c60f133f1b447ec48df8c5a18547b493170a3a1404295889f08623b4c22781bd11bd1bae32183510dd6138c3f3c6d30eb73f4c3078ff08dd729d43ea87e1258a1f743bb823708a21f9c0f684050c721bac27c8ff486a30d44321c6430eb5267644082350feb26c4414475b8eb609a2321c2690c12190a33fc67f06590d461a8870b9f6e1b447dd4351933a0ca41848237061e07b43e583510aef3f843688fe486a34a1c10b82b70fea4a5c2fe85fb08a20d4421786390c6e14ac25e870f0aee1ad434c870b0d5a40224cec4e30da240143078fd88c67135c319467b9da6183c76646498a561922005c00b0cf5265e3048fb91ee605347d749118bfe00343d647b186521ef23b2d0010eb71b44802474f8da64002376c6cf200505363d8814d0eb51ba611b89b111761af6414876289c740043078fd484a3094427142cf859e06ea35dc32112c90416281830d061605fc08289108d2b099c046467f8da609a233dc5ff253903e62a380f88c871b447ff46338bfa17ec16b827f0cf61ab22e1c6d104d10cb67f786091fe109a6196874f04d21aec03c89a8865b09a403d86ba858b1f443ee832c84d318cc3a782c5103a20a432185ff0bfa17ec374867f00e21a54134856b0b861af44d646e98c66265a35ec45308061d942cd4633858a207432185ff0bfa17ec03980770d2a19fc13382690ad618cc2e189ad08a6100c202848b0a16121422186bc8bd3002441642c5858a17f496f92f50bd21ba437689ad130a08d4196821704e61d3a376c5ff0ad61a54039807113521d3a2f4c5ff0bd21d3c37689ad0ad601cc34a46ed8bfa17ec13485c30052267c37685e90e9e200c321899d0d2a004435e85a900ee18cc133867e93634bd496f88a8935f2b5410c49ad9e9218247a649a9932619fa34ac6952001268e016899f868226324ced2f525be0b142fe80730e9e17a419686e893331b6493649978e9e264e2fe840b11dd08c60148230931b17ec4204987804e03224c1c367008d09961af826492ef0594184404f861e234402749758e4a1c1a4a6c3d71299026612388d709ae243c16b857b10da026406344eb84aa13aa221c4431409236646c830888030dec484815c851f0314063802700021bc40b880a4845f17ec20040d7806208bc06b828e894b12940b149738dae43da4b5c35712d313540b1426384c605724abc6d52235254e11f890c92a3128c46b494f8f961e1c3b0494d85fe1a124a5d24f0da2494a4a4c36b138d12b6256841e87071b6436b9214843b) (ReplayFast.packedGroup 6 0x27ec30185fb13ce28643be835514361d6c263863f05ca1f623bec93313f6277c50b817d0c3e279c500877d143528063128a1885070a0c86f49fb93fa27ea141c6d521b9011e023828293fb05f430c8a1693d70a5c4f5830a9127114c2cd8893103d263e03a8f86904f01d403d8f848ec7115c501836906111b2e0db831512b204d4365409b813621ba36ec9fd21711b6e2458dde8bbb00a4166898e868f0a349f8417d942e1bac0be40f38d960b440db82ff104e001a016c02d0cb60b441a3873b01e515d6295889e8a8f01d47c8444584861f44434876311e1103e048837704f905f60be8401a15e1b44856417d8b1a05f2100c8af064d05f64ef8547142211141f992e313ce111450b813d0aea06cc4fd8a1d107e0ab42ee8a1b14560fcc995823714321d6c22d817d04021b6c36e8aaf081e2b12100c65f13ce01d43178f8f121e1e24100840908021c8c80a45dd944608dc34986b70bba3bc4777873f0d3e2b6a2eec2371432116c2ee49fba1be1b4486d4929865224aa430c32913f5177626385dc8a8f285c2ba8a110a8e1bd22e1c015030515d62c68a17088a277c50889e707e6182c1aa813d0aea0ca42e18a1d0c7e1d6c43087d98fb21b449718ef08fb30fcc3ec4861846a051449582190f7a0c3c18887dd0faa0a1418590e10f124b141bb8635007a3e3c065801508d91fd65178ef08fb328b44f3475ba0be1b4482e463fa02e1b4480a45c3907e28722bac60b06aa0c244b18574888b11142c6c6d90eb511164998a11088a170c50b89df0fea16344f388610c7e12341fc8a3314021f6231fc3f9218624a4863863f265524a611b86b707ce282422e8a53125218da3fad0d90b1a1fd2222ca110b86285c4ef844507f2279c511848d143228cc51886d1145b3bbc03a8a2c94630fe45188ef0946708d445d876e946301d4517c56b1f2528b62b58f8e888b151c17588f70a020b4c1948507088a113c2028817250e086411a8a2b9de228a63688eee944f08d4512c4530ec1288e87186d121c1287e22988928b87287c51185c314211df611b877c8b87285c1fc8aef0b1a277c33285c2944728545084a21868a1c1a2e1ca190dd2170c86f4639846e18e22c6c5470b19287e4f38a1d80f6281a50dd0e70da2439250cd0cb0da24322508d0d70da2434a503d0bb0da242da2c6c5050a020b4c2c68445004a11d2465c011030518fe1fc80750c7e28243bb8a5290c301ec50347f58dd243123ecceed00ea284209ec54b02791df622884c70fea10ba249c4c709251d2622987490dd915163be80190a3a4c5c28088f30a8a16441f885b1083e2184239477d8fb2147498b83f10a0215042c844818902232c3be483f87e6183c577403587e600d213bc00f004a20fc23382770891285e5078a12942b0fe40444a13a1da1b448744a118ad63e320f7c28503dd283e36786d521d5282e187884493ff27fc85f4a099dd215ac7c449ef805627ba503d0b5216642c42468a01846e22ec4be47498e921f424ffc6cf217927f636790b693f70c3c49547b78f6e2a8a3dfc465057915d630c87bf0e0d153e2a7857493d70b241414297817a0dec14b47bf8e4a0c9a3d2c50113d614122d0c0170f490cae2d087be86070c0c036413d8a0a1404195813c8b8f171c44249f988a610124fac50727d927c60a281e68227044c5b7872093df078422449ed83c2111a2cac549005e16540c949eb871e2b224f3d0cd0da2433a4f2c235043119de22e88a48c6718cc33b49e38daa429a4f0c6d12149277e85286d1215127761bf809e8c8708643ee87890f52190a129c15d04a60d2a1acc3592211276e0e480c293b34bcc10c49b388b64ba439049a187720b7a195c2ed15910ab619582ad086d1a3e4d98a008d1719644d046318d1e18c434644fd936a134427e8482874700541d14537877214dc1c046318c1218c2055c0150155061e0b38186874b183c32c8087036a0e9434549d78c1e220a4eac32d0a3214144e9c1670f710d5e1ab842493a30e7419383e50569220e32c8882874b0e9402647d9803214740c3841f08ce006428e85410a921f640b185b10221018e2a28027039a018a4e6c58909a2120a4e5c5ef0a4927262be8436938f19741968486938b00bc03185d5032526d64da89069387184c41849bd804e018a07dc02701f526ee0c7850480a70bfc049805301c126e60158446914b1adc45249b7844226d630080949367000446749b1837609fc39d83d7056926a63e38997865a140a3a9c32d09050a2e1458ff1050e44e2145c28b0ea63e7a4c8c0151059261e196816307e2120a48bc013105924068418f39028a40f2211c00f08ce107c1f88422895b058c3f584ad0c1611ca256c0150a3212b23f5c5190fd52296390889195ba18da432c61b08ca182c3f1485b899e038455c83d7150d0f0e11b83c2893f127c0b1483581a2084c0da47e7a5422d3c06182f510691eb648385ad0441050628081410a0908a62c482288ebf1b4c36c91e88de3240442d86f1048645ca3adc6d321d51d4e14682891f851cae7a286d11e811c2e39088650c6d159e2b391fc8de70cbc3a846f1846a216a31bc23f0c6d191e323815c8ddb08d40f6467b877a0edc1eb83d3114a09f2338c4650b4d190e3b08145089e28540914421a6f2264421045cb91ae091c26b85ad169e261c0e6858e887f))) (q (ReplayFast.packedGroup 6 0x41023bfca790326083c2f789cd0de601ec57d46f394f2064c2f78a870efe1b5481691db0de641da4e6c02b075a210c00e85f103be27322f7ca790bde11d42d345ef8326083c53c8ac30bde112c4fb8771065a15341694ac394f200ac52e850502da058a55bcab700f62b2a3b8c02b1196112c42d4193832629fa2a6c02b1196112c28d89f70b6204344b1830d0a4e14dc1c080c107ae0382086c771026a043418e834b07ae0ef407080c08327064c015861b0b6a29745788841067621dc0d0840115da01e42a641a18afe0de40d0817e90ef186c0158841066a094c0ae82cd10ed064e53c8193120629fa2f8cac30971064e55b8a7f005618a4420833b066a01840a0854114f20fd40c98aed025a11d42f889ef07e215fc2258503003a16dc0ed83e3016a02a257cc02b0c52210419d8335028215040308a5d03fe076c57c86c904d61a3257dc6d51e792be601582cd129a21da481c4d112052bde8e38ae980ea3f2253cc87f156e1b54367895f80e6403a35fc07b210d153636a91ca85d701ec7f6416b8daa4782098c46902d60bac30d802b1082095c2a686bf02622ba22fac65914f10abe0158629028221042fa895f0d921d642a0833506760aba04ac629012a0fd4314806103252bd61e78af38cc2241c3d684ba8a8f01e42a347a780261e9a467c95901811206015861b08ca12044674af18c36025626880950a82261a576c07b00ee279a53cc32d0441096612c92ec94773b2c53c8ef28eb300ac3ac448193de1f1c51d84ab09012bae03d80731fd51d6652e85b4892312dc8f992071fae40d479786b709221d62574c0b700d92b9e8e48ae580ea3f2a0b7c58302dd25264a4932c95b72b9436a8ada95cb2b2c9234ae3a3ea1b448f849a993520cb42824ae180ee42a256fc58908792b3656691ca95bb491c56dc6d124852b4689a86d122612b3e3688f38959b1b448e34acb8daa1b3c9224ac78daa47d2562c26704521392220c4570c9900c62d084410062244407c442b922210aa561cac1076e0d2c1ee838095830c244b18abf864e0f541c049438612250c1854ab585c2418a559c61306a926561058995041911062d083231546005c2fe844106120edc1a583dd26d64e5c1028ab5002e0c8c4778ab2957b2a1c5544abb953e47aa55bc6d50d9e47a255ac381093207c2559c29b02112a0e3678a82955b4464368911c94fb482c368920e90c30b2c43093da86a323bc300859514fa0d42170c6d520c9064e30a86630c0d00be2a4802f03261404564838705c205b2535ca6b1557455c368915a95534854553c6d124212a968d986d123692a8654f91e90d9e47aa54fc6d50da2479a54ed26d0d9e49ba540c6d515012a5e36a91b495271b5480e4a918daa3d42545c2f90459262e368905a858f0b1c399815c831b0dfc41e818d0e66262a544ca85213a1b4484c4a878d9e1b549094a858d9e1b5484d4a838daa4162540c6d124d5271632f88ee8a8b152428081931592151401d89c486a30dfc16593db12f622c43e783bd124a0d424bdc37f059619ec4588105063e25ec4534a7f94da46a436891a494db1b545364a7d86fe29f44589377106d29f641e867b86fe4f6c33d88b094f3004c0964a118ec61f8a29cc3f50a711f9e01387e684a70d7c129428b84e20a2a4ebc4a113ad27162a489c4874b12841d2494d85e62532482c3df120909ae2f7826a93d7196c4f5458d8b1a284206bc62901ad05b62e8816c91130004444482780f2209a50ac619142904f60bb813c8d1712843454a778cc210f21d8c5b10761015632f80548903186c24088650d8e0f9422b495792ae4472477d3db11de0ef40ac43518b2a0d44458492787f20dfc165800702f20e7c4934a73a3b61b548ec4a6d8d9e469a235c37f08d60b2a2aec32927b513ae8bc86d522ed0abe15783f104d61a32157c55d03b60abc17884ea84d716bc135850294d71b54534c6cf22b1039e30a866301cd246e03a8f968e8b08fc3a2405587ea4ae426d85a705ae00ac062827f00aa024448d49a5921a2b744d2403d828a00f238cc7cf064d040e081871888ab1ddc22a49fb93f64702531ca631ff9299e3ee870b90d21c2a2aac7e70aa929967e2856b1e39298e3678ffa94c301cc7e84a5fa4323cec43f8fea82074a8408193c694bb15040b14719a78e16dc38c4a5b906e295e057887094ab141c18782908fcf070c3f34a53914e29460ed8a4f937e05721a3c495068d292e0398fe6948f01dc5234a41a6061ddc5208880935f08d44d74a498d860ad23abc7571e81291e0388fc0948b00ac4674a43a05e3d943a08eda948314ac54a89f8947f183c1aa42e18a920b82373c6e71fd528f614a815c9477182c20e4a3980e63e2a51bd2a1013a4f1a51ac235130a4be448648db804e228c38c40998132009c26b88db11ad28ce22980cc946301dc517c0711f2d28b603991008747128c07e848703a602cc1d149af8fa21f744d786ec94170ca45054a2b846e18d2511c453019a0b1250ec881268a27e250dcff5051a493a504c52b0a0e25e21f0c23707c1280e1fb856a92d7004441647ff8bf64b744b580fc87c30a341f044ff8a860e3c27f46e38ffe1b8c9f84a01850e1ef24fdc6cf237d21b616b886c8fb316342008a108efb05f486b86250daa4352200c17d142e189c20089df142e04f40be861f0c4a) (q (ReplayFast.packedGroup 6 0x27ac88e872d07362aba04ac45b012a03cc3f280cd0fba21a439086990c6d03ce11f86770d362ac2073c969090502563f48507132d018687c86d121e9016603a807b1d9500ee017877c806316b42d8873c805f039c01885490a0200ac1fa802f00c200bc01885950c36152428085050056172404a402f8062152428285010b5600ec02c802e81cf00c42a489b702de26d204ac54502da2b2202cc0310a9200ac1fa92a106a601644f6402f9592073401740618386214c3f840498de2444c88a9117134a43ea018c02b0b9200c44d48adb006226a40158061025a006c04a804901ce0d4435f40e781e6050206bced70da23b5204ac67109010186015803103a626a404a8061012a00ac01881d30325025601889a9159600ac01881d300ea01ec11740899f4208fc7644049805600c40e989a90846119c28c81e10f8e111a018c02b07ea00c430d85b50a82012402a8089012a039c06b883303a218344bd842a81af00c457880d715ba00c4015861b0b6a2974024840f15e21afa073c04900622bc406b8427006614e443f81310cf61004073807114bd039e0188af10a72012443f81310cf61afa04ac3f50062186c024808900aa00ac2da8a5d0a82281428d89f7089607cc3b185b110b6073c086843506120c343f1831d06f617f416481b90d090126018802b15e2035c1fa80491066039c030caeb23910126024806100622bc406b809501ce47cc79d9133210a40fc11a9243062214442e340e781ae01ec55d409581ae00c457881970056035c018861b15e216d452e8841067621dc0d0840100f22bb48e440938da23d6a024c061005600c430d85b514ba14e423481310f261d8c2f884b903420df413180490ca219541f286090d8d0186018802b0c3616d452e854110221dc426d854d10820cec4a481a510ed00c606b802b0062015404982d3025a150404a838d01ce09541078273003a25ec0b1826b07e221cc34f82af0a8e0182157d07b2402124490642738062095410780e7012a00ac096809301ae004c1708401155201e4030425581ce00c404982d301ae00ac1fa825510660744139425585a603cc53f40e7805600c4096809305a6035c43f800d04aa0b8420080e700e23faa073c87f0a8d0256018809301ae2b7406b8031012600ac1fa8a0525ca0b4c0f980f305c2151a030cf3b246e42149218773207d00c6030803100560fd4419809505b213f422b409580c2035c01583f510660aba030c0d709d60254030820f01ce17d41d6807b139a3cec91b9085248613cc81f45739316415a1d6d14720c6406c782877322ad039e04a802b01ce13441d6877102c511d6368915681cf232c06b82ae80c3025406b806112062734465857280c3025427580d70be6065c2fa8aeb02821504015862910820cec19a8061012a039c0ff8af903b611d44f7819f04d602a448c868c8beb47648158f2520ea479c88584f38a2213ca2f9c0d7119615cc2f984010326291a2f9c629012a112c23a89ee812b0fd404a85f303e60b642f845f381ae00cc21385f3239201cc52f45f381ae21fc0c94573a2d601cc7dc44eb81ae2aa2157caeb15cd09ce8c380751f71065e8b5807b230d064e03d8ae4812b0abc04a40d781ae024c565819701ae0fd4015819325ca20cc107897b00f201d436a8f9281af09cc06b42c787b619449b5815c81af13ac16c8acb150a064c01583f510660b1c972819701ae078c197807b00ea15cc51d87511f8913ae01583f5032620cc018845709fa13aa2b9ced920521c4481344eb959600ac1fa883300ea19d20cbc193032e024c1698a7f03a30fd415d802b106618a40e886ca832f00ac1fa819309d6186c3068607032e29fa275c19309d6074453f44eb80560fd40c98833058e00c4379857308ae13f4275457380560fd40c988331206291c4f344eb9f6201cc8b0442b90b610d450842d989fa203a06bc0d7032600ac1fa883309d610ac2b985050b120b622b9c2d909fb1504268898689d7024c56344578a0a14043d2857d09fa17d425d442b952e01dc4ff42d994c246b206bc02b07ea064c419803101ae083c16c897b00f601d47de42d9832600ac1fa883300f2263a163c1930056003409640d780560fd40c9883301ae186c578860d0ae6065c7d6807522dd065e30685eb049e296444c84570c9a0b640ae831f032d035e0c980d7058e13ac4818ac6858f10ac006884322dd035e0c985f309d6035c2f5833b058d17ce0c986f309d6074601586290bd6210444c81d1067617ca379c19300560fd441988268327064c04982d314ba103c200807915951afe03c8400881f0dfc165844b03421c620e7c61b005604b416880d7036e073c060833b04a6103c4ac42d3805604b428285010b6a16ac30088ef05a6164422382ed15b205b22f7c0751f51177e0388fec812700ac09684d10cc224e429885f508f623bc2c18527099e03240498af515710b861bf88b10f9e4ddc49341358c0223ba079c02b07ea18a416880d7036e03cc2ef813505f2226a12ac02b07ea18a406b81b701e61d6419d8255034204d20c9c19304e72bc455b419394f217bc0c9820f139a2a1c37982730d7e0b841978a930daa1d448a446bf80f63be2139ca790326083c2f789cd0de605540d9877f046a1b5456186bf028a09cc37d895484e708d419781450f7a09cc3ed4ac380f6) (ReplayFast.packedGroup 6 0x10cc24581b283c3287478341a9951a120a0c5c5890a0a15642eb818a8267114c091c5050246140a073c0e70586023a080c30b020205e2091c52b13e9039e04788fd01ce0254570807713c5042e1a081ce81e716241fc8a05033205ec099880e81cf03340f3409587f2162404a93c681ab069c55640cd87f216240818502812b28dc0cf80e6811f0254047859900f601cc2ce86d901d600247d4408f811e1e6489d408f86b201ec0f0871b034e023c04a842710be06a400080f30352087429a86d307ee114c15284b10a0e2094039930d019a035400881990216050c1b790f5076a048c8ab83290f81087636c90648353200c01488f901e601cc10e801101ab1b6483285a92039023e1fb81a7084e0a7c00081a90836023c06a84bd09aa0b6417a832905c23bec2b690f285c30d44219859b05c10d4641492f5045e25ca17ac55115310b66878911d057e0b620d4c3f725420a7c0d3801d01c606a417a84bd00e63e5415f8ec91f3e114c2cd881f255a2e54230832926210bd601381c3019203ec17a82df06870df49c0408f804e0fdc95081c3019203ec04780db134205e216cc2d913e6446a170c5331e090b6688885332235069e0d3815a84e7152c28241a7834e09cc57642c3827a4cca139c07b04e5084e10985590bb205ea139c273034e109c16180010c164cc489980731f3a1fac169c9bb0a86058a161c6eb034e4cca157c0790fb10a7e476829e84e701ec139429f8682070c32988c684e7069c89581a70b3909ae1f992a10206070c00c849b11b610742cb87e684ab135447141a7834e006440181a7084e11dc000882f0227044c04a422f857e086a10bc3f30946110c12a81fc834f085c21381a6842f085c117835903c32b8436c81e0845f109c23b8001042e0d64135822f00e63ea2135c60b0946264496e825503fa2454444425589aa161a117c6d900e63e7a06ac6191442017404f872501a9085e213819702de056c0f3c07700e63e0208ac6d50229069e0d380191005078603b909e834f069c0f381e10daa1b5c8a041e183c2456a0f3c62706860d6c383896306d20c9a026c6c905fa0f7c026868a83c31b6489f41a782de07841aa88390a3a006498b89a30a0227240d38583272e4cb42e7855883c3065c0f381e114d2456a0f3c1e10daa11d20f0c343039f2b0418641cd86fe0b0a0dcc3d1083d061e2818a090a0904762d289cf09520a7c3184061894a271a000c13100022b440898060819b1b647d44061823a01840e680cd13be061c03b81ce830f277c1fb81870ad606e20c3c9df07ee15ac319932b030d073e1fb856b145d03360e781cd03a2026406641d180ee277a066c65d221a43ec77984d70daa114488580cd0c3e299a0e7c095048e235c2c1849e839b197456f809480030004089c6d30db24562079c6d91e0d00060008ad08093224443c400180020184079858907f2140c53b85070092448489290fd057e065c88781131dee15ac0398f9a836712f424140498b12141429585030a0e065c02491130366287477e41b38b1229dc88183f90ad601cc7d04049832e1624282852b0a06141c0248979222d01260cb8589087a1964282852b0a06141c53b81b3039a0afc02481130dfd012677a845b009107364bc90fa8367065c2c485050a56140c2838a7707f215ac4bc90fb035301cc7cc41978b12140c28c8193896a039a079d11f225644ec89b8193222211440cb8efb047e23748808953134a1f740799138832f0fdc00f85cd1f3e2374516419380ce3bec0c988dd2201064e11f845b057e26944d984e9227100065688001026105be251801513aa0d5c3a34131a2521b448934001800202568a086d1227900de33087ff09c900060308001012a074c01b90a100e23e8201bc3f70002001c04a80670366228c0e98037022b06e48544037806e065a044c6d51f4d00de4ef803708b601c4764403780ee045403886a71d9202247cb89f102de14ac01b409580020fdc04a90a322aa04c42f480711f4504c68a1911708a206cc2388f01047e064c83088fd0261064e780811500e23e8c502901902aa2daa04ac11d0002025485481cd012a447422881b308e206a4783914f047e229435b8192839b17a40dcc0711f51025604a81a98cb2069621e857d0b06045e32c8969094a121204ac001022e02542f48197832e278208bc6150002045408b85e9034a28c44f041a588f629dc272837706f618ac06e833911ee084c4cb4197832e23f40c3c6d5030d065e0388f70812b06cc238809511fa065c22d83a8832f065c77f914d047e1d5455841978daa1adc782911b047e22940c9cab10d3617e204ac0951dc5061e0388fa6822f06cc2388115012a1bfa000c117003e06cc08e801f0dfe277c11f845b004e000403b892302de44342df82ad155e1fcc0b7c47b14ee0ddc293857d141a057c4d581ab0352061c49a4141a2aa1b448a841318daa454a08bc01f0366045c08ed1490da2451208bc01f08e2009c0988f01222e4184851845b047e01dc883866108f6033429387dd141a21e408b811d03cd04c600f84710dfe009c04a410d8da24462079c6590199025611f845b13be01dc04a8ab112ae08fc22d810d01e61a6c3f28217019a1f72086c23f13661a5c2fc409593be01dc11f845b012a43ec23d8a7706ee149c2be8a0d1562057c4d581a91212))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c477847b121204642c681f3017a12e412a81b9116e122c142826d09e6026c2a987cd100201c443d8ff084db1b6436984db0936403c1f0927283730064416893909aa09b40dc4255803220b433084a3126a121c12a888909aa16c421f42558946095449a40e78cc2039a112c22508b3127c3b3422589221164089808700320fcc250929d0e5608d427286d107de021c4c9837f08ce089450d84ea89cb1cac11a83ef010e264c1bf8467044a13ac336925289430fcc36c86d3213649cc250929d1eb1128636986d9046a060c91584c70a6a01e44ec855d0b19127e36c88f489371b6424d449187e60064950445988b21d9c36c88f508b3021c32f88ef07df01e42c6409b813613cc3688237249e18d47fa409ba496494c5158ff8810f13dc22c809b0922183c24f84a1280a220c27280870d920f7c1f7449f89fa116404d814b00320fcc24f44e587e6183c1e382c2893f060c2b5847288b3026c293808b0585026e3db809b09ed085e7f1808d1fbd026e08984e50a4e085c04d894b02261394293821709b6026e0338289093e15c416184f30e56026c22d84590a56204c38783290e11127e14480190db21b4c91592671eb2026c29a849f2135085e29381130a72252c033821686eb1ad406a421785121cac1ba863d00e601dc15f858d042e3fca29cc4db00ce0a2436c86d306ea3d6451a927285a31b6416845278a3e13da27ec4e909f9147e27d84fd80f61d9a27dc6d90da601ec92242258032215441b8727044913de3af876a89e74924368924a89d71ec418644e98da61b644af44e58032060a26dc6d31331134e194861f047e116c324889e89734a7404c44b59dae08fc7ff43758cba0dd2170c01f05c10506017814084c700bc13144b18c021c1a234c469061112b6541857282df00bc0b744ab805e1fba252c02f12e10d6e086835a85b3007c16c449f87ee4a8208ec659023900c60048030882f004420b449d83ce43ca0ecc1d9280d126e369926688eb00bc1fc84748923183c255851f0e9903460ee80d1106a12844eb868f0d92021c1ef877a882b0fe432e861f0c0e265c20a89c68903134c2984475869a0002238c65d15bd11ae5678f3c88d3247c3844467826a20fa230d1c30da246fa22bc0df10e10e161c28ff8859b1b641664447a4a21b54929444380e6404221bc6d30dae3d5a21ac6d323d110ae03a8ff887070e0c2b34423903a1af2131c60b04c5103e196843c881b18043ff44018bfa0d521eccf4108a647e21e8cf4b08a6480a1dac589101e10dc4e943ad805a40621d4d28508623c8422991b0874f114c1cdc58902450e6603d891a86b700b48924359838605e21abc02f09590d4e04a818a86a3036c236433180322302195c02d225d02b603d8a4a810f1a2c0568086862b00b489d4303805a4552168c6d324550b3e1cc8244859b1b4c7ac405380a6200a115c029140a00440cc8603114e210435d833502ba0b3454589be844b07242c541b785a200a40448225036e180430e892104fe1cec1bd868505f6057419a876d11b208aa0dbc22501120b440148315036e127419d894d02ba0ddc185839d04f90896168834111420c54112860106ca0b3a17ac6d9248d0b8606c80090b250b6606c800900c90b0e32084fa84a301cc7fa41e783ce0942152d2570daa4962128c02911f213ea116c61d0bb907e636a8f4483cf00a447c864083c31b5c36c927480a7188c26b82db00a6235a0d3c25102b905b622d83d880a700a406280530459059644a8502805b044c0178693005a04c2011c0230bd10506015866109a2088448383fd115a26e40b6840d108504562d8858a821b0504016c11508ee00b4089808f02ca1afc047811307f223bc32d810d00ea069c2b586d11f49069e26386f70bca1b44246914a821b00b40864165898e11dc88e86bf07f223bc32d81e70ad617ba080c3f925420dfc16581c30f9e015c0bc81010afe244c1cf81bf03f10456568808f022602461968a7681130b4447793db0596226c300833b02ca06da016c113011e0f3c016809108ee131c03a807901121f644c9837f27b60b2c1aa8329022a07840d38f5e83c3109c13141a7861e3dc40828ec90afe244c0bc81af06622a6c2de411593260d542354091805a109c000809115a2182c04787c5155502469988113084e065c0b781148113044c0478427011207843ec4089832e277a016c08f02260f3c1fc84f70122230425f8019005a0a941949333098e2ad40d3807501110a9601482d127b608ac9b5894d26f5079e8a781e71e0d0a5e1d380aa84d70fe49504263802a09ec10e85050b0a12b210ec5430f7507962c284de834f456c783901d14e214ec1954117836a07942be81168123198446a81a70052200c16888b702b21cec34282fb01220384472815c83cf12342f241a791aa0b441a088b712ee2282016c02d034d07861bf899307e64a8438181c304d600640bc85b1127d00b640682d1005a0a5c45083650449069e1a082d1062a2284300822506ca26c2073c15912de206206ac6190c9d023e047815a819b18744264095812a0332047c07b15a2069c04780d501ce07441fc842704ce08a42c48adf0a06141432c85070a5607842b581f3020a062c1c6837906fa237c000826327da113c181864e83c31624282852b0a06141c0f086d127da114c78141b3880e) (q (ReplayFast.packedGroup 6 0x84104418181e2140c2c2857f02c5039630683f90c2e181c02583db0c960b1c07286a30d4213249bb80c682cb18343cd831b063e00bc2ae815d04b61b0c06a80a108dd03c607881810122279c025843903e205920f4c1e9082103c625880910a4e012c03880f08a4f1b44025807100ee3f32258c04b0a4e01e4258452780961b4403c85de896301c47f4449180e2403a242c31b02b910e603a8f8e85ef0bdc1f543c987f20aea1a8c6d11ed90aae36891f484fb1b4485d426b8da23f32104c00d07f218341a6826b02e907c603a89e68303012c0c0818f00e2281a0c7cfcd0da23f220c0c04b02e701dc0398f8f02cb1b447c941478cba2a3a025c00b041e004c0b281690096184c3f5879b063e0c6c0a384d526ee0df40c78180828f004c309879b06360c7c1da8169028e2504293835682d3004c4c9837f0e661fe49ed892504fa0ef40ae404b82ca05cc00581f1154205a418f804b26d60aac01781f50c22004c1fc855d078e08242a4815d0b0a1ce406d89bf09be15420f8c1731542004c0b2812d001622cc2ae81d5041215642c4857f09650596009800b0792184c3cd831f063605940f889c30e2e0b5617f815d06f60b5449241f183e20f24248817309622b6a0f8c3c90016004c309879b06360c7c13d81f106a10f260098439090a081414d88b707920c6c0df448587f215ac009826b041e002c21c848503ca160c2a344b180f21b7221cc0130872002c13584ea887322cc0058439061a0c2c19f84b0887322cc005843906f60ddc1a8443982e62b3403c8a0682e7004c0058173105a12442a0858904ce230c3cd84a7033e0c6c21c88a703a9150629c85408923004c30984908a83083c005827102e6121403b8a168923275413d4485802620b4459854d090a124418584b1863e0d42248c381063e1242242c3d3067e15040b28309123e077c258888909091536009882d0c1a1e6c18f81650a9a0cfc47b854303be22243a9455d867e072a2a6c0130c1a1e6c18d867282e7004c0b9860d0f360c7c18d854d0ce5151677386d11dc905964b6816489d7079401788f30f490796281838f095505ce1fc84eb0026002c41981730bf607942a282090afe139445981d5267e156621c80a7033a036c0ae4549861a258c1d88a4e8a8f00bc4b04545801613ac0b985fb0a92079600983f9254200bc3d281e5041223cc2e888b30b2207541f886448413004c1fc92a11066140c461838f07e216dc2558679087107963d2802f07aa07942a388f283cb0f54281838f0a8e12aa0b9c4eb002600bc005879b063e0c6c576854d03aa057410480db137e0bcc0cf85450d82230c0b981e5018d15460b980c68a9b2bb42a4c37d061a0cfc2724351802607541a8815c8a8f0cfc3ca4545928e029a275c4eb0a730fe42b544eb84e2002c10784eb028f004c309879b06360c7c3f5814702ba075406d803908da0bcc1ab89bb05da175c0634147828e184c01783f907ae0d5c36685390cc6181c3158541867e150c234453985ba13743574527a6ee0df42c2818089fb3d6436a8f5681271b3c04944eb8026184c13d879b063e0c6c4a081f109cb01ec56d44d582ba075412c44b9805e123e1ff922b0daa48a21ffc6cf0da248b21ccd03b0da240e2192d0810da241fa153c07b04c3486c368921683e3087419f88f683970df418640e5801a098435880e482eb00341308807091e0d9c0ab4109a542423a005c00b11d2002c551832306120fe400b8175107a08141bb810906c20ffc1f0417595460c8c18483b70b4218341078175054e0e620bac00b005e01640e58175235601cc7e741758396002c2d08aa306460c241db820f002e18340f8849107020ca402c8325048a05d4282852b154a12843688f310e8a480a250c0731fa90c96005801704d5072e00585a115460c8c18483b7041e005c30681f109220e04194802f00b209ac122817509420c940e58686864b0c9436892248943140c28385050a56061c1e8d3ed08a60f443688f4889230f7c1cb866a891f08243d9878100c910fe2298a3309ae1c2a0d5c07b035510a632c8ade883f0fe408344098da2472a1f6d21d1fe63cfc247924c84fb0a4c10482f304f908163d3829b081217f43068205085209fc184835f11c224f21f0d32d021107a62e886f48017005c02c832306120c2c194819110420b0c31d85ff0c221a0c005818303d1002e00b832306120c2c0c8832900b218ec41084f30396002c39541e9802e1b6436984db093648ac84d81cb0a6a3d640f4856b201d0e6612a8380864b078c3ae85a0854f005c1ef83dd064a0a9c335425586460c2418583b70bfe005c0cc86bb09320ffc9cb88e10489089600b832526f9072e43c81cb0fb907d648b85a50166234a0e5c23f08ba23fa0e0c2dd039603020dcc07913bd06ae0398fe8810f07043234059810e2acc043851d00320fcc28185010ba2089402c841b0ad607d41f6811080b3021c1aa860f03560894305851d0a0600641f9825503724a840888175061a0c2c194830f005e083c02c8399000101664958059108a3cda136c0730aed09564748086844b021c28e8996837314740178019262e2474239841e8357021c28e801907e6140c1aa850113261744950929d022216c42c8847b097205bc1bb81aa813748d43689238810f1edc112808711ce1984089801907e6) (ReplayFast.packedGroup 6 0x26c0c485a30da20afc9204185802a0352031c50d0a9609cc03189bd03862b2201ac61f030a00d40c5419192121aec0cc8a50830b06140c5c07b15c5061606a870307f215ac0c2805900f62bb4131809b03121b4482090871e7a0f3490d4189a47640f490b8f39210615bc443418581aa0fe42b5800b041e01ec5768263000106064cf8fd482eb150c1ab412b83aa096416f41078f0a207c2cd40e581b2007c26e89da8167160c240408d93aa4b7201fd0b900e23f2a010c07121d100361bf873327b61f3c072834a801700fc005829d0cb618440ba88b70df21ccc0108207001a068a010c61106360bdc2dc400d84be04aa005c03f0042002c059800d132605a4046860d0bfe17f42fd863305761cdc0c2408d807e00344c98278801b00fc0468217118a003401f80210301023601f81750cc20fdc005816901660084161813711de041c04681858b1a06140388186830b1cac2a9857109e628cc11f807110d222347f8417584f200fc010837f0e660b0c47787cf01cb062c07240b3804205d40598021007e085c462800d03031e6c18f815d06f607c2059c021016605d6309863a816702cc00d81aa816702cc010863b007e008412d8175007e0614010820f03020f5444e8995123e09420c0c03f03120a4c0c287330042179c0ae8253041505d601f818905260614399802102920dec0ae831b041606441b6825082d3004c14d873302d217f44c9840b04fe0814482848482d31ccc14d80130ff220c40b482d508d902ce05981aa81e30dfc9ed87cf10b102ce01f800b041e184c07887a70ff21ccc059894106f606fc49240f180160084309801b02ea0a6442b803f03020c7c078823903b10a6601f82990042184c00d800b02ea0604078823904f300840ec425b8f8a0b0a129c36d06be094638482c2826f04dc161423986fe05fa0ecc3ef08b1062e14982790e6a0572059c31f0036184c418829b149a0bfc0b4846c807f008427b803f04b6076201fc1d903160fdc2b5818b007e076412980b3002600841fb863b0da61b642858f592456114c9f685352542426a0ecc4e9007d072e03b80731eb9064e23f872700b5042612388d70b5a12ea028c65d09ae0b74359403f84a2096c17580210316094401f925d00260fdc910805101d63d12028c00b0042412428884530b82205c40e87870f42042439188850ec2492c1878233272500fe00983f72572004c07580210da20acc010857107f60f6439581f5249e3a2c00585610026078c03e83f7105a0bbc2a982bf0cee13cc35281930f360c3c9508769007e1f7411780510652072c0ea403f828a4c0c3c4879f0eee166c4408761007e22143b784e1099614bc11c850f03b10bbe161865d011a187c51986a50fba10fa175c2510316008431d80b380260084005861325ba149439385b70f721de4059882c84a3008412880731ff10b1e03b8a38856701dc2c6425180421b44128425b8026060a129c00b0f5d08a603a900e842f0c6c405420986fa07c639a82c28357008431d41938c1a0c6c12f820a8317062c010851e831b1ed48e2418b804213da0c3c6d30c410606393858a82eb272c28b842481e320ac41d84248097012c82386d920b1012e36986688043012c07881f100420dfc0c687cf26ee057414980e5837e226a010c0f103e2012c017800b004205d40728adf0b12099c32c8503075e20ac0bd809503161bbc1e48461071a00bc46183f1090602fc0398fe11ec63f947ee82171eee3b3c39f82bf028a256a0bac17501e10086078802102eb184c00d827b0a3203942c4819281cb0394104416595d201d413540e58096035607281aa810f1b447a8402181e2012c017800b0042059456f85890cb202540c580870a06141c282852b23663f2446191dd07e2125424184bd05dd021e078858903e2012c0058503105605ec082837d0a0e14142958adf0cba19641338229005e230c1f88483097a02ec219882d103e208c00692d90fee11bc250818707a2003407881771166002c0c087e301aa159435a8309010e0c3c7a99053110a42520b2c04b02ca008457b41658042012c0d5402181e207c4025802f001600840ba8adf0b1208a432c865d0a0a140c461852b10560fc40bd8483097a02ec2198095105a207c414818b001a4ab497a88b30f2a1b441948219096a05948f08aa50cde476a0b2c22f02c90826025820882eb012c0ba8209831e07de03a8acc82eb012c072c6d100e60baa010c0f103e2012c01783f9001618340108adf0b1208a40a386590a0a140c46181050a56141c41583f106fa05ec24184bd017610cc04a800702ea207c411818b08de4ab43fb88b30302193c35a81f704d62a9420282ef08a603920fbc0870da20596039900a810f0afc34e402181e2012c010808715421b3c57540878c1a07c401788b30aba021c0ae800d03021b140fb40e5892a3c7a010c0e5154201cc01040e58c1a03c40f8802f1166157420f815d0cc6096c361816501aa0034237402180960fe40108663020e26b2010c04b01e2083c10480e5004218340f8830b06120df41298337030205743b1880884a7094c1a5845f07ca0aca104c60d01e207c401788b30aba05940c0815d001a1b0c0fbc46f01a907c618f8964830307dc12d896502b90396306879b01e20594010c31f009600bc0058181071e151c3b180e508de))) (q (ReplayFast.packedGroup 6 0x1e243c287dd10d2207c2698a74815b07a41ab4097a3b61b448eb4095806a0592028c0350016083c02880950002056c32f886d05ae243c1cb8097015a167204bc00b0c3e02c426b859c812b014401a800b012a025a058c1ad14921ab204bc00b0b3102564e281b880a3002c01a820f012a00040288097220244ac056ca030131025e00583f902b615ac04b4051812a0144019800b02b6025e04c8ad080a3002c30f809722023bec89589c505ae007c2e587df09de014434240978016083c23a815b138a21b416b89c1121e025c1cb82b502120bec77c813d08c502560058095001611dc056800b02b502b64e286be812b44044e28079213d00d604a80ad006a035405883f50056281436c86d309f607742688ad301fa08d4082890d0faa4b144c2828924d9041636c81e120aa49a4312850b05121d0c22440fd89a20fd42b586d9086e10b403b81fd1de102c601a80d5012a03f41fa856b15a613440ee802b07ea28140178077020a08d409082bf121a23ac3ea830f258a0c240f583290512111c05886250a9e190c8444121846a00bc1529045249a18942a782890892422c4c2844f129d0416268802f0eae3bac21681fc81fb00d4017851e81ab00d427480fc815b00d405685c301a902b627480a9806a02a443f802f0c7600bc03380ac815300d404a80a9005e0fd4015810523ee3ca415f823511d60e0c039830f0c4a153c7e99079140a40c44688642820b00d401581d301fb00bc0d540d5805e18ea054c02f0152170c31d40b5805e0612054c02f03ba02b204ac035001600bc089404f80160c0a01ac04f006a021e1688570806b013c01a808704da0fec15383f90ad61a1c24780771432068c2c480950732141428188c309fe0c9429584a70b6e05140fe83e3035e02d409080a90f460a144f44087809e002c098406d8332004435d88a700da0c7499b830880db0044122815d061e07bc4df404f81fa035401a806d009e021c159404f8d76021c1fb82c31212013c0cc88a702ba00440f989bf01b6061414280a50916144a027c08700160fdc0f98185046a013c0e893030eee28cc44089f90cb213e41458a3507d9021e043807d07ee07cc0828181135e054a0c0ca4102a701dc0c0410587ee07cc0d185890266024a043c3f703e6021c0828073031601dc0e882351d8d04161fb8a4103bd021e1fd8adf06a616240a986950cb204143f68073031206a43b2406d806a035407e806d010e012c1fb856b030a08d450f887d0faa0864486832906120c3c22682910916142c46b925483530dc415f828904e9021e03b81a90fba01f400583f704e215ac04381cf03020ca44f2408787ee15ac0d487ed0fa20fec56f8589012a196428285030246230c0f284110a56114c2db817f03fa0f8c2a2808706e212f40d782890b7a07ac108827483530fdc0a9800b04e2073c19487770f1201f42b580770c7e060411a845313f2010c074892a830328a43fa406d806a03f403680d482a71ddc98185890a0a140c29585070365035e80586d91fe501b60c080d702a600cc00583fb04e206a43ee81d1046601b40e78329045e01cc0c4406d87f6162404a839b0a06230c227838d07e216dc0368483016a05ea0d4c3f7260606a40efc07300ee1fd43688f8e8353162428288c30a560fc40d4415389d2235c12385ad07f606ac40a816281af035c11a804f03a24c0c3bb888113f213e411a804f03a24c0c440852b0eee27e4283850102a60b1a027c23507ee1a4c32e88d71466122c3e8851312ba0a24027876482a708d40a981d126062204295880f035507463e887dd12ba24340c441538cba235c56f848b070a0a1c28940d780e6035a07ec0d50016043453581130d2a074206ac03501fa01ec0a980d500222bb40cc845915b623a4484813d03be11aa0a9c07b01fa00d406a81f108b20fe40a9856b065211ac11a8a1f0faa08620f8d0410da240f20a9c45907f20c2418780d50ad61d24235405b80b60c740a98498809f199433f804f078e06220efc11114aa09120dac74f1fe1064e11a84531176101428385010a56089c4408329103e1e441844185859a1caa043c0871e9903f6005807b15a102c682886d92085016e35d8199114e05740ed8456806b00d402d863a806302c401880e50b15016e02c8035030a060425181d300b617f407e84870692222202dc4a3081a00541f992dd0c0e016c0c985b711121ee20c0c4e90355051e02e809f028e06020d5c073070901361f9860f036a0e9404583c70099061601a851e83030e5455f414780ba027c013814682e7002c089414783860e541004035806a2af40b9803507f2051c005806704e201640cb81cf06520604049867f046a28020c0c95102dd051e23b800b041e00041ad860b028d05ce01a84e48127024c27e4035806a05cc0c283f90ad606020d1c90907f228142c4855d0d76066442a841102ba05ec06d80b90176077c1474185830a00d40b981a314fa17dc15f80771266002c10782670b121414208852b03fa11bc25e82a30af208cc1ba86f083471a5403b8932831719742074185806a05cc0c0c073030105ce20a819702de05ca01ac18b030a00d2050c3511ed500d601a80a101aa2bb41e7814b04c611ca0c4d00b0da2401a050c05904e2198c08c80a100c601ec005835b0136068c0c482890da248fa0d1c00b06b6) (q (ReplayFast.packedGroup 6 0x304051c0790061004e00980a2819f01d401840a3818200c403a8fb68027004c0518168818745f401780a68183024405ec09f2321029e36c919081470c8c102409f8db2469a035d16900e63edc1da8077215901a60098199064609541058499041a0dac0ea837d0d120c1a023c0050ad500c68c486d1230900260048007000b00242ff8031000a097406882d8800b036405e80a3000a0ee4186400581b202f405183f5014e0fe40f38031001600141c8855700fa00cc96188bd013e1a4c0344005817a029c00280d900d603040e3804680d7036405e80a307ea0fdc30182dd00d61c342cb8166814f001406c80a7038202f601885ff0012075426a80e50419029e035806907ee0fd4035859701b202fc05380a302ce0aa2053c5ff0c0a00c40fd83f903ce04aa035c0d90bfe181401881fb000a4b0c061806b0782089426a409f87f20fd42ab8391116a22fc17180cf075603d43c6406987ea0fdc06c800500d101ae1fc81e7000a002406c92c301860f0416f890501f60472034c0c10bb6137a023c3f9000a0fd430180d9119a0304051893a80630fe40f3800507ea00c4034804700d6027c06c80a30d0a0d2c053805101b2028c1fc81e70e720b7c29b82d907be0bc407b830a814f181416480bd0615027e0238031061a258c184800502e225341eb82d9119a260c07b406b813e0da41ae86030e0e01aa04fc309067201ae1fc82c2808f011c19b80a70611011e302806b061a0c2c19e809f008e0a0204fc06b013e0504034406b80d200c40358141068a01744b1838107ae055a035c0050c0a00241bd837702ba037c14a846d04fe053c4a2406987ee180c018817d07f2079c0348079035101a6034817107ca0f7c1eb803107f2079c1f983f722e2460c24e806b05b221240bf844f06120c3c07b828503b62b5c246918c81ef036400485ed01ee11b2035c3f903ce0fdc8c183e507ae181417981bb00d505fe1fc81e707ee460c1f283df07ae0b640bf81bf00d505fe06c8005098a23320b8c157061205c41b0835f05b105c61db800905d205741cb85ec82af03640028395014e0fac1dd815c814f0d9c1b282d880d30fdc301803102fa01a405340e5873e17b2053c3f903ce0fdc03c918281470014051406987ee180c018817d00f20fdc018830b061a0fe40f38069013e0602034c35d000a036403480a3877a0efc060406987ee0fe40f38605119a0b24576916080cb062c8b140318062181400283f507ee180c00480d9258603042ed806500d205c44df82fd0d56137a034c06507ca0f7c002803101b203040e3830b273e01a2035c07b22c501a61f283f307ee00240bf873d137e16b40ed84b280cb001401880d90182071c004806506161f3c0ae819d073a17b2032c0050062036406092c30bb6181447783f507ee180c004837902e21cf42f682b109be1a0435540318c0a23bc1fc81e707ee180c004834300ca0f941ee82df006201a4158806b0e7a05ec34080bf0d5101ae1a183f903ce181447783e505be03940cf816280d30d0c1fc81e70c0a23bc1f282df01ca036400480a7014616ec0b1406586860024032815d06f2067421d85ec80cb001400482f301be0bc40328069014e21c405181570b7601aa0a0c3f9006a1dd2035c163038a113c15b860511de0fe40f383f507ee03ec25e8167153201ac1948141035a062403d8180835b0fd45ca80350db2470a0a0c78f172a00d48db40f99222093440240ed832623ea068c36706d6082a062c5eb01f2005c993832304460f8205ac377126d02ce1fc834c815323740a040618f5a134411088dd07fa163c4dc85d509c614f200fc01f02a60b5c26b80b3018a01842774083916e02f437c405f87f2017a03fc08301a5013e11b82351e9500f6232807f009e03440a5803d0452491201ec465005e00f415e82c280ff14b405a404f83661efc232804f0c1608d401e926d00fe24c480780a910ba491203fc02f08ca182c30d80590f964a1c2d392730842243400a91e9201e1cdc03a8458807b1b4c017852d07f6119402781ad24ba3d148478311046a051439487cb0fa21e1c3cf803d110a03b4283807f0e2600547fc41b3805e0b0a027c5a7009d02a60d9862507f600bc05481b9006a10d20dcc1b900aa013a0dcc625001611dc0dc926700f205f41658a0b27b506e601783fb0c4a1b4c054c00b08ee450492581ad24ba08dc18880a908f2474c194807927b605f20d9c00b023211dc3388a450cc62194380807927b627f20d6d04900b247f20d5cf3100b23b820d4c6d32309062e36c916c83131b5c8b541818dae461a0a9c2d7121e026426b82470b96007c3974131932e146c0b1832d082104861e58486823b0f9417982e0816f273c08e84a9043e16942d780b70e3d042636b91a881fb01c42c6405180a200d4566818b09ed035601a8acc80a302b402840b180ea15da056c00b0c3e11dc4e2809580f205f2028c0d5015a014401a8095016203f2082d1e10da2477207ec0fd08c22a9408486d11e4e04148f041099e464774082c9af08a61ddc44740fd8c12218c27b40d5812a00d405687410c3e11dc005807902fa098c27b40ad806a1d7c01a8051012a02b4058c53909ed02b605684f708c202c406a8193235d03563748aa481633c743748f14815b118430f801500b20fcc05691cd1e364094950907109e2) (ReplayFast.packedGroup 6 0x2648208661087a15f404f409980ea011c7b6408d810601a4017800b075a0234368903b032640da046c02f2072020c819806900160eb40c98068810712b404680830132198408c80c28133028404c86d100ea410204cc07520790236034800b0106030c30583cf011a02647708edb0daa01e476f82630fb102663058015079e1fac0b1806900160eb411a84ad04f61864131821d01320ca438284790f7a0d8c187828506160cfc1bb8989149d020e025806900160eb411b80c708f2086497a87d50fc2204c142802f0732108c18782cb061201a4256833901a2405c82c86df0c72116c041807900e2290a068c6d1202a01e4041903c818f012c034800b075a2b5411b81ed25be0ca43e59297005e031c368903900d2002c1d68329046e2b540f692df0f964a5c06386d1084618b4256903308d20f3c29584cd1db9031e017862d2076108c81b83cf095a06ac2ba846881874134368904a8133150c3864069836e022202dc05b0c1a093c30e8a6f0881016e3068a6f00b5015e1bf813500d2015c1ac84d90229007e04c8047003d028e36880188113030c00c405b8496187402d406381b200bc8c080c7006200340449178803300348bc80d9005e4604063803101a202247dd400d879e031c01880d5003241bc06c80c7006200bc8c08f1301b645e40098a7f0aba018c81080df22da028c477800d23360f3487c40df818e0302031c0d9018e00c401791811e26036c8bc840111de037a00cc0d9018e00c401791811e26036c8bc83f9254200640318a7e818f033c0638fba819f033c06c80f322f2011c78983a7215e01dc048916c81e702f44a8816f2329022602380db1e250036044800c81e300bc09b407f89da01fa075c49b09e5039600589de81b7036c06fc07b22d9036e22980db2346131c03a80790b363eec857881f255a223c0e6919e81b7271406a40cfa30200bc06c40a3819e42bc051860b0cc2036c8ca805f14fd036e30587c50211036605e9194819f469c06786d32329033e06c8fbb158a033a06cc60b0fd60b4c53f40d580f242ba068c0cf018f01cc038916d11ba42ba05fcaed239201e485c40bb848e0d6a057c661144502ae02a832a814f198405f85e10a61029625d8120813f14a44cb4085a3021b448be4069805600bc1fa8085089215549d3406580160164193405b8f561932022c6610cb612da008c1ed10a208dc11a892e800b08ac0228005014e004406a8030802300142c480d10a050016002837f01b220dc0a480b912d50016022822b00d206640088065000a0c3c18e8321013e00c401a88a700b643fc8d691c5238e057478c850901be08d436d409f800a0c7400884a9036208240ed40058022001432c84a90e2a25aa002c22b008a0014018406580b2239c018401180221aec0324011808a08ac0088031006a0632008c011006a13da008c09f033205ec2c080a5106e0df40cc817b0336004418e815d01be26fc06d813b1216031a052c5210625027e4b581990022027c1898521015e129c052409f92d6295c0558417013e160429040ab8456004c0348321063a25ac1fb80450022049ca058a570562027c1eb80df05f20bf42bd847f119603ac1b786550c2a000418686070696187c072409f92d621541bc806905620f940cc817b0456004446580eb038602ec1228489060a180449d8a7e80cb011411580690332016401884a301550116022831300da08ac03280a700f6027a032c47700c903963699163231a3c348bd918f02da462a022c477008a019606c806d045601ec0324045808a03fc0cc8011025a1404097804702210116190831d03320114453815d01be03940ff82ed0b0a05ea072c321063a066402288a702ba037c20b851b0a3a11dc2594045882e11dc02280d906420c7403481990b6606c406f88a703b60ac2022c321063a11dc0cc8011008a294c072404586420c740cc801103a6058c0e4804502f60df42e9815d01b626fc17880c681cb0c8418e8199114e057425980de815702ac06f82b080db01b401a847701b213da06fc1990022029417d81b0800b066402c800502f60c4c2d58520800b0c2424c836102524cb400281f2808b06640088855106e17542c585ab0b5a105c0528127008a044206cc19906fe08e441b85d50b1616ac2d6831303620c8414a80f080db016401a80a7154a0044096806d082e0c4c280812f008e0fa2036c069014e00d4036844b137600441fc92a103e6141c0cc88a7014e00bc01a852b0426064478f8a1d2375029e0cc88a707f2029c50240d1833200bc2c480f30a0a068c109406d8a0e056c1fc929b103a4b7c00881f3254201b204fc51d013e4572061c6d1002502f63698012814f1aec165837f063a28f452d409f80220fe420d88e9033204442838069005e457c78490ef13f21f4c036406b82ba0a540414013802645a403b801322d203040359175215a029c04f9191005e16248be8133008e3c42035c01322d20304009806b0179029e00980a722d1030603d8030814f01cc7db4013a34e030c06890ad234e0dfc4c98013018200c40539175017a0c2c1aa8467138a1f3c80f8327055a468408083cf073a0e7c263906b02aa3c4444d8179028a02fc4bf89810e62259a053d1a7014e034485681351326030401883f915de23bc4e2919d2342123426385e51e2201d494f8fb681a3)))) (q (q (ReplayFast.packedGroup 6 0x12fc04686eb000e13ac0e781e50cb212a42d28335067615f40ed809907161a34318860912321a1204cc3a107260c2a048c007021502361fc86570c4602cc35c860700522634023886705b60cd413783010d55003e00786eb09710216176857b095501b603688c906820a7c0e188af12c6069a036c37d26a101ae43792df08450186193894280bb00fc53f404d800e00fe01a8aa0806f00fc03b80731f210086123808e803f00a4419401d800e0164814400f805e0212003c069003a11dc00582af0042001c034801f003a0b2c9ed8101061e0ca449580751dca011c7be400780d2002c00e8477055e01a40038037001e00840c98005003e0074368804d00ea3dfa026c01d08ee0fe409e8a7b0125003e00383fb00d200dc00f801d00160b2c9ed89c506520d740808327073a068444d82b70a52086c28087dd0da214ac9819285212d001e010801f00d2002c1fc8061009a0b2c9ed837f02ee0c3c194833912560c9c1ce839f113605e405c80070da201740078ee6809b013455e406180d2016455e806900b2017600f86d102ee41f2026d3db05960d741bf8069041e01941e98101116100de25c801f003a11dc017813d0649007e026801f0042007423b8069001601e403a87d905964f6c1878329125600dc3688fd5008e3cb2026c069003a013400f8477001601e43ec837f05964f6c3e78329064e0e740d0839f113605e415b8529035e14042958124809b01a400e8477001600bc026805d0fb201b4058405d80f20072026c06900420fe43748193009a07cc7a486d11e95013603480210326013448480b5003a11dc00583f9037e07cc1578619121202d40108069041e264c16593db0aba226c187815d050a1c7417e864f0c9a113c2b28a9506e501361fc81f3012500de7ec80471e61007e010801d08ee01a4005801f0da201e403a87d9079e0dfc16593db0f9e0c3c0328329073a0e7c495889b02f23b5405c81d2803f00dc010801f009a017418880690042007423b800b00f201d43ec83cf27b60ca449588451e96098c76b405d80d2008400e8477001600bc939922b098e01e403a87d9201e0f3c1318f5905ca499a026c01f00d2008400e802f009a49dc939922b065e14ec26389d9046a0f3c049404d80d2008400e847700160c4403c87d9079e4f6c4948092806f01a402c84ad00d2016402580ad00390086034800b005e0d6c00fc01d00d2002c23b89c5055d0076034800b003a008401b801f021900de01080690016007c01b80210262000a01bc021003a01a401b80af07f2024c02681f30005013601080690016007a01bc02100d2002c55e8059003e00da022c23708a21304446881f08aa21a2010c06900162b44022846b07f24b8c01082ab00ba013402283f903e611aa02ec069003a1ba4022802106221444368846b15b6026c0238a151fda0d1c91f404d80421b448204045804201a400e86d1008a03b48fa4045804201a43688adb027a421c00e8235004e1e7c3c4805920820f341888761013611e4442844f0c160ca4283841d11ee06f4281402180d200740109235046e1ba48f88059207a009c3c480451e7213c456d813d210501161fc92e2804301a4922800b004223bc1bf82cb27b6196c3e7830f065248ec4958f3911d20c9c1e78047073a47c47f48045051a125411e83c4804301a400e83f9004240f402c91f1032607cc79c402180d2002c3ec862d003a038c0108f39046a2b6c038813d1fd2420c48080270f121e7c3d48a2723e21b8400a817504f623dc283832901de057c08f40278fa21f74454402180e2011c7f4401d803a00bc130401d80d2002c00e801f00050076017801d24561b540989228803b00bc09883fe800701a40058661000602dc00e802706b50076001801d016e19840268adf00421b3c36889ad00e243b2010c021141e1b54248402180424032026c01d058500de001801d022e0b0a00ec003009a000c01b801d0cc2069201bc0b70cc2009e0178061108500763308069010e0b0c31d808b0cce03aa001c003003a019c054401d800602a40238af28007000c04880868007237400180910585000e0018661081e11ec034800b021a017419c8309006e0c3c1b48367004e007409f88af097a14ac0538433116e1f2440f405d86ee0dec035403788f60ddc034800b084e0c241938369013e25a400ec66107fa1c22001c03700d2002c086809100060234052801d116e052414289d1056a0dec1f282c300ba0c2406e83290f7a08d40c2401d811a109c1fb81bf014e026400e82c3013f0c241b4809e814b1984052409f892e1c2200ec06900164a84013813902a2007204cc339058502361bb847a806f012c046809f006e02641c2806700d2002c08686610186403c76b89ad046a0b1408c88fd0f123ffc2b48f7e818701a4005810d0cc21b4436a8ed5201a08d4162811911fa1e247fd85691ef900de4c98037000502867c6816f21a1027e03380690016043403e8003009603f40388661141e284c08c88fd0eb6027c3c4862f058a3bb204fc09f0da2437c02785691de1027e86d8eef046e15a2001c66100d2002c07383d307ba000a046c08d11ba061c04cc6610745023633086d90da601c447790ea8107186419c89748097012c0418099207a026404680751dba011c7b5408394ee15f4041809e8133023404186d11dc2) (q (ReplayFast.packedGroup 6 0x4600680cd0dd6007c185808506760cd4008822d02ba2594014800f07f21d8c00e8013003608cc12b8265019212f44678a0501262af4083801880370034116801b0046009c03887d8804f17f4207401f8dd6001c00e801f154100763758335001a004411680290676033430e80010c16148c00e401f8dd60cd419d800d002208b40ae876306420c3c007810d0026007c55e4023808e043a00fc00d019a1bac007801f0036011c039810e803f08cc12b81ed0f961e1c00cc4ad1512289404940138dd60cd4006822d0c3a000400982570031007645581d30026099407086850002001c0cb866280370034000802f0d8e11bc32a40198ec6003400087e3005e11ba009c6c7088100460068001005e0584127876300b6065401c846e801b004400c80350036004c368800c803300bc00c800708c10046008801b8dd6006425c4011802200d40444011803200bc00391b92356000420c83f900363efc0238f170022457c01486eb003e28148e090fd2046090c4d391be8023001c01791b91e2e1174000800b0c6e012487e886b0652225c96f8309061e004200dc019000e00bc8d591b9000246ec20c807d092a006c8af800b21fa104c1e1401b800e00bc00c86eb13f50066013801d0dd60064033803115b50066013801d0dd6006400d819709c9006e013801d008a001c00d8037039e0ca40118aed003101161fc8330806f00a41a0806d039d008e00e8197004e1bac25f8019000e13d403b8073006e072c0508ec700de3dba00dc3f90036230200ec02700461bac00e8aa70daa007600e80190046018c086806b008e0112035c001240648240b68f3080c7009c00c802307f2007c022c0731fb100c603d8018804f00c401380a28063004c013c0350031007600e8019004e00d43758012804f007400c86d1006a1bac8d1401d803a49c43689274803b1b3c36a92728033001c00c808f0016024200cc023014a0064375809e8033001c00c8013236608dc0f1800700b200748f480270f122a7c0a3907309e20f3c7914019800e02b40038aa5000e006413580a3000e08dc368809707ce472c0388197217500660038703008e1b4400c8059205a41dc1e68f26804700c40118007014e01148b2800b021a0fe404d40458046001c01886eb14e500c60188035008a03040458012808b00c401180290dd6011403180770505011603d92370daa48e2018c023014e298c0538023000e3f1401a86eb1f69008e053802300620114035807b006a0c6437586e680d7029c0118031008a00d422881230b1201ac37580771f0501ae4d682c1054101160038fc7008a3eac375826880c720b4375802f0b1201b42818505094a084c04e8482808b002c022810c8063008c01880630016004c1fc801e80c7043402380630dd6001c5508093051201aa031c6e9002500c60118063021a026405786e9011600c2057c00707f200a43758a05008e1b3c049824300d621f4144902a81331144246897d09261b3c3bb84450dd2011c78786eb1ea9022e36880ce80c70fe400f800b0da2018a011c0a70046002c044800107f21bac00f892c8047000405380070116008c8ea8035232e499437586d524c5008e086802308a21ba41cd8001000e026403b9166804711441cd8029016225ac01180af048601ac2118133050a1e2c96f8583008223c4065830f061623241d88241099d02c63758001125902be375800115223d3a045c10d0002001c04591d50dd2459c375816b23bd022e04580350181022e00086eb00f6022c91f40a7814e1bac010800115021bac0008a9c814f008400080a7000e01cc8b340a780420004003800b006a043437491d48133000400390b5006a42aa010c073004202642c4800703ed026604c8071000e09f2010c09900e2001c13e850300ea029c04c84950a0e001c20482670b42008414686e2815b1b448f240a780fa0fe408184950a0e101c40e92df01320fec1c784ab0dd61b44003802f22da472c816800b0cfa02ea04cc49500e201f41fd8001000e01cc0538507080e205c94b90b7013201d48e385050a5610cc25e848307e212ea04cc0070131029e03980710a06001c85b80998b1201d48e340978002001c8f0408d862e145440d87fa81171b5491e4001800200d4045808d012e1b54367900f00e60002046c001006a29fc04684e4812f000422180010da201cc806408d885207d40464001800202460038aa101171bac04440018002022c007800b000e056c3748aa5022e07da000c08b0016003c0038001154a1ba40ad40018002001c0c78aa10116003c005860f0296218c227808f046e009c981842f098e0242000c007031e022c316800b041e003c0178001159a1ba423e8aa48117001c04c8097000e029c0c7800700ea022a053c0070652011c04f8083067e076c3c1800b001e001c059808f013e08d44958027061e4c0c185808b014e02b45528a3f095e098c14b40ad9482003a053c0b30c12003c00387eb07660e1c29583a8813f001c55040998016001c04c809f147e073c052823b04c62a82052c007012d027e04c8007013e2a94059800b001e001c0478193008e1e0a04fc09900fa003c005800707f2440c8d7809b8326299204cc007012e0264003808b959a022c5504099800e0592048d1e50da2478a007c00f005e001c01a8460811b00a41fc8a050122) (ReplayFast.packedGroup 5 0x1e4923401d80d2008c00e80130c4a002c477817d00f2009e011849f0041008e00e8013006602a2010c01d002600cc0548001003e01a400e80130016116403c88610075007600080690016044c010801d08a601a411a80231126166c2f2881f1052167c3c292c525ea010c37681eb0432158c1a786e507120232011c0690042007401387cb0dda0c3c01188d1044d008e22980230806167c3e586ed0dca0c3c11a81eb0ab6234410c82150faa0b9c50f8515108e1a4403f402788a601a400e80210046100c2cf84e1046a4a5c3c392870862010c10c852b0ab617140a181d702360ca401386fd0fad009e000813f1aed008e11a8453102e207494b8787250e4b7c218804304321bb40f586e50ab61714074811b069e1bf41c4853f0f3a0c5a010c01d08a601a400f8a1d046a27e43f488170b8a1e1c9438043133608642af811b069e0eac37e853f0666178c427401f800205cc034401d800201a4005801f003a114c2618a1d046a27e429987e91116205c3c39287008601044cd8219069e0b8c273808107560ccc069933b0ff9007e034801f09f2267200fc00100d2002c00ec10d0cbe0b5c0a986d902b2039403c913480371b6401e4017800213da009c001010d004600b80110036000400e8047002500760008756803700043cb40178dae005a00cc37f121e012c0f9860511dd005e0088437008e0bd4000801380ea0532008c013002e00d400c8437000200d41fb81f30021006600083f723a2003c7a140178002005c0f39192802f00040f380bc8027004c00081e714d9004e00080350eea000436b83f7000e07cc0fc4011800e1dd2007c1f3000f0004003400d8002079a003c15300050006000800d001d00060008007005e0144044800d801a00043758471000e2b6c03d8aa0801b000400680530fb21bac003874b0d9e02fa006c00d066a0cec0008623109a1bac008830b0406004c02984ea802703e40628017059d0046006833b0002188c42686eb063e0924433400d8f8600060068011061a0c24000861d0461003e003805c8003022401a8007154200d40008097001e002c086801112c60c240068007010601948da819300423c9c0238fcc8003003c01a800b021a00444b18309001a000400386d123ba013404180652366064c0108f23008e3f22008c011002600d40038019031e003c000800700420412008c013006a004400d4019802600d40088007154a003c00c810d0026064c0098047006a001c3c1401b800e2a92008c0010032001c008800d0c160d5400d801d0672017c33189c902c6160c45c401d800e00fc009401b87a60f5419e833f00c1006600580138112))) (q (ReplayFast.packedGroup 4 0x1a400580590006003c0c18015002601a400580590056012c00186d9009e00641578075026a4f6c76b8f7f0652190a00cc00100d20164001845880270fd49714011802e01540034009802e001c03480590006002c00487d90022197c1fa899301e100460008135132609dc034800b062a0b2c9ed830f065224ac0c24009800e060c00a80790002008a003c0010026005c034800900220164003845900d2002c00c80590c02001c04a80690016006432f886102190066477800100d2016400381d880230004002c0050c7500260008005003a0f3c31d4005802e0014004400f815600b403a8fa28013003c00e801100260064004849e803f1b6436b9246801301d40128009030d00660098021000200940048075070900460078011003e0062011c0711fcd007e4ee802280330074007801f004600040238019138a23bc32d845900021b6403a80d71efe06d429a884b10e9008e034800b055e008200fc001001e007c22c40218002116200fc01d001e007c02386d100ea00047fa401f8002011c2159232801f00741fb800e803b00040c2400383ba000a002c017004e007432f8021003e142c02585090c02008c034800b0db201d403c817d000a403a00fc01d0cb601a4010801f135e1ddc94d84da803b000400e8023004223bc36c86d70572) (q (ReplayFast.packedGroup 1 0x1400b8007001201a400d8001000e005c0048183002a004c03480590006003c2a78057003e01a402c800300160aba007c007002e060c00a80090022) (ReplayFast.packedGroup 0 0x1001a0222000c0350002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42517 : (runProg 6 (evenMask 217) (s42517,get4 s42517 0) p42517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h71 h73 h89 h104 h108 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := (R u71 Z300 71)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s42517 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7028 u122 122),(R u65 Z19 65)⟩,⟨Z928,Z5188,Z7757,Z928⟩,⟨(R (R Z1734 u2 2) u33 33),Z5765,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2511 113),Z6424,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u5 Z250 5),Z3830,(R Z7369 u125 125),(R u5 Z250 5)⟩,⟨(R (R Z1093 u69 69) u81 81),(R Z5339 u127 127),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1911,(R Z5859 u127 127),Z1911,Z1911⟩,⟨Z2776,(R Z6628 u125 125),Z2776,Z2776⟩⟩,⟨⟨Z502,Z4779,Z7505,Z502⟩,⟨(R u96 Z1245 96),Z5476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6048,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3035,Z6802,Z3035,Z3035⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5035 u127 127),(R Z7604 u125 125),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1516 u125 125),(R Z5631 u127 127),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2330,Z6278,Z2330,Z2330⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7226 u125 125),(R u65 Z116 65)⟩,⟨Z969,Z5224,(R Z7781 u125 125),Z969⟩,⟨Z1761,(R Z5785 u127 127),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6466,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3876,Z7405,Z293⟩,⟨Z1133,Z5373,Z1133,Z1133⟩,⟨Z1956,Z5918,Z1956,Z1956⟩,⟨Z2816,Z6668,Z2816,Z2816⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4875 u127 127),Z7533,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1339 89),(R Z5520 u127 127),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6088,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3077,Z6825,Z3077,Z3077⟩⟩,⟨⟨Z707,Z5069,(R Z7627 u122 122),Z707⟩,⟨(R u96 Z1558 96),(R Z5671 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6316,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,Z6953,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3708,(R Z7271 u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z1003,Z5264,(R Z7814 u125 125),Z1003⟩,⟨Z1808,(R Z5813 u127 127),Z1808,Z1808⟩,⟨Z2670,Z6548,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4512 u127 127),(R Z7452 u125 125),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1163,(R Z5396 u127 127),Z1163,Z1163⟩,⟨Z1980,Z5976,Z1980,Z1980⟩,⟨Z2870,(R Z6710 u125 125),Z2870,Z2870⟩⟩,⟨⟨(R Z564 u73 73),Z4921,(R Z7551 u125 125),(R Z564 u73 73)⟩,⟨(R u89 Z1400 89),(R Z5558 u127 127),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2226,Z6198,Z2226,Z2226⟩,⟨Z3165,(R Z6866 u122 122),Z3165,Z3165⟩⟩,⟨⟨(R Z749 u7 7),Z5116,Z7658,(R Z749 u7 7)⟩,⟨(R u96 Z1606 96),Z5713,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z6348 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z186,Z3763,Z7316,Z186⟩,⟨Z1031,Z5304,(R Z7834 u122 122),Z1031⟩,⟨Z1843,(R Z5834 u127 127),Z1843,Z1843⟩,⟨(R u113 Z2726 113),(R Z6590 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z405 u104 104),Z4742,(R Z7480 u122 122),(R Z405 u104 104)⟩,⟨(R u32 Z1203 32),(R Z5416 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6012,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2952 57),(R Z6763 u125 125),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4992,Z7570,Z621⟩,⟨(R u96 Z1445 96),Z5579,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6240,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z6907,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5150,(R Z7681 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5741,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6386,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,(R Z7006 u122 122),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3615,Z7032,(R u65 Z62 65)⟩,⟨(R Z932 u81 81),Z5196,(R Z7762 u125 125),(R Z932 u81 81)⟩,⟨Z1749,Z5771,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3858,Z7378,Z262⟩,⟨Z1102,Z5353,Z1102,Z1102⟩,⟨(R Z1923 u69 69),Z5863,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2782,(R Z6642 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R Z506 u73 73),Z4828,(R Z7509 u122 122),(R Z506 u73 73)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5480 u127 127),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2144,Z6062,Z2144,Z2144⟩,⟨(R (R Z3048 u121 121) u127 127),Z6806,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨Z678,(R Z5046 u127 127),(R Z7611 u125 125),Z678⟩,⟨(R u32 Z1530 32),Z5643,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z6288,Z2339,Z2339⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R Z7235 u122 122),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z5236,(R Z7794 u122 122),Z980⟩,⟨Z1770,Z5793,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z7410 u125 125),(R Z297 u69 69)⟩,⟨Z1139,Z5377,Z1139,Z1139⟩,⟨Z1960,Z5938,Z1960,Z1960⟩,⟨(R Z2834 u127 127),(R Z6678 u122 122),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z544,(R Z4900 u127 127),(R Z7538 u125 125),Z544⟩,⟨Z1360,Z5532,Z1360,Z1360⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6098 u125 125),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z3103 u108 108),Z6841,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z720,Z5077,(R Z7632 u125 125),Z720⟩,⟨(R u32 Z1576 32),(R Z5686 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),Z6324,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R Z6958 u125 125),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z174,Z3716,(R Z7277 u125 125),Z174⟩,⟨Z1016,Z5271,(R Z7820 u122 122),Z1016⟩,⟨Z1814,Z5819,Z1814,Z1814⟩,⟨Z2674,(R Z6560 u122 122),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4620 u127 127),(R Z7458 u122 122),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u71 Z1177 71),Z5404,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1991,Z5984,Z1991,Z1991⟩,⟨(R Z2890 u104 104),Z6717,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z588,Z4939,(R Z7556 u125 125),Z588⟩,⟨Z1406,Z5562,Z1406,Z1406⟩,⟨Z2230,Z6208,Z2230,Z2230⟩,⟨Z3182,(R Z6871 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u71 Z765 71),Z5127,Z7665,(R u71 Z765 71)⟩,⟨(R u32 Z1632 32),Z5721,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6356,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,(R Z6979 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z190,Z3799,Z7325,Z190⟩,⟨Z1038,(R Z5309 u127 127),(R Z7845 u125 125),Z1038⟩,⟨Z1854,(R Z5842 u127 127),Z1854,Z1854⟩,⟨Z2749,(R Z6598 u125 125),Z2749,Z2749⟩⟩,⟨⟨Z475,(R Z4750 u127 127),(R Z7486 u122 122),Z475⟩,⟨(R u32 Z1216 32),Z5429,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),(R Z6020 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,Z6784,Z2959,Z2959⟩⟩,⟨⟨(R u5 Z632 5),Z5007,(R Z7575 u122 122),(R u5 Z632 5)⟩,⟨(R u96 Z1452 96),(R Z5583 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6248,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6912,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5156 u127 127),(R (R Z7686 u122 122) u125 125),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z6396,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3519,(R Z7013 u122 122),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7036 u125 125),(R u65 Z66 65)⟩,⟨Z941,Z5202,(R Z7766 u122 122),Z941⟩,⟨Z1753,Z5776,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3862,(R Z7385 u122 122),Z285⟩,⟨Z1121,(R Z5362 u127 127),Z1121,Z1121⟩,⟨Z1934,(R Z5867 u127 127),Z1934,Z1934⟩,⟨Z2786,Z6648,Z2786,Z2786⟩⟩,⟨⟨(R Z510 u73 73),(R Z4848 u127 127),Z7524,(R Z510 u73 73)⟩,⟨Z1327,(R Z5487 u127 127),Z1327,Z1327⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨Z3054,(R Z6815 u122 122),Z3054,Z3054⟩⟩,⟨⟨Z693,Z5058,(R Z7615 u122 122),Z693⟩,⟨(R u32 Z1534 32),(R Z5649 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u125 125),Z6296,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3394,Z6944,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,Z7250,(R u65 Z130 65)⟩,⟨(R Z988 u81 81),Z5253,Z7801,(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5801 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2646,Z6488,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),Z3885,Z7425,(R u71 Z332 71)⟩,⟨Z1143,(R Z5381 u127 127),Z1143,Z1143⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨(R Z2838 u127 127),(R Z6688 u125 125),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z548,Z4905,(R Z7543 u122 122),Z548⟩,⟨(R Z1381 u25 25),Z5539,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2202,Z6178,Z2202,Z2202⟩,⟨Z3109,(R Z6847 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z736,Z5091,Z7648,Z736⟩,⟨(R u32 Z1580 32),(R Z5697 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z6332,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,Z6963,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z178,Z3733,(R Z7286 u125 125),Z178⟩,⟨Z1021,Z5283,Z7825,Z1021⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨(R Z375 u7 7),(R Z4708 u127 127),Z7468,(R Z375 u7 7)⟩,⟨(R u71 Z1186 71),Z5408,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u71 Z2016 71),Z5996,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6724,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z599,Z4947,(R Z7561 u122 122),Z599⟩,⟨(R u32 Z1420 32),Z5568,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u108 108),Z6216,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z6877 u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z777,Z5138,Z7671,Z777⟩,⟨(R u32 Z1642 32),Z5728,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6368,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,Z6993,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3817,Z7336,(R u5 (R u1 Z199 1) 5)⟩,⟨Z1042,Z5329,(R Z7849 u122 122),Z1042⟩,⟨(R Z1867 u104 104),(R Z5851 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6606,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4758,Z7491,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1229 96),Z5459,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),(R Z6028 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3000 57),(R Z6792 u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z647,Z5016,Z7590,Z647⟩,⟨Z1466,Z5603,Z1466,Z1466⟩,⟨Z2312,Z6262,Z2312,Z2312⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨Z920,Z5167,(R Z7745 u122 122),Z920⟩,⟨(R u96 Z1658 96),(R Z5749 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6404,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3635,Z7211,(R u65 Z70 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5211,Z7774,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1757,Z5780,Z1757,Z1757⟩,⟨(R u113 Z2603 113),Z6458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3868,(R Z7395 u122 122),Z289⟩,⟨Z1126,Z5369,Z1126,Z1126⟩,⟨Z1946,(R Z5872 u127 127),Z1946,Z1946⟩,⟨Z2797,Z6656,Z2797,Z2797⟩⟩,⟨⟨Z519,Z4861,(R Z7528 u122 122),Z519⟩,⟨Z1333,Z5504,Z1333,Z1333⟩,⟨Z2167,Z6078,Z2167,Z2167⟩,⟨Z3067,Z6821,Z3067,Z3067⟩⟩,⟨⟨Z702,Z5065,(R Z7620 u122 122),Z702⟩,⟨(R u96 Z1548 96),Z5659,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6304,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,Z6949,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3675,(R Z7262 u122 122),Z160⟩,⟨Z995,Z5260,(R Z7807 u125 125),Z995⟩,⟨Z1798,Z5809,Z1798,Z1798⟩,⟨(R (R Z2652 u50 50) u51 51),Z6536,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z343 71),Z4212,Z7432,(R u71 Z343 71)⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨(R Z1974 u104 104),Z5966,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2864,(R Z6700 u125 125),Z2864,Z2864⟩⟩,⟨⟨(R Z559 u73 73),Z4911,Z7547,(R Z559 u73 73)⟩,⟨(R u89 Z1390 89),Z5547,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2206,Z6186,Z2206,Z2206⟩,⟨(R u57 Z3117 57),(R Z6860 u122 122),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z745 u7 7),Z5100,Z7654,(R Z745 u7 7)⟩,⟨(R u96 Z1600 96),(R Z5706 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z6340 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3451,Z6969,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z182,Z3759,(R (R Z7291 u122 122) u125 125),Z182⟩,⟨Z1027,(R Z5297 u127 127),(R Z7829 u125 125),Z1027⟩,⟨Z1827,Z5830,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z6580,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4732 u127 127),Z7474,(R u71 Z380 71)⟩,⟨(R u71 Z1191 71),Z5412,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R u71 Z2021 71),Z6004,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6752,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4969,(R (R Z7565 u122 122) u125 125),(R Z616 u108 108)⟩,⟨(R u32 Z1431 32),Z5574,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u108 108),Z6226,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3232,(R (R Z6882 u122 122) u125 125),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5145,Z7676,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5733,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6378,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R Z7000 u125 125),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3826,Z7355,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1077,Z5335,Z1077,Z1077⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨Z2770,(R Z6618 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z498,Z4771,(R Z7500 u125 125),Z498⟩,⟨(R u96 Z1238 96),Z5467,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u57 Z2086 57),Z6040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3009,Z6798,Z3009,Z3009⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5025,(R Z7596 u125 125),(R (R Z665 u69 69) u73 73)⟩,⟨(R u89 Z1498 89),(R Z5616 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2316,Z6268,Z2316,Z2316⟩,⟨Z3331,Z6925,Z3331,Z3331⟩⟩,⟨⟨Z924,Z5183,(R Z7751 u122 122),Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5758,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R (R Z2487 u104 104) u108 108) 112),Z6416,(R u112 (R (R Z2487 u104 104) u108 108) 112),(R u112 (R (R Z2487 u104 104) u108 108) 112)⟩,⟨Z3566,(R Z7021 u125 125),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7029,(R u65 Z23 65)⟩,⟨Z929,(R Z5189 u127 127),(R Z7758 u125 125),Z929⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5766,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u5 Z251 5),Z3831,(R Z7374 u122 122),(R u5 Z251 5)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5342,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1919 u69 69),Z5860,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2779,Z6632,Z2779,Z2779⟩⟩,⟨⟨Z503,Z4789,Z7506,Z503⟩,⟨(R u96 Z1247 96),Z5477,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6050,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3045,(R Z6803 u122 122),Z3045,Z3045⟩⟩,⟨⟨Z671,Z5037,Z7605,Z671⟩,⟨(R u32 Z1521 32),Z5636,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,Z6280,Z2332,Z2332⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7229,(R u65 Z117 65)⟩,⟨Z970,Z5230,(R Z7784 u122 122),Z970⟩,⟨Z1762,(R Z5787 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z6468,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3877,Z7407,(R Z294 u69 69)⟩,⟨Z1134,Z5374,Z1134,Z1134⟩,⟨Z1957,Z5922,Z1957,Z1957⟩,⟨Z2817,(R Z6670 u125 125),Z2817,Z2817⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4882 u127 127),Z7534,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1341 89),Z5526,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2184 u108 108),(R Z6090 u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3078,(R Z6826 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z715,Z5071,(R Z7629 u125 125),Z715⟩,⟨(R u96 Z1559 96),Z5678,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6318,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3422,Z6955,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3710,Z7273,(R (R Z165 u2 2) u3 3)⟩,⟨Z1005,Z5265,(R Z7815 u122 122),Z1005⟩,⟨Z1811,Z5814,Z1811,Z1811⟩,⟨Z2671,Z6552,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4536,Z7455,(R u71 (R Z348 u69 69) 71)⟩,⟨Z1166,Z5399,Z1166,Z1166⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨Z2873,(R Z6712 u125 125),Z2873,Z2873⟩⟩,⟨⟨Z565,Z4926,Z7553,Z565⟩,⟨(R u89 Z1401 89),Z5559,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,Z6200,Z2227,Z2227⟩,⟨Z3175,Z6867,Z3175,Z3175⟩⟩,⟨⟨(R u71 Z761 71),Z5117,(R Z7659 u125 125),(R u71 Z761 71)⟩,⟨(R u32 Z1627 32),Z5714,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6350,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,Z6975,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z187,Z3764,Z7318,Z187⟩,⟨Z1034,Z5305,Z7835,Z1034⟩,⟨Z1844,(R Z5836 u127 127),Z1844,Z1844⟩,⟨(R Z2731 u125 125),(R Z6592 u122 122),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z459,Z4744,(R Z7482 u125 125),Z459⟩,⟨(R u32 Z1209 32),(R Z5417 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6014,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2953 57),Z6765,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,(R Z5001 u127 127),Z7571,Z622⟩,⟨(R u96 Z1446 96),(R Z5580 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6242,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6908,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z5151,(R Z7682 u122 122),Z883⟩,⟨(R u96 Z1651 96),(R Z5742 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z6388,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,Z7007,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7033 u125 125),(R u65 Z63 65)⟩,⟨(R Z933 u81 81),Z5197,(R Z7763 u122 122),(R Z933 u81 81)⟩,⟨Z1750,(R Z5773 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z6438 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3859,Z7379,Z263⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,⟨Z2783,(R Z6643 u122 122),Z2783,Z2783⟩⟩,⟨⟨(R Z507 u73 73),Z4831,Z7510,(R Z507 u73 73)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5484,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2145,Z6064,Z2145,Z2145⟩,⟨(R Z3049 u121 121),Z6808,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z679,(R Z5053 u127 127),Z7612,Z679⟩,⟨(R u32 Z1531 32),(R Z5646 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u125 125),(R Z6290 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z6939,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3653,Z7236,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z983 u81 81),Z5242,(R (R Z7795 u122 122) u125 125),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5794,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2626,Z6480,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u69 69),Z3881,Z7418,(R Z298 u69 69)⟩,⟨Z1140,Z5378,Z1140,Z1140⟩,⟨Z1967,(R Z5942 u122 122),Z1967,Z1967⟩,⟨(R Z2835 u127 127),(R Z6680 u122 122),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z545,(R Z4902 u127 127),Z7539,Z545⟩,⟨Z1368,Z5534,Z1368,Z1368⟩,⟨Z2189,(R Z6100 u125 125),Z2189,Z2189⟩,⟨(R (R Z3104 u108 108) u122 122),Z6842,(R (R Z3104 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨Z721,Z5078,Z7643,Z721⟩,⟨(R u32 Z1577 32),(R Z5692 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z6326,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,Z6959,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z175,Z3719,(R Z7280 u122 122),Z175⟩,⟨Z1017,Z5272,(R Z7822 u125 125),Z1017⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨Z2675,Z6564,Z2675,Z2675⟩⟩,⟨⟨Z353,Z4628,(R Z7460 u125 125),Z353⟩,⟨Z1178,Z5405,Z1178,Z1178⟩,⟨Z1994,Z5990,Z1994,Z1994⟩,⟨(R Z2891 u104 104),Z6719,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z590,Z4940,(R Z7558 u122 122),Z590⟩,⟨Z1411,Z5563,Z1411,Z1411⟩,⟨Z2231,Z6210,Z2231,Z2231⟩,⟨Z3184,(R Z6873 u125 125),Z3184,Z3184⟩⟩,⟨⟨(R u71 Z767 71),Z5128,(R Z7666 u125 125),(R u71 Z767 71)⟩,⟨(R u32 Z1633 32),(R Z5724 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6362,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3489,Z6980,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z191,Z3800,(R Z7329 u122 122),Z191⟩,⟨Z1039,(R Z5311 u127 127),(R Z7846 u122 122),Z1039⟩,⟨Z1860,(R Z5846 u127 127),Z1860,Z1860⟩,⟨Z2750,(R Z6600 u125 125),Z2750,Z2750⟩⟩,⟨⟨Z478,Z4751,(R (R Z7487 u122 122) u125 125),Z478⟩,⟨(R u32 Z1218 32),(R Z5430 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6022,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,Z6786,Z2962,Z2962⟩⟩,⟨⟨(R u5 Z633 5),Z5008,Z7576,(R u5 Z633 5)⟩,⟨(R u96 Z1456 96),(R Z5585 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6914 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5158,(R Z7687 u125 125),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),(R Z5746 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6398 u125 125),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,Z7014,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3620,Z7188,(R u65 Z67 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5203,(R (R Z7767 u122 122) u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨Z1754,Z5777,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z6446 u125 125),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3863,(R Z7389 u122 122),Z286⟩,⟨Z1122,Z5363,Z1122,Z1122⟩,⟨Z1936,Z5869,Z1936,Z1936⟩,⟨Z2787,(R Z6650 u125 125),Z2787,Z2787⟩⟩,⟨⟨Z511,Z4849,Z7525,Z511⟩,⟨(R Z1328 u25 25),Z5490,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2158,Z6072,Z2158,Z2158⟩,⟨Z3055,(R Z6817 u125 125),Z3055,Z3055⟩⟩,⟨⟨Z694,Z5062,Z7616,Z694⟩,⟨(R u32 Z1535 32),(R Z5651 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2346 u125 125),Z6298,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3395,(R Z6945 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3660,(R Z7254 u122 122),Z141⟩,⟨Z989,(R Z5257 u127 127),(R Z7802 u125 125),Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5803,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R Z6490 u125 125),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z333 71),Z3886,Z7428,(R u71 Z333 71)⟩,⟨Z1145,Z5386,Z1145,Z1145⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2839 u127 127),(R Z6692 u122 122),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z556,Z4906,Z7544,Z556⟩,⟨(R Z1383 u25 25),Z5540,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2203,Z6180,Z2203,Z2203⟩,⟨(R u57 Z3111 57),(R Z6853 u122 122),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z737,Z5092,(R Z7649 u122 122),Z737⟩,⟨(R u32 Z1581 32),(R Z5701 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z6334,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,Z6964,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z179,Z3739,(R Z7287 u122 122),Z179⟩,⟨Z1022,(R Z5284 u127 127),(R Z7826 u125 125),Z1022⟩,⟨Z1822,(R Z5827 u127 127),Z1822,Z1822⟩,⟨Z2679,Z6572,Z2679,Z2679⟩⟩,⟨⟨(R Z377 u7 7),Z4716,(R Z7471 u122 122),(R Z377 u7 7)⟩,⟨Z1187,Z5409,Z1187,Z1187⟩,⟨Z2017,Z5998,Z2017,Z2017⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6726,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z605,Z4948,Z7562,Z605⟩,⟨(R u32 Z1425 32),(R Z5571 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2237 u108 108),Z6218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3208 u125 125),(R Z6878 u122 122),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5139,(R Z7672 u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5729,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6370,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3496,Z6994,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3821,(R Z7340 u122 122),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u5 Z1045 5),Z5330,(R (R Z7850 u122 122) u125 125),(R u5 Z1045 5)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5852 u127 127),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2763,Z6608,Z2763,Z2763⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4761,Z7494,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1232 96),Z5460,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6034,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3002 57),Z6794,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z648,Z5019,Z7591,Z648⟩,⟨Z1486,Z5604,Z1486,Z1486⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨Z3322,Z6919,Z3322,Z3322⟩⟩,⟨⟨Z921,(R Z5171 u127 127),Z7746,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5750,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2476 112),Z6410,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,Z7018,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3639,Z7213,(R u65 Z71 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5217,(R Z7775 u125 125),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1758,(R Z5782 u127 127),Z1758,Z1758⟩,⟨(R u113 Z2604 113),Z6460,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3873,(R (R Z7396 u122 122) u125 125),Z290⟩,⟨Z1127,Z5370,Z1127,Z1127⟩,⟨Z1948,Z5874,Z1948,Z1948⟩,⟨Z2807,Z6660,Z2807,Z2807⟩⟩,⟨⟨Z522,Z4862,Z7529,Z522⟩,⟨(R u89 Z1335 89),(R Z5505 u127 127),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2169,Z6080,Z2169,Z2169⟩,⟨Z3068,Z6822,Z3068,Z3068⟩⟩,⟨⟨Z703,Z5066,(R Z7622 u125 125),Z703⟩,⟨(R u96 Z1549 96),(R Z5662 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z6310,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3413,Z6950,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3677,(R Z7264 u125 125),Z161⟩,⟨Z996,Z5261,(R Z7809 u122 122),Z996⟩,⟨Z1799,(R Z5810 u127 127),Z1799,Z1799⟩,⟨Z2660,Z6540,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z344 71),Z4236,(R Z7433 u125 125),(R u71 Z344 71)⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨(R Z1976 u104 104),Z5968,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2865,(R Z6704 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R Z560 u73 73),Z4912,Z7548,(R Z560 u73 73)⟩,⟨(R u89 Z1397 89),Z5548,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2209,Z6188,Z2209,Z2209⟩,⟨(R u57 Z3118 57),Z6861,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z746 u7 7),Z5104,Z7655,(R Z746 u7 7)⟩,⟨(R u96 Z1601 96),(R Z5707 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z6342,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,(R Z6970 u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z183,Z3760,(R Z7292 u125 125),Z183⟩,⟨Z1028,Z5298,(R Z7830 u122 122),Z1028⟩,⟨Z1828,(R Z5831 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u71 Z382 71),Z4733,(R Z7476 u122 122),(R u71 Z382 71)⟩,⟨(R u71 Z1193 71),Z5413,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u71 Z2022 71),Z6006,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4977,(R Z7566 u125 125),(R Z617 u108 108)⟩,⟨(R u32 Z1432 32),Z5575,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R Z6230 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R Z6883 u125 125),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5146,(R Z7677 u125 125),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5738,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6380,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,Z7002,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3827,Z7360,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1083,Z5336,Z1083,Z1083⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5856 u127 127),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2773,(R Z6620 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z499,Z4773,Z7502,Z499⟩,⟨(R u96 Z1241 96),Z5470,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6042,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z3011 57),Z6799,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5027,Z7598,(R (R Z666 u69 69) u73 73)⟩,⟨(R u89 Z1503 89),Z5618,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2317,Z6272,Z2317,Z2317⟩,⟨Z3333,Z6927,Z3333,Z3333⟩⟩,⟨⟨Z925,Z5184,Z7752,Z925⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,(R Z7024 u122 122),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7030 u125 125),(R u65 Z27 65)⟩,⟨(R Z930 u81 81),(R Z5191 u127 127),(R Z7760 u122 122),(R Z930 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5767 u127 127),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u5 Z256 5),Z3832,Z7375,(R u5 Z256 5)⟩,⟨Z1095,Z5345,Z1095,Z1095⟩,⟨(R Z1920 u69 69),(R Z5861 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2780,Z6636,Z2780,Z2780⟩⟩,⟨⟨Z504,Z4794,Z7507,Z504⟩,⟨(R u89 Z1281 89),Z5478,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6054,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3046 u121 121) u127 127),Z6804,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨Z676,(R Z5041 u127 127),(R Z7609 u122 122),Z676⟩,⟨(R u32 Z1522 32),(R Z5637 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,(R Z6282 u122 122),Z2334,Z2334⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7231,(R u65 Z118 65)⟩,⟨Z971,Z5231,(R Z7786 u125 125),Z971⟩,⟨Z1763,(R Z5788 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6472,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3878,(R Z7408 u122 122),(R Z295 u69 69)⟩,⟨Z1137,Z5375,Z1137,Z1137⟩,⟨Z1958,Z5930,Z1958,Z1958⟩,⟨Z2820,(R Z6672 u125 125),Z2820,Z2820⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4888 u127 127),Z7535,(R (R Z538 u3 3) u9 9)⟩,⟨Z1350,Z5529,Z1350,Z1350⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6092 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3087,Z6827,Z3087,Z3087⟩⟩,⟨⟨Z716,(R Z5072 u127 127),(R Z7630 u122 122),Z716⟩,⟨(R u96 Z1560 96),(R Z5679 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6320,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z6956 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z172,Z3713,Z7274,Z172⟩,⟨Z1014,Z5266,(R (R Z7816 u122 122) u125 125),Z1014⟩,⟨Z1812,(R Z5815 u127 127),Z1812,Z1812⟩,⟨Z2672,Z6556,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4572,Z7456,(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1173 u7 7),Z5401,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1988,Z5980,Z1988,Z1988⟩,⟨Z2879,Z6715,Z2879,Z2879⟩⟩,⟨⟨Z567,Z4927,(R Z7554 u122 122),Z567⟩,⟨(R u89 Z1402 89),Z5560,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2228,Z6202,Z2228,Z2228⟩,⟨Z3176,(R Z6868 u125 125),Z3176,Z3176⟩⟩,⟨⟨Z763,Z5120,Z7660,Z763⟩,⟨(R u32 Z1628 32),(R Z5716 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6352,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,Z6976,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z188,Z3793,(R Z7319 u125 125),Z188⟩,⟨Z1036,(R Z5306 u127 127),(R Z7836 u125 125),Z1036⟩,⟨Z1847,(R Z5837 u127 127),Z1847,Z1847⟩,⟨Z2734,Z6594,Z2734,Z2734⟩⟩,⟨⟨Z471,Z4745,(R Z7483 u122 122),Z471⟩,⟨(R u32 Z1210 32),Z5423,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6016,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2956 57),(R Z6776 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u5 Z627 5),Z5002,Z7572,(R u5 Z627 5)⟩,⟨(R u96 Z1450 96),Z5581,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6244,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6909,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z5152,(R Z7684 u125 125),Z894⟩,⟨(R u96 Z1652 96),Z5743,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),(R Z6390 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,(R Z7008 u125 125),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7034 u122 122),(R u65 Z64 65)⟩,⟨(R Z934 u81 81),Z5198,Z7764,(R Z934 u81 81)⟩,⟨Z1751,Z5774,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6440 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3860,(R Z7380 u122 122),Z267⟩,⟨Z1114,Z5359,Z1114,Z1114⟩,⟨Z1930,(R Z5865 u127 127),Z1930,Z1930⟩,⟨Z2784,(R Z6644 u122 122),Z2784,Z2784⟩⟩,⟨⟨(R Z508 u73 73),(R Z4837 u127 127),(R Z7511 u125 125),(R Z508 u73 73)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5485,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2146,Z6066,Z2146,Z2146⟩,⟨(R (R Z3051 u121 121) u127 127),Z6811,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z680,(R Z5055 u127 127),Z7613,Z680⟩,⟨(R u32 Z1532 32),Z5647,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,(R Z6292 u125 125),Z2343,Z2343⟩,⟨Z3392,Z6940,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R Z7237 u125 125),(R u65 Z128 65)⟩,⟨(R Z985 u81 81),Z5247,(R Z7796 u125 125),(R Z985 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5795 u127 127),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2628,(R Z6482 u122 122),Z2628,Z2628⟩⟩,⟨⟨Z299,Z3883,(R Z7420 u122 122),Z299⟩,⟨Z1141,Z5379,Z1141,Z1141⟩,⟨Z1968,(R Z5943 u122 122),Z1968,Z1968⟩,⟨Z2836,Z6684,Z2836,Z2836⟩⟩,⟨⟨Z546,(R Z4903 u127 127),Z7541,Z546⟩,⟨Z1377,Z5537,Z1377,Z1377⟩,⟨Z2193,Z6170,Z2193,Z2193⟩,⟨(R u57 Z3106 57),(R Z6845 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z723,Z5083,Z7644,Z723⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6328,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3432,Z6961,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,Z3722,(R Z7282 u125 125),Z176⟩,⟨Z1018,(R Z5276 u127 127),Z7823,Z1018⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨Z2676,(R Z6566 u125 125),Z2676,Z2676⟩⟩,⟨⟨Z366,Z4632,(R Z7465 u122 122),Z366⟩,⟨(R u71 Z1180 71),Z5406,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2014,Z5992,Z2014,Z2014⟩,⟨(R Z2892 u104 104),Z6721,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z591,Z4942,Z7559,Z591⟩,⟨(R u32 Z1414 32),Z5564,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z6875 u122 122),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z768 71),Z5132,Z7667,(R u71 Z768 71)⟩,⟨(R u32 Z1636 32),Z5726,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z6364,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3491,(R Z6981 u125 125),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z192,Z3810,Z7330,Z192⟩,⟨Z1040,Z5317,(R (R Z7847 u122 122) u125 125),Z1040⟩,⟨(R (R Z1865 u104 104) u108 108),Z5848,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2754,Z6602,Z2754,Z2754⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4752,(R Z7488 u125 125),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1219 32),Z5433,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z6024,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z6787,Z2965,Z2965⟩⟩,⟨⟨Z634,Z5014,(R Z7577 u125 125),Z634⟩,⟨(R u96 Z1457 96),(R Z5586 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2307,Z6258,Z2307,Z2307⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6916 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5160,(R Z7738 u122 122),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5747,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z6400 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,(R Z7015 u125 125),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7199 u122 122),(R u65 Z68 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5204,(R Z7768 u125 125),(R (R Z958 u17 17) u51 51)⟩,⟨Z1755,(R Z5778 u127 127),Z1755,Z1755⟩,⟨(R Z2574 u122 122),(R Z6448 u125 125),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z287,Z3864,(R Z7392 u122 122),Z287⟩,⟨Z1124,Z5365,Z1124,Z1124⟩,⟨Z1943,(R Z5870 u127 127),Z1943,Z1943⟩,⟨Z2795,(R Z6652 u125 125),Z2795,Z2795⟩⟩,⟨⟨Z512,Z4854,Z7526,Z512⟩,⟨(R Z1329 u25 25),Z5494,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨Z3056,Z6819,Z3056,Z3056⟩⟩,⟨⟨Z695,Z5063,(R Z7617 u125 125),Z695⟩,⟨(R u96 Z1546 96),(R Z5652 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2347 u125 125),Z6300,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3397,Z6946,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3668,Z7255,Z158⟩,⟨Z992,Z5258,(R Z7805 u122 122),Z992⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨Z2648,(R Z6492 u125 125),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z335 71),Z4028,Z7429,(R u71 Z335 71)⟩,⟨Z1147,Z5388,Z1147,Z1147⟩,⟨(R Z1972 u104 104),Z5962,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6696,Z2840,Z2840⟩⟩,⟨⟨Z557,Z4908,(R Z7545 u125 125),Z557⟩,⟨(R u89 Z1388 89),(R Z5541 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨(R u57 Z3112 57),(R Z6855 u125 125),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z740,Z5095,(R Z7651 u125 125),Z740⟩,⟨(R u32 Z1582 32),Z5702,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z6336,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,Z6965,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z180,Z3756,(R Z7289 u125 125),Z180⟩,⟨Z1023,Z5287,(R Z7827 u122 122),Z1023⟩,⟨Z1825,Z5828,Z1825,Z1825⟩,⟨Z2680,Z6574,Z2680,Z2680⟩⟩,⟨⟨(R Z378 u7 7),(R Z4720 u127 127),Z7472,(R Z378 u7 7)⟩,⟨(R u71 Z1188 71),Z5410,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u71 Z2018 71),Z6000,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6728 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4951 u127 127),(R Z7563 u125 125),(R Z613 u108 108)⟩,⟨(R u32 Z1426 32),Z5572,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u108 108),Z6220,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,Z6879,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5143,Z7673,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5730,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),Z6372,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,(R Z6998 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3823,Z7341,(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5331,(R Z7851 u125 125),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5853,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2764,Z6612,Z2764,Z2764⟩⟩,⟨⟨Z496,Z4763,(R Z7498 u122 122),Z496⟩,⟨(R u96 Z1235 96),Z5462,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨Z3005,Z6796,Z3005,Z3005⟩⟩,⟨⟨Z654,(R Z5020 u127 127),(R Z7594 u122 122),Z654⟩,⟨(R Z1488 u25 25),Z5608,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2314,Z6266,Z2314,Z2314⟩,⟨Z3326,Z6922,Z3326,Z3326⟩⟩,⟨⟨Z922,(R Z5177 u127 127),(R Z7747 u125 125),Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5751 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2479 112),Z6412,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R Z7019 u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3641,(R Z7214 u125 125),Z87⟩,⟨Z967,Z5220,Z7778,Z967⟩,⟨Z1759,Z5783,Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3874,(R Z7397 u125 125),Z291⟩,⟨Z1128,Z5371,Z1128,Z1128⟩,⟨Z1950,Z5875,Z1950,Z1950⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6662 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4863,(R Z7530 u125 125),Z531⟩,⟨(R u89 Z1336 89),(R Z5507 u127 127),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2171,Z6084,Z2171,Z2171⟩,⟨Z3074,Z6823,Z3074,Z3074⟩⟩,⟨⟨Z705,Z5067,(R Z7624 u122 122),Z705⟩,⟨(R u96 Z1556 96),Z5668,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3417,Z6951,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3699,(R Z7269 u122 122),(R (R Z162 u2 2) u3 3)⟩,⟨Z997,Z5262,Z7810,Z997⟩,⟨Z1800,Z5811,Z1800,Z1800⟩,⟨Z2664,Z6542,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z345 71),Z4400,(R Z7450 u122 122),(R u71 Z345 71)⟩,⟨Z1159,Z5394,Z1159,Z1159⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨Z2866,(R (R Z6706 u122 122) u125 125),Z2866,Z2866⟩⟩,⟨⟨(R Z561 u73 73),Z4915,(R Z7549 u122 122),(R Z561 u73 73)⟩,⟨(R u89 Z1398 89),(R Z5550 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2211,Z6194,Z2211,Z2211⟩,⟨Z3121,(R Z6862 u125 125),Z3121,Z3121⟩⟩,⟨⟨Z747,Z5110,Z7656,Z747⟩,⟨(R u96 Z1603 96),Z5709,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6344,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z184,Z3761,(R Z7304 u122 122),Z184⟩,⟨Z1029,(R Z5302 u127 127),(R (R Z7831 u122 122) u125 125),Z1029⟩,⟨Z1834,Z5832,Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u71 Z385 71),Z4734,Z7477,(R u71 Z385 71)⟩,⟨(R u71 Z1194 71),(R Z5414 u127 127),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2949 57),(R Z6761 u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4981,Z7568,Z618⟩,⟨(R u96 Z1440 96),(R Z5576 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6234,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3235,Z6902,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5147 u127 127),(R Z7679 u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5739,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6382,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3505,Z7004,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3828,(R Z7361 u125 125),Z247⟩,⟨(R (R Z1089 u69 69) u81 81),Z5337,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1899,Z5857,Z1899,Z1899⟩,⟨Z2774,Z6624,Z2774,Z2774⟩⟩,⟨⟨Z500,Z4774,Z7503,Z500⟩,⟨(R u96 Z1242 96),(R Z5472 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z6044,Z2110,Z2110⟩,⟨(R u57 Z3015 57),Z6800,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z667 u73 73),(R Z5028 u127 127),(R Z7602 u122 122),(R Z667 u73 73)⟩,⟨(R u89 Z1504 89),Z5621,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2326,Z6274,Z2326,Z2326⟩,⟨Z3335,(R Z6929 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z926,Z5185,(R Z7753 u125 125),Z926⟩,⟨Z1723,(R Z5760 u127 127),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3577,Z7025,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3614,(R Z7031 u122 122),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z931 u81 81),(R Z5192 u127 127),Z7761,(R Z931 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5770,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6432,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z261,Z3854,(R Z7376 u125 125),Z261⟩,⟨Z1101,Z5348,Z1101,Z1101⟩,⟨(R Z1922 u69 69),(R Z5862 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2781,Z6640,Z2781,Z2781⟩⟩,⟨⟨Z505,Z4803,Z7508,Z505⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5479,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R (R Z3047 u121 121) u127 127),(R Z6805 u125 125),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z677,Z5042,Z7610,Z677⟩,⟨(R u32 Z1523 32),(R Z5642 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,(R Z6284 u122 122),Z2336,Z2336⟩,⟨Z3352,Z6936,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,Z7232,(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z5233,(R Z7788 u122 122),Z979⟩,⟨Z1765,Z5792,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3879,Z7409,(R Z296 u69 69)⟩,⟨Z1138,Z5376,Z1138,Z1138⟩,⟨Z1959,Z5934,Z1959,Z1959⟩,⟨Z2823,Z6676,Z2823,Z2823⟩⟩,⟨⟨Z543,(R Z4893 u127 127),(R Z7536 u122 122),Z543⟩,⟨(R Z1359 u122 122),(R Z5531 u127 127),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6094,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3101 u108 108) u122 122),(R Z6828 u125 125),(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨Z719,Z5075,(R (R Z7631 u122 122) u125 125),Z719⟩,⟨(R u32 Z1575 32),Z5681,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z6322,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,Z6957,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z173,Z3715,(R Z7275 u122 122),Z173⟩,⟨Z1015,(R Z5267 u127 127),(R Z7817 u125 125),Z1015⟩,⟨Z1813,(R Z5816 u127 127),Z1813,Z1813⟩,⟨Z2673,(R Z6558 u122 122),Z2673,Z2673⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4588 u127 127),Z7457,(R u71 (R Z350 u69 69) 71)⟩,⟨Z1175,Z5403,Z1175,Z1175⟩,⟨Z1989,Z5982,Z1989,Z1989⟩,⟨(R Z2887 u104 104),Z6716,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z569,Z4932,Z7555,Z569⟩,⟨Z1403,Z5561,Z1403,Z1403⟩,⟨Z2229,Z6206,Z2229,Z2229⟩,⟨Z3181,Z6869,Z3181,Z3181⟩⟩,⟨⟨(R u71 Z764 71),Z5125,(R Z7664 u122 122),(R u71 Z764 71)⟩,⟨(R u32 Z1629 32),Z5720,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6354,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z6978,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z189,Z3794,Z7323,Z189⟩,⟨Z1037,Z5308,(R (R Z7841 u122 122) u125 125),Z1037⟩,⟨Z1848,Z5840,Z1848,Z1848⟩,⟨Z2748,Z6596,Z2748,Z2748⟩⟩,⟨⟨Z472,Z4746,(R Z7485 u125 125),Z472⟩,⟨(R u32 Z1215 32),Z5427,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R Z6018 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R Z6778 u125 125),Z2958,Z2958⟩⟩,⟨⟨Z628,Z5004,Z7573,Z628⟩,⟨(R u96 Z1451 96),Z5582,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6246,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6910,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5154,(R Z7685 u122 122),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),(R Z6392 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,Z7009,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3618,(R (R Z7035 u122 122) u125 125),(R u65 Z65 65)⟩,⟨Z936,Z5201,(R Z7765 u125 125),Z936⟩,⟨Z1752,Z5775,Z1752,Z1752⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z3861,(R Z7382 u125 125),Z284⟩,⟨Z1119,Z5360,Z1119,Z1119⟩,⟨Z1931,Z5866,Z1931,Z1931⟩,⟨Z2785,Z6646,Z2785,Z2785⟩⟩,⟨⟨(R Z509 u73 73),Z4839,Z7522,(R Z509 u73 73)⟩,⟨Z1307,Z5486,Z1307,Z1307⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨Z3052,Z6814,Z3052,Z3052⟩⟩,⟨⟨Z692,(R Z5056 u127 127),Z7614,Z692⟩,⟨(R u32 Z1533 32),Z5648,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u125 125),Z6294,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3393,(R Z6943 u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z7249,(R u65 Z129 65)⟩,⟨(R Z986 u81 81),Z5248,(R Z7800 u122 122),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5798,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z6484 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R Z7422 u125 125),(R u71 Z331 71)⟩,⟨Z1142,Z5380,Z1142,Z1142⟩,⟨Z1969,(R Z5950 u125 125),Z1969,Z1969⟩,⟨(R Z2837 u127 127),(R Z6686 u125 125),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z547,Z4904,Z7542,Z547⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨Z3108,Z6846,Z3108,Z3108⟩⟩,⟨⟨Z724,Z5086,Z7646,Z724⟩,⟨(R u32 Z1579 32),Z5694,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z6330,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,Z6962,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z177,Z3724,(R Z7284 u122 122),Z177⟩,⟨Z1019,Z5280,(R Z7824 u122 122),Z1019⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨Z2677,(R Z6568 u125 125),Z2677,Z2677⟩⟩,⟨⟨(R Z374 u7 7),Z4676,(R Z7467 u125 125),(R Z374 u7 7)⟩,⟨Z1185,(R Z5407 u127 127),Z1185,Z1185⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6722,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z593,Z4946,(R Z7560 u125 125),Z593⟩,⟨(R u32 Z1419 32),(R Z5565 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨(R (R Z3206 u122 122) u125 125),Z6876,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z773,(R Z5137 u127 127),(R Z7670 u122 122),Z773⟩,⟨(R u32 Z1639 32),Z5727,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2411 48),Z6366,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3493,Z6992,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z193,Z3813,(R Z7331 u125 125),Z193⟩,⟨Z1041,Z5322,(R Z7848 u125 125),Z1041⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5849 u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6604,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4757,Z7489,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1221 32),(R Z5453 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z6026 u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R Z6790 u122 122),Z2999,Z2999⟩⟩,⟨⟨(R u5 Z638 5),Z5015,Z7589,(R u5 Z638 5)⟩,⟨(R u96 Z1458 96),(R Z5597 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6260,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6917,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5164 u127 127),(R Z7740 u125 125),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5748,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6402,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,Z7016,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7201 u125 125),(R u65 Z69 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5208,(R Z7773 u122 122),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,Z3866,(R Z7394 u125 125),Z288⟩,⟨Z1125,Z5368,Z1125,Z1125⟩,⟨Z1945,(R Z5871 u127 127),Z1945,Z1945⟩,⟨Z2796,Z6654,Z2796,Z2796⟩⟩,⟨⟨Z518,Z4859,Z7527,Z518⟩,⟨(R Z1330 u25 25),Z5503,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,Z6076,Z2162,Z2162⟩,⟨Z3066,Z6820,Z3066,Z3066⟩⟩,⟨⟨Z697,Z5064,Z7618,Z697⟩,⟨(R u96 Z1547 96),Z5658,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6302,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,Z6947,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7256 u125 125),Z159⟩,⟨Z993,Z5259,Z7806,Z993⟩,⟨Z1797,Z5807,Z1797,Z1797⟩,⟨(R (R Z2651 u50 50) u51 51),Z6534,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z336 71),Z4148,(R Z7431 u122 122),(R u71 Z336 71)⟩,⟨Z1148,(R Z5389 u127 127),Z1148,Z1148⟩,⟨(R Z1973 u104 104),Z5964,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,(R Z6698 u125 125),Z2841,Z2841⟩⟩,⟨⟨Z558,Z4910,Z7546,Z558⟩,⟨(R u89 Z1389 89),Z5543,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2205,Z6184,Z2205,Z2205⟩,⟨Z3115,Z6857,Z3115,Z3115⟩⟩,⟨⟨Z743,Z5097,Z7653,Z743⟩,⟨(R u96 Z1599 96),(R Z5704 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z6338 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,(R Z6968 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z181,Z3758,(R Z7290 u122 122),Z181⟩,⟨Z1025,Z5288,Z7828,Z1025⟩,⟨Z1826,Z5829,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6576,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z379,(R Z4728 u127 127),(R Z7473 u125 125),Z379⟩,⟨(R u71 Z1190 71),(R Z5411 u127 127),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6730 u125 125),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4957,(R Z7564 u122 122),(R Z614 u108 108)⟩,⟨(R u32 Z1430 32),Z5573,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u108 108),(R Z6224 u122 122),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3226,(R Z6881 u122 122),Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5144,(R Z7675 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),(R Z5731 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),Z6374,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,Z6999,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3825,(R Z7342 u125 125),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1070,Z5334,(R (R Z7852 u122 122) u125 125),Z1070⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨Z497,Z4768,Z7499,Z497⟩,⟨(R u96 Z1236 96),Z5464,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6038,Z2084,Z2084⟩,⟨Z3006,Z6797,Z3006,Z3006⟩⟩,⟨⟨Z660,Z5022,Z7595,Z660⟩,⟨(R u89 Z1497 89),Z5610,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2315,Z6267,Z2315,Z2315⟩,⟨Z3328,Z6923,Z3328,Z3328⟩⟩,⟨⟨Z923,(R Z5182 u127 127),Z7750,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5757,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2480 112),Z6414,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,Z7020,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R Z7224 u122 122),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z5221 u127 127),(R Z7779 u122 122),Z968⟩,⟨Z1760,Z5784,Z1760,Z1760⟩,⟨(R u113 Z2612 113),Z6464,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3875,Z7404,Z292⟩,⟨Z1131,(R Z5372 u127 127),Z1131,Z1131⟩,⟨Z1955,Z5879,Z1955,Z1955⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6664 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4867 u127 127),Z7532,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),(R Z5508 u127 127),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨Z3075,Z6824,Z3075,Z3075⟩⟩,⟨⟨Z706,Z5068,(R Z7626 u125 125),Z706⟩,⟨(R u96 Z1557 96),Z5669,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6314,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3418,Z6952,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3703,Z7270,(R (R Z163 u2 2) u3 3)⟩,⟨Z999,Z5263,(R Z7811 u125 125),Z999⟩,⟨Z1801,Z5812,Z1801,Z1801⟩,⟨Z2666,Z6544,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z346 71),Z4492,Z7451,(R u71 Z346 71)⟩,⟨Z1161,Z5395,Z1161,Z1161⟩,⟨Z1978,Z5974,Z1978,Z1978⟩,⟨Z2867,(R (R Z6708 u122 122) u125 125),Z2867,Z2867⟩⟩,⟨⟨(R Z562 u73 73),Z4916,Z7550,(R Z562 u73 73)⟩,⟨(R u89 Z1399 89),Z5557,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2212,Z6196,Z2212,Z2212⟩,⟨Z3163,Z6865,Z3163,Z3163⟩⟩,⟨⟨(R Z748 u7 7),Z5113,(R Z7657 u122 122),(R Z748 u7 7)⟩,⟨(R u96 Z1604 96),Z5712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z6346 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,Z6973,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z185,Z3762,(R Z7306 u125 125),Z185⟩,⟨Z1030,Z5303,(R Z7832 u125 125),Z1030⟩,⟨Z1839,Z5833,Z1839,Z1839⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4741,(R Z7478 u125 125),Z391⟩,⟨Z1196,Z5415,Z1196,Z1196⟩,⟨(R Z2024 u104 104),Z6010,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2950 57),Z6762,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u5 Z620 5),Z4989,Z7569,(R u5 Z620 5)⟩,⟨(R u96 Z1444 96),Z5577,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6238,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,Z6903,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5148,Z7680,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5740,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6384,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3506,Z7005,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3829,(R Z7367 u122 122),(R u5 Z249 5)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5338,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨Z2775,(R Z6626 u125 125),Z2775,Z2775⟩⟩,⟨⟨Z501,Z4778,Z7504,Z501⟩,⟨(R u96 Z1244 96),Z5473,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2130 u121 121),Z6046,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3018,Z6801,Z3018,Z3018⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5034,Z7603,(R (R Z669 u69 69) u73 73)⟩,⟨(R u89 Z1509 89),(R Z5624 u127 127),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2328,Z6276,Z2328,Z2328⟩,⟨Z3337,(R Z6931 u125 125),Z3337,Z3337⟩⟩,⟨⟨Z927,(R Z5186 u127 127),(R Z7756 u122 122),Z927⟩,⟨(R (R Z1733 u33 33) u50 50),Z5764,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2509 113),Z6422,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R Z7026 u125 125),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42517 ok42517)
