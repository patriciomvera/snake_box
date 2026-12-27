import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s21159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860492) (lf 57349) (lf 57349)) (node (lf 3825606693) (lf 105015708942384) (lf 3825606693) (lf 3825606693)) (node (lf 1098999269653250196) (lf 129757136912476) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16846250203)) (node (node (lf 10403029131) (lf 7600842268271616311320) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 8560117987306438590472) (lf 16443138197) (lf 16443138197)) (lf 1892581) (lf 9482761497348356702400)) (node (node (lf 1220755) (lf 7822347324439237607470) (lf 1220755) (lf 1220755)) (node (lf 96718788228421268288241696) (lf 115458653700116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906726091) (lf 3457357)) (node (node (lf 270351) (lf 9298276011418640646208) (lf 270351) (lf 270351)) (node (lf 51132458639373) (lf 1044936275599491120) (lf 51132458639373) (lf 51132458639373)) (lf 68727597867093) (lf 107212048007184))) (node (node (node (lf 1597579) (lf 6715398548333900709904) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 13154902084) (lf 11745452171) (lf 11745452171)) (lf 138003542139083) (lf 139105067180253)) (node (node (lf 1171471) (lf 7822257240352062128152) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 666609713886167052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 3293461)) (node (node (lf 10268893319) (lf 864791189114060854) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 127550328537124) (lf 1728707) (lf 1728707)) (lf 16980484325) (lf 3318163)) (node (node (lf 1826967) (lf 1117015860944044108) (lf 1826967) (lf 1826967)) (node (lf 16040714383) (lf 14093533232) (lf 16040714383) (lf 16040714383)) (lf 16980549861) (lf 954870333587488792))) (node (node (node (lf 10000375941) (lf 7822257235954015617040) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 15839256684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 68725987057749) (lf 2105595)) (node (node (lf 26939175837705) (lf 1134990677303197720) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 1044912086343614476) (lf 12416639129) (lf 12416639129)) (lf 1892455) (lf 3162419)) (node (node (lf 88520954912905) (lf 8855392020763685584954) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503843527) (lf 13556596772) (lf 15503843527) (lf 15503843527)) (lf 8855513644349823500462) (lf 3375473)) (node (node (lf 15100813465) (lf 9150666041026793046100) (lf 15100813465) (lf 15100813465)) (node (lf 120410953392339) (lf 120958627840056) (lf 120410953392339) (lf 120410953392339)) (lf 16577650871) (lf 1116988376039227438))) (node (node (node (lf 1122313) (lf 1116971880478769168) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 909801896485879816) (lf 4362477585) (lf 4362477585)) (lf 1843423) (lf 8658034801)) (node (node (lf 5570453523) (lf 9297978763947629002798) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078634) (lf 129751768203276) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8121098345) (lf 3178821)) (node (node (lf 14698111123) (lf 8043735284817523802176) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 8560118003799113007142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1153054011731837160) (lf 3441021)) (node (node (lf 127005875298439) (lf 1044909887320743944) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327135158293) (lf 8560280149878373056580) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284712) (lf 981891934036115520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987066810892384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 778288) (lf 7046897701) (lf 7046897701)) (lf 135804116066455) (lf 2072701)) (node (node (lf 13624270987) (lf 8855220865286147522584) (lf 13624270987) (lf 13624270987)) (node (lf 16376021140) (lf 107761266884616) (lf 16376021140) (lf 16376021140)) (lf 1876131) (lf 3285391)) (node (node (lf 1253525) (lf 8043735274921919152174) (lf 1253525) (lf 1253525)) (node (lf 140750441922744) (lf 134150351650836) (lf 140750441922744) (lf 140750441922744)) (lf 16846250187) (lf 3490127)) (node (node (lf 188431) (lf 1008919572671742028) (lf 188431) (lf 188431)) (node (lf 12249124504285601153036) (lf 909834881834975280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 13724936103172250566740) (lf 1080953530431176720))) (node (node (node (lf 1089541) (lf 7822203192758487072784) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1044943972181205062) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9224371956933029675210) (lf 139104664527069)) (node (node (lf 5301739535) (lf 8043645190834743672856) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 801717702841630732) (lf 1515577) (lf 1515577)) (lf 7315693637) (lf 3359007)) (node (node (lf 14429642899) (lf 954863182198439990) (lf 14429642899) (lf 14429642899)) (node (lf 11953868503918561476612) (lf 11945787428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7584211023) (lf 3473761)) (node (node (lf 2214797329) (lf 8265096221399022469198) (lf 2214797329) (lf 2214797329)) (node (lf 1695889) (lf 15838576688) (lf 1695889) (lf 1695889)) (lf 2023543) (lf 819750800632234030))) (node (node (node (lf 4764803079) (lf 7822284257551779889168) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 1062970465587028060) (lf 131403384938639) (lf 131403384938639)) (lf 123709890978005) (lf 2056439)) (node (node (lf 10035244966473436872716) (lf 8265096191712208519192) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12953526425) (lf 8707691942095406694412) (lf 12953526425) (lf 12953526425)) (lf 16040927463) (lf 3424567)) (node (node (lf 720660063086346376) (lf 981890277923455040) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8486466157489704943750) (lf 14764703780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577380161132323242088) (lf 3506545)) (node (node (lf 352291) (lf 9150593986731289870426) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 14764703804) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445950943288) (lf 927848737836482614))) (node (node (node (lf 9731907719) (lf 9298113855443775946768) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 7231871349203642138632) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 8657969217)) (node (node (lf 14161191059) (lf 7822284274044454305838) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 9932406804) (lf 532543) (lf 532543)) (lf 16712016103) (lf 3293509)) (node (node (lf 14832328853) (lf 9298113881832055013440) (lf 14832328853) (lf 14832328853)) (node (lf 120410416439435) (lf 8560235097389424853030) (lf 120410416439435) (lf 120410416439435)) (lf 16577896691) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 105013292957716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330785989) (lf 8560235117180634153034) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315186360) (lf 1080971125838446656)))) (node (node (node (node (lf 1335429) (lf 6862873421732043227152) (lf 1335429) (lf 1335429)) (node (lf 7046832137) (lf 12819251250) (lf 7046832137) (lf 7046832137)) (lf 1108007568553853078) (lf 68727329235005)) (node (node (lf 1155085) (lf 819738700165857304) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8117477194329896861704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892515) (lf 3178765)) (node (node (lf 1220741) (lf 9298113871936450363438) (lf 1220741) (lf 1220741)) (node (lf 1597507) (lf 11140382756) (lf 1597507) (lf 1597507)) (lf 62129722662989) (lf 3277139)) (node (node (lf 1319055) (lf 1008922871206674508) (lf 1319055) (lf 1319055)) (node (lf 12322848423038629232654) (lf 1044942872669356080) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16980549875) (lf 783709901133471768))) (node (node (node (lf 2483134469) (lf 9150368766067990708240) (lf 2483134469) (lf 2483134469)) (node (lf 15839084684) (lf 14093639762) (lf 15839084684) (lf 15839084684)) (lf 9224371956382669815962) (lf 1153060609606910172)) (node (node (lf 11745239183) (lf 9298023787849274884120) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 9395535884) (lf 3825655833) (lf 3825655833)) (lf 6778560549) (lf 3227941)) (node (node (lf 7896026202252887867526) (lf 1135007169977614390) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369674949) (lf 127550328635428) (lf 15369674949) (lf 15369674949)) (lf 16175194347) (lf 3162467)) (node (node (lf 6509830161) (lf 8265105228598277226574) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 120958225186866) (lf 1843345) (lf 1843345)) (lf 16712130803) (lf 95668450983982))) (node (node (node (lf 11208302727) (lf 8855301925681393827856) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 7231790284410349322248) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101305045) (lf 2023615)) (node (node (lf 9731940489) (lf 8265123213309972791320) (lf 9731940489) (lf 9731940489)) (node (lf 1116998273120780440) (lf 8560172032700990390284) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16040911047) (lf 3350935)) (node (node (lf 828750302635262088) (lf 1135012667535753280) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1908933) (lf 1062977062656868388) (lf 1908933) (lf 1908933)) (lf 13577380161132188991536) (lf 3375481)) (node (node (lf 1466531) (lf 9298276037806919712880) (lf 1466531) (lf 1466531)) (node (lf 8929206032956583854226) (lf 111063828348996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710125199416) (lf 1008908582051905594))) (node (node (node (lf 10268844169) (lf 8855446040869469945872) (lf 10268844169) (lf 10268844169)) (node (lf 12282388627) (lf 8560054936911655288840) (lf 12282388627) (lf 12282388627)) (lf 12987084341976450695200) (lf 17249050849)) (node (node (lf 14161240211) (lf 9150449847353957941294) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 882786895388868628) (lf 1581247) (lf 1581247)) (lf 16712081641) (lf 3227975)) (node (node (lf 14832377997) (lf 8855419045659984740416) (lf 14832377997) (lf 14832377997)) (node (lf 1053962173196812426) (lf 93462515286058) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880275) (lf 783715955024183312)) (node (node (lf 2617548809) (lf 1062954525352886292) (lf 2617548809) (lf 2617548809)) (node (lf 134704470319253) (lf 129755928952906) (lf 134704470319253) (lf 134704470319253)) (lf 8389615675) (lf 113262784528460)))) (node (node (node (node (lf 1335431) (lf 8264825971336519286800) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601250) (lf 12348809272) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 104576584825608357357961290) (lf 114852675792889672658288700)) (node (node (lf 1207006482449645572) (lf 9150404799263056248856) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107859607) (lf 127552476479496) (lf 101717107859607) (lf 101717107859607)) (lf 1990851) (lf 3490065)) (node (node (lf 3691192343) (lf 8855446057362144362542) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 4026925092) (lf 680003) (lf 680003)) (lf 16175177963) (lf 3391835)) (node (node (lf 1564827) (lf 1008923970718318668) (lf 1564827) (lf 1564827)) (node (lf 16040714443) (lf 13556596784) (lf 16040714443) (lf 16040714443)) (lf 16980582645) (lf 878307490654584856))) (node (node (node (lf 4630814725) (lf 8855256889685120040976) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 14764728412) (lf 1433647) (lf 1433647)) (lf 68725987057755) (lf 1056879)) (node (node (lf 13892706439) (lf 981868287690899480) (lf 13892706439) (lf 13892706439)) (node (lf 8120705081) (lf 882782497342357516) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 3162411)) (node (node (lf 10330428900450345598996) (lf 8855301948771138011194) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12027736550504854511682) (lf 1044942872669356068) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040943791) (lf 3211625)) (node (node (lf 1581217) (lf 9298276019115222040654) (lf 1581217) (lf 1581217)) (node (lf 102158438020456222141603906) (lf 8707746009480191049784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 1008901984982138926))) (node (node (node (lf 11208417415) (lf 963849490866470928) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 74770012209160) (lf 7583703087) (lf 7583703087)) (lf 794719) (lf 8658067577)) (node (node (lf 3422724115) (lf 9298275989428408090648) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 8707773006888699510796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15503777959) (lf 3473729)) (node (node (lf 1269899) (lf 8265069192104676802624) (lf 1269899) (lf 1269899)) (node (lf 127556637982856) (lf 882796790993518630) (lf 127556637982856) (lf 127556637982856)) (lf 141303419347177) (lf 3539321)) (node (node (lf 6912663591) (lf 12818907144) (lf 6912663591) (lf 6912663591)) (node (lf 64327672045651) (lf 120959433146436) (lf 64327672045651) (lf 64327672045651)) (lf 141303956283625) (lf 107215269232704))) (node (node (node (lf 2885787659) (lf 9298275985030361579536) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 1044909887320358920) (lf 16308920467) (lf 16308920467)) (lf 1153045214564941984) (lf 17249018049)) (node (node (lf 10182981044251920580612) (lf 1008901980485681198) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 101165002326036) (lf 1581121) (lf 1581121)) (lf 7315742795) (lf 3244363)) (node (node (lf 120957017735316) (lf 9150593972437638709312) (lf 120957017735316) (lf 120957017735316)) (node (lf 59929625469003) (lf 11945787440) (lf 59929625469003) (lf 59929625469003)) (lf 16309182643) (lf 864780748316999696)) (node (node (lf 7046832167) (lf 1826852) (lf 7046832167) (lf 7046832167)) (node (lf 134704470204565) (lf 127557442535506) (lf 134704470204565) (lf 134704470204565)) (lf 16980599003) (lf 123156241842252))))) (node (node (node (node (node (lf 90117) (lf 963883583041880142) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 115461539381296) (lf 3288637449) (lf 3288637449)) (node (lf 47834326425623) (lf 134155183489116) (lf 47834326425623) (lf 47834326425623)) (lf 16846250171)) (node (node (lf 11476770955) (lf 7822203197156533583896) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 9127297032) (lf 16443187349) (lf 16443187349)) (lf 1925349) (lf 3162371)) (node (node (lf 14295408787) (lf 8265069182209072152622) (lf 14295408787) (lf 14295408787)) (node (lf 96718788228421268288176160) (lf 120956211920916) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906726059) (lf 3359055)) (node (node (lf 778273) (lf 954876376337989708) (lf 778273) (lf 778273)) (node (lf 59928551661581) (lf 1062950674377408560) (lf 59928551661581) (lf 59928551661581)) (lf 66528306045013) (lf 963877532305375248))) (node (node (node (lf 1335443) (lf 7084333429808762830864) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 13154115652) (lf 15772016811) (lf 15772016811)) (lf 121510733373595) (lf 141304224719085)) (node (node (lf 1140973579) (lf 864774696439644184) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 81373255860236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258181) (lf 3326229)) (node (node (lf 12282175639) (lf 8855301946572114755638) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 129749620228132) (lf 1613893) (lf 1613893)) (lf 1135039063399416036) (lf 3375457)) (node (node (lf 1564815) (lf 1117024657037197388) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 1098993765584617520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980549845) (lf 1008895936929988632))) (node (node (node (lf 13221601413) (lf 8264979093723850162192) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 15838576735) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 68725987057741) (lf 2105591)) (node (node (lf 82208726765350394861289480) (lf 7822347312344609701912) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 7231952416195958210572) (lf 16711622839) (lf 16711622839)) (lf 7047274567) (lf 3227955)) (node (node (lf 101715094446217) (lf 927847081589702720) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893165191) (lf 990902974870536228) (lf 13893165191) (lf 13893165191)) (lf 1974385) (lf 3408241)) (node (node (lf 12953329809) (lf 9298239993616737894484) (lf 12953329809) (lf 12953329809)) (node (lf 133605092925651) (lf 127555697705016) (lf 133605092925651) (lf 133605092925651)) (lf 9150697582724241866934) (lf 1135002774548742190))) (node (node (node (lf 1140924423) (lf 1134986279256686608) (lf 1140924423) (lf 1140924423)) (node (lf 7583834161) (lf 9127100424) (lf 7583834161) (lf 7583834161)) (lf 1827035) (lf 8658034785)) (node (node (lf 10134659219) (lf 7822257252446690033710) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 134149814779916) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13282196226605860044900) (lf 3195205)) (node (node (lf 14698111115) (lf 8265096213702441074752) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 11140562982) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7852679251) (lf 3539325)) (node (node (lf 819750800901554310) (lf 12818939916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045637) (lf 8707854102468317904964) (lf 64327672045637) (lf 64327672045637)) (lf 9445854497302812360888) (lf 1008911880586788928)))) (node (node (node (node (lf 1106053) (lf 1135030262339436640) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 1826864) (lf 7046733833) (lf 7046733833)) (lf 1108007568553951430) (lf 68727732084845)) (node (node (lf 11476885643) (lf 9150368770466037219352) (lf 11476885643) (lf 11476885643)) (node (lf 16376070292) (lf 8560172030501967134728) (lf 16376070292) (lf 16376070292)) (lf 1925351) (lf 3326211)) (node (node (lf 14295441557) (lf 8265096203806836424750) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620231119008) (lf 91262686642212) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846250155) (lf 3162451)) (node (node (lf 86441664369572614215221262) (lf 1135020364117164108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601103884) (lf 945863679390810160) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104933028083) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 7895990169053459496976) (lf 872488965) (lf 872488965)) (node (lf 15906201741) (lf 13557555274) (lf 15906201741) (lf 15906201741)) (lf 8191345281055680184474) (lf 9445872513900345131228)) (node (node (lf 5301985295) (lf 8265006119719660945432) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 882782497342259212) (lf 4362543159) (lf 4362543159)) (lf 7315693605) (lf 3522847)) (node (node (lf 12282159239) (lf 1008906378532192310) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512599404548) (lf 12348489764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584210991) (lf 3490145)) (node (node (lf 4362346521) (lf 8855392031758801862734) (lf 4362346521) (lf 4362346521)) (node (lf 16175079631) (lf 16375513136) (lf 16175079631) (lf 16175079631)) (lf 8121147479) (lf 837765199141748782))) (node (node (node (lf 4765048839) (lf 7896071233846752313360) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 7231754255613330292744) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101305051) (lf 2056431)) (node (node (lf 10035244966473436872712) (lf 8855392002071987912728) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711688377) (lf 7453367388276404027404) (lf 16711688377) (lf 16711688377)) (lf 16577798375) (lf 3506487)) (node (node (lf 828750302635278484) (lf 1008911876090331200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630405) (lf 15570108452) (lf 1630405) (lf 1630405)) (lf 13577312605488510992432) (lf 3539313)) (node (node (lf 417827) (lf 9298276025712291807322) (lf 417827) (lf 417827)) (node (lf 8929206034056162730178) (lf 15570108476) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13872528070710259515448) (lf 1008906383028650038))) (node (node (node (lf 10268778631) (lf 9298122862643030704144) (lf 10268778631) (lf 10268778631)) (node (lf 11289920813158002606098) (lf 7453232278088559411208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1585337444088922204) (lf 8657838145)) (node (node (lf 12013723795) (lf 7896071250339426730030) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 1044916484390027284) (lf 516155) (lf 516155)) (lf 136905372803301) (lf 3342661)) (node (node (lf 14832328845) (lf 8265105220901695832128) (lf 14832328845) (lf 14832328845)) (node (lf 1053962173398212802) (lf 120957419880486) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846332147) (lf 107215269134371)) (node (node (lf 8486322024707295297670) (lf 909832138022010900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206611) (lf 8707809069770579001418) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410180968632) (lf 1116999922857476160)))) (node (node (node (node (lf 1597573) (lf 7084234350616960499728) (lf 1597573) (lf 1597573)) (node (lf 7046897673) (lf 11946156082) (lf 7046897673) (lf 7046897673)) (lf 9076798001593970114710) (lf 68726792364093)) (node (node (lf 42332338626571) (lf 7822239225953552613400) (lf 42332338626571) (lf 42332338626571)) (node (lf 101717107957927) (lf 8707773004689676255240) (lf 101717107957927) (lf 101717107957927)) (lf 1990891) (lf 3326221)) (node (node (lf 1745045) (lf 8265105211006091182126) (lf 1745045) (lf 1745045)) (node (lf 565315) (lf 1044926379994693668) (lf 565315) (lf 565315)) (lf 68727060930637) (lf 3342675)) (node (node (lf 1564833) (lf 1080980466318344268) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 1062957271447273520) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16443662549) (lf 783715955561054232))) (node (node (node (lf 4630618117) (lf 9297942718657935556624) (lf 4630618117) (lf 4630618117)) (node (lf 15839084684) (lf 990907373118521426) (lf 15839084684) (lf 15839084684)) (lf 1810525) (lf 1139548161054703836)) (node (node (lf 11745222795) (lf 927825091357147160) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 990868890009763852) (lf 8120639543) (lf 8120639543)) (lf 15906709733) (lf 3260709)) (node (node (lf 1253401) (lf 8855392018564662329398) (lf 1253401) (lf 1253401)) (node (lf 14295801989) (lf 909834881834975268) (lf 14295801989) (lf 14295801989)) (lf 16175194343) (lf 3309923)) (node (node (lf 6510092321) (lf 8265123242996786741326) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 12348522552) (lf 1974417) (lf 1974417)) (lf 16712130791) (lf 107214061273134))) (node (node (node (lf 13355786375) (lf 9150449830861283524624) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 81372987424776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16980386013) (lf 1958079)) (node (node (lf 10805715081) (lf 9150593950447406153752) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 8707745985290935238668) (lf 1531963) (lf 1531963)) (lf 16040911015) (lf 3375425)) (node (node (lf 3959644179) (lf 7822347334334842257472) (lf 3959644179) (lf 3959644179)) (node (lf 1613961) (lf 1099008059235991588) (lf 1613961) (lf 1613961)) (lf 132507192107241) (lf 3424633)) (node (node (lf 1315106069256880132) (lf 666607518017028104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 8560199085085080240196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554793) (lf 105558217064483))) (node (node (node (lf 684626317392527492) (lf 9298167898639304491024) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308953267) (lf 828737101985349640) (lf 16308953267) (lf 16308953267)) (lf 1585337444088922144) (lf 17249050817)) (node (node (lf 14161436819) (lf 9298023799943902789678) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 909808493555744788) (lf 1564859) (lf 1564859)) (lf 1117024664621465828) (lf 3260743)) (node (node (lf 14832279693) (lf 9150566950839874437184) (lf 14832279693) (lf 14832279693)) (node (lf 51132458688581) (lf 11408900138) (lf 51132458688581) (lf 51132458688581)) (lf 16577880243) (lf 878297594512916496)) (node (node (lf 7046750245) (lf 1062930883168428052) (lf 7046750245) (lf 7046750245)) (node (lf 134705007206597) (lf 134153975529546) (lf 134705007206597) (lf 134705007206597)) (lf 8255135803) (lf 116559171977292)))) (node (node (node (node (lf 1597575) (lf 8855121781696298680336) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 14966784056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 104576584825608357357895706) (lf 114852675792889672121417788)) (node (node (lf 1155211) (lf 9297978751853001097240) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 129751499767816) (lf 135802102669479) (lf 135802102669479)) (lf 1990819) (lf 3522833)) (node (node (lf 5838675991) (lf 9298167915131978907694) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 107756703318052) (lf 1614019) (lf 1614019)) (lf 16980484331) (lf 3473755)) (node (node (lf 1826971) (lf 1135024762163740748) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 990902974870536240) (lf 13893197967) (lf 13893197967)) (lf 16712114405) (lf 89620398833688))) (node (node (node (lf 9463472261) (lf 9297978747454954586128) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 15570821224) (lf 26941189349415) (lf 26941189349415)) (lf 51133398294605) (lf 1056863)) (node (node (lf 13892968591) (lf 1008889885857775640) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 909804095509233676) (lf 66524816023577) (lf 66524816023577)) (lf 15906676933) (lf 3244331)) (node (node (lf 10330428900450345598984) (lf 9150449853951027707962) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12027664488512300269574) (lf 1062957271447273508) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040911055) (lf 3178861)) (node (node (lf 1843361) (lf 8855419056655101018196) (lf 1843361) (lf 1843361)) (node (lf 102157552558725185994768402) (lf 111063023042616) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880247) (lf 1008913530592428078))) (node (node (node (lf 13355901063) (lf 981863889644388368) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622097) (lf 828737101985251336) (lf 35737416622097) (lf 35737416622097)) (lf 778331) (lf 8658067569)) (node (node (lf 5570207763) (lf 7822239238048180518958) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 115458116829196) (lf 138001260109995) (lf 138001260109995)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 1532059) (lf 8855365002464456196160) (lf 1532059) (lf 1532059)) (node (lf 1663051) (lf 11140464678) (lf 1663051) (lf 1663051)) (lf 16175177961) (lf 3187075)) (node (node (lf 100617059360903) (lf 9127583752) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 127556503011396) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283577) (lf 927848738507571264))) (node (node (node (lf 5033271307) (lf 6715398552731947221016) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 1062924286098276360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 942181) (lf 17248952545)) (node (node (lf 1243039678052057092) (lf 1080959575597350958) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222010417) (lf 107762072190996) (lf 35738222010417) (lf 35738222010417)) (lf 7181262891) (lf 3342667)) (node (node (lf 120957017735308) (lf 9298167925027583557696) (lf 120957017735308) (lf 120957017735308)) (node (lf 51132458688525) (lf 882806686598234160) (lf 51132458688525) (lf 51132458688525)) (lf 2007157) (lf 864770297789153296)) (node (node (lf 3825524745) (lf 12819152934) (lf 3825524745) (lf 3825524745)) (node (lf 990909030104334484) (lf 129756465823826) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980598971) (lf 123158389325900))))) (node (node (node (node (node (lf 155653) (lf 1008919577168183374) (lf 155653) (lf 155653)) (node (lf 7046832165) (lf 516144) (lf 7046832165) (lf 7046832165)) (node (lf 12618104422856248672278) (lf 134155988795496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099)) (node (node (lf 13624254603) (lf 7895990173451506008088) (lf 13624254603) (lf 13624254603)) (node (lf 12349489300) (lf 1044909887320457224) (lf 12349489300) (lf 12349489300)) (lf 1990885) (lf 3187075)) (node (node (lf 14295408787) (lf 8855364992568851546158) (lf 14295408787) (lf 14295408787)) (node (lf 96718788228421268019740704) (lf 127553281785876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040943819) (lf 3408207)) (node (node (lf 221207) (lf 963883575726948428) (lf 221207) (lf 221207)) (node (lf 59929625468941) (lf 1098979471933243440) (lf 59929625468941) (lf 59929625468941)) (lf 13724918087124272316500) (lf 1008895936393117712))) (node (node (node (lf 1597587) (lf 783705505100316688) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1062957271447494724) (lf 12550758539) (lf 12550758539)) (lf 138003407855819) (lf 141304224719069)) (node (node (lf 1140973575) (lf 7600923333064909127704) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651826838) (lf 747674506507878412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258149) (lf 3424537)) (node (node (lf 14429659287) (lf 9150449851752004452406) (lf 14429659287) (lf 14429659287)) (node (lf 55531042086981) (lf 134148203610148) (lf 55531042086981) (lf 55531042086981)) (lf 7584211051) (lf 3408225)) (node (node (lf 8191210140627507527822) (lf 1135039055815114828) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843407) (lf 14764703792) (lf 1843407) (lf 1843407)) (lf 16443547861) (lf 1116999920173121560))) (node (node (node (lf 13221666949) (lf 864770298393133072) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 16376127604) (lf 96218744414351) (lf 96218744414351)) (lf 68725718556749) (lf 2105583)) (node (node (lf 10035172900632860393480) (lf 9298086838244058185752) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136902151184567) (lf 7453313345080875483148) (lf 136902151184567) (lf 136902151184567)) (lf 7449927751) (lf 3326259)) (node (node (lf 101715631349897) (lf 954868679756578880) (lf 101715631349897) (lf 101715631349897)) (node (lf 15503909063) (lf 1044946171204288548) (lf 15503909063) (lf 15503909063)) (lf 62129856946281) (lf 3457393)) (node (node (lf 15101075617) (lf 8265123247394833252438) (lf 15101075617) (lf 15101075617)) (node (lf 120410819158163) (lf 129754720993336) (lf 120410819158163) (lf 120410819158163)) (lf 2039929) (lf 878307492667850806))) (node (node (node (lf 1140924421) (lf 8265096187314162008080) (lf 1140924421) (lf 1140924421)) (node (lf 7583703057) (lf 1044909887320260616) (lf 7583703057) (lf 7583703057)) (lf 1827031) (lf 8658034753)) (node (node (lf 10403094675) (lf 864786791067549742) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 8707854071681992327180) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 136905372803303) (lf 3227973)) (node (node (lf 14698373275) (lf 8855392024062220468288) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 8560172046994641551398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7852679219) (lf 3359103)) (node (node (lf 1035927981531652258) (lf 9396019212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995510293) (lf 9003074065242245660740) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664) (lf 1008913531800387648)))) (node (node (node (node (lf 1138821) (lf 6420151563962208682000) (lf 1138821) (lf 1138821)) (node (lf 3825606665) (lf 134153237332016) (lf 3825606665) (lf 3825606665)) (lf 999917328870719638) (lf 68727329366109)) (node (node (lf 13624369291) (lf 9297942723055982067736) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 8707745983091911983112) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3482023)) (node (node (lf 10268876933) (lf 8855392014166615818286) (lf 10268876933) (lf 10268876933)) (node (lf 140750441922720) (lf 882796790993436708) (lf 140750441922720) (lf 140750441922720)) (lf 15772246187) (lf 3195219)) (node (node (lf 1319067) (lf 963886874261880908) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 13153894448) (lf 1695823) (lf 1695823)) (lf 16712114419) (lf 1116999919636250640))) (node (node (node (lf 2483101701) (lf 8264925050528321617936) (lf 2483101701) (lf 2483101701)) (node (lf 1392780) (lf 13556768842) (lf 1392780) (lf 1392780)) (lf 9224371956933029675162) (lf 1153060609606975724)) (node (node (lf 9731956875) (lf 8855301930079440338968) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 909804095509135372) (lf 35737953558553) (lf 35737953558553)) (lf 7852564549) (lf 3178789)) (node (node (lf 14429642887) (lf 1080963973643862070) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 1044936275599491108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960527) (lf 3514795)) (node (node (lf 6509830169) (lf 9298113889528636407886) (lf 6509830169) (lf 6509830169)) (node (lf 16174932113) (lf 1062970465587003440) (lf 16174932113) (lf 16174932113)) (lf 8121147447) (lf 864786796906020910))) (node (node (node (lf 9597689991) (lf 8043645186436697161744) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 8707493781512778776584) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14832853205) (lf 2056383)) (node (node (lf 10035244966473436856328) (lf 9150539907251877609496) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711622809) (lf 107761535320076) (lf 16711622809) (lf 16711622809)) (lf 15638257863) (lf 3522871)) (node (node (lf 828746454143238280) (lf 1080969471202000960) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1908935) (lf 15838576676) (lf 1908935) (lf 1908935)) (lf 13577380161132323242032) (lf 3309941)) (node (node (lf 1368227) (lf 9298240000213807661152) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 15838576700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543863466164280) (lf 878307492936286266))) (node (node (node (lf 9731907717) (lf 8265123208911926280208) (lf 9731907717) (lf 9731907717)) (node (lf 11289920815357025861650) (lf 91268592222216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1585320401457348640) (lf 17249050873)) (node (node (lf 14161207443) (lf 8265006131814288850990) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 8560036929110215540756) (lf 516151) (lf 516151)) (lf 16175145189) (lf 3162439)) (node (node (lf 10805747853) (lf 8855401031261475225664) (lf 10805747853) (lf 10805747853)) (node (lf 981897982089117834) (lf 127554489745446) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443662547) (lf 13086851107)) (node (node (lf 3288653861) (lf 9932890132) (lf 3288653861) (lf 3288653861)) (node (lf 121510330785941) (lf 120959835799626) (lf 121510330785941) (lf 121510330785941)) (lf 2056315) (lf 1135012670153392192)))) (node (node (node (node (lf 1138823) (lf 684626313297985552) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 882810542673657912) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 114852675792889672658419804)) (node (node (lf 42332338626565) (lf 8264961083723387158552) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107957911) (lf 115457848393736) (lf 101717107957911) (lf 101717107957911)) (lf 1925315) (lf 3375377)) (node (node (lf 14295408773) (lf 8855401021365870575662) (lf 14295408773) (lf 14295408773)) (node (lf 581699) (lf 11408850980) (lf 581699) (lf 581699)) (lf 13429734148749317144652) (lf 3424599)) (node (node (lf 1269911) (lf 1117009263874179148) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 1098986069003108400) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104933028069) (lf 864774695634100248))) (node (node (node (lf 2483200005) (lf 7084369458605781860368) (lf 2483200005) (lf 2483200005)) (node (lf 15839084684) (lf 1044950569250971730) (lf 15839084684) (lf 15839084684)) (lf 53332555817045) (lf 1153060609204256988)) (node (node (lf 13892706443) (lf 954846689524023320) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 1044912086343516172) (lf 66524279136281) (lf 66524279136281)) (lf 16443580645) (lf 3309861)) (node (node (lf 31337759285257) (lf 9298276005921082507318) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276495052932) (lf 13153894436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194287) (lf 3342691)) (node (node (lf 1319065) (lf 9150593980134220103758) (lf 1319065) (lf 1319065)) (node (lf 131956429406352) (lf 7453367412465659838520) (lf 131956429406352) (lf 131956429406352)) (lf 16712130775) (lf 954858789453594670))) (node (node (node (lf 11208351879) (lf 9298023783451228373008) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 8559955857719852957704) (lf 4362477615) (lf 4362477615)) (lf 16980353237) (lf 9445859000902036996286)) (node (node (lf 720655664502898824) (lf 9150666008041444212760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 111060070252556) (lf 33539064487979) (lf 33539064487979)) (lf 16577781959) (lf 3408193)) (node (node (lf 6107389979) (lf 7896134310629814681664) (lf 6107389979) (lf 6107389979)) (node (lf 15637979273) (lf 828753594659766310) (lf 15637979273) (lf 15637979273)) (lf 16175194349) (lf 3449251)) (node (node (lf 1368103) (lf 891787499385962504) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 115461874925636) (lf 1744981) (lf 1744981)) (lf 136905775554745) (lf 105564055633984))) (node (node (node (lf 1006739467) (lf 9150666003643397701648) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 882780298319101960) (lf 12550824083) (lf 12550824083)) (lf 17248821469) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 927837185985052718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 9932505108) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 3293511)) (node (node (lf 87971266199692) (lf 9298140903429819285568) (lf 87971266199692) (lf 87971266199692)) (node (lf 59928551710789) (lf 120957688315946) (lf 59928551710789) (lf 59928551710789)) (lf 16846315731) (lf 837759150552727568)) (node (node (lf 3825606695) (lf 1564708) (lf 3825606695) (lf 3825606695)) (node (lf 121510330671253) (lf 8707854105766852788298) (lf 121510330671253) (lf 121510330671253)) (lf 16980599027) (lf 117660831105100)))) (node (node (node (node (lf 1204363) (lf 9150269686876188377104) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 1098983324787834936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 121510733439179) (lf 139105067245805)) (node (node (lf 1187981) (lf 7084387477402337886232) (lf 1187981) (lf 1187981)) (node (lf 135801968418983) (lf 134149546344456) (lf 135801968418983) (lf 135801968418983)) (lf 1597603) (lf 3178773)) (node (node (lf 5838921751) (lf 9150666020136072118318) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 111055640854564) (lf 1630403) (lf 1630403)) (lf 16175177957) (lf 3490139)) (node (node (lf 1237135) (lf 1008926169741606988) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 1044946171204288560) (lf 16040714439) (lf 16040714439)) (lf 16712114389) (lf 107212584878104))) (node (node (node (lf 10000343173) (lf 7084387473004291375120) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 15570108511) (lf 25841409253391) (lf 25841409253391)) (lf 68725718605901) (lf 974959)) (node (node (lf 7600842263877932630150) (lf 1080947480969445400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 9395634188) (lf 8120639513) (lf 8120639513)) (lf 16443547845) (lf 3326251)) (node (node (lf 84122774184073) (lf 9298023806540972556346) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106338197510) (lf 1098986069003108388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040911023) (lf 3244397)) (node (node (lf 10805780625) (lf 8855446078252865290324) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020455122562727954) (lf 8707773031077955321912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781975) (lf 1080959579020197934))) (node (node (node (lf 13356032135) (lf 1008885487811264528) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 74770817515528) (lf 62126769446959) (lf 62126769446959)) (lf 778327) (lf 8658067553)) (node (node (lf 3422740499) (lf 8264961095818015064110) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109979) (lf 120955675049996) (lf 138001260109979) (lf 138001260109979)) (lf 1908841) (lf 3522881)) (node (node (lf 1794203) (lf 9150512907644345892928) (lf 1794203) (lf 1794203)) (node (lf 50033081294923) (lf 1044926379994775590) (lf 50033081294923) (lf 50033081294923)) (lf 17248952557) (lf 3391869)) (node (node (lf 127005875364007) (lf 14966390792) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 129755526299716) (lf 64327135158341) (lf 64327135158341)) (lf 136905641238713) (lf 954870336271843392))) (node (node (node (lf 5033517067) (lf 7084333434206809341976) (lf 5033517067) (lf 5033517067)) (node (lf 12416606357) (lf 8560090965708674318344) (lf 12416606357) (lf 12416606357)) (lf 942187) (lf 17248952513)) (node (node (lf 10268876947) (lf 1116988373153185838) (lf 10268876947) (lf 10268876947)) (node (lf 96716463925156082222497824) (lf 8560172037099036901396) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16040960235) (lf 3375437)) (node (node (lf 120956615032972) (lf 9150666030031676768320) (lf 120956615032972) (lf 120956615032972)) (node (lf 59928551710733) (lf 891813885987192880) (lf 59928551710733) (lf 59928551710733)) (lf 66528306159701) (lf 878307490117713936)) (node (node (lf 7046897703) (lf 12819185706) (lf 7046897703) (lf 7046897703)) (node (lf 1098999269653364884) (lf 134154512400466) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846315739) (lf 131954482479180))))) (node (node (node (node (node (lf 155659) (lf 1135026963804553306) (lf 155659) (lf 155659)) (node (lf 3825508361) (lf 1564720) (lf 3825508361) (lf 3825508361)) (node (lf 12618104422856248573974) (lf 134156257230956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9298289549712696230074)) (node (node (lf 11476787339) (lf 8264925054926368129048) (lf 11476787339) (lf 11476787339)) (node (lf 16376070322) (lf 7453367386077380771848) (lf 16376070322) (lf 16376070322)) (lf 1876163) (lf 3219847)) (node (node (lf 10268876933) (lf 7896161322331974303790) (lf 10268876933) (lf 10268876933)) (node (lf 106115624272032) (lf 129752305074196) (lf 106115624272032) (lf 106115624272032)) (lf 16040943787) (lf 3457359)) (node (node (lf 221199) (lf 981897974504865868) (lf 221199) (lf 221199)) (node (lf 12249124504285601153092) (lf 491568) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 13724936101522781798484) (lf 1008913528579162128))) (node (node (node (lf 7158066364012550996100) (lf 7600842263873569800208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 13288333382) (lf 15772115115) (lf 15772115115)) (lf 120410684874907) (lf 141304224653533)) (node (node (lf 3154255887) (lf 7822284261949826400280) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 76969035464716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852630117) (lf 3490073)) (node (node (lf 12282159251) (lf 9298023804341949300790) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565911115702338) (lf 909824986230177828) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 7584211047) (lf 3440993)) (node (node (lf 1318945) (lf 1135043453861691468) (lf 1318945) (lf 1318945)) (node (lf 1974479) (lf 15570108464) (lf 1974479) (lf 1974479)) (lf 9298276040563618513108) (lf 1134996726496591896))) (node (node (node (lf 882786900221427845) (lf 7600923328666862616592) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 131403384971431) (lf 16375513183) (lf 131403384971431) (lf 131403384971431)) (lf 105181121531399715726983244) (lf 2105535)) (node (node (lf 10035244958226898321416) (lf 7896161310237346398232) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136901614297241) (lf 101164465455116) (lf 136901614297241) (lf 136901614297241)) (lf 6912794663) (lf 3359031)) (node (node (lf 6789122479188201341064) (lf 963875879145537600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14430036103) (lf 14093533220) (lf 14430036103) (lf 14430036103)) (lf 62129722695729) (lf 3482023)) (node (node (lf 303139) (lf 9298276023513268551766) (lf 303139) (lf 303139)) (node (lf 133605361377491) (lf 13153894460) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259515496) (lf 107214598144054))) (node (node (node (lf 1677860873) (lf 8855391997673941401616) (lf 1677860873) (lf 1677860873)) (node (lf 62126769446929) (lf 1062924286098178056) (lf 62126769446929) (lf 62126769446929)) (lf 1827023) (lf 8657969249)) (node (node (lf 12013707411) (lf 7600923345159537033262) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 81367081975828) (lf 68723839311931) (lf 68723839311931)) (lf 16175145191) (lf 3260741)) (node (node (lf 10403094669) (lf 9150539929242110165056) (lf 10403094669) (lf 10403094669)) (node (lf 129207314800843) (lf 8560199068592405823526) (lf 129207314800843) (lf 129207314800843)) (lf 7718199347) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 860280997248581652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 115462277578826) (lf 64327135043605) (lf 64327135043605)) (lf 1121531563521933496) (lf 1080969474624847936)))) (node (node (node (node (lf 1204357) (lf 6715299469142098378768) (lf 1204357) (lf 1204357)) (node (lf 7046897713) (lf 860288695843356722) (lf 7046897713) (lf 7046897713)) (lf 1108007568553951382) (lf 68727329366077)) (node (node (lf 13624500363) (lf 7084369463003828371480) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 111059801817096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892547) (lf 3383707)) (node (node (lf 14295441557) (lf 9150539919346505515054) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620231119008) (lf 909818389160312868) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1941613) (lf 3227987)) (node (node (lf 1319063) (lf 981901273039798348) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 990899676335603760) (lf 61028197556295) (lf 61028197556295)) (lf 139104664576213) (lf 1134996725959720976))) (node (node (node (lf 4630585349) (lf 8855220860888101011472) (lf 4630585349) (lf 4630585349)) (node (lf 1933482) (lf 14094426194) (lf 1933482) (lf 1933482)) (lf 9224371956933029609626) (lf 1153060609606975708)) (node (node (lf 9731956871) (lf 9150449835259330035736) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 945832893064970252) (lf 66524816023607) (lf 66524816023607)) (lf 7852564517) (lf 3195173)) (node (node (lf 14429905047) (lf 1116992771199696950) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943859833552900) (lf 491556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449731119) (lf 3539297)) (node (node (lf 4362346513) (lf 8043744299713359953998) (lf 4362346513) (lf 4362346513)) (node (lf 1974497) (lf 1062977062656868400) (lf 1974497) (lf 1974497)) (lf 7986667575) (lf 878307492130979886))) (node (node (node (lf 10134560903) (lf 8265006115321614434320) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 666607514057605128) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16980353243) (lf 2023663)) (node (node (lf 9731956873) (lf 9298113859841822457880) (lf 9731956873) (lf 9731956873)) (node (lf 136902151184537) (lf 8117450174931155845132) (lf 136902151184537) (lf 136902151184537)) (lf 15638257831) (lf 3359035)) (node (node (lf 828750302635278472) (lf 1116998268757835840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630345) (lf 16375513124) (lf 1630345) (lf 1630345)) (lf 13577380161132323209264) (lf 3252619)) (node (node (lf 1400995) (lf 9298276029010826690656) (lf 1400995) (lf 1400995)) (node (lf 8929188018558074372242) (lf 9002902928456405270596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872528070710259417144) (lf 102265520750650))) (node (node (node (lf 10268778629) (lf 9298140877041540218896) (lf 10268778629) (lf 10268778629)) (node (lf 12550856883) (lf 8560036922513145774088) (lf 12550856883) (lf 12550856883)) (lf 12987084341976450695200) (lf 17249050865)) (node (node (lf 12013756563) (lf 8855301942174068244526) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 828743699055116308) (lf 516143) (lf 516143)) (lf 16712016101) (lf 3211591)) (node (node (lf 14832378005) (lf 8265123235300205346880) (lf 14832378005) (lf 14832378005)) (node (lf 1053955576127045770) (lf 134151559610406) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662515) (lf 113262784528419)) (node (node (lf 3825524773) (lf 1044940126843371540) (lf 3825524773) (lf 3825524773)) (node (lf 134704470319301) (lf 127556905664586) (lf 134704470319301) (lf 134704470319301)) (lf 8389615707) (lf 1135014321366990912)))) (node (node (node (node (lf 1204359) (lf 7822104113566684741648) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 12819300408) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 51133398278219) (lf 114852675792889672658419772)) (node (node (lf 1206973497100812292) (lf 8855256894083166552088) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669491) (lf 120955406614536) (lf 135802102669491) (lf 135802102669491)) (lf 1925283) (lf 3457297)) (node (node (lf 1237015) (lf 9298140893534214635566) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 101158828245028) (lf 614467) (lf 614467)) (lf 13429788191944845590604) (lf 3359067)) (node (node (lf 1269903) (lf 1135023662652096588) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 13288128560) (lf 13893198023) (lf 13893198023)) (lf 139104933028053) (lf 864774695835664408))) (node (node (node (lf 4630683653) (lf 819734302119346192) (lf 4630683653) (lf 4630683653)) (node (lf 1933452) (lf 1062964968028889170) (lf 1933452) (lf 1933452)) (lf 53332555817037) (lf 1056887)) (node (node (lf 11745222791) (lf 963853888912982040) (lf 11745222791) (lf 11745222791)) (node (lf 4362543129) (lf 8560036924712169029644) (lf 4362543129) (lf 4362543129)) (lf 15638241477) (lf 3326245)) (node (node (lf 84626873552489231146975240) (lf 864793388137316410) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630279) (lf 990899676335603748) (lf 1630279) (lf 1630279)) (lf 16040943823) (lf 3178857)) (node (node (lf 1319057) (lf 9298167932724164952142) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 107764488110136) (lf 1728595) (lf 1728595)) (lf 16712130743) (lf 981880387217866798))) (node (node (node (lf 13355835527) (lf 954842291477512208) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 747672307484622856) (lf 3288719377) (lf 3288719377)) (lf 1135030266232520916) (lf 2105473)) (node (node (lf 1204243) (lf 9298239960631389061144) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 8117477196528920117260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781927) (lf 3440961)) (node (node (lf 1269907) (lf 8043708263219759530048) (lf 1269907) (lf 1269907)) (node (lf 1908873) (lf 91263492030502) (lf 1908873) (lf 1908873)) (lf 16175194345) (lf 3506553)) (node (node (lf 3691372583) (lf 945830694914506760) (lf 3691372583) (lf 3691372583)) (node (lf 51132995625029) (lf 8560235113882099269700) (lf 51132995625029) (lf 51132995625029)) (lf 136905775456441) (lf 105558217089088))) (node (node (node (lf 1812045835) (lf 9298239956233342550032) (lf 1812045835) (lf 1812045835)) (node (lf 16308986035) (lf 9127198728) (lf 16308986035) (lf 16308986035)) (lf 15101304993) (lf 17249018081)) (node (node (lf 1220629) (lf 954858784151928878) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1098959680723877908) (lf 1564847) (lf 1564847)) (lf 7449976939) (lf 3162443)) (node (node (lf 990879889287708812) (lf 8855446067257749012544) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 42336231399437) (lf 882803388063301680) (lf 42336231399437) (lf 42336231399437)) (lf 16846315699) (lf 864770297587589136)) (node (node (lf 3288653833) (lf 778276) (lf 3288653833) (lf 3288653833)) (node (lf 134705007206549) (lf 120960372670546) (lf 134705007206549) (lf 134705007206549)) (lf 16980599019) (lf 119857706909772)))) (node (node (node (node (lf 1335435) (lf 9297843639466133225488) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1564732) (lf 12550791339) (lf 12550791339)) (lf 138003542139091) (lf 139105067245789)) (node (node (lf 1155205) (lf 837753098675372056) (lf 1155205) (lf 1155205)) (node (lf 7010591510958326464662) (lf 8707908112678497615880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8929278100447367282850) (lf 3277077)) (node (node (lf 10268893331) (lf 9298239972726016966702) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 393252) (lf 1663171) (lf 1663171)) (lf 16980517101) (lf 3277149)) (node (node (lf 1564823) (lf 1080987063388209228) (lf 1564823) (lf 1564823)) (node (lf 13893165199) (lf 1062960569982206000) (lf 13893165199) (lf 13893165199)) (lf 139104664461525) (lf 954852741401444376))) (node (node (node (lf 13221568645) (lf 837748700628860944) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 15571083368) (lf 61026049810471) (lf 61026049810471)) (lf 53332555767885) (lf 115457138689183988937637950)) (node (node (lf 9346855575561) (lf 1116976278525280280) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 990868890009862156) (lf 12953526455) (lf 12953526455)) (lf 1099008067021611204) (lf 3359023)) (node (node (lf 101715094462601) (lf 8265096210403906191418) (lf 101715094462601) (lf 101715094462601)) (node (lf 14430101703) (lf 945866977925742628) (lf 14430101703) (lf 14430101703)) (lf 16040714415) (lf 3285391)) (node (node (lf 12953329817) (lf 9298167936022699835476) (lf 12953329817) (lf 12953329817)) (node (lf 102158438020456222074355730) (lf 115461069619256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781943) (lf 1080971124630487086))) (node (node (node (lf 7305658333200028598407) (lf 1080943082922934288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 882780298319003656) (lf 62125695688721) (lf 62125695688721)) (lf 778319) (lf 8658067521)) (node (node (lf 5570256915) (lf 8855256906177794457646) (lf 5570256915) (lf 5570256915)) (node (lf 855786745484361882) (lf 127552744914956) (lf 855786745484361882) (lf 855786745484361882)) (lf 7584161893) (lf 3547567)) (node (node (lf 12550627475) (lf 9298086860234290741312) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 101166210285606) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 17248952553) (lf 3416479)) (node (node (lf 127005338427527) (lf 990866691188293640) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734814781461) (lf 134153572876356) (lf 46734814781461) (lf 46734814781461)) (lf 141303956185273) (lf 963877535526600768))) (node (node (node (lf 9597722763) (lf 783709903146827800) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 101164197019656) (lf 16443187379) (lf 16443187379)) (lf 106994141370981130044981282) (lf 17248821441)) (node (node (lf 10268876947) (lf 1135002771931103278) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268288241712) (lf 111060607123476) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16846266603) (lf 3391821)) (node (node (lf 120957017686156) (lf 9298239982621621616704) (lf 120957017686156) (lf 120957017686156)) (node (lf 59929625468997) (lf 12348489776) (lf 59929625468997) (lf 59929625468997)) (lf 68727329415253) (lf 89619861962768)) (node (node (lf 7046750217) (lf 11409285162) (lf 7046750217) (lf 7046750217)) (node (lf 1098995421161226388) (lf 127558113624156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846315707) (lf 136352529055820))))))
set_option maxRecDepth 524288 in
private def p21159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7c6334c598af231b261dc31f18b130de1898c36895712ac61d4c4f8376313a60cc31f18c11d4617b875088cf113c60c424d85ee0932129c2f704a50e8e23383a28853118c214433586360cd21b6c31f06d90dae18f836a85430bd415042a585ea0a92153c2f5054d0f2e19083ca85c30bcc17042df85e60b7a0f4c1cd03d107960e681e483d707340f543d386420f4a1e6c3210799078e0e681e288271194209441188ca1042207c465081d0a7e17a829e85470bd4151427b83a209ea114c1cf04510d2618e834886df0c7c1b74371863e0dc21e8c32107a1102e232840a881b1194206430985e20c22183c2f1060d11e623084788863118c218442d88c610b2215c463085510be231842e97730c7c5dc4c9f863a32f2645c3211915127624e8c9e99b706e463e4c3188ca30c2614c1cd18510fe602283f899b31c9c352c7550d49335e01b832c8d4703ec351832c8d931d543644cd58a6a1582669c21f05bd33460ad81748b0b16143a6c32d0dd21d32667c1b9061933360df830c999705d4664c15d08ad331e350874c998b12ec19a4cc38382053a660c05100ba0d6265fc6550492069265ec05d09b20d2265dc0b70166009a196c313065932e6247801b03cd2c0622c866b08dd2bee58083e107ba2bea580cb0107ce2f5265bc5f9089e18ba1e7c321079d32d60928ba2994306cc650447388b211ca659c5330a62127a658c2f502460a7a657c4590cc611bc2e38cad8e4e1d4e3aa8752911f0af415982b9111d32ae15e82b90f3132a604e817c994f133c279492580a200f403940f9862600dc07c86a306590f3e2bc83ce9133249444c4ca582b2026c0ba4ca38cde147c3164ba388ca16f41a28410972b11943478c8d0b7a104257bcb9515ee0f7c5d143cf81e60f3a3d2c7eb056e1e92650c4590cd611bc62a8302993f123c00d81e8993b11840e0867108f10b8e17982e2828f06340ca814699370f441e58129082132660e084788d7b1b4435e4925856e0ac4492489991320aac4574c97832a05e264ac0e907a1324e6448c8c9923005c0394c8f968e0f5c59a4c8d80a207a2645c46308ca0f2a644c4d709a61952135c1cb04d5321e1ef8a88990b06d40a34c83864203a41e74ae58bf60b8a56cc321079d1ce60e684cf03c91afe39c86be8487029c12142e585e60b9256bc2f30bf60b92128c2f704a12b4e17881b9060d2b3e1268acb8a7a14e424f432986260ca21bccacb06f22b3c1ba8ae486f32b2c1bc837315a50de61bc8acb95b22b5c1bf8aca9903192432085e897c70dec1bb8be2986706340ca8148843b072403e821c8e4312a419746e98e421ba2359c0db006a0f8461986b301f11a8639086a08d471bac36886a28d1f1364347430b8966133c2fb41c585e219fc0e2830a98ff19fc0e2830c848314ac177825f014e090263ec673061931ee32f830088e31164333847098f3070c1864635813618d402a802698ef129c01681d298eb17dc336865498e7175c2ef865497cb01f410d46c18eb61b0259ec25904c6208a59dcb3b095e12ac5f24b3b9676129c59e4c71840607dc5864c6f963607c45ac4151893e162c291414d829a063c0a84c6d81e60f4a147c2ed051d31461748c5098d700bc1954c6985261a3a633c15d02b20db2632c7670d7d318e39c87028bef17dc2fa849e83cf07340f34c61810a0dba347c1cd0d1d0c3e178830e98bf12d42ee84f298bb14ac12c854e98b714ac0eb824298b302141b84c57889e18ca62ac6db0e571cb43954c5385da0aac628c1b30609313e230845108f1313623182f30c0a19520bfc0b1038603520bec17d031a05fa39dc47f0e76145a625c2b705622482624c1bd029d311e53f8c4584162caa621c4dd06b117ae2fd86548bcf17ac32185e698831a14370473b8e761d6c3984c3f86a62eda61dc1c7187530f6563837717751a7e0da814a8d131b9c344869f01f51b96372873d8e9e1cf20e9c1c703a51bde37b875b0dc130ee01881d29873050409e81a4986f12b401b83e7065d30d61f080db01f530ce25781d298631704097840e985f03ec359c6b30e7e1a7a616c5d30bb21952615c11b0b5604ec2e787578d4e1cb43ab47518a6a0942363c2ed023216b414885cf0d8e1d9c3a84c27863e309a614c4cf053201640f44c278a1a023c1b740e381ca038c0d2424f85ee093a607c4670a7e0e8a31ac16702da026c0d280e3181d18ce31986410c69303e0e6802702ce05b46074c2582460b040a346f58e421bd2611c63f0a9e1d9439cc7670e811bb63ad86f68d0b1a1437647018e8e1c021fcc31b07f11ae63ad86b88e230de45c746ef8d121c42343c6870e711b0e34386ee87f312f41fc833484970bdc12546bb8d861d3c35d4c21835a11640338471183f033460ec7290d2f1d1c34b412d825204b4013412b8256049c0134c1b8242047c013430d85e20c3260cc5f902ba10b2347c05d03d10c0e17483028d1b14ac333845b014e06c423887230e521a3c34687170d2e1d1420d80c906fa153260bc18f032a05ea5dec1b50246053a5dcc15902ba0dc25dacbb9177a0e0c5da4bb986fa0ddc5dc4c158322065c0bd4c138c8e19040ad82e2982330443f4877d04be1eba608cc110f7e096c3c54c1184ba099c3b94c0f80b20692606c0430669302e6058ae107023002605c38306fe2b72604c1b30601) (ReplayFast.packedGroup 6 0x36ee0e781cd049915ce2bb85729b7317c430d4d5f804e32ec6af468d84be1a326b1c4dd0a8e358c1ac452f815614ba6dbc125029136d6321864f0ac135566aa86149b6706fc1834db182ca18142164d6f8cba35ba6d7c6770bc902be05680af004d36b62288dab8cee334a6d4cceb0609369e2df82a69b4b197421c8c989a9b06c46a64da38b5e04741364baf823616ac2024b5184d215ec1444a9f975e2a7c1018b509b43070c1834d9f840e2c82622c4b106592cb61658a818cf20c3a52dca5b188a2cb41018b8094b729cc540820514b5367639387290ea61cd42e7863d0a9105fe04e817e9b3711cc3a786cd8d9a1cba6ccc2bf060d365e095802704e20a8a6cac27505c53626096841098170ad46c4474f856a04642d6826c86f30de43a78c0b17a132be2c08cae998b13846624d93825e104a6c8c1ad0275363e2d585ca9b1304646c5417f82fe31e433e80b10c8a09440e18d8918fa088c18382bf191a120429182369b1b055c0ba40f181e203b40d24ae197e22b841bb8bdc9b17198c68bc1ad1a2d3626127824b0c8a14f418782bf1919361e179815b034936160ad82e49b07042c0a44ce5836633926c0c5f319f535fe60e80c89a8b056c6a24d498cce06c46a44d7d816e076c1284d7b8362344c0654d798782103a6b4c53f1ad135de2f7861a8d97097c2a646a78d4e1b2a6bac6490b761704641842c9ae71c1c3944d71825e10426b7cc9918de18626b6ccbb04a135ae190831f085535a605d82509acf056c0bc4d658312032a6b1c0610195358665e80ca9abf08841274c9b8176326a326c64d0c6135760218c949ab7089c1724d3585e634d26acc03d183e009a6abcc1f00e535566378c989aa70574225817a9aa31c543934d259932307469247198e321c926a7c0670195353605480c89a9734541964d498a5202a45f14d238a26349a68fcd23043e0c340c681911a3d351e33e8c7899cf19c46734d45843e2b5a6a1c15702b2009a6a0c125082134fe08c813a98fb070c63e4d3d82ba05ea382c7190e0934ee0ad8ad68207055c0818178957f08a411a4abb957e2ae41b98aba9a7316e432a4d3786ba14be29783929a6b17fc17185738ae61952699c1b91a6319f418646af8d0e1aba697cbb9074534b636d872b08e534860ad8d20971f2e3c1c0837b17112e3e5c78377173534ae28582289a53180c1724d27814e14ac5f14d25814e096c0644d23843e190432282e5032e33fa121c7290e6a1a5c3918c6504ca029c2958c5d048607fc0654d21843e347e67f864b05c9347639986d4820f041c07e80269a37042c0a64d1999ba153268bc47319b204ea68ac6b70dd5344e60e84729a2317cc1ae841a9a1f04ac1524d0d8c0a10c2685c51d093d34262d78d07823a101a682c123054533862948ce09a07096c0538d01860633ac0644cff843e093a67ec1550be60b5a67dc155083533e60c8819d029133de09182a499eb01440f34cf3899e079a678c15d085d33be2f7841a8aa306d408581768a97154431c854a99db19a41814ceb8d321b6a674c0b1049d339e2298cd299cb19ac1814ce38246052a670c0a90725337e39a854e8e971b743a54cdd997e11ca669c1bb08f13316294854e997f1cac3a44cbd8e061a52655c535049d326e29f824e95ef2bec57b4c9381961a6c2a74c7b8dde1b9a638c19d029d31be399872498d7319c62dcc1d0195314e37486a8983f013402781a4981312cc2794be5983e319a5f1c0c90a9a1a6e34d874a972b00540394585895a161259ec4b3194d2b3e19f8410913302a4065488f8a6a093231ac0410c691e9617b8cbe8ed30c8464d415189720542346c4370d191d9e17b8ace8ecb0734649475f839a2e523aecc7118dd11be331846e8eb7096462d46c7856a1b1a3aac2f319a51d3e1be8be28e8f32ac3d2424385de090a3a2c88f11311c861328b3c8617073418546b385d231ea0e3c1c70d650c4e18987208e7f0c4c635472d89f62f9238ec4af03a50d963358c52860b0ba418242198392086210dc1c904350ce618b836485230c5419c426d85da0a4210bc1c9042d072e0e5826c8dbf0ba4604430185d20c0217fc2e905fd0bf617482fc86570c4c195432786260c9a197c313065d0cee18a833a867b0c5419e43b986320ee21dfc319077d0eee18c83ba8837116c20d439388be0e4a20cc45b0831062e36f818a8dbb1b7c36e46cd8dbe1b3234dc6df0d351c2639687088da31cb438e46998e5a1a62353c72d0d4d002636880088d6f1b4435b46938da21a4a362c6d10d891cd63a387448e0f1d1c38347158eaa1c52399c75f0eb91c663af87188dff1d7c37f47318ece1cc2345c7670d151c5e3b387168e071d9c38146cf8ece1b3a38fc73f0e3d1be63a786f888ff1d6c23f46838eb61a0a385c75b0e1518fe3b4863e8e631d9431f447f8e6211fa355c73508fd1aa6399847e83171aac0c5468b8d52062a004c68b00111a0e341800887eb01141fa833485b30bac16c42d785d60b5a202c45d0809101e22e84068723117c1c8439588be0e521b0c31706c10d8e18b836286bf0c5c1af43bd86320ef264cc45908dd11ae22c846a88db11642364c9586363312580c1b3160111862308c98991b07346464c0d86363032572c2f315c931b61908c9498d313646344c67836211c2628c66b18a1087627d821c98c3)) (q (ReplayFast.packedGroup 6 0x113c6784def9bde172a72fc66308e5397600e8017017904be09782a695d7080c5754e1782321a943a9813b0422385a72dc65d0882326272cc26f0511395e0c6842c9cab046415a8a8f1c2d394e1378ae495172ce41018a8a9ca309bc5728195054d37e608c8df89b37198c0d68d9a9a2f199c2394bb5887625ba564c66708d52b160718130958716b415a85ce86630cc42d284be952719ac68b4a8f8eae04ea398cbb515922b0c1ba8ac48c17182c3984a4d951e2a4c1bb8a4c951f0dd45474e4f8cc604ec3ab85ca9c9b04bc1524e4b8b4212fa724cc1d0189391e38b875a8d63192c32286b0800300041954e458566248a0fac20f03ea2c4a721c2bd1159299602c81e880bb01740f34a5794ae07e45324e2b80b238aa720ca6303ee2c4271fc5ad08dd28461808a110dad38f6322864f0bd138ee5a581f9162138e661481a49c6f014402782a69c6b0ea42a04e338cc638c60d684729c5f0dd439f4e2d8232345a715c29903d138a61be83929c4f1b246d14e1b8366386a711c1b31c4538960ce80d48dbf2c0462a86de9c4719ac69686de9c4314fc1da4e1f88a20ed270ec6450c9e178270dca2108e538661cc8c269c2f16b42e74e1584fa05d2709ccad08e538460ad82e29c1f02c41254e0d848e1502705c18d032e0352704c1b702e9381e1cc8c189abf046c68b4d37836e0352693c48509020a4c39e801704f534460ab80f48c6b073431a44c38ace130a645cdbb1abd1da612f8d268d6f322c3b4403180621ada237c65908dd340e0d78d028ecb37043b24c5983623162197c4b1065d335e2518cd68bd70bcc2f540ab815634da3adc1551a210bbe177875a8d8f198c3634565896215926a9c1bb1aa51b7e33586de9b8b0fc46e24e058ce63332233c46308cd159601c832a87c30f842b24e0394b608041078a649bff10741b84d718b8235c26fec4c9099619526cfc44d1b3d37e62d6828e85cb087c1724df7810601fc1274de5993235cc1ca4d9f8782364e0ae842c9b0706d46c1405780ae06926a5c20d0426367a1c8c0a90721337e16181e4998f06ac09c4c958a1a023c22783708a6f14dc24f4c5984be029c6bf8c66988702a42948394986b15bc2d3432f80720cba617c66d0bc106fe33c81be97cb10dc6334b8f8b3a179a579c5291405161e3318d8e8acb00d42c3426b8aca09aa578c56d07a52aee4fc820514152a8613280ca8e5b0cdc621423b897a30320e4c1c904761cb24c7c3d706e6263a371c1b117c91a1e34386e2948b06cc335830518aa2c02520c0a91af528ee0228c94945f32fc2a64a2b882e0862343c68709c51a2663d8218898f1a24194404b8096131c19e45878ac6161c61a4a21995a173a50fc2bd18550c4e1ba84f90e1e1bbc37c86e706c6000c18943f589760fd250ac639193128463a985ce941b099c5064587998e161a507c11302f128363348529035e27c64f883049407199c63389fd997e153a4f8ccdf0db127be1908c5885cb18140b282e493d72e3c55d42cf95422bcc1bb8af0837f06fc167830e88df1164220858108de32b42e549e98cea17a22f5c66f0bd5279e07d83bd0e161a72214c5f90851263e20b898e8d6f30bc0e946838a020dba255c50d06e10c6635b84aa81bf0c6406f80770d05278e0ae84308e7b0a4c0f446c187060caa358c5a10c59151e2e08d92898703840e5854703a5085e4fa8a21042e12c401c83d50985151e36086ac865f37dc197447d896237e210cc0e1043109a6258803903a508662b383bc842f287c4f189f504d228841428289142200e425881d30d621cf435686c10d7227f410b89e71bca37f452289eb13e213d4241849313d20dd428b85470c1227bc2ee85a6842f0b545018219042e11f400381ca9407280c4ec49fd807212c40e986ad0d821ae44ec80d913fa0b540e5847d043208ec50349fd807212c40e986b10e7a27f46f28dfd148a13d424184931482283430485a70bba281c5158dff1475283628b83751455280e11d89e88e3b143c11746a18906124c2d3426993ea09a42588a2084d309a40f789d884d3288413489d903da27a44ec81ed0d42283413f8a008d4327640f680391ba2074c50186b50d4230d2134c9d904fa09a40f78a1484d309f41408dd104d228bc50780391a961c72507c9d903de283a522c2f305ee379a517ca4507ba28ba700c51317c537fe1ba85469bfb0bcc17b85031bcd287612f826710f9283e50e8281141d27ee17982f70de927664fd82f505ee1ce44ec46f5846e08b428182288d531bd435449d9947627644fa4dfb8916148a4ecc9fb1b82082c4ec4df3851637cc1434df98072130a6fbc6eb0d6e074a6fac4b90b4e124c2914df385e60bd46f8c0e704f537be3ab81389bdb099c12f88e89bd712e431485a698a7314c1964de9845208ba6f3c0830451379617982f71bc7143404782288d1b05542f9868c9bc30bd417b84d900ba07aa6efc4f10bc137762808c3a9bb70e5c61344c39a96074a148c4c30521376620e8c3a9baf01f427d83629ba712f46e94dd58ada169a6e9c3f31819374617982f51b9f03cc2bc827a9b9b140429145478a8e14526e3c4bb1b8d372e32386510bd1372632386510bc9371e01f83349b8b15b46364dc38c8e19442f04dc185ea0bdc6dfc05103c51b2e29586ca9b7b0bac2f887309a0319a40d782671a01) (q (ReplayFast.packedGroup 6 0x16dc32a4d0b8a32342a50fc1a900ce287a255c08f09553cbe2de84109c7338e43a840b7816e07a22dccc2701660dba2b8c5750ae21952209c5b90caa15d420940b38166093a796c56b0ad21952795c101022232ea50dc2e301ea18142ff83ca942f286c50b81a49e5316cc2d8849e9d63146c7584f278cf20b2c184454d8a5215326d4c1af1b513c960d780a90cd214a46494f23858e33da790c5b50bc13c7e27889e89e3b06bc03382611b5336a40654f1b84ce3b5a78cc4e91e313a0e3338e8286d30da41d14f1989de17da35fc66d0c550bbe2708661014e317435f82ee9bdb198474187270e521d4c39a85c716ab18f42a74b21887e2912585c5b5082109766f6825c83fb2d54590820903fa2c2a26ac4d50ca93c5e6dd8027197601441284b6183da08045b04253839a094a578c40115e20fea78ac10902f93c4e6d480c89e2315b41e54f0f89c22832786c191032e02747048ea3022202ba785c50906d53c2622a86329e0b192c32085609e03139c27685f69a5b16643194abb836634b2275c4eb09ca17da51fcabb147d15261ae85290cb6144c21e85ef0a921d24368870908363bf60c383929de312ec2914d95811e378c6ca80269dbf091c77e4edd8cce19744bf4b9d87ce11f2560cb9115820ddc5ce43e1895e0f8274ec50f1dbd0f0e2dc83c29d23198474e45f58bea3a426fcc2b51bf138ee2dd8e3a9c2317fc7084e618bf23982726c5c11c99017626c805c9c0f1414703492f925e3b744a7492f85560ae44974edd85662482590cb5d03de2c8274dc2b705722332264c4c91db92e9e74d8ba7129d3a6e15c82bd1145305e60b82a495bb2f6456e837717d939ee04e8d8e964717445bf44c989922c8c28f8e7b0a4214ec706c5d11e01132626480691de2091c7064b5597022c5c0f98b54974f0adc45f4b2389922e9c29a8efd1a8e192c32780710a3e328c11782370b322c8c04181951d352e9e2648ba71e093c1e6e982369e0b034411b4f038a0a0daa706c0d104592e9e2648357174e132427e80d1075208b470685d0974f132427e80d107522e9c58f822d03e638345ad4b6397962d8c0f98b2e9e032c7c5d381f316b53bfe12a88fa9dfb0144778474d832a10b22c4c4ad006e0f9c3a68588899302742648555046d234e15c88d29df702c406a4b5f978607e45af44c9813a132411b4b2396460b42269c4d303c9132632784fd1dfa0ea477084c91df53bf6290853b09fa027477e4a2f8cce28ba77ec22d0752383452bca571dd51d2e3a58ed69df7150476ac0b11d2538362698e0c964709fc1534a7b94f6082c5914ced89a20e742a041bd837a38940a44b1399da1d2e3a58ed494df0b542614a57962629bc52b4ef39de60b4277cc25904c61eb274dc27f1d3608ba77bc74516fd34561348d150ac93bd61458ef385260a22778c4d303cd29e65c68bab07ce2bd252cca7904122962777ca7716b607c458f4eed85060522775ca77174e07fc5ad4ee984c609543df4ee7854e0b42772ca77163e082c5d34ee394fe2cac0f88b5e8d63192c322862d0d6216446594ee18b3230ba73dc6450c9e39ea755cc0707ba2fea2bcc5791d55294601a8a509dbf12a459d4edd813a08da76dc64b0c8a18c26f7c2b51bdd3b6607883cc9daf19a41824ed58cd215324c7cba5171a2e644c78ba09da72b2465fccbf0a9534b66968c509a33199c68c4a2f945e11b2768c1b30cd611cc62a8ce49d9f03cc1ff4ecd84f60a22764c21f045d3ace29e8ec90b223aca765c6ff0e493b2632586450c5a1ac42c88aca9c27087c6c245878cc6384c2c3446188961182763c50507320daa6b7c581088235ba762c44b19a5363e0e7822c951f046c5478d8e9d8710cc760c11302f92ece1738bb29d7f144c6dc4ebd831e11e275dc591051133c62258cf09d7302a405389029bdb37b44b2825b12190976424886704ba20a275bc4fd0a45397e0d88e5e9d6b06cc2394eb389fa3ac6290849e9d5f392464c4a218cc62882756c33f1ae13aae07983d09423042414542af8b5a0abc5084de58cba3792754c78904ba1de2753c8e50a2623ca50ecea7143a204c12e880c9d4f22b440d825b11113a961a1805e9d4704040ba4e1582b638541714ea18972148a74fc66506013a76331866512ed28463328a109d37192c1718e949d33073c1174e978a26253a74ac50704513a4e0db809d01a938960c78e249d2316446514d899cd23622733c56f1ccd3a3e0e782309d1b197c4e74e8b8a0a0dba744c08100fe0692733ce6707fd3a1e2218c989c2309dc7084a219cbe16ac51041c585960712742c7090db538ee1608e3a9d0706c42394e81840629b273fc48d092615026f7c1190b5a37ba1e1c3c3081d39f60c6830c9cf716642f24cd999b2326273cc15b1cef09bc1714e75839a074415045cd995a1732739c64b0c8a18b229dc4c909e514de29d85369ce315ec1ff4e6f84ee0b8a736c15b15c92b1e5e28bb707062b1a5f8c35d17e139ae1548d1a9cd30c8418e840a9ccf07441908579093d312609182c7189138ee1398d049c2f06b472f8e170e4d2db616185e28c6f2f0c1028b2a8ba338ec10281ed16d917362e886370b99399624f83c31861380e701820d14b511ae32e844308d535ce6b980aa8e0b1d6c38280aa94df08140f68a6e9cc7080c5a54b13842207dc1018b129cc3) (ReplayFast.packedGroup 6 0x3eec3ed87170eb61f3410f823283433f34219877d03623eec3ed87d917e202a417b809102e605c40b58e4719aa13c41ab87eb0cc63abc7da8149029a06840ce8e389f9b3eec3ed87d9063e35ac3f0843706ba2fb2723c4371f761f6c32b86411932384c3918e470f992fc67dd8bf107693f2e7dd87db0642119c6a287e10f9a10dc0aa4bf199ce1f643f78f590fd2144c3ed831f1f922fc43f04fc9889635aa601cc030fbd3f1e34c80c69f8b114c64e4fc399ce1f927ddc53f1f753f063e685ef0c021f827dfcd6b0fc13ef600d848f03fa17a42db81e89f770c7418f80bb07453ee60ca818f02f13ede24c802505160a24161827a9f6b1df403387989f670c6c1908bd8980716d47344bd997ee2f641ee8c029f630c741908faf824a1032581c31b06422fdc5ec83df160535ae0ae8d6a981f02ec6074fad836a04240bc44e5890212342728bdc9f57055c080817898f713c463d4fa9837205e27d3c513145d3e9615f87a09f47215c13089449f432174130894a9f3f0af415c88b09adf0b9c6b74f9d8c4e188432a4f9b89723e1a7ccc59b0bcd3c8e79188e504ae2112737c57107a136e633d8cd296c305d40ad86f496bf09bc1534b0f84de1bd2586c2e71b7107d65b081f516bd2ade20f8606954b2c345878377154a07b47374aa5956e08145524f978902148a7cac4fd09fe19527c9c119056a36427c8c197032205d27c7c67d19993c2e785830c9bf712046fd4f8d84ca098c4094f8b90ee09844bf4f8984c621227c3cacb093e140c1274f858cda17a27bfc4fd0a0633a25e5cbcb040a2cba25fc59b097d3a2e6b48e8b1efd3e0e131826110bd3d5e7ab88449f0304041444f7f984e09327bec223045d3dee59a8b4707be2ba27bcc81b04c222b27bbc56d07a13dd62c58595093d3dce7b9826504c6214a7b9c87504c225f275fcebf10cd3dc66b48c269d7f09844b24ae395b60f745714db3859236ca5b3cb6704ae09544244b6791d209844144b0d96ce2c340fc8b3896cf08140f68b64961f2c3c10281ed16cd2c3e5a281f9161d31762498c5c9cdf07e455a4e65863a0d1473247218e423afc7374f5784ca2532791c26104aa2092785c19104a13afe12b825510a139be417826111dd3806084869e96c308145b04c35897230d26f2c237010608ba453c28d114d358628f822e9a7f18a46e64d398c523a82680c20f04022d2a675c5b5081d32fe3378cd4825f17040974c5d84461d9a5aacf57193d280e1f58a02965b12ac64d836c811302241cd836c884310847854a0783d21ce402a824e940715b420e83d093eb16dc79149e799d6031a467c2ad1a7d2336131826510a923260bc8dd302e9231e259855b0a45230e20e8dc48e3727644fa81ed140d11962328d388e0f15cc13d45f38cb638020c0c4850a4505561ae85f302aa1d6c20d871b03021c1c1c9447b812208da0b0c161078a10aa066c4bd066900c606d803108f6279a063c0c703020332176c6610dae1b643a9873516aa173a0c5c2ed0232062a0cfc193033e0522450c0a91a01224e0548d6118851c662dd8273054d106e64c871908351c461ba8710902f07ec0ff85ce8f4319f4184479f8bfe39ba0e1c1c316591d0632d8ebe851b0a3479388cc860f32fc633428d98fe06e469888cb051a205c0bf88830a560c1c63c8641013a232422c8cdb119e196427082bf1c2a224c45085ad1b7a1d0462e428d919206e469888cb19b6233c66783070c861914501828d057e224a146c2a90362138451088c7051a1e7c3d08f710142065c0ce8f2b017610440bc88c3066e10cc2948de49ee3093c12882210d1e3624208809f022206540ba4a03837234c4465888304be14ac4648cdb119e1384501844311693dbe13082b918a13db62db85e893fb199c4fe8e829ed7107c1e54f698fb21f54013479d8f3a1e6c01343718a020dc27b3c64905c52b1656281a49dff3bfc472825912993bfe1318efe9ecb3d041434e8f892e3a3a7b1c4b31ebe148a5dfcbb7177e0f7c57c4e438572390a46ac8d5056e25f27b0c4ab04653d7e245848309e53d76247848709e53d6e248848909e5125e24b84890a453d6624a84870a45094e0e782529eaf30c43474e4d9ae201747264bfb9a8605d25eeccb30ac12c1e5838bdd07be2fea7aac1ab035e20621dec56307793d4e25d8dcc9ea3058407a4c559d06315478d4f4f82ba06ec2258178861f063c1874f4d8b6a102a7a5c2f70a7a19527a4c1b7013a05ea79dc56d07de169a0b1c1631e753d1e0928f45836a05227a1c5fd18da10ba68ecd1d060515ae2b5856d1b2528de0b2860505c5289651b83df14492b3e2da8ace9e83122424d85a69e7f12d42d34c6d863e12e46364f3d808a0cd279dc161004d3436166814c8c03059468645fd8bfa180424f43b9895a0ee279cc08d06e126de2c089b68007117c22d800293ab0a444ea4c6d8a02127a37bc03318da1bdc1954f2188be116c03e84fb067131ee33a8f2086c30a4451340038de21a1437c86e106c2000c1954c6d88be116c79c460d87c628e21f6c3ed18d9111e22d8459088d0ee61ee832d18f6116c22e85630771111e306844686bf117c22d84f906bd0a4622f845d05213ce603d83609e6f00dc1ef832918f60eee22d845d01b60eea79ac04906753cce339830886c713e41b14d519a2e35442034f3185ea)))) (q (q (ReplayFast.packedGroup 6 0x9841328257012a055469987be880f0c7c190837307ae2f9a1d6cae306ee2fcc18d831f06422f441ee8be686f30c6c18f8325971a0dd45cc431198820cb2147c5a90b5639a43c141d9863a0c6c1ac8f5d18920c944fa83b51f7632e2025c669062206bc5068f1b0fe21dbc40187c90dae1b6408e85af0e2a1b2439a8407080a09b4147854f0a96012c0ec856709ee1444354432582460b1c661424186360c84119cafb17be2c241ef8bfc83fb192431641f583ea07f20aac241004a006c010801307523da40aa87ef064208cc19287db0fca090404a87af086e02ac381872307662b243f44325876209060aa87ef1f8605543f78379064a1f841208091012a0eb43f487af0efa009400d80210026316421b8f6886f3090404883ad0fd21df404a87af08660de462c87e4848305543f782410fca114c04a83ad18220c6c18f89eb0fb10de60aa84530fdd09061bc81550fde0c8411980950f5e0eb43f4877d0866319c3918c65048208540aa87ef0fb21a3469d87cc86f31df40d880950f5e0eb43f4852b18220de42878d18875b009400d802100263da431c877d075e1f940d8843b08660eb40aa87ef0cde02543d7851f08c61f8405587050e061f3439185fb193218b433185990fd5118e0aa87ef0a3e02540108495063e0c8437e443b875a05543f7851f06f10eb60aa87ef0efa147c1d687dd08aa168c31943ad863e05543f78e610fc2147c1d6843b02aa1fbc33780950f5e18c42fd87cd074e1c143ed43ad875a1fac18f81550fde39843f0843b012a1ebc22987e50cc606c43988c98875b05543f7851f012a1ebc18d83211a5a16640b9825715ed05560aa84630fca10cc21c8fbe82ab055428784630fca197404a87af0a5a0eb40aa850f08c6182404a8021092a0c7c19084570c0237a237ec601157d0eb60aa80950f5e1c0422687d90fc2144c3f487370efa0eb43ed8d730df91cde23187e50e0211343f087d9012a1ebc32e81b119321c8c38180ab0fb6055428983a70fd11c060aa850f08c61f9432e80950f5e14b66b583790fc2024404e877d0362316464c87e90e461c0c38087d882ab1f6429687e9012a1ebc0aa8d6b0fc21bf4398c7230e061c060558639874e1f6a0aac60908c618e420a84570fb21bf408981548dfb118c23587e482ab118c3f284430cba055418d83210e4a1ccc73886148c73118c3f287d9088619740aa831f06421f84300844d0fba18e464c87250e6618542bd85810fd61bf40b98fb68dfb025401086f48c73118c3f2852d0fd206c41d9877c8a5b18242a18f59046e118c3f286390866027429646398a86118c3f286091ad61f8421c852d1eb202741bc452d812a1ebc29585430efa30440d88a2e88c70ebc23184510fb218243f48f590a261f7418d831f06422c1c0b98ae088c71f643048db90fd23d642898fc90fc210f418f8bf506ba0e943ed4155863e0c842f88fc0812b02540588fbb063e06dc0bf87db013a3bec69087cd02aa39843f0846306f21f6421984530eb61f9438b8723076601c43f48799035a11c2231c09502fe05547e18fbb012a05fc3ed81550a3e1fa429487d90cce3f2a0aac52d1eb202540bf84630fc21fbc29687e90cb63eec3ed8529016234843e6809d06f210cc3ec815507621f92231c09502fe14b40db809d1df602c417b831b091e0c7c190846313c605740d2864b0fb23d641ab807104a238ac64087470e6114b61d9809486f30c6c18f83790fb113160d480671541121e33080a90a5209942708c9288cf0a6c0f44429983a319a1c9c1b91b3102561c98094883306e4540439398fe34cc7dd83b487231904186438f8cc2138450f4325863e0c8421441a18ce639f45724095812a1f941d78bf0812b1df47dd87db0fb21264243831b063a0c7c19081b11f9a10cc04a87e10c021f340d083250fde19742f88c990e4a1ccc1c8838f07261fac22687dd0b4e160430a8375179d0e4e5f884f117e206847dd87db07220e3c31e8fcd08661df40d883250fde197464c87250e661c9c38a8321063e02543f086010f9a0e4c3e28d0718050e4e2db841887233f34219877d1f761f6c0d883250fde197464c87250e661c8c190831f012a1f8430087cd17e2117c6de85a907221fac1c987df0b5e1f1427884198cea10642878cd4883317c430a857b16d90e4e2d48e6887230c7419085ad0b561f142a387de864b0c8404a823388ce1f820d0cfcd08661df40d88fbb0fb602a40d0863907261c0c391846c83431df47dd87db0fb23f3421980a9036208cc0d083890a1e02543f08bf1064232643918703072618f419284670fdd0c96190831f086611344f187dd0c82335426e84f1195e1faa0d0cfbb0fb61df405487d903623f342198233012a1f845f8876b06360c7c1908e61089a278c3f787dd0bda190432e8c990e461c94381873307220e4c262852d0342143c1c18cd517120d5c0608a868343150c188831f06420e1c30a832507ba16042bf847f17d61cdc2ad84e317d102567e684330efa06c42348fbb0fb61f645f880a90ed60c4420a835d0342143c1198389070e025428f87ef08ae19746d285ef07aa1c8c39287030e2e1ccc1c8839308321854262852d0ac612b462942338dfa1c043818729142a0e4a0d0c7d91f9a10cc3be81b117e2068471c8c9904661c8a71cc6570cc6335427887ea8467) (ReplayFast.packedGroup 6 0xe440e782d50e3a186a16ac0df0be21f4412a8ca0839712740e58d330912124416a8f2709e516160dc8d3c8397006400881cb00e5159608d865d057a16ac7278d910c223362296c65d08e5072e0df81ca84a70aac65887ca81bf037c0e681cf1c1e094a0fdc1fb16211446270854e839707441648e0503963d9216ac1cd14ad094e06f825305aa0ed40e681cf111d13ee0548da889ef06cc51744c383560adc201445385721384201430f8be210f41ae8cfa85bf0adc78e4253817614fc12942d581be07340e7888f1b7619146698453053f125c74c40df81be0b543dc829f086636e216ac29f0866037c3d88443086e1f0c3db866f0a3e17e4318429f87221eac06f829f0f5a073c73d8771035e0ebc3dc866b19321c94399822f0a1e147c58687c281bf0b7c16a829f0f5a1ef406f830f03a20a2408487930356073c62a84c2861f074418742df81be074416f830f85520a1a16fc7c307221eac2f8829f0f5a0b9c06f87bd0cd2074418782890212044c3c987b503561acc36a87330c3611143d840df853e1eb416f87c301be0b9c1c887aa81bf1ef416f87c30af60a7c3d68669039e0e443d5830f0be2185c3b186dd01be1acc0d784c38ee2126604e822c81bf0a7c3d681d1039a0aa4142810902261e4c7a082ad01be1ea21c8c1d1039e026216fc7bd0af60a7c3d6866903a216643e082df0f26042414282a905821ea42d68ef909c217243ac86dd1dae31440d787b90ee2114c65442df853e1eb40d582bb1cf61dc462a82d599ce1ee2150c1cf1ac10a7e1c882d5037234c43de865b09320b7c3d585f1061e185c3b08db30f2612743b881a905420a7c3d48f2702321f02187c5130f610a8614f87a91b660ac43c9429f857e07440e682a1053e190c18742d589860b243c982cb0f820b7c3d581d10032073c00881b9093a34c43b880730f7a3d6c03384e114e20b5453e44c383a20a1c1428f331e4e044c7a0449d839e31f46a38497045d12662bd81d11e4e1f0414481130f6a16041c8ccdb0f850b7e0e881cf05be06341c882e0827319946d441198b5a046435286c90ea604e46fc85cb01ee2d4224ac0050b2e192478c8c2e891f14a420144638aaa1574796443b8b66136a20bcebf04ca3e22203cf831ead04d609a8a76880719a44f843bf9f1a3de21dec4b30a450eb6256832c86f306c43b443638cea377a19cc66b15750ca6325862e864316dc152431f975a1c445cd431d8c9218ba18dcbe115a20dec5e94313961a31bc580428f8be206cc6b742698362316a10ec7090da20d7477e8cee81b7159c06d41d9836a05d40ca814a83af129426141cb821e0b2414241c98bde197c30c419b8b6e36ba07dc19b0ca9037e2db82a081b7038416a81cb0d76087204cc15b05bd01f622e845b077d01ee00486fb067101260d88e4908d90086570802117a20df4566401395ba01245e8837b1599001618d831f0642004c0eb8b41168e01ec5588005163e0dcc1ba8b49169a05cc1158ae91ef62c5401b80db01f601f427d869d0d72072410d8b11047232e2002c1d700f62ac418f8b4100260c6c1908099000a00dc57481731692037c64781d90e1e0c4c37c8b4d1bae08ac58a409983ae01ec558801306360c8404c81731692323c06f831f16820ca437086ed0e1607646eb8007162a0d8c1158b4c83b30c845a3831f1682037c51583bd16520a045a7409983ae0c845a3801306362ba47bd80db098d01ee18f81d7168201ec00983770066076404c832883b30c7c0eb8b4100f6004c1bb803306422d1c24a831b191e0f745a48b4f03b2090619580998dd61a4c04c41d98952128c5a68b4b0c52231a0ebc01306360c7c190847d04d20f5435a86e90aca101c1208add03b20eb418d831f00422b8424c8495050618a46f588c71eb219d40eb82051f79076619081d906ee2b6c1ef8aa28483101c24a831b06420a3c1208b0303b20dd45838629118e0c741ef8ba1040a2fe218ecaf5040a2c12147c407007212c418f832102e62f245f68bf71f660dd41408c01176208ac26182d516e9076618f832117ce0f7c57f402186ea00820ebcbef02ab0ddc56f401386362e3418d8b350636004c102835717b5037e18f83211682105c5a3409596820ddc558404986e60e0456a4025965e080c541402187062b5200dc3771579004e18d831d06b2004c0108a7700922c7c18d8b8d005e006c247820703e22dfc5ad80250e7a2de2024c3b30ab61e041bc8ba8804b0c845d0856706362e342478f5d18be17145d583dd0b090086009831d06360d640108f5d004a02540aa81c30091012e72081ed1d0101263c582590ee5009618e831b06b2004c01082631dd23b543c5402189ba0ebc1d984f10f1a0a3c3c3866300420ae470d40219a660552009c43b0026098412b80950f65004e53b806706362e34017831d172e012418f8b9906422e845048a0508760d64012801b0042004c3b6879d1f621fd4201804b075e0e9c278855b0ff61fc43ff8ba90362397c05484a90e461ca4717868b0d2e1b8406f80c88097006c009843b004a29dc03380210f3a3ec418e831b06b213747ae87fd03b206fc24e87c702aa2d6c155804b035e31540eb8fbb074a1eea21dc31d06360d6424a831f064210ec53b8b8d17422e641bc806706e60ddc5d48ba5157a231c3148b1f1756071c0b98af48877)) (q (ReplayFast.packedGroup 6 0x29c63e881e282ef06dc0bb4a6f93ba19523f9c0150fe529666b483b48a7314f429c8a3f8efa3872515c68f06b1285611c80df05ee195412889dd09ae07a2505c245054d28163b581e892c325844a2843712c517fe27f85ff09391fce00587f288cb11942de849c93f30d641d38c9e93eb06b440949f18ae227a60788ad893bb16fc2dd849c918f19b411c80df0baa1ef438245098a121952447c5d50bb6195242dc5030939202e00884af0ff5202604380bc900f06d40ba48038e360692400ce0b1c111ffe613802088cf135c2334635802219bc31a8560853b07544ec8573053a1f1424e47fd993e0d623fdc5990fef19b431647f583d21aec09581a48fe7005c36447f1832e06440bc47ef82e205ac0d245eb8bd6313422b47ed8f6e15cc14447eb840a080c54245af8d6216ba3f4c277050d1f9e31187b68fcb0e8c1da47e3828a04fc3dc47e1828a04fc0d247df93d2179c25c86b08fbb1aec0d247db81ce009a34fc2f304ea1ee4013442f893e1a7a12ac82d04aa213a0a0c5fd085d04f609e81410fb6059c3d54127824e03d2086c0ff021a094a3edc0110f72041a3ecc64308f1053e776814e8fab0ae472247d180b201540d247cf8bf618ba3e6c5930e1d1d5e3318ac30eae3e4a3e5c08b03490dbe1b7836d0a1210b2185c30b07791f261238e948f1f0d3c20840578f1e015a3e3c78f1aad1e0e3c7878289a31e3c26844638f1e118a3e2c78f1f291f0e3c78e6e8f831e3c7ce47bf8f1e2b12383c78f0e0d1ef63c78f4a8f771e3c76c44138f1e104a3dcc78f1d1115c63c785708f6f1e3c79647b58f1e3cc23d9c78f18711ec63c78dfc8bd71e3c2f545738f1e15ca3d7c78f1b0d03c63c780f08c031e3c30047ad8f1e34d23d5c78f183d1e963c787a48ecb1e3c3b245c98f1e17223d4c78f18e516be3c785ae8f4f1e3c61640e38f1e038a32ac78f0ca906963c781a48f470aa46a58e0314b11e7635885e48f332b942d3478f8f1e0d5c51f479380a233ca3c7c9dd13f2080c505478d890a13ca263cca7054d036606c8037098d1e2e431843910b51e264a4843912a11e1e2218a448f0b185c37e46df85ce1b7a3c1c03b1aad1e060878d0c8eff110c36f477d8b36163424e477980ba35c2365c65b0a261b2a3bac1b10191153e333854e8ee7144c3a54771878210320a4c49f0291015e02d80568c0b13bc274849c82cb05943028e768edf05943028db1079e0b8a3b6c44308e1051e0da814702e91dae64484cf147d1da605c80268ecf062409d47638582338a3b0c15d089e3eb23adc1b502120522181c44d02ba0c0a3acc09f013604b23a3c1b118d51aa6354833c80bf124426784cd00be009a10ec43d0a52087239bc65b0a2635da398c44908f2063c6bc44d588863e9a268c4d109a900160028d948e3b00147c3470f800a3e6a382c0051ee91c060028eb089cb001427246fd800a35b237dc0051d651bde0028c5c8dd700147a145fd800a17f236cc00517b9058e00281628da300145fd46c9800a3c5a35dc0051a851ae60028f0c8d67001478c44eb800a13aa358c0051e511a760028f2a8d270014687468d800a3c0231cc0051a1518d600286b08a6f001429b461b800a322a057c005015d18660028d96820f00140834617800a2b2a300c0051ab117de0028cb28b9700143b345c9800a18d2185c005061516be0028c7482a300140a844af800a17da095c0050255127e0028c1a825b00140964027800a009a24ec005093d02ce6138b2d1e0602ca08dc11b1525107e2ba841f07a503ee0cc80fa8627197c189423d890a08f20e5c6630395030e32d80c289370ddc37b4489836631521c8c2671e490de63358eb485ff15d47b542d583663d52150c1af1e350a7e3358edc84a7001411c80df197508fe0d88eae847b123473341cb856a385a061c25f1a45007e0ab8ea2803302e47524011818639ec00f8cdb0022037c00c825b04be1f9a00ccea901bd00460e7822f0a1e08b400880df039a2dc45ab823f00321e243bc8b13003e06cc67387848033007c0e581b1035e00620e5c1cd00222d5c0e78b710122007c0e5823d0cce19a400c423d803e1f9c3358ce71011072e06f823d047e00445f18d030fcd004673d801f0542007c66d80108047199c1bc401999ce1f8a008c011039a3832008c1d1003e037c11c849b004600640088f5b0cda166465b8289022604241e880730e4207440e78a77163e2dcc5bc8ba1175600b42578a6e81870a8400fc01f075e0a7a00fc391003e072c17f80c310160b9c3e840c38396030c219866b01be39ec12984370886201c3c7815d014e0b7c7d687a684a7200417387ce8187072c0e78e7b045a19ac0d980df0122030c1738d250ee9030e06f878f014e030a0e5c1cb039e1fb43f1865d091208b406f809d04a6095c3bc401f8396037c00f87ed0fc6122416a82571b1e02743bc448988861f5216ac1cb0fda19740e7822d04a7037c048809d0ef2029c0d880c39afe326200fc01f1016363c048866b01be0274681878e803f0bfc06f81cd0cbe094c36d86d50d321ccc16a8d8f0122027400f8785014e06bc0618b5703e22c6200fc44308821fcc21980df0046006400f8011087206cc22187f70efe057405380c300ce1e74181c1b5021605e217fc25501bd094e0e881cd06060bfc67281ab0552094c3d142d58cbe) (q (ReplayFast.packedGroup 6 0x4416882f5055200a4030822d0a06148c24284bb03ae0d3c77f8d710442046c01e8acd01cb00f4034802701ca2c5208dc28904e2055452e811a859f00a420381d7845a285c2818ef0831b0914387415587aa0f3a06cc63716fd00c60088b18805308dc11683b3069e2e544fd83570a061474008855d00622a1423186b1175a01841d78353074e24940288073001e00a431c84c10fbe0aa42e28c270a860b2c2ce82cf15b20b4c06c818d1ef608145f7815517b506365608b1f094a138c35781d281b301841d983af06ae0d4c1d3851f045a00c42e2850300221f7c154834f172a27ec28e855d150a118c3588bad124a18e4260805100e600a4165859d059e003c56c82d30aaa223c0c68dbf043e181c20a8c270a8603640eb8b2715590b4e08d8a171ef634541028bda823725144c8898d023622d2167c3b306ae08b4281851d002215740188a85172a27ec231834f0d622eb4492818d0ebe08660ca89cc831b004428182c30fbd036623e8687059d00c61d98b9513f6147428f85550aba0d4c01887a101b22b6c1ea818d0e8a2caa0c6c22d07662e544fd85550a3a157428f80d915b6118c018850306ae0d3c00889dd0caa02545d68b97137d036611680310f420ecc1ab80d90e8a0a2c4928b2281b3147428183b3002227741458095924a2e12018c22d07662e544fd851d0a3e140c2aa855d06a60d5c1a780111556118c13f8adb05060f5404a82d11a6206340c7841301b200c47858bad1ece08a2018c22d07662e544fd851f0a0615741d38c2706a60d5c0288a051b7e01cc10f800f0052181c20a81d704322c9c18d8afd16722b4420f803117ad086623e837b083e0864167caa706ee2ad210cc4a30d120cb41bb86e115522abc385821883af0b3c4f5841f0b7e2ae458d8031171503661978aad040a2cd459480d915d1025611683b3172a27ec2aa851d0aba147c5558adb07aa0044231863904fe140c1d38c2706a60d5c1a78d71057e27745a98bad001e00a40ee822905a605941e98ab303ae2ab404a8b27840a2cd204ac47d0129075e56081d70b7f11f42df8b1c83af2c6c5bb81d717152ace791832e95572aac168855d199d2ab65a5847d17b52aae11683b3172a27ec28e85030aaa15741ab834f00220afc4ee8b53007a3bd43f68bac954f2f4c23e8b448d0f128c343468996662cfc59384a30d120cb2343c687065916fe23e8377154d0c6e1bd847d06350dee2df8aad166e0dec5554aad86e60ddc55945bf955a2ccc1c08b428b77004434985bb0b7e2f3e31c8db480372e6400d8b8c973b30f45db42e184de0b825c2cb95007a01cc349827d1c6d27360c781748e3b004438e470f80221c3a368c0110da10c2e27f830a8e6f10f439b46fd9b761bf237dc0110df51bde24186f6847b124c11e45cb8022172a3e7c66113991dae33987ce8aef00e462242dd8aee0b7218bc1d50ed501ee18b807a943719846ce415f82be286a27bc52909ed00d63308cc4806300d401846199cea1862577caef16f62c5c5ce8b849793098419c4bb182e205ac3c14bad8a3a004431c85f709b52dae5b581f917fd2d4e16883b3172a00440398acd009a01443a88b529737253c4a8858112892e5e77a824503ba1f325cac00d17292dd605e81a4942f2c7c68a8b8c82c7059c0b68a16800b14340b1800496e306d4652842e96db009c07f842e9663296c5b34a5d87fe100422683d28adb15bc2b647ff98961ffa3f5c7eb14ba084459848eb91d6288447842a3854639d40954b5f9cc62a625adcda71b6a16ec31c4387870e3b2c64c4b57840229da469c8d3056e0af44bc4a97952e2e941088bfe96a72d7c37a46939cea1a4a0a0c43107d20502595cb2b08fa2eda2d7c5af0e0a37225a8c163034903be07781a4937f08b44df86f48fff228c155889084631ffc11840af802202ba2f1c6750bc526fe16d828492c7003437a42b1856222c249fc9bf127e0b9c4b14b4d842e1fb2561c1ad1145139633784e50ac214c45614b49811608a25a3c3fb01e22bc258cc67516312d066e78288965b1ae474947a98e361ea258cca3f0ac11d3e32e8d548b6719d451f85e10ac216c42d986388d4f1d3c3538f92962b034c06781a488cb119432a4b118cea13922b6c56d01e92c363588a850c3a1952046c08d06d92bee57d8b7e961313b424e4b0380963bba197cb8d065e2c7a580c211040a298a07dc15d01f52bfe53c8b1f08fa2e3257dca7f15cb080c5954ae38e361e9a570c5f90ca92b7e0808a818222009a07dc19901f6056c5404a3f8a6214cc51f4a6d840e07bc536477983aa07943b5c9d90ed504be3bc812e8f7f1aec3df4a5b85120f3e1e782328bab175452d42dd85ba03bc13d4add85ea04ac01381a501de0a9a0b1c1631e71249e1448cd104f50ac6158892694b71f143be47a38f46296a56dc7b70b4d104e2098f2f093918b63ae8a74824f09c4093434980221c14316405b80b604941a44ad581c603c41ff4acd8256127c1684acb890212342d348d391a622aa564c4cb0b852b162da813095871c1470e4abf93ba341255dc19d18520942558c9dd054d2a8e3d88c5e95431c6c32a45cf8cc2173a4e6c6630cb22732258c4ad09623a745a94a938c9e19142f24105820a009a542c6b10bc12a063e2860694fb19bc2b043638d620d8a0d1c71b14dd03560c981a301a9) (ReplayFast.packedGroup 6 0x1cc026804f02c50256002803b00e60144027801104fa0b440ee8b5b0129138e0aa800509c60a94282c2f50e8a2802271c155000a0b4417a82a58076059c0b687c682ab055427180050122085c036874517622be45958bc107ca2eda036c005007601cc028804f172a0a942dd806c89c7055477b82f509931324002415589c6001401d8073009e01441688719000a00ec039805100a635c417a804f03ae00445d8815514ba2bc413f85a502ba26fc71b8da70dd6190c36c4155800a00ec03980531ae214144df841704fe0552282c051009a014c6b8804f00221d44598827f1c6e369c5e744e3800a0b4417a84c99762129657a8b8d174a2c7c1f2847c879319dc7b6436b87920daa233c9830cd213ea1f0c67315c10f26282850886e30f2467542d3836e33420c6c0e71d9d06062fd822882cb142c283888e82372ea45cc837d157900161a9800481c70b4c29140298f8a148a00dc66d0c5d001611b801b000a00a47998da108323d8c07140d9856e0aac44d401b846e0d5c00d80050c6d006e29b801a819f309c116401b800a00a45ca81d700361c84067868307323a2c1cd8c9b124a33fc1458285063616440c640cf80520d5c00280cf0d5e179a067c01b000a03640678b9c80370d5c00280d90052006c08d8f990bce16646e6411b81b200141ab801b172a1a0c1cd839906e2140407185210bf2046c37a81651ded046e6b487f3124a2854311828a81c700a418d828b124a07d2069c66d0f39033e116850300521c8417b80110e8a033c37d828a819f00f404a806d8c9e21d2034ce8b1399001611b80e3019e0afc16580d90052034c036806902fe31f46df8f631d1e08b463c8641000a2a92069c0e3019e0afc1658029172a0604341822d023638641cd80d31b7e17420c0c0e3069e033c15f82cb01b200a463f811b076a303c6df8aa4823708b45ca82f1005230242598f630a76132c33984a509c61952071c0d9150a03641f080cf00520afc06c8b95045a31fc1da801b06e20e641cd80d30dea28dc13f827d15fd034e2818251094a3e5c64640cf846e046c01e802901b2038c357818105860d5c70e887500d2034c06783a90e1608b46138aa4823700a407186af03020b0c1ab811b00da01a406986d0823700a40eb811b0e41060629b818087c3119c11642318a421d7a0c0c0d9150a0d5c0eb8b9501c603640148181046209f437a8a3706e2006a118c02901c61abc57f41818d5e387416186c9007a046e17b8e1d051208b4281821f0e0e09ec336818081c70f8406c811b00da01a41d48231019e034c014835705a2004417a80d9045a140c61384c9131a038c013808b162a0a6455244c985ea12e418d86230c3a27742648654931b033c06982f505123bd414a8297162a022c56e411b80520f841a782d103ae077408d823683bb00f413e89be82371c846b8811b076a35a40ee8ef5131a164418d411b8e42004417a822d0446046c37dc4b90636188c30e86fb14dd046e144827302aa046c20b43e187c214de11680d908cf0ea4613801a87c303645428b9501b200a423383e1074a1a0c4f58aff0c520c6a233cb9505a214dc01e827d012a119c3248e790de914de1168503172a004417a8029076a2a9c25c831b0b22188c30e853714dd2a9e77a82891ad22c3a542cb8d157a0e0c5d440e58446039250bc5b70c31235672188d4940b2f6c58283e7180927ee0ad8b48939b12ac51b8de2937f119c390478d8822102c0948a0281b3036411b446783ae2e5403986c90c9e38da209c48d0f190dee1eb8bfc865f140c75040d9865e0364233841900520d5c2f38f990b320dec750850308250dee06c8467005210641bd498d802231b460783b488cf036401486af08cd21d65ca81d70d921c82233c32f01b20b2c161802910ea01a41ab80cf1c3a3bfc1288f7f08ce32347708f9690eb0cbc06c82cb0052101a3afc66d16191c2e6e08dbf01c6186a079c1cf01e6373c112c225004d1abe2cc831a88c7176c2ea41f383e62e4206cc0d908c636841ab80d908c605fc15f8dbf1c19130661a828488c70364116850309823ccc01484631d420a2a0c6c18d04f5118e06c822d09820c243218b95007a249434984628c6f340431b468996c62dac35786110d12096413288328d5f30140fc8b6e8d1321dc12b891e8d0f1a1c12c826510611a1e48e825710e9129633984a51e1516fe30b82508983036415f822d08c703640148c7f0a060cbc26084a508c5138e2fd86f4898300a42918481191a118e52c8462894b19cc0eb82f1124a36fc76f87651a3e1c1c30e828888c7107c41b881510c2072c42e441f84ae099447d44139dfe3dfc67484c90a450fa66be861a83e72d640f98b1a87c30b445ca803d012a01cc324864f037638543f986f4879f26542708992831b07740c640d986ae0362072c1dd093903660728ba701b103961ab83cf076203921e7c02906f7101c197c353142d0c6e75082d38a0608b2167c4930301075e0078c90823710041ff844907a5039616882f50052004407284b9045a140c4ee85031d42188c30e86551dbe3832072c0110236146c168852113ba0bd4014822d03ae13243e0835300220bd41678eff01620884128829901ca3bd2167cbab174a2e341f1832e83af18240148407012a2eac58f8af5142e0f8401f833517420fa4760411b859e))))) (q (q (q (ReplayFast.packedGroup 6 0x303c37a801519e62c0a083c01109662cf4604853b099a0ed40a7809b013e2b34083801905a2009c1388da6829f35a411686f5065e053a083c107093e0062197cf711bc5053e04383a28027004c63f814e8497094c125430784ee1bd20a7c013029e31f46fd82bf02fe0b760f28a5683f70994183418196820ffa0a7c0130592053a045c08b0459053e0a784b9002606047508dcd0a060afc1da8c9b0f9e295a0c0c013029e004417883b506b20d041ce87e70e01007e008824d0456007a0a7c013057e0d641da8343072e0cfc1cf814f059e004c00882f1199e06e432082dd03f606e400882f113d206044f1809f08ae1aec7d442dd82221efa0fdcad514b9053e66d801280b7099412b8918808f026c04f81488027011c0fd801303820d641d282dd1bf6016c0a742dd8c523272023ca57008e004c0fd83ed03aa27640e082c1065e19c408482dd05110fb602381fb03aa276416081e509a637ec26b87c11e29011e0fd83ed008e08ac125810d821a33e2023c011002607ec0e0822d0442042402343ed83f60b045154047808e05221f1c211040a297a1bdcfab15e107ee0fd8a56865f37ec16781eb002e015402c81bb0b661ebc76641fb86f60cbc64d81fb097207544ec83e3092e004c1ac87f31bf61a3c5aa85c1059e118c1f880290fe21c3a197c1fb07c60cba014c475005107ee42182d11dea07ec26c423d965e11f45e341fb85a2076c11e884300260f8c1688ef50fe607ec167844b07d913662d9822c847b08ac123823c803f08b43e2801f04422a0224ccc9b0956303a1f1cce7002712641158013039e1ae469b43cd97962e1a1bdc05d06b1004e009864f0c8a192c329862f1c42004e24c80131bb60d6211ec3cd02f903a658d8b91041629d2009c013009f0d6402e8a56802712641108359002629640e78c691982136412281050f9a0a22009c49906b203a452c82f70a0608ac347824505861a0414c82a91d420ed4027833f07c605a41bd801281d30ed411e84990456073c15483590682376c19f8343073a1c0452b8de10fce017407486270fda0f3608081110c3503a6009837b14b603a473083cc847b12640e785030b1e0d04380823d1403044c14449eb859e37ec25c8c6d1d6e0e8a498cddd0745118e6fd84631be9126624c8930937f026c4c6c09f004d24c64988a569293026c04f8106809f07544ec829b009e3bd2498c359076a326c02e49278c3a188c2c8816e8b6707544ec85b2820f06d40838148924b326c70783b491371f4414c8b74912b11540be487580ce29da1cfc39f06b1210e1618a2a8ffb1c8457f462f8c5e0d623f9c3a50ff91f3e02e81e309a601541d147cb8d1e399464f47c78ed20e8a3e2c01f124d1e3e3e7865d0cce27423b4c0b50ed118be3e28ced0ca9163e1a0858e86531914194423d84fa08f218ec643063905be18b870082d305bc0b481a48aeb18842ba8ab6898f06bc3a544af8f623022009c0130f1d10fe0088521095e18ba21ac7c7087e10d44a442ed85da04521f1c57119050dee1bd8bd887b32774263437b86f60f8c1ec437b86f62f7a3e3cbb512951eb6270854a8f3b0574215478f9322264c4a2848910ad0d061a083588ebf33040f1434186820ed216ec1e514e20b7418b46fb8a5217ca328c2cd00091196324864f0ca21192301c2c10009174617b83b50a2a303a1ecc3d917a91456280839b16a10b8630182e086570cac28a41478df6051a218c5fd086114263d685d10a111c6602b81a5010e009a385c9dd19ed1bee04f809b093e3212375c0870f9514263d685088d930ecc79146af92a224c415688c08a0b294c1f38a9c81df0bc4282408f81de213a034c08f00d11a8e221874e86571b94195459f874e309a1e2c3c51b25163e2c7859f09390ac604f82b08d1300442578ca28d073a6c45382bd12cd18de2b883ca8bb71edc79f43e98a6a0fa22eac01101ca32aa2e8c227093916ee1438df1051516ce08085c8864b0c945d445a7984e08ba158c09b0d25036606c82b0896f12dc19a437386e62e7a2d2c1cf08761df229cc34d0fc9081e0c88c70826b2dfc09a8af483bb2bec0ee8afb041a081a29bc7b10939075e0eb8ee28a1334a424e44e3899e281a264cdcf05091296302843b8a0e142c3d34439812a09ea190c0670352121a152c2b3112904560d58ed6820b0454082420794ee081c58f41d794da075a118c7d119e507ee618868f0816103426b8a6483bb2d5c53141d783f6298a0c0cccb02f901ce2ed87b700e5058e4bf843912e10556285818081df21cc173884280e7181c447406d8a3608c2029c2731d75013e75086810f8900161ab8005013a013c793806c809f001403681551b960a94002803b00da0554039804f01de014c71e843b0642075c0088c810bce16343be828504f6089c6c2415580da00140aa82a50ca2191c14185e082ab001401d807306a6014c036801101de024410b8bb1094a05540188a3f0b6619d421d85d482ab0044002803b10ea14e439040ef800a00ec02880d100e501b61a9806c81d700dc351409581d603ba036c06d013a0012036c00500da0bc4152806d000a025463f82f1007601cc0268051009e014c6998ccf0372336c5d886430c8a06941da878f0fe605741d18b471772120c24985a70d11025603682f1099101b62718155012a01b43a280050076) (ReplayFast.packedGroup 6 0x1c6c037813d010e022a024c047000a01ac0378011028a050c09f828900920ef413a8225045901260238603000a050c1448dcf028a01ac03783631f1e0ebc287812f05ee14d430d809501421b447d5809108660d4c030823307fe08f449f8049062504be301800502860a246e78f8f06a62bfc11983ff16cd011e02381dc81c734cc1684047825e038c0848011036a011a071c12f0212038a097c3630ab6034c1b182731a660b4413e83630222044c7c083e9147604bc4fc8a5684e70a241b180d30022128416882731dea18e42738a56894334cc1b140c1840608440608ab488ff11fc43684a110b911fe23f878a894310f4439449183aa276428c855d0aaa1fb431c8607062d0c4e420886510920c4c434438783620e1a23fc443086e21ba1b1c05701a70044069851d0a320d8a231c2050422293a069c0d31e4e00a2069c01108c6146c29080d288c70a2c23f8dab0bce2a4c0088491050e039c16784e9096600441f08463076a14e411680410ed111fe008849108fd125e12288088923147428c84f10d62178a23fc28b1bf60b3c0b985e709660f841164465889a3b02231c5010b5e3732230c3f31bd507360e68926887f0b0c50b4435802216fa0f9c05503e5067e2de819e881313fc2ba43c588d21e3a1b8c44d07890b4e04e82d2825304a41b843fd89222c421f6c0110ded07460e887da87c3073c42d43d38cce090a15ac1cd0fe9046615a8118862b0c5435441418bfa05021dec1d10d3d0a760e8829c874306b42b243498cda0d221cfc43512c10e76292852708fd0d161a6841085bb17fc6c241a582f2055c0ae83d2816f10240d240578022015c009802905920afc25d800519b637ec7b180b705b9015e50880570a4200140e341db9afa076c327869280af0a2c1678df300ae08b428183bd068300143d14057822628ec0808111002205b404d81670c02009c02b8f6306b1051e0da8146866707544ec85c88653329404f842e860f32945b04147828e329416dc06f085d0a5e037824f80d6009a125c64308c9021e043822c838f1e8c65381d68383190c75e408b802201ac09e87b30116009a0cfc345081501b63f8824e80a71fc406d402980a600440148dc31c3a01b46fd801309760b0c05b8cdf0ca2295a05bc5231bf60b3c37b80b70e3900a600983530051038e61988068053038c125828900520b0400984bb0696067c67c8c33100e08ac0e38f531d6e148c16783a309fe356c13d83b5038202520e3cad71b9e071a126c68f181e1f3a014c02900a70d44009402985a2014c071824b00260b6c19984bb1d6e3d4c17a828904e20a5c13b802907fa3d3c4f740538496001416880531dea3baa029c01305a20044071824b0e4212ec1998ef500a60a2430b82710df9071e22a83fc81c70934160801309763574071824d0266004c25d8335001e00346ae824b00220a241948721060e1c0465a8ad9038e2c7a194c4bb066a0a24007800b1a8a09ec24681e91ad23f141da424d8026357425d824b049a038a179c8cd1f1509361688e5909760cd40068d5d0022014c77a86f50c2e09320e3caf51756071c5d042db869635c2125c113049509de008834b0f8e0ed200fc721003d092e51d801283e709140f140db86961f9200fcb73170e2e645bc80db1741004e0098357003d03e638d80f0803f007c0098db30009007e16d801f09fa37ec009801105e604fc0a2806b00de07cc07c854083e7194c1d087dc81f309dc00982f3003e01bc0358145027e191417880110ba2313c00982db05e2007c16784fd1d423adc1798133028604fc0a2806b00de09dc32780110ba20ca42508645068208ac12580d708c21adc119841703e603e423e8ae68683004c1798143028a01ac03786d08653192c32286030ec9007e0098651003d0936126825104563e4200fc01305e601bc0358145027e050c16d832900260bcc03582db1bf60b040f48db3028a050c16782f115fe007c390432984fe00446fa8ea10a0608b404882170f72009c35d8fad07d603d2186c69d04a10c2e38d84d085b7339c00982f100220b6c32983b507420bcc09f814500de01ac3ee42f3800a004a16dcce700260bc400883b5000a04fc0a2806f00d60b6c38d851485b7004c1788277076a0bcc1d18197002600140a2814305b50bce13b801305e20044002813f028a3814037806b0ba21c82178c07100090b6e0bc862915fd09de1a78012829f0b6c773401b840a2a62009c01300360ef427f84b31d6e1ea4009801b1ec504361f58dd48037339c00d4107833e0b4200dc01300360ef427f84b31d6e1ea4009801b1ec502b60868250803702b4339830d003631f40c8801305960bc42598c090a76133426583e112620ed200dc0ad0ce60bc4009801b0c3a2a8a00dc013015a041c339843f099a0ca400d876b18fa053c1da401b8966329c18585dd0035041e056867305e2004c31087b105963022056c51b002612cc0838ed5013a3a4c00880d51c1602b460a86f50c42189c13b4025804a2e1a13bc7b11c6a1422083c51b0026004408385fb1b0a39b411582f304ee1812179ce6d05e612cc604853b09961f0413e817c865f05cc10b41078022004c08385dd0bbe175c359801b065e0244115817102e605ac10b8341124a1ff21a0cc290f4a08c2197c0130022041c35985dd003608b464a83b5069a)) (q (ReplayFast.packedGroup 6 0x27404f815119ce05cc76d8599020212d427984cd194e0a041da80110ed20e8c034822e803305442cc821706a2044404e809f02a2063425a809b0022339c7af853b09e6329c17184cb099a3ee46c48357076a017c00c8179004e06441d18c3b04a217e41b8876f1bd10636048832f03190546088809f0c6605cc0a880110136127c1ab8f4482ab190c0fe4151845e044462b809d042e339c0a883b5069a12620a8c11119b618cc0b9816b18ae3c2404d809d06a2085c390815102aa1fda0a8ccdb1ebe379c736857915ee1a0c5778e5305a1044608884b3046d044611b821702a213cc265853b08263d7c1a880bd001a044469c8df30f810446178811082a308dc0068011046e146c3588351017a19b410b81b70bca19b400886290c3a05440bd81990f610bd6312861f0b321ec427942e38c4a187c3db8536842f0044337851f0d1a18c46518f0706ae07741ab84f100221a3427384ed05ea14c424982e31a6619bc10b831305ee1952189c0110d1a19bc27884e709da0bd42988d3305c6085c32a8603060f0a6c58142f5802217d424e421785ea085a17bcac91e8e0b42171c66f0a3e004434682e30c61085e10b82d085db170c1e5812685c705cc11b405f832e055c02f42178332085c0488806851b0a344c98983132a0c8442b406d8c5201b216ec32112ad03ce1d980f2859f1ed456242a78a262ea213ac35d19c109ce0068560848306246bd423d84c60adc182422d800a29da113c5290ee5089615d82ec83eb1d2c36d86990e1238a406441e18cce337401a41cd806609020e3c1c7129606ac45d41c783662b0a0dec71b0875069e0788a02834b11241e0873108f2192472b416f8b02173472d40bd8a3e004a026c04d017904460db8e0b02f502be0db817b0202044405741698a26301c3088c00820f13e40b7407180e2027408481bc815f02bc0b440ff949a03fa07acf1101e903a608380e8834732b42e7415f84ea057a0d0c4ab0499067e5768b6907be2d920c9c4b116750636323864c82df129c28b86e5186d053e0ef849c811b108c04641499dca2c045af41478a8a182a07dc2d501f504f616a813d0352213a0a2c227045d050e008812b11360a9a09ec2d501f622aa047c08f12f503ce079827d140104be316875d14be07b453440f387fe0034008810f025e0b040da823701360a2404f814900d603ca097c10f07fe100400680111a6608dc0b8844d02d60a2404f89ef031a37443ac8c7b0e3235c4168410f801a08ba083c3e3151503fe5468a8706fa292a045c7890886022a07dc1b113e903be38d87ec80db12e456d405388b2117422f89b0808f095c478401b80d60522006c0470036003431484b9039a164421a85cb032e0644115817a801b0044023801b00a6003403686230c3a146c25c8abf0e1615bc0b7406d8036014c02386230c3a18a400885910e0201b43d881991f5901b600d80470c4618743bc81f5001b014c166801b00a6011c28f801307f212e413f85a30b22357419a800d007e1bd4619879880a7011c00d851b0972004403680530e0a1ac42748f8480a7006c0368f33008e188c30e851b0a3e12e4008872101de12bc07d8053000a1d1458b8b81041629ca07dc61d0c46147c07784af000a12e4799851b1dee2774317406d808e006c2cc801b0a3e004c023851b09720044036805393ba12e42d181cd1ca2014a036c51f002612e4168827f0b460684029cd5d12c60cd200fc58d0c09006e023801b00da37d425c82cf1bf60f8407d801f045a0104008809b02e604046d5802700a60ed207dcd5d0459030604d843e803f006c02384b91d6e148c27f806d1bea0b3c6fd83e1045a024410b87a7003e00440a3834080db011c2ce801f003612e406080fb00da0d4c0e3406d822612e42c98dfb07c23adc008828507f606ec16e81a500da39346e740fb81820e9400d8e1e8183011c25c801b0b2637ec1f0859d1ec6007c00883b51936014c0f381f480a702e41a189ea803f006c0098047003e357418d401f8036004c02382830972164c6fd83e107e63adc036827f07de3d4c0298c7f003d006e02380c1003613c42ac85530e36176a043c6590c29006e00d801103ba0014035806f01f603fc043802681f7011c060801b002214643ef84c081a7078430c40c1803600440ee8005021e051a04cc659151d023e4b7843d1295022e3c4843712e9015e71688e08037011c14180470022006c27385590aa618e43db82f70332064c18388c901222d3200dc04704fe12e4008801b0ca20014037806b028a04fc35d8ca51f5a009c024c10d01e9006e1d7804704fe146425c80111a66006c04c8e1102b6304c11585f705c6201c0be82190c920e9c2f5859d07e6053c3e58358803734cc0238519002215541d3804900ae006c0be822b1aba01b4027401b808e12e469980110a320e9c02480570552115c664808b0efa0b0c023855d14ae3324219857b0a1e0754347831706b217b42048d5d1192067c0d383cd011e3b94060801b14c5023e047846d0e9e1c9c41d8e2710d5022e5658dd50861015e2aa855d04fe146425c859d0b2618e40458fb91b062e8c16889dd1b4e03ec02b408b8972118422683590c0e068c08384d080af12444fc846107de10aa024cc19019d011e06980470a3e015a023c047000a01bc0358049050e0a2c07381d1010f) (q (ReplayFast.packedGroup 6 0x89e1e6844511d2243441482271216122415c890e8893076447b42278892220c1e68829088a23a40d7825d121a339c48888f7074a24040548529044e17cc154809103a9112647b890f121a111447482bb079a20a4244890b03b20e944804445921a36cc22b88830892242c1e688291d061ca439a87270ea6111448784e1047a18f42e7445785522b4a224c3cd1052243c1d28321120111161e68265105110fe47488e305ce339c488443989ba383220fc9110eda23da209c0e505a10ac638d82b081e31c6c07844078e361f821fac71b08710d8e38d8362816f1c6c05b406d8e3601b217ac71b05e9069e38d81a682871c6c0a143f38e3618da1f6c71b0fdd08c638d823080e71c6c03940958e3602520b2c71b02c90dae38d836a87871c6c44743a18e3629c21b8c71b0fa10ad638d82b486571c6c3c142c98e361c1a157c71b0f750a3e38d87b284e71c6c4f842639af20f043a642298e3613a42d241cf8e36073c25242078e3639fc2b841f98e361bac11441f58356233a0ecc1af04ce14a405481f50541075608481d881a7135c069417f80ce228a0bec2e7113d040e2d0849c816306dc3b88498815b06ec2288ca5020626340be404b8b6608da012c71b036a1f72007c00f004a01c46d98406804b0014012800f087e2b4c2034025801e009420f8407016201c40028e92804b003c20f817f057e0b240128c7f0096075452c404b801e098c025826509c22054363885c8097217c45e899f00ce1a9a012c92d04ca20da007cd33040e0ebc131802504e6098c01282b9001e09841d983af1f4219bc3208643083e14d42e282d1009635041578858804b0ecc1d78fa10c86107c29a82630b8a21140d8828f001e0094168804b1a82251c51081f907d9012e1a7868f015900963378951051e003c1d983af1f42098c1d988450362107c29a82c10c0600944518b010292012c03383a102de0b5455d83f3128e3e8c11783c3096a0392147c2a9001d09ce1d98fa10cde190420f81b3057209844318e1304e60b9c14786df1d3e3e8c219847f0dae364c1b8815d1b3e1c541db83e910b22ebc04f855110290abe20f81b304c2218c41b8e1304e60b9c74f82af0dae07e4713420787660034103400f883e098c1d9800f108a0ae416a82070c8219bc4318e13176609ca007c00f0766003413185c5125e0fd4195400f84c2098c2e2800f000a2e9c451806714fd003e0ee841f001e01bc1f4400f883e14d46be83b3001e007400682070c8618621fac1d5040e19bc32183af0766098c3478fa107da211441b886303660da440a8d4110b2161c5e2860f1c450fb6130892106d2228c6a089471b461b3472f432b840e157c70642078e36107c29a82630b8a00442b084ed09ce0d5c103875107da07740ce849d0ae62ac40564207883e0e9c29a856106a20d5c276854307ea081c5e28a7f176e00bc19584f509f216e45dd420784c6171420f8ba7125e081c71d85d487eb1c6c20f85350ac2139c276801107ea1edc7be849c87eb107c1d985350ac20d441d383af08262aec1a6835709ce13b426e82631f423e8c3ad82a90766171407d82d1144205bc6b88689133509ce1fa893684c709cc1318445089213c420344499e4e098e20f826308ad09ce139844908af21841328261134634cc4a7444984e6107c131c3b31346098c0bf894e84e709cc222c071000a10fe76a841e84e710fc20f86750a6a09ca21fcf27080d107e21f8d33079a111420f885e888b09641e68265104910fe3648efe88772bac52a442b80222dc2211c94512d2144c4b243178c3e189418b441381e60ed201ac26500690fce5418a9d0c1e2a6a056c0ad05a1072e1f9841304b220b40e58820882720e40e5887087e7016c12b826507e51026479825710a90fee38d87aa87eb098441f401385aa004a158c2f105610fce46f83699c661c9c3a986631b3616b440b8c0a847b1984288413d86a6052208fc1ab047903f608f80fc816b02d41b440fb827a11a407d43e380aa125a1e9c1b107a50cae254832a81cb073c07243e18b2e1afa1e6c09d015d042e048823e81ab042c21740af85e2035405743cb813a00321dec0cb0d36153a064c1b11a2603221bec37d0cd2197c4d2437d929a196c4a840f19bb21074249808907a205c4078437385e200321b1c501083a37fc763801d07a21f0c24286270aba373219ac1d513b2015402c87ee865f0dfc1b9431b82e618ca057c8011c1638940574297802225220a5c2cd0295093e0da8011100e363414b8c32810306d4008817902fa30cc04081570076093a0a5c14d036a052c008806f194a127a18ac1b502120b340a581b500223344652809f093d023e045808e816f02dc32a43138ac60c5217bc4450e8100d61ae8ce118c600d2171c5250a4e15f42c1873a85ab0ecc00642b18fc62e5213bc26713ce0a8210bc39706b107f61588c16836f00443ac821882bf00641a0415582aa003404e815f07ea3d241a98e0a82bf0554006809d1f2222546e38e9282ab055411b84bd0b4630320aac23718ae3c246068483187618cc0b9809b013e02740aa8e7300320044673834b1b1206340cc827701b60674117815f0451066600c8e7314f906366078cbf076903260648775027903f607e8d1082a30b541824111846e017e008800d05e22cb200cc111013a00340888019042e) (ReplayFast.packedGroup 6 0x4c4f682811425014e38686c306220a444ed8357147900f60098053016a01b423b80b7146201b41d8800d007a0cf44f289ed14860e0c79b40b7883a02240d340b5816a014c036845f08ba0e941d8800d06c2260c1d680b7130902d619e80b507ca28e205ac03d13d901b603682fd02820cf41b189e480db00f419e832313ca117c22d8459136601b44c48383016a1074226844f1352033c51289f2819f0f7400940b588be11644c4845b1366057401e836102ee0b541da406d88b2117c19e89e506ee262201ec03d00a70cf44f28377028100f601e806d1aa63d8201ec05300da0d8422f84591312014c0368361072e00f41dc84591ae224aa01ec39707360e64029806d06c20ee407b833d0646004c22c80cf1b8a109421380b506ce1fe40d281830b6a2b8c6c4803d042d069622c87f90772004c6a0828f049612d410b418388b22684009857b030618ec6f788ba819f0e5c029806d06c20ee407b80130af6116c0c1863b08b2102c7a6840d1f5e19240ca842d139237bc46840b788be116c03e8397130e0694321826280fb102c0e0840c80db0bf4067405386f2004c461805300da0eac03e8a430c521404750407d93ca28c44fb8a13006e0c64389406d80a6004c19e89e508b6117422c806d133227141c18367074e0ea2036c053072e0e641c0801311860fdc07b833d13ca15ec0c1863b08b21e347a68faf0c8601b45218383117624ac6f789a080a7004c1fb88c300fa014c613878d1e9a15a46f5823480fb014c210808d00fa11dc23a844b01123b1c05b407d80260cf44f2845f08b226241c1807d14850f7628082d51d410e0600988c3070230c4029c45f08b611744d7844b00a50ea669c8a428703004c46183970a8e0cf44f2845d08b20e941d48999001a0d8a1bcc28100250d8e1c18a4286c30cf44f2838307022922131c64104c50cf619e8a2286bf0e94225836c81c30c44379835f146101f625c82d51a7d00de2b380e100f900ce1bc8cd6802700cc1a9835100261a141a5803713aa278201bc03300261a141a5835106220d84514401380661ab41a98013148e276c5218c7713ed00ce0198a2306c628e4504837f001d00ce0198a22805f00bc01b89d2806700cc52383dd07ce05cc4f643dd88fa27da019c03313c90f0622d845d08b226641e0899c8773117422c89988067004c0198a4286c7004c521403380660cf61a8835307ba28f2019ca2306c60d345138033067a1b84342836306ae0c444ed4363947a288c019836307710f764ed83c7842228221dcca2706f20cf21d6c45f08b611744c289870782260a1b1c363148e12b424d83ad0026291c22f845b0c1a290c516841d07060e5c4c343ad948e12b424d80330026117c22d83ad0dce290c516871f0706111c1cb8a39083a261a1b1ca4700660ee4518420f85220c4451a835713ad05060078a0880270f2c00981410a020d2c25d835308be116400683a9076238944028053049610420a0c013148e0f2c25d835308be116c22c800d07520d2c1d88e251c1620144d98053174610c40a08b0b078e1c044d489b71369004e0098a1906c628f41078a0886c70f2c1b183dc86ef0ddc51643dd88be116c22c800d05e20ea41a683b11c4a014c4d4877113650d8e1e58a471412288c30689e507ba0f540078377145a0d8c518437998820a421b2c26104ae23b21afc6ef07750cf625486c08623117c22e8f3486130dd41af42fd8752003217cc06f00d62db216fc2a9174e1ffc127c5b71e3d089e3258e0719e1006e0058015003504861508e851885043e0da8109194a04840378011049e127c04083ed0ec6043c0f983571c19043e038810e844306bc78941bf8022094c11081be8433201c0ac824e837f127c4014175821204867a28121186606d414b8174822b0f3420b40d3844e034c7938b6681a704540698883037e0adc47441bf844e19e408a82a90611045647b811511d206fc66d8910837f06fc48583cd1052034c44181a9044e19742218c990e4e1ca4352869700ce30846af889901960244483890103122b3c09b80f704310aae1658f32837f045447481c5044d04560df83cd1052034c44181a9022a0bf436a8733044e19dc6738ec5075e244447b89090e6e24320dfc0d311060f34414890b0352045417e86db0e560de208ac115121606fc48683a512020f342248828822b06fc48681150db61cac1e6882901a6220c0d4822718ce10cc0068d2d083d06fe0698883079a20a40df83a7120202a416f41bf85f2089c33581be822b0be41e6882901a6220c0d48227022a0c14628890d037f197c4858911087e17ec28f87fa81a7089c1668365044e06fc47483cd04ba00341888e0d16fe0aac22288db00de33d46f280d286230f344148227037e23a40d7836504ba003448684dd06ae0d341a88445141a100c5398b8316fa2dec293806300ca0cf42548310888b0aac5de88da86cb089c27883af1216111448888f7079a20a40d8865d0886326439786dd044e19d47c788e908c217a42db8b6706ca236a230c2a916ce1e1a222c22709e20f3406f800d09c9089e22288e9044e11847c7888288c30f344148067044e0ebc485844511d2089c4878c0b1f4a236a222c227088a0ebc4854445879a0be42228b67067111161548227121e111444182bb0f4223a2222c90f088a0ae447444459f1e)))) (q (q (ReplayFast.packedGroup 6 0x2446b18f3d19a1004e63f88a3002606bc0d3401398fe228c174818d117a000c460865b001e114c76b8403117e1b7426e86770bc23b142d488b90bde004a000cc7f11460ba40c688bd0006230432d800f0af6160445f8677076220541d281af116614a409882a108061d2c36984dd034a0002098c2a90261069e1d8881482b7056c1378754834b16a42f0419b80062304173889f02260b4a0cccc9b10fd0656057887e831b34cc0c6419185520afc71f8890831b0b7c45183af1176003c19c418b86a60d443d14183835e06a44564131974e066c3ff404180820442096c299048a200a095c19d141504162738b0881db06bc13380ec81f3081c1e840f19cba03e2076c65f1a3a0722075c46b0a26286a068c14d00220b6a057c3d31d0502165bf800f030629fc1a980d1158e02bc16a808481a3060c53f818b176e060c53f850f06ea2eec06880850b3e08ba042c0f1030629fc61f80eb010a00345e240858646143c1ba837f158e2eec5e0808506bd03ae008818314fe0d5c1a983b517862edc08284a3178a03c4563837506fe00ec5dd8bc1073602140b9816b02e20fb417c8af907f604b4095813101da035c5df80ea83170dcc5e2418395ca2dfa0acc0b306b104160068bc305e2311a03ec59d00f902b645188bd102a2284459407d98fe02b4082807d069e0a0c6db82d0815b01f41a380110159041603e834700220414056cc3107e202b2082c07d00220d1c2288c4f0c86283c0ca815902b6103c08284c880fb060c228807c83070fc41f58c97081a10441f587d882ef00442288c4f1f72190c208834701590596332865f13a1057e2d9830c812b0a2c1448095052a09ea0aac1b10779032e05380cb197a14ba0a7c2e70efd051e27883fd19aa050e0f28e0c8283118c21d410380c22902080c4cf09660a7207ac00503b900be27085ad005d03c60078b7e81c32e4c3888b8881bf0d9412a40cf94a6321c54a40bd98c20dba018c2d509e200c205bc2d5006102d6332822081670d3c1a6814880ff2ba41f38b4e80930124144402d805a2942036c2650cc6019c15e82411b15011e130804680d33b243904017802e0b2202acc1d1d05014e00885f680a308e406f8616800300040a3402f8002308a013c00103150066000868a8027000431f4003879a0034001802702bd000e00180510c3e189422a844f02aa02f40098019079a004466d82371bca027c0b9816b005e014c240848b091a1b6439088c70f7a1e14566827f0b7a03d2029c05102aa02f411b816b02e6027c1178de50006187c0088cdb00aa2b341f680690446014c129406982aa02f466d83cd0026006431a872080ab05941a440538ada040a017c05102aa02f411b8171013e08bc6f28003062e0cd401781e680a3055405e80191db629f40098003079a336c2c885a105061fc402884350e4101460aa80bd046e027c00182831f721fc411785a10b22006476d8a7d00260f340088cdb00a200943908223029d014639085a10b32164420940138006336c02f805102be004c1178c9509563b6c2fc856b0786168413f89cd082601a2009c0030b32017c117811101363984028815f02aa000c66d80130b2216842d1827f1cda1f24168829b01ca379c695848b1542079c31280171eee263a028c05f004f08dc02f822f079a00440da8109194a027c24f805f007a00640018ce700a6122c249850b0a0e088c2868a7d1cc2014422a862502d60fb45508055004e0bb42e081eb1c19015605c83b480a3122c00c8011036a0424652849f0fe200947068051184a0792029c011036a0424652809f093e017c00185910b4212740298edb0fe205e47d58d67004a2d240ef86fc80a70f3400880030b22168424e805f0ec212ac00c81b50212329404f849f19ce189430f830b00a609fc736818d03f1014e00881b502120ca201ec599000500de0e882a28067326c059402f848a0ad2014c37103d1000e001802903aa057a014c003046e147c1e68cdb005208dc001c09f0006147c0cc400380660a2401b817102d600bc00183cd19b6339c01481550032026c1178e4b007a014c3fb85fb07ea34ac0f98a5880a7336c001802f006e0f34014822f0032026c0088acd07da07cc706403d891a124c3cf82791016379c0df82d0806f00bc1e68cdb0c66147c014402f805e00ce02f831a805f10ac0af40038022000c04f802f051601fc0b98adf063a0154349402f813e000c03f8191032e0f34008802f02e6040413e869d063a1da40a1402f9dea004e00c8e0c8007004402f809b013e18cc09583ec800300041a68003078e28f2000c001144d000e4ed8001069e289a000c001005e004c51e89ed13ee0a0c1048a188003000c0178037007a28c451e829100661bc41ea83e50df201b40008f21148608ac4ff402f805e290c1e5803c805f0d5c02980b514460f5401b84a9005e0dfc19386e10d0a083c1e083a5075900be1ea8037002602dc017832d0dc21a1418889d707d6277a05bc01307ee0fc451940b580a6288c4ed800109520c4434286e10e7e0dfc01b8a3100db00f451c80f11459000e0298a228003117c22e84a906ea0c2400186ed06761b840004053802612f401b803d181a0fbc5184037807a004c1db80371ba628e41fc89ed06a60f6c07089da806f288c01e803707be0f5c4f68173147100de02983bb006e) (q (ReplayFast.packedGroup 6 0xf3440741d5879a20720e9c3cd10f107461e6883483930f3443b41c7879a20ba0e1c3cd102507061e6884a834b0f344274199879a214a0cbc3cd076906561e68844830b0f344394179879a21520b6c3cd10c5059e1e6884c82ab11340ca414f9d4e23ba08cc6750db103d60dd815d089603d40bc81131ae903d60bd81791f560ccc0fe40ef9c661ca434b8198819b11ec0634045804603d201fc2cd008a053401f83550bce2e3c0664045808a03bc1aa8781096d01fe08c807f029e080c53c414f8a0a2a2208cc07f06ae28141028a7880ff01fc59a410d84660ffc08a40fd80be3b22058ce97130102360b68a9e81131084046836d1d8e02244018015003a02c2077c3f90bcd005e14980170e7902e62038004805b00b40e9409d809202061ab81dc80fb14ac05381548093012413f8283010212d42ee80e305ea043403e408185060204024407d81fa06d4008817d003626fa024c11101c60d4414185dd096a13cc02481bb19ce3d3c565845100fa0dea024c09d0bba3d7c25a853b09e60d34008828304fe0ed40cb80ef05ea2b2c2268c3b0746067405c8049137d03be0088fb91f52059c16840c981520322055c01109d62b8a006c00d021e232a006c14f12ca04644de83cd001a02ac06883cd19ce270c32f8867035203bc764822f1282085417385f106021b5c36986a50d9e0b5c67e81851376331c07b8f4e81570f3408c89bd19ce01c40a789651386197c43381a9014e096c0778221060a024436d8d530e1226ec05583a51355053e08c8c7f1379046608c8071079a00344b283cd01de069412e80031d92270c0a7894082333c9c4e086631c661c9c56983cd10ce06a415f8118837f04945674119823224ca0d2c7870006270a077c2a915a6259407782b7119503be154802280e306fc0e08071000203bc0e283b1128a215c15b800f075e0e94233899281df000400281c100e203bc4a282b7001e264462886d70d4a29cc00082c303ea24a2077c07101de0aac4cb40ef80e2070c42b89910382003c32e80ef034907060df800100ce071a0dfc11f00e106ce007822c81df0e9c520898280e301c41d98857075e26440d9806700023e3c4a280ef179106ce4ca800f075e264433183a713060ecc520885680e30f3c4c98995001e01c400081b3044a25120d9c07103820ec41d2828c80e306cc0388ccd128901c603888570382264c1e780ef141a06fa0e0c9931322072403888570382251407784888383264c0e48ccd036706cc4c981c1021e07264c88995000201b40e3c3cd10ad07060d983cf1326003c33f8945021e00042618529037f0e944c141b3801e0ecc42b81b3000a21d400041b38cf60ecc4c8867d128a215c0d789951ede1b6c395865719320636219818c834f04247a341a59e4e06941d2867f199a0a320d2c99510ae264c4c8806d1b6600020cbc1971a5d0386070831e834302a4294815481c30cbc07040c1846e027c06040ef85722652071c4f101de064407140ef85aa03bc082c165046d03be1ab85570abe0b54008822f01de041428583071541066e2d38324833335946c540f9842607fc13640f181e203e20cac1b902ba16140b28178809b01c4008849f00d60134012419186ae05d20c6c109010105f60848218821702840858f9082db29ec108820514cd059e7af83d882cb026c0b68167021203b40088adf06e22c0a0a5cead0769006e008801a826306cc0d888528017002c0ed411f8212052a076c2f1065500e63348164805b00e401640d38cd2047a068c3cd01a502c61678aa0815b19bc28f862a805f326c0d08d68804706d40848ca501a1004e32e8e868003000c4608013114602b401782e7113e087c43f80230002071c45d818d117a11c41e983cd1029008e00188c10046184c0564023805e004c45180011176000c460818d117a02c440a80ad05ce03b444f8091043e008c43f40b1801e004c45180011176000c4608441116a066c768402f805e03b405880010026071c45188bb031a22f400784f7116628bc295819881db000c46080011176110476188b48163143c0178234815b000400988a31176003c768402f8026228c0c688bd0006230432d8091005e027440a80ad0162340c0cc40b1812200bc00188c1031a22f404e80ad102a000445d861318b20662056c8150026000445d80031182063445e800f116602b46a68613085100be04880010026071c45188bb000623040c688bd001e00bc459852909ee35245898441102a066c45a402f8122000445d818d117a326c43f8023013a2052009c3cd000222ec0c688bd102a004c68f81948027227c00188c10be20bac00088bb102a06c40c688bd0cb6003c79388bf15a60aa40c882bf116a224408984e105de00bc510887f0a5222dc459833f016100060c688bd18fe228c00088b51b5a0ec41d288bf174e205478788b2800300040768131002631fc451818d117a003c1d884c7102904c60c681311179004e000818d117a03b400981318a520e9445940ed98fe228c00188c1031a22f43cd82a9079a2e9c3ff8131102a19dc2c683c91b563b1430281cf086622e4170817d01d9004e00188c1031a22f400083d518fe228c0dd865b001e004c1d88815035e0a8422984030db61b5445f86990e121ccc33b8dab1d8a0e9421988b91166166c0e480a9072a0b9c1108337113e) (ReplayFast.packedGroup 6 0x54477417f802a22220b7c01512b5057e00a890482b3005448a414d802a07d20a5c0151245051e00a897c827b00544bb413b802a24e2094c015112d049e00a8970823b005448e4103802a0722080c015038d03e600a891881c7005445640bd802a25b205bc01511f502d600a88d6815f00544bf408f802a2692039c015123d01c600a89d080b30d441a98ee4809b0054038800d135a108c0ec81fc808b2ea45d5860f170d010e00a8059116100c60cb8015822200c402283a7002a0ac4021800500d6013400a803b056234cc1338005004a0b5411782451c19010e1ab801583ba038c0ac8a5703ba05d4057828f01360e9c1d78d3302ca010c1548003066a00c41688ef307d2005405e879d152e011c001827900e6023a057cd33016e055c0b2800305a209c40938015051102b60af828a80e70ce475c8091000600c405a8e8d0441016e15f87a1029500fe00e810f000100760ca8067026606ca008c05f08f5003e0ca800f129600741d3894300b600fc4a786631482018400881a7128d004601f894f00e6004439387531296003c00e83a7128606543318a4100e206c42d5800312a22e6c23782130b8d01ce4a5803f129e198c02d801d074e250c0ca81b1001e01cc15482c1124216b40568947023a28840088a410d9a03e2056c05b034e06544a5801d007e253c33183a71286003c0814073929600fc4a7801d074e04a44a1403f80b6051c00e4011832a252c72f8010803b065c02d813d00e6253c00e8191007d007602d8073129e06fc4a380af11ca14fc4a58195129a199c0d884730e4e1c5409e83370686342449082c70b6e00740a640738b8a25340ca894b001e02b403884e11bda01cc5cd40ad80b604f44a68195129606c400784e11cd603ca02dc05b000206544a581b1001e04ec4a188990d2e1ca47198011929e06544a581b100be345c296846d129a25442198011015a04042fc839e8277252c0ca8001074e253402d81b100be003c68b804f0e4e1ca40c480a30d4a1a5c09d80c70552062c0028a9b151212a40e640af929a0654057894a828706c41218d16827b008c037806b129a01844a58195001e04fc01280a1031a1d1a094c663032a003c52080611a36016a039c1951cbe1ca439a86090fa61f5c007894d09c208f403982e31bd9043619b88928203096c1f040f393fa345c31e81a2815702a437d405380a2353a008c58b0b2a014c0558010809b01bc026401185aa004203ec25f00f9037e0848262802b12f479d400b802a002a06ac05104a902560c78094811b00ec06a407384ca1eb202dc17f0329016628988ac80ab01543ba404f84d23a0a023c045008e180c02c805b009d011e02c805b0ebe016c023805f00e614cc6da80b309b501ce02d8142808f01140238051048209b463f807304b2095c11982bf0395017677a873880b70114071824100a206e47af805f045e27ec11882411b660014581405986a204f2023c051008e016c02c81e50f42083c15c808480b3011c02d82d500ba3c1470683af040e003c046877903c636fc3378059042e110c06f408d80ba383414c82c1008e016c16a805d000a1fac04680df0006184c10b40df85aa38341d3822f046e2a5c13783ec80bb038c02d404780b60174706804701c61e82023c05d0872383406f81b104c2016c028804702020aa40018049051a05bc1a880f301a1040602e8e0d06ae075c02ec05d0f26077402d805d0e720b54024829300960a2202ec05b1a66016c16a8db500ba037c0d8826100a20404106821100ce23ac6a0887c8203098402d83a711ce02a400780df00a2011c33182d500060a3422180e788f608fa06fc0df075e016a06fc05b1a66037a02dc24118fe039c02d820681cf090463f805104da01cc07382651112072c1c9824081cf01cc028826d0482071c0f380e707260862073c4e10eae07dc6cd40739b660902028c03100a23c9c120405180be041403980511e4e0404073803105860a246e7810c80e73c9c02f803100d10146793805f006201a407380490006040402f82c30ca208dc14184bf0b1a167413f8359013e08bc028868f04460f0c03982510dfa06743f8812905fe3d42080c35101ce0b34002814881cf008c00280e71c0500fe01f835881cf07c408080e70502010402f804b033d04060808229051504060f8828b096a17642c680510b9608bc08084e283e30a140888287096a1634028815e833f2a4c37e41478cea0b540a382c7049d00de0018216803b010430d801d006d033e7bd80cf041607c40cf411980920522008c011023103261e680c882630f3409840f1879a03c200fc011003d052e1e6814a81ab004406a415f8022057a034c3cd00d10a3e00889be81bf0f3406f402580220092146c3cd0811072e1e681ca84f70f341794151879a054207dc3cd01f509e61e6847e84df0f341f140db879a036a136c3cd0d0d099e0088acc84c70044217425d8022181212dc011092909561e68f7284a70f341df424b80221ac2120c3cd0e4108d61e68a1c84670f3440d422d879a1dea115c3cd0eed08961e6883c843f0f344084219879a208210bc3cd106508561e68824841f0f344114207879a20b2102c3cd104d080e1e6884683ff0f3440f41fd879a21a20fcc3cd109107d61e6885083d70f3441541e7879a20320f2c3cd1061077e1e6881883b7))) (q (ReplayFast.packedGroup 6 0x43c007801b0086138407d82bd00da0da451081d1038202cc6b84043834a22ac19089588037003c087800d0066006c0d288d311560e3c042896b1d5a0b4200dc00f0066043c07d800d0036138415e806d06d228840e88ead0381006e01f800f001a1384087808f006a006c0fd4035821e110c00188b0803700fc08780030085003e019810f01f6003406a8199115e019c01f800f12e625e4333819917ca10dc39182430dc61d1c38b88f1012202840c380a912ba006c1ad8cef1b0226046a2893a803714fc02f8c0f01b60d3c07f400d806a00340308174801b003401a8033027a05340d881471cbe1ca434b8109036a006c0be8091051e0a5c04d80c5011a055c05080b8806b00cc0a38197027a05340df80e300ce362c1b48d5f022e052c00280bd0b820d140a4400d8066051c0cb813d029a017c0068035000602bc220806f037e038c0338d8b0312039a037c4410212069c092806100de01ac0858024806b000c0a380bd0b560034019813d029a06c4057803508de04240da82a919c60652019c03f074a00ca01ac14d015e051c0c1800d0b020262019c1bb021e01f40608ce700be00d40a680af02de049c0c180e3038e10f41ae8067010a0b440028087008e08dc0198a61152208bc0f6816b025a29aa043c35d015e053444c80cb0d2a062c38b815b061e04ea01ac10f00fa03046738089013a00d406c88b0806b339c060807d0112027428987ad0e9200d4101821d02cd00d667380c100fa022404e810f006a0b74454403599ce030403e8089013a144c3d687430e661984270810f006a17bc21e88a5010e287c2c0895512a6044c0bb409d930202c44b9895d0cb6027a044c0d5039a099427082030a92059a03ec05f00a219dc060810f037636ac1d2808902360e946d680c1037619dc0708ce7021e36ac044809d00fa0144048817302d603b405580590fe6033a04ec05100be0d4408d809102e602ac04e807e815700340fc896912a602ac45340e18b6a030433b83a506d6017c02881e481b302bc0bc832112bd030e028814e813305340e380e3015e02f403380988183112c0ae81bb1e9e05940bd40bb8a2600fa055c1a90155027e2a6821d0e91023e047800303fd023e0478457011e3c9c0ea8001031a027c0ef84e101d5027e67381ff18fe023e0c680010a26023c02f8bcc811f017c0e182e7043e063400082a701fa067203ec3f301e20abc1248e0c801f000c4c0807d12f204c40cc8147001e02c4221876d0e4a1ca437f87350d9623c4047844d0062027c048838906b6058460780b586860a3a04fc465011f051c03e800f0332000c4c0897902621db439487350d9623c43928733088602c4333805f12ce023c4ae809f016a0d6c1c382e5127617c417b874f0af605a420e8eaa816b14fc05d800f00be036c010409f828e01f40078199000626044bc81310eda1ca439a86cb11e2259c047895d0a7e02ec39286ff088602c40c7805f01220e2c1c4832306b6303c19f8c0102e605c41398b06811f051c03e800f0332000c4c0897902621db439487350162199c132854c80f711c439286ff145e149403d838880fb066408788af0352051c6738981129e01f4478815d089606ec0bd8fab1e9e027c2d982270df901f606180911aa501c609481db00fa21ea026c2bd054900e603382768017000c0268935007200744e781c90016019c716404d8072007400189cf0392002c0d480671abe271c0388ead0099002e00182a900160adc5698980809b26e40868d7080170aa400e80030832002c15b897a801700e415b804d00060aa420c80af033e06a402f8e830486002c479404d80060aa420c813301b1002e00580c08073000c0e98f2702f200e415b80848073007400181850206199c0998f2702f20aa40a886db0e5638c200ec04d0396078c00180b5003a00e40d5808f03a601c44d383a51372226427d869505520ab4381893504ea03d44e5401d816a078c02f8ba9009a0e9400e408f811e02d6001804d039631fc08780b5116207fc46c81af074a121c462401d98fe078c00180af02f200744af81a900b2226434a870304ea33844ba844b0e21023e1d281e30006017c026808f02da01640cd408f8006072c01c81e303560aec18286d70d4a1d9c09c404d83c6016403081cb18fe078c001804d021e269c01f800102da023c0d582bb074a262c090872d091d01361d2805f03c6013422885a701c1013602f81e3175201840e58c7f0006079c0f881d9026a0aa40268a79150a0c943508c1883b331fc0878003016a22c40ff88c51f3e07620f8c1e302ca2a120f3c1cb021e000c0e9806711b1072e0f1810f0376000c33b805f08f23b141d28089039601840f383511dc9079e192800100ce05b20e5c6771d8a043c0dd8479074a022402f8c7f03c6000c0e581e580b20c920e5c03f02da072c047898b072213ec26e82a907921aba0f1cc7f000607320eec0e907ca2a5a0a7c05f054d00ce2558032802b00540a7400d802a0032078c01501e1060e00a81828073005401c4069802a01a20e6c01504f5072e00a837c81b7005406d41c9802a0f120b1c01502c5071e00a88d4822b005408a41bf802a390a06ac01501a906ce00a8252834700547af419f802a0a7a0cec0150469065e00a8e90832b00543ea4191802a329a0c7c0150d01063600a82328317) (q (ReplayFast.packedGroup 6 0xc0008b0300920a2401081910016349a001c00106ae017c082800100920d4402f80030b8a014400b8009002a01142c44003800201240018ef31605000e000804906a201fc0d1805f0582044400181150031000e20083ff030237640348011002e2ea40048015008a0dd40834001801e00040028db30681000602f8005045e06e4793800318fe000415f8e0d03e600c4126850d1772006c01488030016123456580948003001415f8c7f006200640aa80230001001600280510031001600c8005000e0bec0064005810a003c02f810f00320074009827f022208bc11d800505a204540118e0d02820a6414d801f07da077200ec05f0026043c00c83310b2608bc1688023003a3832009c10f0512004c16840238472011a010c23900b900060178000803f04ac000401d81ca000200dc239074100260048b1a8033002458f401780122b9a00ac009164900460048b1c801b2cbc004c05f00120044006810502320a22008c01106a200340a44011802a0044004827f04fa01fc006805f032600b435a86e9045e3b242bb812f099e349c1238017032219043d44015801200347068c6906b10046004800d04fe09f40238a790022017423e812e802329e4008401385263832008c00d08fa03a2004c00d00120a2c0eb805f0095002600681d70f4612d40048190801f017c082400d86e608dc0068085000a01ac1ab8e0d000a04fc02f803b004a08bc16081f2801b00140358357041207bc1008b5d055200ec0068dbf03d214f46fb80de801b001409182a91c020012005cd1f0003006c007800b038a0aac0008073002a246c446866708320aa4162805680030004006817f0a26017c0238ba8801b011c005805f001a019c15381a9001e071402380f90cba004c393872908321a9434b82a900a622646af818902be056409b8acf01ee06da005c0110032222c023800a8033017c008811d008e0a9c00040118002004400d8019008e017c5d4851300060052008c011003736cc00740118046007c33084e1003a00444438207071e244c756801b110d004600f802700da1e440088023071a138400e800f008e3a0c6f689fd009e03cc39387290c7a14942938189014a008438a87350a96129c02d88851aa20c4c20240278022008c00f866109c2023c15e87571856086475681ea8047007c270801d008e008c008802700da07841024027811e06844404023910e081c19089028043013415e82b300e1007e00e8047020205fc07c81b1057a03ba00ecc7f001d006e10388dd0352395200cc10100ce05fa00ac21700ce2232008c1b1035a023a000c00f042a02dc63f8db31e4e23e4000806d11f9003e008800f000e00340d78047021e007402f8ba90a26000406980670db61a6444c83a511e900460078ce7000e00340d78047016e01cc02f80590cbe2ea4087800502fe0adc033830514ea1b6c1c18fc6801f001c0078011056e0ae40bf811f0239004600780f9000e011c19c400f808e017c5d48007001a003c28988f909120aa415b80230001003e0018007008e003400782a9056e008c446400f91fe246c02f8ba9164229140688437070a245c01c8303111900360238101042a017c5d48513006d002602f80091526003424987e9045e08dc0568de6801b017c00682368013017c004400d84ba004402f8041001a003c117808300961a4a008c05f045e06f4145400d84ba017c00681cf045d003e277805f0b6216dc2e9824b001b05142dd4009803e06f41174007801a00f40218009000e00d40cf800d00a2017c74187230e521c0c38b8697002200644ba803f011609d44af801506b6303c0078343069e024414b8c21116100560d8819f1b0224f418a8e13116217b4262818708350046006805100360022007cc0f06960082004c007006a067c057812702c600241ad8035029a0034028800f18420184071400f807e0034028805f0122046a004c035029a06c46d287290d2e1c8c38b800d1b0233bc09d8187062a014c0714007801a014402f8015000e003c0a64007800e00d40cf800d00a2017c0d88011175211cc394869700121dd2008c01100c601940338035036200540038415033e0034028803300be018406480e30f2a229474180550e4a028c01f86ff0886144c1c4838b00f60d6c19180d7181e02d40104015802205e40338061116100260538014800f00d400380090033067c0578179028623ca004c00d00a2017c5d4800901760532004c00d00a2004402f8007175200d40338009023e038a004c19f036211cc1218014800f00440158035001a01440198061001203ec047817905ca08942f8814d045608b4048803f08d6144c22184d50e461cbc76986a30a4a149c36784df08ca07e42bf839d0d561a443628097000e01d403b8079004e09ac16c4009847200ac048819f0362019c03180bf08e61c8c39486cf0e6a22c407187950f2e0b9444e82eb0be200fc28984d50126152c35185250a4e137c23288a70afe1aac35e80090436054c00c80dd05b1018608f800c802300d4006805100be010c00880af007e11ac3948697019900460068051006a010c74187290d2e00440634043807e05e40a680c3001900d6019813d001a014402f803d001e25ea00dc05f001f0a9c01f400d801a00cc087800f09c2006c0218061011e06cc4528af3006a00fa030c033001a) (ReplayFast.packedGroup 0 0x808100020d5c00182cb001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21159 : (runProg 6 (evenMask 217) (s21159,get4 s21159 0) p21159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4618 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z981 20),(R Z6354 u88 88),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2188 u108 108),(R (R Z7844 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z225 65),Z4958,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),Z6826,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2525 113),Z3316⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5481,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1629,(R (R Z7158 u44 44) u108 108),Z1629,Z1629⟩,(R u113 Z2732 113),Z3675⟩,⟨⟨(R u15 Z728 15),Z5752,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1942,(R Z7509 u88 88),Z1942,Z1942⟩,Z2977,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1052 86),(R (R Z6550 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,Z2329,Z3211⟩,⟨⟨Z300,Z4995,Z300,Z300⟩,⟨Z1389,(R Z6887 u88 88),Z1389,Z1389⟩,Z2541,Z3418⟩,⟨⟨(R u79 Z543 79),(R Z5599 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7212 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u86 Z2797 86),Z3756⟩,⟨⟨(R u79 Z753 79),(R Z5812 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2013 104),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u90 Z3009 90),Z4096⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1153,(R (R Z6682 u44 44) u108 108),Z1153,Z1153⟩,Z2360,(R u127 Z3248 127)⟩,⟨⟨Z365,(R Z5028 u102 102),Z365,Z365⟩,⟨(R u90 Z1423 90),(R Z6956 u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2594,Z3553⟩,⟨⟨Z602,Z5690,Z602,Z602⟩,⟨(R u100 Z1797 100),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2855,Z3826⟩,⟨⟨(R u79 Z791 79),Z5850,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2110,(R (R Z7678 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3063 127),Z4362⟩⟩,⟨⟨⟨Z141,(R Z4874 u102 102),Z141,Z141⟩,⟨(R u20 Z1199 20),(R Z6756 u82 82),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),Z5442,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u94 94),(R (R Z7029 u44 44) u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u20 Z2665 20),Z3632⟩,⟨⟨(R u79 Z657 79),Z5733,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,Z7340,Z1893,Z1893⟩,(R Z2907 u88 88),Z3876⟩,⟨⟨Z963,Z6019,Z963,Z963⟩,⟨Z2146,Z7763,Z2146,Z2146⟩,(R Z3118 u108 108),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u20 Z985 20),(R u20 Z985 20)⟩,Z2235,Z3177⟩,⟨⟨(R u65 Z233 65),Z4963,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z6843 u44 44) u108 108),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u113 Z2529 113),Z3324⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5489,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z7166 u44 44) u108 108),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u113 Z2743 113),Z3686⟩,⟨⟨(R u15 Z735 15),(R Z5792 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u40 40),(R Z7523 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2991 u26 26),Z4038⟩⟩,⟨⟨⟨Z35,Z4806,Z35,Z35⟩,⟨Z1075,Z6591,Z1075,Z1075⟩,Z2342,Z3220⟩,⟨⟨(R u15 Z309 15),Z5007,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R Z6904 u82 82),Z1394,Z1394⟩,(R u49 Z2547 49),Z3460⟩,⟨⟨(R u79 Z551 79),(R Z5618 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u63 Z2814 63),Z3761⟩,⟨⟨(R u15 Z763 15),Z5819,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z3018,Z4318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4852,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1174,Z6695,Z1174,Z1174⟩,Z2375,(R u127 Z3253 127)⟩,⟨⟨(R Z377 u40 40),Z5038,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1432 90),Z6980,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R Z613 u108 108),(R Z5720 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1817,(R (R (R Z7283 u44 44) u82 82) u108 108),Z1817,Z1817⟩,(R Z2880 u40 40),Z3831⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5864,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,(R (R (R Z7723 u44 44) u94 94) u108 108),Z2122,Z2122⟩,Z3093,Z4440⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4888,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1235,Z6769,Z1235,Z1235⟩,Z2454,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z441 65),Z5457,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u100 Z2681 100),Z3639⟩,⟨⟨(R u78 Z704 78),Z5737,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1912,Z7385,Z1912,Z1912⟩,(R u113 Z2940 113),Z3886⟩,⟨⟨(R Z967 u84 84),(R Z6114 u88 88),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2167,Z7805,Z2167,Z2167⟩,(R Z3122 u108 108),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R (R Z6430 u44 44) u108 108),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2240 u108 108),Z3196⟩,⟨⟨Z247,(R Z4982 u102 102),Z247,Z247⟩,⟨Z1366,Z6859,Z1366,Z1366⟩,(R u113 Z2533 113),Z3372⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5493,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1659,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1659,Z1659⟩,Z2765,Z3703⟩,⟨⟨(R u79 Z744 79),(R Z5798 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1999 u40 40),(R Z7528 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u90 Z2998 90),Z4061⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z6655 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,Z2347,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z334 79),Z5011,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1402 20),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u49 Z2551 49),Z3491⟩,⟨⟨Z562,(R Z5624 u102 102),Z562,Z562⟩,⟨(R u100 Z1752 100),(R (R Z7245 u82 82) u94 94),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u127 Z2834 127),Z3765⟩,⟨⟨(R u15 Z767 15),Z5824,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7623 u44 44) u108 108),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u127 Z3045 127),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4856,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),Z6738,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u78 Z2387 78),(R u127 Z3259 127)⟩,⟨⟨(R u104 Z392 104),Z5047,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1445 u84 84),Z6998,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2632 113),Z3613⟩,⟨⟨(R Z617 u108 108),(R Z5724 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7290 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R Z2885 u40 40),Z3858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5872,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,(R (R Z7743 u44 44) u108 108),Z2134,Z2134⟩,(R Z3097 u44 44),Z4498⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4898,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1264 90),Z6790,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R Z2478 u40 40),(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),Z5462,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u100 Z2690 100),Z3645⟩,⟨⟨(R u78 Z712 78),Z5744,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1922 u102 102),(R (R Z7400 u88 88) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2952 113),Z3990⟩,⟨⟨(R u20 Z973 20),Z6162,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2172,(R (R Z7810 u44 44) u108 108),Z2172,Z2172⟩,(R u63 Z3128 63),(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1045 u22 22),(R (R Z6475 u44 44) u108 108),(R Z1045 u22 22),(R Z1045 u22 22)⟩,Z2316,Z3200⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4989,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1375,(R (R Z6875 u44 44) u108 108),Z1375,Z1375⟩,(R u113 Z2537 113),Z3397⟩,⟨⟨(R u15 Z518 15),Z5503,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u86 Z2783 86),Z3735⟩,⟨⟨(R u79 Z749 79),(R Z5803 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2006 104),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u90 Z3004 90),Z4080⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z6675 u44 44) u108 108),Z1129,Z1129⟩,Z2351,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z344 79),(R Z5024 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1412 20),(R Z6949 u88 88),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2572 113),Z3517⟩,⟨⟨(R Z588 u44 44),Z5660,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1786 u36 36),(R Z7254 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2847 127),Z3794⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5837,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2104,Z7650,Z2104,Z2104⟩,(R u127 Z3056 127),Z4354⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4870 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1189 20),(R (R Z6750 u82 82) u88 88),(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z414 1),Z5056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1473,Z7014,Z1473,Z1473⟩,(R u113 Z2636 113),Z3617⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z5728,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z7310 u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2896,Z3864⟩,⟨⟨(R u20 Z926 20),(R (R Z6010 u44 44) u108 108),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2142,(R (R Z7759 u44 44) u108 108),Z2142,Z2142⟩,Z3108,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4903,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1271 90),(R Z6803 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R Z2503 u108 108),(R u127 Z3297 127)⟩,⟨⟨(R Z483 u26 26),(R Z5477 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1606,(R (R Z7113 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2706 49),Z3665⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5748,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1932,(R (R (R Z7496 u44 44) u88 88) u108 108),Z1932,Z1932⟩,(R u113 Z2958 113),Z4006⟩,⟨⟨(R u20 Z977 20),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2182,(R (R Z7834 u44 44) u108 108),Z2182,Z2182⟩,(R u127 Z3153 127),(R Z4606 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4628,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z982 20),(R Z6378 u88 88),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2204,(R (R Z7845 u44 44) u108 108),Z2204,Z2204⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z226 65),Z4959,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1330 90),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u113 Z2526 113),Z3317⟩,⟨⟨(R u78 Z492 78),Z5484,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1630,(R (R Z7163 u44 44) u108 108),Z1630,Z1630⟩,(R u113 Z2733 113),Z3680⟩,⟨⟨(R u15 Z730 15),(R Z5789 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1943,(R Z7510 u88 88),Z1943,Z1943⟩,Z2979,Z4028⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1053 86),(R (R Z6551 u44 44) u108 108),(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2330,Z3214⟩,⟨⟨(R u15 Z302 15),(R Z5003 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1390,(R (R Z6896 u44 44) u108 108),Z1390,Z1390⟩,(R u49 Z2544 49),Z3420⟩,⟨⟨(R u79 Z544 79),Z5605,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,(R (R Z7213 u82 82) u88 88),Z1712,Z1712⟩,(R Z2800 u102 102),Z3758⟩,⟨⟨(R u79 Z754 79),(R Z5814 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z7556 u88 88),Z2029,Z2029⟩,(R u90 Z3010 90),Z4106⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,(R (R Z6683 u44 44) u108 108),Z1154,Z1154⟩,Z2362,(R u127 Z3249 127)⟩,⟨⟨Z374,Z5029,Z374,Z374⟩,⟨(R u90 Z1424 90),Z6972,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2597 49),Z3557⟩,⟨⟨Z605,(R Z5717 u102 102),Z605,Z605⟩,⟨(R u100 Z1798 100),(R Z7268 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2859,Z3827⟩,⟨⟨(R u79 Z792 79),Z5851,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2112,(R (R Z7679 u44 44) u108 108),Z2112,Z2112⟩,Z3068,Z4366⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4875 u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1200 20),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z434 65),Z5447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),(R (R Z7030 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2668 u36 36),Z3633⟩,⟨⟨(R u79 Z659 79),Z5734,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,(R (R (R Z7348 u44 44) u94 94) u108 108),Z1896,Z1896⟩,(R u49 Z2920 49),Z3879⟩,⟨⟨(R Z964 u84 84),(R (R Z6082 u44 44) u108 108),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2153,Z7764,Z2153,Z2153⟩,Z3119,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2236 u108 108),Z3182⟩,⟨⟨(R u65 Z237 65),Z4964,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6845,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,(R u113 Z2530 113),Z3327⟩,⟨⟨(R u78 Z498 78),Z5490,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1655 u94 94),(R (R Z7174 u82 82) u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u113 Z2744 113),Z3697⟩,⟨⟨(R u15 Z741 15),(R Z5795 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1950 u40 40),(R Z7525 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2992,Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4807,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1112 86),(R (R Z6610 u44 44) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2343,Z3224⟩,⟨⟨(R u15 Z320 15),Z5008,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1399 20),(R Z6907 u82 82),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2548 49),Z3467⟩,⟨⟨(R u79 Z555 79),(R Z5621 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u63 Z2815 63),Z3762⟩,⟨⟨(R u15 Z764 15),Z5820,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2064 104),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u63 Z3024 63),Z4322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4853,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),Z6721,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u78 Z2378 78),(R u127 Z3254 127)⟩,⟨⟨(R Z378 u40 40),Z5039,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1433 90),Z6993,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨(R Z614 u108 108),(R Z5721 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R Z2882 u40 40),Z3832⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5868,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,(R (R (R Z7724 u44 44) u94 94) u108 108),Z2130,Z2130⟩,(R Z3094 u44 44),Z4454⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4893,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1259 u26 26),Z6771,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R Z2475 u40 40) u44 44),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),Z5458,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7050 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2684,Z3641⟩,⟨⟨(R u78 Z706 78),Z5739,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1918 u102 102),(R (R Z7388 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2943 113),Z3930⟩,⟨⟨Z969,Z6138,Z969,Z969⟩,⟨Z2168,Z7806,Z2168,Z2168⟩,(R Z3123 u108 108),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4740,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R (R Z6431 u44 44) u108 108),(R u20 Z990 20),(R u20 Z990 20)⟩,Z2241,Z3197⟩,⟨⟨Z251,Z4984,Z251,Z251⟩,⟨Z1369,Z6861,Z1369,Z1369⟩,(R u113 Z2534 113),Z3380⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5495,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7185 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2767,Z3706⟩,⟨⟨(R u79 Z745 79),(R Z5799 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z7529 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u90 Z3001 90),Z4062⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4812,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z6659,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,Z2348,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z340 79),(R Z5021 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1403 20),(R Z6913 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2568 113),Z3493⟩,⟨⟨Z565,Z5635,Z565,Z565⟩,⟨(R u100 Z1753 100),(R Z7249 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u127 Z2837 127),Z3773⟩,⟨⟨(R u15 Z768 15),Z5828,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u127 Z3049 127),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4857,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z6743 u44 44) u108 108),Z1181,Z1181⟩,(R u78 Z2390 78),(R u127 Z3261 127)⟩,⟨⟨(R u104 Z397 104),Z5052,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1447,Z6999,Z1447,Z1447⟩,(R u113 Z2633 113),Z3614⟩,⟨⟨(R u15 Z630 15),Z5725,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7292 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2886,Z3860⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5959,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2135,Z7745,Z2135,Z2135⟩,Z3099,(R Z4517 u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4900,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1265 90),(R Z6794 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R (R Z2479 u40 40) u44 44),(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),Z5463,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2695 u84 84),Z3647⟩,⟨⟨(R u78 Z715 78),Z5745,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1929,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1929,Z1929⟩,(R u113 Z2953 113),Z3992⟩,⟨⟨(R u20 Z974 20),Z6163,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2179,(R (R Z7811 u44 44) u108 108),Z2179,Z2179⟩,(R u63 Z3140 63),(R Z4594 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4748,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R (R Z6476 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2319,Z3201⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4990,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1376,(R (R Z6876 u44 44) u108 108),Z1376,Z1376⟩,(R u113 Z2538 113),Z3399⟩,⟨⟨(R u15 Z519 15),Z5505,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7205 u82 82) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u86 Z2788 86),Z3738⟩,⟨⟨(R u79 Z750 79),(R Z5806 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),(R Z7542 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u90 Z3006 90),(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,(R (R Z6678 u44 44) u108 108),Z1130,Z1130⟩,Z2353,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z346 79),(R Z5025 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R Z6951 u88 88),Z1413,Z1413⟩,(R u113 Z2573 113),Z3521⟩,⟨⟨(R Z590 u44 44),Z5661,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1787 u36 36),(R Z7255 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2849 127),Z3810⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5844,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2105,(R (R Z7662 u44 44) u108 108),Z2105,Z2105⟩,(R u127 Z3057 127),Z4356⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4871 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R Z6752 u82 82),Z1190,Z1190⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z415 1),Z5436,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R (R Z7022 u44 44) u108 108),Z1491,Z1491⟩,Z2645,Z3618⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z5729,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1871,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1871,Z1871⟩,(R u104 Z2897 104),Z3866⟩,⟨⟨Z960,(R (R Z6011 u44 44) u108 108),Z960,Z960⟩,⟨Z2143,(R (R Z7760 u44 44) u108 108),Z2143,Z2143⟩,Z3110,Z4524⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4953,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z6804 u88 88),Z1287,Z1287⟩,(R u49 Z2511 49),(R u127 Z3298 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5478 u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1617,(R (R Z7132 u44 44) u108 108),Z1617,Z1617⟩,(R u49 Z2719 49),Z3670⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5749,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1933,(R Z7502 u88 88),Z1933,Z1933⟩,Z2965,Z4007⟩,⟨⟨(R u20 Z978 20),(R (R Z6274 u44 44) u108 108),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2184 u108 108),(R (R Z7835 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3154 127),(R Z4608 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4634,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z983 20),(R (R (R Z6381 u44 44) u88 88) u108 108),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2212 u44 44),(R (R Z7847 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z227 65),Z4960,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z6836 u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R u113 Z2527 113),Z3318⟩,⟨⟨(R u90 Z495 90),Z5485,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1631,(R (R Z7164 u44 44) u108 108),Z1631,Z1631⟩,(R u113 Z2738 113),Z3682⟩,⟨⟨(R u15 Z731 15),(R Z5790 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1944,(R Z7511 u88 88),Z1944,Z1944⟩,(R Z2989 u26 26),Z4034⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4804 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1057 86),Z6563,(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2338,Z3215⟩,⟨⟨(R u15 Z305 15),Z5004,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1392,(R Z6901 u82 82),Z1392,Z1392⟩,(R u49 Z2545 49),Z3434⟩,⟨⟨(R u79 Z545 79),Z5606,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1729,(R (R Z7214 u82 82) u88 88),Z1729,Z1729⟩,(R u63 Z2808 63),Z3759⟩,⟨⟨(R u79 Z757 79),(R Z5815 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u90 Z3011 90),Z4116⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4850 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z6686 u44 44) u108 108),Z1167,Z1167⟩,Z2365,(R u127 Z3250 127)⟩,⟨⟨(R Z375 u40 40),Z5035,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1427,Z6974,Z1427,Z1427⟩,(R u49 Z2606 49),Z3561⟩,⟨⟨Z608,(R Z5718 u102 102),Z608,Z608⟩,⟨(R u100 Z1799 100),(R Z7269 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2860,Z3829⟩,⟨⟨(R u79 Z794 79),Z5853,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2116,(R (R Z7680 u44 44) u108 108),Z2116,Z2116⟩,Z3071,Z4428⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4885,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1201 20),(R Z6761 u82 82),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3271 63)⟩,⟨⟨(R u65 Z437 65),(R Z5455 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u94 94),Z7032,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2678,Z3635⟩,⟨⟨(R u79 Z660 79),Z5735,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z7359,Z1897,Z1897⟩,(R u49 Z2921 49),Z3880⟩,⟨⟨(R Z965 u84 84),(R (R Z6083 u44 44) u108 108),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2154,Z7768,Z2154,Z2154⟩,(R Z3120 u108 108),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4736,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z987 20),(R Z6398 u88 88),(R u20 Z987 20),(R u20 Z987 20)⟩,(R Z2237 u108 108),Z3194⟩,⟨⟨(R u65 Z238 65),Z4965,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z6846,Z1341,Z1341⟩,(R u113 Z2531 113),Z3335⟩,⟨⟨(R u90 Z499 90),Z5491,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z7178 u82 82),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u113 Z2745 113),Z3699⟩,⟨⟨(R u79 Z742 79),(R Z5796 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1977,Z1977⟩,(R u90 Z2995 90),Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z6611 u44 44) u108 108),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,Z2344,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z328 79),Z5009,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,(R Z6909 u82 82),Z1400,Z1400⟩,(R u49 Z2549 49),Z3488⟩,⟨⟨(R u79 Z556 79),(R Z5622 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1736 u36 36),(R Z7235 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2820 63),Z3763⟩,⟨⟨(R u15 Z765 15),Z5822,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2066 104),(R Z7562 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u63 Z3025 63),Z4326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),Z6729,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u78 Z2381 78),(R u127 Z3256 127)⟩,⟨⟨(R Z379 u40 40),Z5040,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1436 90),(R (R Z6996 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨(R Z615 u108 108),(R Z5722 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R Z2883 u40 40),Z3848⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5870,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,(R (R (R Z7725 u44 44) u94 94) u108 108),Z2131,Z2131⟩,(R Z3095 u44 44),Z4472⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4894,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1260 u26 26),(R (R Z6774 u44 44) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2476 u40 40) u44 44),(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),Z5460,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7065,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u100 Z2685 100),Z3642⟩,⟨⟨(R u78 Z708 78),Z5740,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1919 u102 102),(R (R Z7389 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2946 113),(R Z3938 u102 102)⟩,⟨⟨(R u20 Z971 20),(R (R Z6151 u44 44) u108 108),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2169,(R (R Z7808 u44 44) u108 108),Z2169,Z2169⟩,Z3124,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4742 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6454,Z1023,Z1023⟩,Z2295,Z3198⟩,⟨⟨Z260,Z4987,Z260,Z260⟩,⟨Z1370,(R (R Z6869 u44 44) u108 108),Z1370,Z1370⟩,(R u113 Z2535 113),Z3392⟩,⟨⟨(R u90 Z505 90),Z5496,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2776 u22 22),Z3719⟩,⟨⟨(R u79 Z747 79),(R Z5800 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R Z7530 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3002,Z4077⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6663,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,Z2349,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z341 79),(R Z5022 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R Z6914 u82 82),Z1404,Z1404⟩,(R u113 Z2569 113),Z3495⟩,⟨⟨Z579,Z5652,Z579,Z579⟩,⟨(R Z1763 u102 102),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2841 127),Z3774⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5833,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z7644,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3050 127),Z4342⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1187 20),Z6745,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u78 Z2393 78),(R u127 Z3263 127)⟩,⟨⟨(R Z400 u88 88),Z5054,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,(R (R Z7011 u44 44) u108 108),Z1452,Z1452⟩,(R u113 Z2634 113),Z3615⟩,⟨⟨(R u15 Z634 15),Z5726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1860 100),(R Z7308 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u104 Z2888 104),Z3861⟩,⟨⟨Z917,Z5995,Z917,Z917⟩,⟨Z2136,(R (R Z7754 u44 44) u108 108),Z2136,Z2136⟩,Z3101,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4901,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1267 90),(R Z6796 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u104 Z2494 104),(R u127 Z3295 127)⟩,⟨⟨Z455,(R Z5473 u102 102),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2700,Z3649⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5746,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1930,(R (R Z7479 u44 44) u108 108),Z1930,Z1930⟩,(R u113 Z2955 113),Z4002⟩,⟨⟨(R u20 Z975 20),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2180,Z7813,Z2180,Z2180⟩,(R u127 Z3151 127),(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z6490,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2326,Z3208⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4991,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1382,(R (R Z6877 u44 44) u108 108),Z1382,Z1382⟩,(R u113 Z2539 113),Z3412⟩,⟨⟨(R u15 Z531 15),Z5506,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7207 u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u86 Z2792 86),Z3739⟩,⟨⟨(R u79 Z751 79),(R Z5807 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),(R Z7543 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u90 Z3007 90),(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4838,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R (R Z6679 u44 44) u108 108),Z1141,Z1141⟩,Z2356,(R u63 Z3241 63)⟩,⟨⟨Z349,(R Z5026 u102 102),Z349,Z349⟩,⟨(R u20 Z1414 20),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u113 Z2575 113),Z3525⟩,⟨⟨Z593,Z5662,Z593,Z593⟩,⟨(R Z1788 u36 36),(R Z7256 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2850 127),Z3813⟩,⟨⟨(R u79 Z789 79),Z5847,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2108,Z7665,Z2108,Z2108⟩,(R u127 Z3061 127),Z4358⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4872 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R Z6753 u82 82) u94 94),Z1191,Z1191⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3267 63)⟩,⟨⟨(R u1 Z420 1),Z5439,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1492,(R (R Z7027 u44 44) u108 108),Z1492,Z1492⟩,Z2647,Z3619⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5730,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1873,(R Z7317 u88 88),Z1873,Z1873⟩,(R u104 Z2899 104),Z3874⟩,⟨⟨Z961,(R (R Z6012 u44 44) u108 108),Z961,Z961⟩,⟨Z2144,(R (R Z7761 u44 44) u108 108),Z2144,Z2144⟩,Z3112,Z4528⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4955,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1317 90),Z6815,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u49 Z2518 49),(R u127 Z3299 127)⟩,⟨⟨(R u78 Z486 78),(R Z5479 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1627,Z7134,Z1627,Z1627⟩,(R u113 Z2727 113),Z3671⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5750,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1934,(R Z7503 u88 88),Z1934,Z1934⟩,Z2968,Z4008⟩,⟨⟨(R u20 Z979 20),(R (R Z6330 u44 44) u108 108),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2185 u108 108),(R (R Z7836 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3162 127),(R Z4612 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4706,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z984 20),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2214 u44 44),(R (R Z7848 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3175⟩,⟨⟨(R u65 Z232 65),Z4962,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z6840,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,(R u113 Z2528 113),Z3320⟩,⟨⟨(R u78 Z496 78),Z5488,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z7165 u44 44) u108 108),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u113 Z2739 113),Z3684⟩,⟨⟨(R u15 Z732 15),(R Z5791 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1945 u40 40),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2990 u26 26),Z4036⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1058 86),(R (R Z6583 u44 44) u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2339,Z3217⟩,⟨⟨(R u15 Z308 15),Z5005,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z6903 u82 82) u88 88),Z1393,Z1393⟩,(R u49 Z2546 49),Z3437⟩,⟨⟨(R u79 Z550 79),Z5607,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1733 u36 36),(R Z7219 u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u63 Z2811 63),Z3760⟩,⟨⟨Z758,(R Z5816 u102 102),Z758,Z758⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3012,Z4118⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4851,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1168,(R (R Z6687 u44 44) u108 108),Z1168,Z1168⟩,Z2369,(R u127 Z3252 127)⟩,⟨⟨(R Z376 u40 40),Z5036,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1430,(R (R Z6977 u44 44) u108 108),Z1430,Z1430⟩,(R u49 Z2610 49),Z3572⟩,⟨⟨Z612,(R Z5719 u102 102),Z612,Z612⟩,⟨(R u100 Z1800 100),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2872,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5862,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2121,(R (R (R Z7692 u44 44) u94 94) u108 108),Z2121,Z2121⟩,(R Z3092 u44 44),(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1202,(R Z6762 u82 82),Z1202,Z1202⟩,(R u127 (R u79 Z2447 79) 127),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),Z5456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1504,(R (R Z7039 u82 82) u88 88),Z1504,Z1504⟩,(R u100 Z2679 100),Z3637⟩,⟨⟨(R u78 Z702 78),Z5736,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1911,Z7374,Z1911,Z1911⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨(R Z966 u84 84),Z6110,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2156,(R (R Z7803 u44 44) u108 108),Z2156,Z2156⟩,(R Z3121 u108 108),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z988 20),Z6402,(R u20 Z988 20),(R u20 Z988 20)⟩,(R Z2238 u108 108),Z3195⟩,⟨⟨(R u65 Z239 65),Z4980,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R (R Z6858 u44 44) u108 108),Z1364,Z1364⟩,(R u113 Z2532 113),Z3341⟩,⟨⟨(R u90 Z501 90),Z5492,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1657 u88 88),(R Z7180 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2753,Z3701⟩,⟨⟨(R u79 Z743 79),(R Z5797 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R Z7527 u88 88),Z1989,Z1989⟩,Z2997,Z4046⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z6654 u44 44) u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,Z2345,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z331 79),Z5010,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R Z6911 u82 82),Z1401,Z1401⟩,(R u49 Z2550 49),Z3489⟩,⟨⟨(R u79 Z557 79),(R Z5623 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1737,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z1737,Z1737⟩,(R u63 Z2826 63),Z3764⟩,⟨⟨(R u15 Z766 15),Z5823,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7564 u88 88),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u63 Z3037 63),Z4328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R Z6731 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u78 Z2384 78),(R u127 Z3257 127)⟩,⟨⟨(R u104 Z386 104),Z5041,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1439,Z6997,Z1439,Z1439⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨(R Z616 u108 108),(R Z5723 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R Z2884 u40 40),Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5871,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,Z7740,Z2133,Z2133⟩,(R Z3096 u44 44),(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4897,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u90 Z1262 90),Z6776,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R Z2477 u44 44),(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),Z5461,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7083 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u100 Z2687 100),Z3644⟩,⟨⟨(R u78 Z710 78),Z5743,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1920 u102 102),(R (R Z7391 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2947 113),Z3942⟩,⟨⟨(R u20 Z972 20),Z6158,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2170,(R (R Z7809 u44 44) u108 108),Z2170,Z2170⟩,(R u63 Z3127 63),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4744,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R (R Z6474 u44 44) u108 108),(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2300,Z3199⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4988,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1371,(R (R Z6874 u44 44) u108 108),Z1371,Z1371⟩,(R u113 Z2536 113),Z3395⟩,⟨⟨Z512,Z5502,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7203 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2778 u22 22),Z3733⟩,⟨⟨(R u79 Z748 79),(R Z5801 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3003,Z4079⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4829 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z6667,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,Z2350,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z343 79),(R Z5023 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1411 20),Z6929,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u113 Z2570 113),Z3496⟩,⟨⟨Z586,(R Z5654 u102 102),Z586,Z586⟩,⟨Z1765,(R Z7253 u82 82),Z1765,Z1765⟩,(R u127 Z2846 127),Z3793⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5834,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2083,(R (R Z7647 u44 44) u108 108),Z2083,Z2083⟩,(R u127 Z3051 127),Z4350⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4869 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1188 20),(R Z6748 u82 82),(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R Z2395 u102 102),Z3264⟩,⟨⟨Z406,Z5055,Z406,Z406⟩,⟨Z1471,Z7012,Z1471,Z1471⟩,(R u113 Z2635 113),Z3616⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z5727,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7309 u88 88) u94 94),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u104 Z2891 104),Z3863⟩,⟨⟨(R u20 Z922 20),Z6007,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2141,Z7756,Z2141,Z2141⟩,Z3106,(R Z4519 u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4902,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u104 Z2495 104),(R u127 Z3296 127)⟩,⟨⟨Z459,(R Z5474 u102 102),Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7094 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2701 49),Z3661⟩,⟨⟨(R u78 Z719 78),Z5747,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1931,(R Z7491 u88 88),Z1931,Z1931⟩,(R u113 Z2956 113),Z4005⟩,⟨⟨(R u20 Z976 20),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2181,(R (R Z7833 u44 44) u108 108),Z2181,Z2181⟩,(R u127 Z3152 127),(R Z4602 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2327,Z3209⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4993 u102 102),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1388,Z6881,Z1388,Z1388⟩,(R u113 Z2540 113),Z3417⟩,⟨⟨(R u79 Z539 79),Z5507,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u86 Z2794 86),Z3746⟩,⟨⟨(R u79 Z752 79),(R Z5811 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2010 104),(R Z7544 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3008,Z4094⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4840 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,(R (R Z6680 u44 44) u108 108),Z1142,Z1142⟩,Z2359,(R u63 Z3247 63)⟩,⟨⟨Z354,(R Z5027 u102 102),Z354,Z354⟩,⟨(R u90 Z1421 90),(R Z6955 u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2593 u82 82),Z3536⟩,⟨⟨Z599,Z5689,Z599,Z599⟩,⟨(R u100 Z1796 100),(R Z7266 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2852 127),Z3823⟩,⟨⟨(R u79 Z790 79),Z5849,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2109,(R (R Z7673 u44 44) u108 108),Z2109,Z2109⟩,(R u127 Z3062 127),Z4360⟩⟩,⟨⟨⟨Z139,(R Z4873 u102 102),Z139,Z139⟩,⟨Z1192,(R Z6754 u82 82),Z1192,Z1192⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3268 63)⟩,⟨⟨(R u1 Z424 1),Z5440,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1494 u94 94),(R (R Z7028 u44 44) u108 108),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u20 Z2660 20),Z3620⟩,⟨⟨(R u79 Z656 79),Z5731,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,(R (R Z7338 u44 44) u108 108),Z1892,Z1892⟩,(R u104 Z2902 104),Z3875⟩,⟨⟨Z962,Z6015,Z962,Z962⟩,⟨Z2145,(R (R Z7762 u44 44) u108 108),Z2145,Z2145⟩,Z3115,Z4532⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4957 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),(R (R Z6824 u44 44) u108 108),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u49 Z2524 49),(R u127 Z3300 127)⟩,⟨⟨(R u90 Z488 90),(R Z5480 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1628,(R (R Z7147 u44 44) u108 108),Z1628,Z1628⟩,(R u113 Z2731 113),Z3672⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5751,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1941,(R (R (R Z7507 u44 44) u88 88) u108 108),Z1941,Z1941⟩,Z2971,(R Z4014 u102 102)⟩,⟨⟨(R u20 Z980 20),(R (R Z6331 u44 44) u108 108),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2186 u108 108),(R (R Z7843 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3163 127),(R Z4616 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21159 ok21159)
