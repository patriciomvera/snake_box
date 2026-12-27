import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s31237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 8707836089169320017990) (lf 57349)) (node (lf 127005875364007) (lf 16912449552) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 1044912086343999500) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 8707691942095406694412) (lf 15772246187) (lf 15772246187))) (node (node (lf 11275411588) (lf 3195229) (lf 11275411588) (lf 11275411588)) (node (lf 3154468903) (lf 7084333436405832597532) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045637) (lf 1062954527768805432) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 7748524305053594992660) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46730922074131) (lf 136352529055760) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 864785693971841068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 1099008059235991647) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 9003074050948594499626) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 138551552344142) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 954868681635692608) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 7969840191345168711688) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 9002983986652628320312) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597579) (lf 3408193) (lf 9003056061838852423768) (lf 1597579)) (node (lf 12416524455) (lf 136347495825424) (lf 12416524455) (lf 12416524455)) (node (lf 1941701) (lf 972858889748545556) (lf 1941701) (lf 1941701)) (node (lf 139104127590573) (lf 8117459182130410602508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461225) (lf 1134992876326748188) (lf 4362461225) (lf 4362461225)) (node (lf 134704738771141) (lf 891820491177246788) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130775) (lf 9003074038853966594068) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 13087506460) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 7084369475098456277038) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 7305577260705321746440) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 9002920932959310135346) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 92361661284368) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 860268901815189512) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 8560181037701221892104) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 7969885255928744820796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 954857684640038936) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438002440724053245970) (lf 882796792805621798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969261) (lf 8560036929110215540756) (lf 8657969261) (lf 8657969261))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 11215908652483279650832) (lf 116559507521576) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 103367511432038939215151126) (lf 1044943978019749958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 7969885243834116915238) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84626873552489231146975240) (lf 13087653934) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810645) (lf 8560036922513145774088) (lf 1810645) (lf 1810645)) (node (lf 139104664395965) (lf 7748479288848530505784) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346525) (lf 774711497837576208) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 909832137216704520) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 9003001974662858768392) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 9003056046445689634876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 105560632983576) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133264076883) (lf 882798991828877354) (lf 51133264076883) (lf 51133264076883)) (node (lf 9224480056519836713138) (lf 7231970434992514236436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322962) (lf 783720900679024684) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106603545) (lf 1098993765584724050) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185273) (lf 9002839863767970807850) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698373275) (lf 107214598160438) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752254075040) (lf 8560090965708674318344) (lf 140752254075040) (lf 140752254075040)) (node (lf 2105583) (lf 8707755016679445807160) (lf 2105583) (lf 2105583))) (node (node (lf 15302197380) (lf 1135001672419213328) (lf 15302197380) (lf 15302197380)) (node (lf 126457193447558) (lf 860280996711710732) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093864) (lf 6936741460621285212172) (lf 136355080093864) (lf 136355080093864)) (node (lf 3211559) (lf 8117540277710028996676) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 8707908146763358076998) (lf 90119)) (node (lf 1035927981128999046) (lf 864793387331960848) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99740291233317385788735498) (lf 1098955282677751820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792478765) (lf 7969840193544191967244) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3342685) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 105563585773596) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237843) (lf 882808887433527356) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135043461982863588) (lf 9002902902068126203924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187346) (lf 107212852920344) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558569) (lf 1116987273641852972) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 6789032397843495747592) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 7748479285549995622450) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 1117009268907638868) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 981901273039798350) (lf 139100905906333) (lf 139100905906333)) (node (lf 1089999768121016514) (lf 9002857859474782650376) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105537) (lf 8707908139066776682552) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 819740897712504856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941645) (lf 1062930883168428052) (lf 1941645) (lf 1941645)) (node (lf 1957999) (lf 7969939272735994298380) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 3309933) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834159) (lf 7822194198753371848744) (lf 7583834159) (lf 7583834159)) (node (lf 121510330671253) (lf 945863686705791044) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 9002812839971183280166) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 9150449847353957941294) (lf 105565532897448) (lf 105565532897448)) (node (lf 1567320846287716380) (lf 8559955857719852957704) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658288700) (lf 8707809056576439468082) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 105557411430416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 860280996443275272) (lf 4362575929) (lf 4362575929)) (node (lf 1876165) (lf 8707773004689676255240) (lf 1876165) (lf 1876165)) (node (lf 3195149) (lf 7969903270327254335548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 864786790262095896) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092925651) (lf 972882534013272102) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 9002776801278559600660) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1098987168514957382) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 9002956955159259398182) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 138550948364346) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810589) (lf 6936741458422261956616) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345000124) (lf 8707709980683172020280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953329821) (lf 864783491727163408) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 972852292678778888) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 7969885260326791331908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1140924423) (lf 3359063) (lf 1140924423) (lf 1140924423)) (node (lf 7315234829) (lf 1117010363385823256) (lf 7315234829) (lf 7315234829)) (node (lf 51132995625029) (lf 990885382885965866) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 7969840197942238478356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 107212852920336) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 11543363628) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 1062968266563772504) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 7969840210036866383914) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 1116999922186387510) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 136354072559706) (lf 68723570860061) (lf 68723570860061)) (node (lf 827427) (lf 7305739390291907379208) (lf 827427) (lf 827427)) (node (lf 2056383) (lf 8117477220718175928376) (lf 2056383) (lf 2056383))) (node (node (lf 30239724199943) (lf 963865983540641808) (lf 30239724199943) (lf 30239724199943)) (node (lf 4765294601) (lf 860290892316508172) (lf 4765294601) (lf 4765294601)) (node (lf 8255283307) (lf 8560054939110678544396) (lf 8255283307) (lf 8255283307)) (node (lf 3326247) (lf 8560280149878373056580) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 8560262143176444936274) (lf 1106053)) (node (lf 2751782921) (lf 1116998268757737488) (lf 2751782921) (lf 2751782921)) (node (lf 1663173) (lf 860288693830090772) (lf 1663173) (lf 1663173)) (node (lf 13429734148749317144620) (lf 7305793435686459179020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 138548935098396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 972880879981101116) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 9002956945263654748180) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670547) (lf 107215269134360) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136297) (lf 102266258800686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820241098) (lf 8117197971152999383048) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727732084845) (lf 7305793456577180106802) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6936696433977169445004) (lf 1135024766928781398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 117655261069390) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047258181) (lf 8117450172732132589576) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 7453367414664683094076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 15637749897) (lf 11274616856) (lf 15637749897) (lf 15637749897)) (node (lf 43435743043599) (lf 860280998456541222) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 9002983962463372509196) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 3457393) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583670313) (lf 95668786282536) (lf 7583670313) (lf 7583670313)) (node (lf 8117540287063797563540) (lf 1044942878508122180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 13087604776) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780456) (lf 105565330604086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810651) (lf 6567788562548890320904) (lf 1810651) (lf 1810651)) (node (lf 139105067180253) (lf 9002983983354093436978) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564833) (lf 774704900767711248) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 828737104602660872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 8707809033486695284744) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 8117540273311982485564) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981860438154) (lf 12885426200) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605092909203) (lf 1044940128051331110) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 7305739396888977145876) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973577) (lf 3391869) (lf 1140973577) (lf 1140973577)) (node (lf 102816619585683) (lf 864783494948585512) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108004270019068102) (lf 1044946177043005514) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775325369) (lf 9003056034351061729318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361555) (lf 14228676692) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 119859653066816) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 8707628889501600137224) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056891) (lf 7969876246530466807864) (lf 1056891) (lf 1056891))) (node (node (lf 352291) (lf 1134999473395925008) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 1062954524547579912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 7969660049559096819724) (lf 8121032745) (lf 8121032745)) (node (lf 3490077) (lf 9002902928456405270596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751602697) (lf 3539287) (lf 2751602697) (lf 2751602697)) (node (lf 15906218155) (lf 756690506821730332) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 1098971775352168490) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 9002857866071852417044) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013723795) (lf 107214597963792) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 136350985551916) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495457816) (lf 1062970465587028060) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854496202495295672) (lf 7305793452179133595690) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569869) (lf 107214866874426) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 864791191529979958) (lf 68723570745373) (lf 68723570745373)) (node (lf 876611) (lf 8117396129536604045320) (lf 876611) (lf 876611)) (node (lf 1153058960071049406) (lf 7969939296925250109496) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 88859811084653856798556166) (lf 12482723856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159877) (lf 891817738975625228) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 6936804511016068513804) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 9003056050843736145988) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 9003056058540317540434) (lf 1138823)) (node (lf 57727112241161) (lf 119852807864336) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722117) (lf 882786897200971796) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 8560172032700990390284) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 3154485289) (lf 7822284264148849655836) (lf 3154485289) (lf 3154485289)) (node (lf 134704470319253) (lf 1062954528037240892) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 8560280123490093989908) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558702747794) (lf 119859854393368) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023577) (lf 117659421818926) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020317460381850) (lf 6124985639985762959368) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727731888189) (lf 7969885250431186681906) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414155484147122316) (lf 136352529055856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 1117009263874408532) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 7453376393276635529224) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 8560172059089269456956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3162439) (lf 1122437) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 92366493253656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 860288695038050342) (lf 1728595) (lf 1728595)) (node (lf 7584211053) (lf 9003056020057410568204) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246853) (lf 3309941) (lf 10537246853) (lf 10537246853)) (node (lf 4362412049) (lf 783718701655769128) (lf 4362412049) (lf 4362412049)) (node (lf 9003002018649834291348) (lf 1098986074036666436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66527500640313) (lf 8707709970787567370278) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 92366493474856) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064422427) (lf 12214730806) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733455517) (lf 7453232278088559411208) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 9003074055346641010738) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 864776894657298448) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 882810539452432392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 8707836055084459556872) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 8560280145480326545468) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 4094009387) (lf 16643981336) (lf 4094009387) (lf 4094009387)) (node (lf 8929188018558074372242) (lf 1098983323579875366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 8117396136133673811988) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731785) (lf 3359103) (lf 2214731785) (lf 2214731785)) (node (lf 102266796662930) (lf 1116985074618597416) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108003719927611542) (lf 972892974609006674) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238745) (lf 7453313361573549899818) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627475) (lf 1597552) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 14630469710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 7305712368694143107080) (lf 778319) (lf 778319)) (node (lf 974943) (lf 9002893914660080746552) (lf 974943) (lf 974943))) (node (node (lf 15369314437) (lf 864785690750451728) (lf 15369314437) (lf 15369314437)) (node (lf 98531217821735768159698950) (lf 860268902083624972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 6936723446222775697420) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440927) (lf 8117513256112264724548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9195012228) (lf 3440987) (lf 9195012228) (lf 9195012228)) (node (lf 15906349229) (lf 774704905331245084) (lf 15906349229) (lf 15906349229)) (node (lf 51133264076821) (lf 860290895269298232) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 8117450179329202356244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 116561319460880) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 9297978762848117375020) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 1099005860212703295) (lf 16711885013) (lf 16711885013)) (node (lf 8255135803) (lf 7969885246033140170794) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 117660831105102) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 1135009369001164858) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 7231970428395444469768) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 9002956965054864048184) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005338443943) (lf 14362001424) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477229060987322376) (lf 945832893937762316) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040943819) (lf 7748461250260765179916) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 8117513257211776352326) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 8560280150977884684358) (lf 90117)) (node (lf 819750800968704134) (lf 864791188308672528) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175256455500754599946) (lf 1062954524816015372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234301610) (lf 9002839847275296391180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3244381) (lf 1138699) (lf 1138699)) (node (lf 3154468879) (lf 783712104586002460) (lf 3154468879) (lf 3154468879)) (node (lf 51132995510293) (lf 1098983324787834936) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 7969885233938512265236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 138551552344080) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 5460866824533992112136) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 7748461271151486107698) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 963886881576763476) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557073053) (lf 963875880890449984) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990891) (lf 8117414143935113560072) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 8560280143281303289912) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9003074076237361938520) (lf 1597587)) (node (lf 11342766217) (lf 138546787516432) (lf 11342766217) (lf 11342766217)) (node (lf 1613965) (lf 990873288258060308) (lf 1613965) (lf 1613965)) (node (lf 15906676909) (lf 8560181039900245147660) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 3154452497) (lf 6420241649148895789096) (lf 3154452497) (lf 3154452497)) (node (lf 119311307415701) (lf 891820484734795844) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 8560054953404329705510) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 819750797209681966) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 7748299118475156291592) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 7969939293626715226162) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 516123) (lf 94560952975376) (lf 516123) (lf 516123)) (node (lf 1564855) (lf 666607518017028104) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 8707754990291166740488) (lf 1941733) (lf 1941733)) (node (lf 3260681) (lf 8117459208518689669180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3375433) (lf 1220741) (lf 1220741)) (node (lf 96218878664843) (lf 94565516541976) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 909832139229970470) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 9002758786880050085908) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973575) (lf 3424633) (lf 1140973575) (lf 1140973575)) (node (lf 11216124835161132335144) (lf 11275206696) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038939215052822) (lf 1044943972181205062) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 8560199068592405823526) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054144109948558278664) (lf 107214061289518) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 117660227125306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 8707610875103090622472) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 7969840217733447778360) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797329) (lf 783718697226534928) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 909801897895477256) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 9003074060844199149628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 1116998268757737496) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369477) (lf 891817740988891178) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7305757411287486660628) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 990910671653404760) (lf 8120901719) (lf 8120901719)) (node (lf 141303956054201) (lf 7231970447087142141994) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618171440365453450) (lf 954870335600754742) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 9002812823478508863496) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 9002902921859335503928) (lf 2105535) (lf 2105535))) (node (node (lf 15302230148) (lf 11677319184) (lf 15302230148) (lf 15302230148)) (node (lf 1035945575395639430) (lf 765688908842614796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080077480) (lf 7231889365801174908940) (lf 136355080077480) (lf 136355080077480)) (node (lf 3227943) (lf 8560262135479863541828) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 9003056051943247773766) (lf 155655)) (node (lf 1035927981531652230) (lf 954868679756480528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772377291) (lf 860278798225293332) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 8560136003903971360780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 891816086688284732) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863572) (lf 9002920916466635718676) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981044251920580612) (lf 1597464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 1135001672419770412) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 6936606350433440595976) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 7969840214434912895026) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 864795044787617948) (lf 116555749425230) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 9003056044246666379320) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 864776894657298456) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832672909) (lf 1098959680724000788) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 9002956940865608237068) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583686673) (lf 774711502401011752) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206549) (lf 945863680263340100) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 7453313359374526644262) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 963865985285799982) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12839492372788973043740) (lf 8707529810309797806088) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 9002956961756329164850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 116553869885456) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 765686709819359240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 7969939270536971042824) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8560199080687033729084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 95665028186136) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 972868785353195558) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 9002812830075578630164) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 9150404808059149271080) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 945866978798223434) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 8560262118987189125158) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 12885540928) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 7231889363602151653384) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 9002857885863061717048) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 954855485616750608) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 990866691188293640) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 6936642381429482881036) (lf 8121098345) (lf 8121098345)) (node (lf 3375389) (lf 8117459212916736180292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 22541666164743) (lf 22541666164743)) (node (lf 59927477723149) (lf 6346436651858344083484) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045651) (lf 1062954526829281322) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 8117414150532183326740) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10403094675) (lf 107213658325008) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1098997064119607384) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 8560136020396645777450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 16643981424) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 7453313342881852227592) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8560199078488010473528) (lf 2023663) (lf 2023663))) (node (node (lf 56628540203047) (lf 95665028186128) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159879) (lf 846753702135431180) (lf 7047159879) (lf 7047159879)) (node (lf 7315742795) (lf 8707628891700623392780) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 8707854102468317904964) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 9002984000946279481426) (lf 1138821)) (node (lf 7046766631) (lf 1135012667535654928) (lf 7046766631) (lf 7046766631)) (node (lf 1810635) (lf 860290892853379092) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314407980) (lf 7748515293456293724172) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 7084369465202851627036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 990895278490615868) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8117540251321749930004) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 13086867480) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 105564793733166) (lf 66524279136281) (lf 66524279136281)) (node (lf 990912328639266970) (lf 8559919828922833928200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727732084797) (lf 8560172053591711318066) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117288054694580748428) (lf 119859854573658) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898615964) (lf 1135024762163740750) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 7748515319844572790844) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 819747494782369816) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920488879339946054) (lf 765703202493775910) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911023) (lf 8560280119092047478796) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 3482023) (lf 10537246859) (lf 10537246859)) (node (lf 4362444817) (lf 6715398561528040243240) (lf 4362444817) (lf 4362444817)) (node (lf 9003002018649834406036) (lf 1044942872669577284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306077785) (lf 7231970444888118886438) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870385950048390) (lf 107213658636328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261800) (lf 12214452278) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353243) (lf 6789149491433807593480) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 9003001997752602951730) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269911) (lf 783712100156669968) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151800) (lf 846751500964691976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 9002956938666584981512) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 8560262131081817030716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578930204810) (lf 639000) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361344659) (lf 1044926379995160614) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 7453313349478921994260) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 3416479) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213631667) (lf 9150449844055423057960) (lf 133603213631667) (lf 133603213631667)) (node (lf 972895731106496662) (lf 1044946171204460618) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956283625) (lf 7748434245155675324458) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 14362894422) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 12885819456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 6789203534629336137736) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 8117450199120411656248) (lf 1056887) (lf 1056887))) (node (node (lf 417827) (lf 783720896249823248) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062924286098661384) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 8559955859918876213260) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 7969903274725300846660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751668233) (lf 3211609) (lf 2751668233) (lf 2751668233)) (node (lf 103915460059277) (lf 94568469331996) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158293) (lf 882810542271004722) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 7305793440084505690132) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 107214866432016) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 138550008840236) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384981) (lf 1098999263142862940) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 7969876238833885413418) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 1116999922454822970) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658630518499585654812) (lf 9150449851752004452406) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8117513249515194957880) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120682653817520134) (lf 12885426192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 891789698409218060) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 7231952416195958210572) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 9003074065242245660740) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 8560280160873489334360) (lf 1204359)) (node (lf 3825541129) (lf 116555749425168) (lf 3825541129) (lf 3825541129)) (node (lf 15906611403) (lf 891794096455729172) (lf 15906611403) (lf 15906611403)) (node (lf 139104127639725) (lf 8707745985290935238668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 4362461229) (lf 864776897878818844) (lf 4362461229) (lf 4362461229)) (node (lf 121510599237829) (lf 1062952873400983612) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 9003001981259928535060) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 13087146008) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279021593) (lf 11677859886) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 6789068426640514777096) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 8117459203021131530290) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615890572) (lf 138551552344176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 105014501302310) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 7748524298456525225992) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 1116985074618007576) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618231379) (lf 860290894061338662) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211049) (lf 9003074034455920082956) (lf 7584211049) (lf 7584211049))) (node (node (lf 11610988677) (lf 3342709) (lf 11610988677) (lf 11610988677)) (node (lf 7583834153) (lf 100066832859176) (lf 7583834153) (lf 7583834153)) (node (lf 1761367) (lf 1098986069003329604) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 7969876236634862157862) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846101) (lf 11543085091) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 7748380183268449107976) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 7231970454783723536440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771900466610318) (lf 954848888546885648) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1597507) (lf 882780300131205128) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 9002983960264349253640) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 8707854098070271393852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 3020251149) (lf 16912449560) (lf 3020251149) (lf 3020251149)) (node (lf 8929206032956583854226) (lf 1098969576328912934) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 8560117993903508357140) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133053390700723) (lf 1134999473396514856) (lf 133053390700723) (lf 133053390700723)) (node (lf 1777753) (lf 990907373118521426) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 7969822195638356869162) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 16912449603) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 917582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810649) (lf 7748434226463977652232) (lf 1810649) (lf 1810649)) (node (lf 115457138689183988937637950) (lf 7453376419664914595896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11544100996) (lf 954857684640038928) (lf 11544100996) (lf 11544100996)) (node (lf 127008023044231) (lf 666609717040283660) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425576) (lf 7231871351402665394188) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490079) (lf 8560235113882099269700) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368171745412) (lf 3490139) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906218125) (lf 9150359765465805717532) (lf 15906218125) (lf 15906218125)) (node (lf 64327403610181) (lf 882810542673657912) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320661) (lf 8560172037099036901396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 117660831105040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7084387488397454164012) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221012) (lf 1099005865245966440) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 8560181056392919564330) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 119859854393422) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 954868679756595264) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 7305757404690416893960) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 8117540271112959230008) (lf 8658034753) (lf 8658034753))) (node (node (lf 100616656707719) (lf 14630469648) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477237858288320520) (lf 972854491702034444) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040943787) (lf 7969822179145682452492) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 8560235114981610897478) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 8707854103567829532742) (lf 155653)) (node (lf 1035927981531660455) (lf 100063074762768) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328513094792527882) (lf 1062926485121916940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3277149) (lf 1006739467) (lf 1006739467)) (node (lf 7449468967) (lf 100066027552796) (lf 7449468967) (lf 7449468967)) (node (lf 64327672045589) (lf 1098979471933562936) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 8117459186528457113620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182728842672787832836) (lf 85764256006168) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 6124949611188743929864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8707691962986127622194) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 981901280086278228) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472877) (lf 1116998268758130752) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925315) (lf 8560136001704948105224) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 8707854095871248138296) (lf 2105593) (lf 2105593)))) (node (node (node (lf 873778601320824964) (lf 3473729) (lf 9003056064037875679324) (lf 873778601320824964)) (node (lf 15637749927) (lf 774704900767711256) (lf 15637749927) (lf 15637749927)) (node (lf 1941725) (lf 1044940126843371540) (lf 1941725) (lf 1941725)) (node (lf 16980484269) (lf 8707754992490189996044) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686697) (lf 94569274638376) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771093) (lf 909834889686761540) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 7748434242956652068902) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 107212853329948) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297257) (lf 7896071250339426730030) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567320846287716436) (lf 7969660047360073564168) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68726792364093) (lf 8117513246216660074546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 95660598820880) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 860278797419986952) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 9002902895471056437256) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 8560181066288524214332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1135001672419213336) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 909818390569893926) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 6789167512429386874900) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 136350717116456) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311441748167) (lf 1062958376529264710) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 7969939287029645459494) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210772) (lf 954870335063883822) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124557991190806554) (lf 12483166266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832803997) (lf 9002758780282980319240) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 8117414170323392626744) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346521) (lf 11274616848) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 945830694914506760) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 9003056017858387312648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 7453376426261984362564) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 963886874261880856) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610195) (lf 909820589593149482) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867123) (lf 7453331363877431509012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 13086515224) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 102266124582956) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 1044953873624399960) (lf 5973401625) (lf 5973401625)) (node (lf 136904835801273) (lf 7305757423382114566186) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 981891933365026870) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 14362214486) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 6936804508817045258248) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 7748542339243313807416) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 819750793317302288) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 801717705861644300) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 7305676342096147333132) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 8707836088069808390212) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 9003056054142271029322) (lf 155659)) (node (lf 1384489) (lf 963875879145439248) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 747678908379611156) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 8707709956493916209164) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3514795) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 10469900316) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 909830485197799484) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004498644) (lf 7969939277134040809492) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981046450943836164) (lf 107214597963800) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 9298276000423524368428) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 8560136024794692288562) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 117660831318102) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730668) (lf 1135023662652096590) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315726437) (lf 7748515291257270468616) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 9003074058645175894072) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 1116978477548142616) (lf 12416524425) (lf 12416524425)) (node (lf 15906611341) (lf 1098983322371915796) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 8117540246923703418892) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444841) (lf 9150359772062875484200) (lf 4362444841) (lf 4362444841)) (node (lf 134704470204565) (lf 972885278027612228) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 7969822193439333613606) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 1116988373153480750) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567320846287667228) (lf 9002677715489687502856) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139105067245789) (lf 8117540267814424346674) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 7516389392) (lf 1319063) (lf 1319063)) (node (lf 106115557171361) (lf 828737102455177224) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 8117513223126915891208) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 7969939299124273365052) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 837765199746654346) (lf 12214255640) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133605361361107) (lf 990896932522786854) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 6936804515414115024916) (lf 7718199347) (lf 7718199347))) (node (node (lf 95667109314694) (lf 3187075) (lf 95667109314694) (lf 95667109314694)) (node (lf 11289920813158002606098) (lf 7084387486198430908456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441649815) (lf 972888576562495562) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 8560280133385698639910) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 13087801408) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 116561118134336) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353237) (lf 7305676339897124077576) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 7305793459875714990136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581217) (lf 92366493253648) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 1044940126038065160) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 1677795335) (lf 1677795335)) (node (lf 12684992683) (lf 92369446043676) (lf 12684992683) (lf 12684992683)) (node (lf 51132995624981) (lf 1062942977796333610) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 8560136008302017871892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 107213926793232) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865689) (lf 1044956072647655516) (lf 66526426865689) (lf 66526426865689)) (node (lf 9187586568371679461560) (lf 8707709972986590625834) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 107214866595898) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 16912449648) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 7748461248061741924360) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8707773031077955321912) (lf 2023615) (lf 2023615))) (node (node (lf 56628540137479) (lf 1116988373152940048) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973270537) (lf 882810539720867852) (lf 5973270537) (lf 5973270537)) (node (lf 7315742763) (lf 7969795157547918180364) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 9003002007648207601732) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8560280157574954451026) (lf 1204357)) (node (lf 31338833174537) (lf 116553870327824) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941707) (lf 846758100181942292) (lf 1941707) (lf 1941707)) (node (lf 13429788191944845590572) (lf 7969876222341210996748) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9150404801462079504412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1044938474622804028) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 8560262109091584475156) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 116561319460888) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 11677581358) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126020867820241050) (lf 8707493781512778776584) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732019293) (lf 8707746006181656166450) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939732) (lf 1117012567442522202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 119854284357710) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7969876248729490063420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 864783491727163416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879339945998) (lf 860285396503117862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 9003001976861882023948) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988683) (lf 3178869) (lf 11610988683) (lf 11610988683)) (node (lf 7583834157) (lf 6862972514117985091624) (lf 7583834157) (lf 7583834157)) (node (lf 9002984002601856041108) (lf 1062957277017636932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306077753) (lf 7305757421183091310630) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 963877533915988008) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 6936723444023752441864) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 8707908135768241799218) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269903) (lf 10469212176) (lf 1269903) (lf 1269903)) (node (lf 9445602264933595545760) (lf 860290892048072712) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577798375) (lf 8117540244724680163336) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 8707836083671761879100) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422538) (lf 14227767320) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206034056162730178) (lf 1062954526560845862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 7748461254658811691028) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 133602945163411) (lf 9298023796645367906344) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108004270019068054) (lf 1062960569982378058) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956283609) (lf 9002812842170206535722) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 917539) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 136352327729216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 6936777487219280986120) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 8560172056890246201400) (lf 1056863) (lf 1056863))) (node (node (lf 11611218053) (lf 11543085072) (lf 11611218053) (lf 11611218053)) (node (lf 5839118407) (lf 1098983321566609416) (lf 5839118407) (lf 5839118407)) (node (lf 136904835915945) (lf 8707529812508821061644) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 8707773037675025088580) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3277145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884139) (lf 6715389547731715719196) (lf 130304812884139) (lf 130304812884139)) (node (lf 51133264076869) (lf 882803389875388466) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781798484) (lf 7748515297854340235284) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 107215269134352) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 1062977068226936936) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615707) (lf 8560172049193664806954) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900736126696652828) (lf 864793390553235514) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8560235107285029503032) (lf 8658067569) (lf 8658067569))) (node (node (lf 100617059377319) (lf 638992) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 909832137485139980) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 7305739392490930634764) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 8560199086184591867974) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8707854113463434182744) (lf 1597575)) (node (lf 7046897705) (lf 1135023662652096528) (lf 7046897705) (lf 7046897705)) (node (lf 14832722061) (lf 909808494965243924) (lf 14832722061) (lf 14832722061)) (node (lf 15906726061) (lf 9002893890470824935436) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624369291) (lf 3228009) (lf 13624369291) (lf 13624369291)) (node (lf 3154485265) (lf 954848890426392604) (lf 3154485265) (lf 3154485265)) (node (lf 134705007239381) (lf 1098983325056270396) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130803) (lf 8707908119275567382548) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 136352529055768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138242404392) (lf 138550143057966) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605909) (lf 6936642379230459625480) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 8560181060790966075442) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 516143) (lf 860264503768612872) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 7969885227341442498568) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 9002893916859104002108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 11543085080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 846767995786592294) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186217) (lf 6789149498030877360148) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11611119757) (lf 3252619) (lf 11611119757) (lf 11611119757)) (node (lf 7583637521) (lf 102265856147496) (lf 7583637521) (lf 7583637521)) (node (lf 48934106587207) (lf 909835989198389318) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 8560172046994641551398) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31338296188937) (lf 11543273516) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949019) (lf 138550679928886) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 7969741112153366380552) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653501) (lf 7305757431078695960632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 85769423388688) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 891817738707189768) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8560280116893024223240) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 9003002003250161090620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 864791188308672536) (lf 7315234859) (lf 7315234859)) (node (lf 8929206034056095482002) (lf 860290894329774122) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 8707691946493453205524) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 133053122240658) (lf 95669054717996) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973401685) (lf 1044950569250971730) (lf 5973401685) (lf 5973401685)) (node (lf 136905641107641) (lf 8117396148228301717546) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 16643981390) (lf 1548349) (lf 1548349)) (node (lf 2105561) (lf 7969795155348894924808) (lf 2105561) (lf 2105561)) (node (lf 2105595) (lf 7969885253729721565240) (lf 2105595) (lf 2105595))) (node (node (lf 15302230184) (lf 94565516541968) (lf 15302230184) (lf 15302230184)) (node (lf 126458200121538) (lf 860278797688422412) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 8560036924712169029644) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522847) (lf 8707809066472044118084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3539291) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062952877763674252) (lf 95667980976156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 882806688410271800) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 8707745989688981749780) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 119859854393360) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 837764096207568940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1099005860212703327) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 9002956957358282653738) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 13087146062) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 963875879145553984) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 7453331357280361742344) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 8560262128882793775160) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875314855) (lf 917520) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 990868890211549196) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 8117396131735627300876) (lf 16846250187) (lf 16846250187)) (node (lf 3309873) (lf 9002956972751445442630) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 9003002008747719229510) (lf 286725)) (node (lf 1035923583082487942) (lf 1116992771199516688) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175328519691862294538) (lf 1098983321835044876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 7305757406889440149516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1812045835) (lf 3293533) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 102265050841116) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 882810542942093372) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 8560181044298291658772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83418980732527781374738436) (lf 85766403489816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 954857686519414828) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 6272523563778688778248) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 9002839868166017318962) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 116561319690324) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 1135012667536048192) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 9003002001051137835064) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3506497) (lf 9003074078436385194076) (lf 1089541)) (node (lf 101716168335497) (lf 10469212184) (lf 101716168335497) (lf 101716168335497)) (node (lf 1810573) (lf 1044916484390510612) (lf 1810573) (lf 1810573)) (node (lf 1135037413930598572) (lf 9002902897670079692812) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 80999653353768227677749252) (lf 3260781) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362461201) (lf 7084324435803647606824) (lf 4362461201) (lf 4362461201)) (node (lf 134705007206597) (lf 909834883244310596) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8560090982201348735014) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184553) (lf 864786793483468846) (lf 136902151184553) (lf 136902151184553)) (node (lf 1567303803656110108) (lf 8117233999950018412552) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792889672658419772) (lf 8560235103986494619698) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 196624) (lf 778263) (lf 778263)) (node (lf 1581121) (lf 747672311309844488) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 8560199052099731406856) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 8707755018878469062716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 102815948431499) (lf 11677319192) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 945847187588923430) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 6936741465019331723284) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3473785) (lf 5301985295) (lf 5301985295)) (node (lf 11216124835160998084624) (lf 138549740404776) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804250415315) (lf 1062958370959122502) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 8560235097389424853030) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 107214061568046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 136351925076026) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072797) (lf 6789167505832317108232) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131196) (lf 8560136028093227171896) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362346513) (lf 819747494782369808) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 972882532000006152) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 9003074032256896827400) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 7748524331441874059332) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293831) (lf 3342675) (lf 22541129293831) (lf 22541129293831)) (node (lf 7315365933) (lf 1117009263874179096) (lf 7315365933) (lf 7315365933)) (node (lf 48933972369429) (lf 945860936517435434) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306159701) (lf 7748479269057321205780) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82814444134824463330082835) (lf 13086425104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 1044953867785855064) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 7453331375972059414570) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944730714125) (lf 107214598438966) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 14630649946) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 7969903268128231079992) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 864786790262095888) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012421) (lf 860288693293219852) (lf 7047012421) (lf 7047012421)) (node (lf 7449976939) (lf 7969759128750899150860) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 9002983993249698086980) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8117540285406610391122) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 105560632983568) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173196812426) (lf 860280997248581652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630956) (lf 9002857861673805905932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033517067) (lf 3162467) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 136349911810076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 945860937725395004) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 8117513229723985657876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046451145187332) (lf 107214866432024) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 100067235512366) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407790235) (lf 7305541231908302716936) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 9002857882564526833714) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 1117010368419266646) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 981902372551442510) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 7969876220142187741192) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 7305793462074738245692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 15637881001) (lf 1134992876326060056) (lf 15637881001) (lf 15637881001)) (node (lf 1062970471896088716) (lf 1098959680724262932) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 8707836057283482812428) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 3441009) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3020234769) (lf 9297933724652820332584) (lf 3020234769) (lf 3020234769)) (node (lf 9003002018649834406084) (lf 990899676537126980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 8117396146029278461990) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 11274838056) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 1135002771931398190) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853205) (lf 6272640657369000624136) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245757) (lf 8560262125584258891826) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 756690501989793808) (lf 1319055) (lf 1319055)) (node (lf 141300197728441) (lf 860288693024784392) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 8560235080896750436360) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 8560235109484052758588) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064430763) (lf 12482723864) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361377491) (lf 990883183862710310) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 7231952420594004721684) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 11289920815357025861650) (lf 7822284270745919422504) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415255) (lf 990902975072010314) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456441) (lf 8707908129171172032550) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 1597518) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 117660629778496) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832803997) (lf 8560054936911655288840) (lf 14832803997) (lf 14832803997)) (node (lf 9445872510601273245884) (lf 7748515317645549535288) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 319523) (lf 1116985074618007568) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 1044909887320743944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161833) (lf 7748299120674179547148) (lf 7584161833) (lf 7584161833)) (node (lf 3440925) (lf 8707755023276515573828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677860873) (lf 3490135) (lf 1677860873) (lf 1677860873)) (node (lf 11611234445) (lf 7084306414808068325404) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158341) (lf 1098983323848310826) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 8707709960891962720276) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 1597456) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 11543642156) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 1044956066809110620) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 9002857878166480322602) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569877) (lf 954870335869190202) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 7969822176946659196936) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9002920936257845018680) (lf 1958079) (lf 1958079))) (node (node (lf 88859811120685952419553314) (lf 12214255632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047012361) (lf 882782499154460684) (lf 7047012361) (lf 7047012361)) (node (lf 8255266891) (lf 9002812825677532119052) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 8707908145663846449220) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 9003002015344788996178) (lf 1597573)) (node (lf 57728185999399) (lf 117653516173328) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663117) (lf 882810540257738772) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314358828) (lf 8117450174931155845132) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 837755300114546716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1044940129527726140) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 9002983966861419020308) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 117660831105048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023593) (lf 116559910174766) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126020867820175514) (lf 9002641686692668473352) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732019261) (lf 9002893911361545863218) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939724) (lf 1135026965952036954) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 9150548947436481200212) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8117450201319434911804) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 954855485616750616) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 801731999512805414) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 8707908114877520871436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 3277173) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583670289) (lf 7084333443002902364200) (lf 7583670289) (lf 7583670289)) (node (lf 9003002017000365523092) (lf 1062957271447494724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305946681) (lf 8560136018197622521894) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759285257) (lf 92366493253667) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 117659958689846) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 7231871349203642138632) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 9003056040948131495986) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564827) (lf 837755296490422288) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151776) (lf 846751503112175624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 8560262102494514708488) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 9002983988851651575868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 917528) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 1062940778773078054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 7969822183543728963604) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 133603213598867) (lf 954855487496159272) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108004270018969750) (lf 1098989367538212938) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956283577) (lf 6936804527508742930474) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 917571) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 138551351017536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 7231925392399170682888) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8707746009480191049784) (lf 974959) (lf 974959))) (node (node (lf 15369347241) (lf 837764092583575568) (lf 15369347241) (lf 15369347241)) (node (lf 6912860231) (lf 1098953083654496264) (lf 6912860231) (lf 6912860231)) (node (lf 136904835899561) (lf 9002677717688710758412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 7969939303522319876164) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92368171745412) (lf 3391835) (lf 92368171745412) (lf 92368171745412)) (node (lf 12684992653) (lf 7084324429206577840156) (lf 12684992653) (lf 12684992653)) (node (lf 64327672078421) (lf 945853783786119218) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250566740) (lf 7969876226739257507860) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 13086867472) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 819749697698054188) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 1062977062656868447) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 8707746001783609655338) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 116561319460942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187757) (lf 9298023806540972556346) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 9002839845076273135624) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 8707809059874974351416) (lf 8658067521) (lf 8658067521))) (node (node (lf 96218610196615) (lf 14227767312) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159817) (lf 909804096918732812) (lf 7047159817) (lf 7047159817)) (node (lf 15906726059) (lf 7453313345080875483148) (lf 15906726059) (lf 15906726059)) (node (lf 3178801) (lf 7969939304621831503942) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 9003002018643323879512) (lf 1204363)) (node (lf 7046766601) (lf 117655261069328) (lf 7046766601) (lf 7046766601)) (node (lf 1810629) (lf 945837291984273428) (lf 1810629) (lf 1810629)) (node (lf 16980484325) (lf 7969885229540465754124) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3260777) (lf 13624500363) (lf 13624500363)) (node (lf 7583686701) (lf 9298113862040845713436) (lf 7583686701) (lf 7583686701)) (node (lf 121510599237781) (lf 1098981670956818492) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 9003056024455457079316) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 138551552344088) (lf 116558702747780) (lf 116558702747780)) (node (lf 11511308769138242289688) (lf 6863008546213539004462) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 51133398294557) (lf 7231790284410349322248) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 9002902918560800620594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221207) (lf 85763786211344) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 630578720997998600) (lf 1581247) (lf 1581247)) (node (lf 1908965) (lf 8117459179931387346952) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 7453376421863937851452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 90068884532266470469812234) (lf 864785690750451736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 882810541465698342) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194665) (lf 6936723450620822208532) (lf 7584194665) (lf 7584194665))) (node (node (lf 774704907278172292) (lf 3375481) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834129) (lf 105564391079976) (lf 7583834129) (lf 7583834129)) (node (lf 103366625961301253300994070) (lf 990900776048754758) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 8707745999584586399782) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846089) (lf 13087637548) (lf 48932092846089) (lf 48932092846089)) (node (lf 94902964506261946789871642) (lf 105565599039546) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766813) (lf 8117315064743311228936) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 7453331383668640809016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214830097) (lf 1134992876326060048) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 891787499385962504) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 8707854069482969071624) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 8707908141265799938108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 1116992771199516696) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 882810541734133802) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 9002839851673342902292) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 133053390676114) (lf 7084333445201925619756) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526426882133) (lf 1062964968028889170) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 8707691958588081111082) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 14227996756) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777825) (lf 8117369107938839773192) (lf 1777825) (lf 1777825)) (node (lf 2105591) (lf 8560181064089500958776) (lf 2105591) (lf 2105591))) (node (node (lf 125355869667460) (lf 1116987273641295888) (lf 125355869667460) (lf 125355869667460)) (node (lf 117661100425350) (lf 747674510333100044) (lf 117661100425350) (lf 117661100425350)) (node (lf 1117020816129425576) (lf 8707610877302113878028) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 9002956971651933814852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11275411590) (lf 3178845) (lf 11275411590) (lf 11275411590)) (node (lf 1433647) (lf 6862972507520915324956) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 909828286174543928) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 9002893894868871446548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496403) (lf 13087146000) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 1099008064269221996) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 8707908131370195288106) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 136352529055822) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 981890277923471424) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 7748479262460251439112) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8707836081472738623544) (lf 17249050873) (lf 17249050873))) (node (node (lf 100617059360903) (lf 16643981328) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1044940126306500620) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 8560117989505461846028) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 8560262136579375169606) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p31237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9414b440f8792103a17fc3a305fd0c0e1d18302860b0e8c1824455879611521adc3a106b50d561d0835486a70e841a95039812e40e222ec3cb08b9115e1e5845685fb0e8c17e430187460c02348c0c90d2140f61d0903c87c70f1c1f143e1878e0f821eec3c707b90f7e1e383de88b70f2c22d43b3873e0eca1dac39f07690ec61cf83b0a27f0f1c89f4acb8b462b2a8a6c5a7218543360e490cca10b0e8c842514b8b361a228a4c8b50ce51f1e46287c68faf1f5c0d451478afe1a22437c88d10dd202e462880a840b080c10280110aea07828a2c8351171450e0e483b6a2831efc45c45c18b8216e4374428d8ee20a340dd513f80c2170c1f1513d81960324012513b802e15ec0ef5139855e0ac45074e8d9d1a119423f847b1ce93a36746847308de39da746ce8d090e3f5a22cc3cb08b1448601c91210aea077a89bc4731fb11f4e41587d29593053c37c843b0a092976380835487a300ec1e848c3918a230a519ca5d159228d41868a3295930c641898ac894bb0c6c188831714b944d66c28d1302d634a2898d131226a05bc0b88d02a26b349c0b58d10a26716e42ed51319a3a342c0b68d82a1b716a486d512f9cfe3f9c2338fdea25b3a6c7f68471202d297e3af87650e89116632f84589477297c51d512b82a602c40c8445981f211625b9c3c90c021622565c03f04f6077a1abc3a106ad298e01c807780aa01da3fac81d0fe9297e52f831506162b2a52fcad3061e2dca51dca5f14760c24531512981de116a893c017003a01da892d11f2241448e00d8076a2430154104511f8b8216f43b842cd83a60b3288ec2ab1651446e1e580ef08b144663808356a22f0f2c22c5115878e16dc1f051138b7208121acc3a106b144461d0870106b1443e0aa8196a21b180404f8252852b0e9414a510b873e07241d851098b4e078a883c0890bda029c8808fe29bc337ac6f0825d1c1937ae13382591bd53bb61328eec847307440448238a20b0a44881c6330c6216227f1c1d1011208fa7e4d1031fc60fbc7e450e984c643a2881c3f507d23ffa1dcc7890771440682c87a6a1ff43fc8808b3106322cea880c30b06262d5287fca59149a0c3452850fd8086045287dc7650eba1bba6eec21f0422377287ccd430426370a87bc7750e5143d61d086510caa0d6a879c03121d543c61d086510caa0d52877c1d1011e08fa876c27721bd43ae2ca83cea1d316542f683bd03a20224018823f0fd60f3a41ac88b1069439e2d4804703c143962d386888f7f222c3df50e3807e076a870c31b0ce5437e01f81e2a1bb20dc3e0c81d0f81436e02381dea1b336b46e0846f1b21435e86b848508da36ca86bcdad08e6370286ac57d0afe1c3281fc5c3207d434e1cf8789039a0ed2868c7830e95433e3c481cd076d43361c38783076d432e3bb83aaa0af164c82b50c9a1621dfc3b846e18d9e1b843b850c7827211fc08550c5811e08f23ffc8cd0ffd430e02181e0a1830a9415d89e6a17f03e422e42eb87360baa85ec79f105d42ee2cf81dea1730f1c02d83e2a16f0bbc81f50b58b3e09bc859c03f03bd1f3646987cca1631bf437d8588a15f0e7c1dc50ad8dfe14fc3a5444d8e06113428a50ab807a1fa401243418df2053c1a0509f8a8a1582844c65f01f20b720cdc64f0b121a7c3464199833206ac0cd50838ae6427c30a479f919e1e7a378d083211235bc2d490a68ddb1bc43af86eca15321a446d87c2a14f0fd47a850a58e3e1852851c57b0aea0f82850c573213f2284466888ea13b18fc308509b8bd6184284cc5ed04c61842844d089212f00e403c5095817e05e40c081baa1270f9c7a85091869a06ea847c615211b20c4452c8bd1149422e0bf81baa113015c7ae83e70b523d42843c7210ce942060b281168fd742043f547958f2a22dc33a50858d5a04c418050838b3e3df2423c84721032334416507f81aa35ba83ec019002601e283dc5970066121c1e750798cba1c2c16f507788e6038c08650758d5a04c426a47bd915a1ef2839c847119a1e9a838c6c70da61dc2837c16d015d41b6361906b8f9222344645069894a0462833c1af035a0a543b58302a0cb0e6c090869705da1b0c40488db117d418e37f8514823f167c0ee4119823e005408c4081812a02fa03fc081002201fa830c5d90c2f1b3436f87708c27185c2b28612a0bf1fa408a505d8bd6185282dc70906a921062c486350ca21dc23f4c0eb01d206ea3a7c22103b50a4e1d282928e9b1d343ae874e8f371e6c3f448398fce222c420478d919a211a003c78d1071000600380010b5e07c282cc8cd0fd5415e3908614913702fc00f811490231e6c40848638f2a218a3c8c7911135200e3ca880290771e4441d50558b52078a400c84b117a21823f0c7e1119e2002829c7990fe5414630a904f908e2334450484f919e1f82147c3a5051d1e663cc884ea09b1f8446787ec8fbf23343ef504b878a0f423f7c8bd0fdd4126077848f0239411e095812f00494116096812900490ede1cf83b6a0871bfc820c1570a2940fe0308208a07b0de40e483b6a07703b416e46918ec61d8412182928d171a442bc868aa0730a1c1264eed84d2096c776503781da40d632a82dca06706b40d98196a06306bc0da8196a05f0f9c1fa83f11b3940b62bf82d3041540ae02c805d037527b615482bf13d940a623184751d1d) (ReplayFast.packedGroup 6 0x6ea8e3c15506b1461e037918696c3153c5b091c700490a5e0fa8296881b049c20651db8bee09428ecc1552231443e32a868c8bc7152c0e5910e8bc317842ba85e2901b438c0ee81db21ce15dc2d1801322e91f3e12083588f6f049c34d81a9101a0baa0b9c0cb03fe0a520a0c44709a9033e0a58399037e1f3c0b980cf01aa1edc3e381408f9f1f3c3e587c70f2e03440a051cfa39e056c16c51d7809607ca8eac06f028d473e84491cf05b5474e2ff8252a3a30b7c83c865f0a29473e32e8514a39b00dc03c412982520bf28e5c2b71421472605e837d221d05462a781510222471c0ca80bd0719471e0a881110325471607682d8a38704c426b51c188ba12da8c2c85310d2461421b51bf852a07dc0ff832ea37b44f414a51bb87960f2428940c18c5203028dcc7670529103634d82ea82bf10340af8516a36f00dc03c91b5803604523e2c7c502e521f643e885490b71f5442d51b3864242bc3af8761235546c63e387b68fa71f4c39451af807a02fa8d6c243052546a60fa8291051e1dac8d44799886e10d42d68799080d46ae0fa8295235306e4181516586ee45928d3c0a9234b1ec441b479390961e4a8d1c4ad209546860ab8535032d467e076811aa33b1524818519b8aee160c34651998b4e07728c5c2472315465e01c91958b46078a8c9c57721bd46462a4910ea2cb459c12083b7035606bc8b2518f835e0eda8c6c221051d462e1688024a20b052c882518982a2054c012510586d244128c3c121028d46163ab84c296d70544088819496ab1d7c3b2874a93ff1ec445541a193fe06848678b55057e2daa8c1c7810e021d2a8c0c225229945fe3528770a2fb19643b8517b8e9a45e60219108a2ef010c0f15175881e10ba8b9c76105291e663cc87d8a2e300c4056516f80ae01e28b6c70906b145ae37f85330e9545a6327868ca2bb09048ae81b52221459e120875d0ec20d640da915ca2cb45748b1c76706b1441637b8342a18f17dc1274af18b4a412a410c8b7104121f643684c2834327fc5b5887d056e0afc578838316a9030606081a122712dbe07e814296c302e4089819296bb0a3c14a863104a521f65b589ff10fa0adc5784b478756431c0a34b3ba08a0c0a562c0c7086d21f65b5887d070a2b1228cc70b0a312a3e1ea869b024e130a43ecb6b10fa2bc415b89fe90fb2dbc547887d158b2d5415f89fe94b318ac882487d958a0d743c481cd215e0ddc1838321168e296459d8399029604844ff81bd16ba01bc2ac80c50f6e06a43ea87970f8e235443e87cb028e2d8426d8560a2c3005416e515f8e0a056416b835aa2bb090414947d38fa6235a8adc14f0df20d0a8acc055040d455e2dc8206a2ab168c0ee50f782ae145a5b4c62b08692d8628d85310a822da45b0814d0dea14140ba847321ed454e0b0870b0a2d45460818174a2931dac26b5139868608dc149512f80720782883c3fd085d44160628434a1d7166c2ef50cb8c560f5421b47cd807241923e2c7cd0f89431e3e48826a18b0f541fd50c184ee438a562cac513fd01f601c807c958b2b1415e8b6aa14b218c419509590ba4522837c6f50a09419e02190658b3e07826f5c49f02312b2602880530375176e2cc85da947706a444a43b9873e0ee2519c03903b5238e07c865f05bd2386008801b02390a361d2828c91bf00f484a48dd874a441246dc263220d2366746912e91a709946f548d18056431a467c02f20dd23361899064918b164c85242ad855a44e245ec555159122ce5198a3a911b0af4860488b872e432a43dc3bd21d520ae2f890c4888306c4833423b83a208ea11fc1d1047d08f60e8823c88130f0420442ed87360bb20f9c1cf03e507be0e781ee83e3073c0f8440587821012167c1d3059d0eae1cb83aa879f0ef41e743d9878611021dfc3bf07b110f61e1843c888b0f0c222443f878610fa21ac55908691f5641587d4905320ac41441a9911a06a23e8c88d0fa121664468858903b223443d47c9911a1f2240dc81d10351ec640e87b08f4b20743d24807903a201a007c88b001d221e44588868f5f222c3d7486591162192458c8b31161215e459885690db23144364845918a2112073c8d301cd22de46988d090ef234c43b481591a62052448c8db11211e5e46d879690d3236c434485391b6214a409c8db1025202646d8808915b22b445b4885915a221243ac8ad10e9203e456880e910722f4441484b917a212a3fdc8bd0ff51eae45e87aa90e7233c43947f9919e1fe23eec8cd0fb91e2e466878a90bb233442e475b91c21d6a44bc8dd0eb52256471875a9127237c3ad489191b21d6a2b9c8930ae5223e44885728fbb223c2b947db912e15ca3ecc8950ae506a63ed81a88fab1f740d447b78fb206a23cbc7d50351039e3db80e6801f1e5c00747938f26003a3c7c78f001d1e2e3c5800e868b0e641a2433f87320cfa1a1c399068514162aa85048983155c26044bf8aae12fa261c557098510ce2ac8432886f156421b44038782100a203c3c1080d10061e0840088870f0c221502988fa40a2890c223224129761d08a5c87a30f141e8514f8446298a1dcc1cd077144661d09118a2530f2c89450b78b8642da877c5f121dd42fe32f90bea0f70ef483d509f8396427a851c05721450d061cc8340a0b70e8482d50438a7e410a3a7c0430e9d0a461d28290852f)) (q (ReplayFast.packedGroup 6 0x30d604580ac986320d41e74c0b8d6611fc3394bdd8ca61a1a5d2c3a107462e6e07c865f05c12c461d083a52459236e02385a92095235e1d083a5218d08ee186830b04750cee870810a8477042c8a08672826b04d490a823b04622e940168029187e108c5ee423b874a314411d833b18aa18fc91a433b826a009c90a85a3189a078c5ee8279005230ec5d283a9045a30e211dc3a5073e2c4c4f982ab16a504d646b823b181604d461d9215045e08c461c833b1749235e11d8c4318aa0e941cf923718a10cee1cf83a9031f04dc52841358476310c09a833b0ed20e843b1839f04ee43b41c585a7031e1d1219dcbdd1886315490a83a5073e0cec06a8ba50462314431f88d596a60e561538b1a8677310c19d8c3918aa48541d1839f072a08c4628863f08372ce45a9830b14ad0e56621833b1872302c5d28137134d0cee5ee8c55242a08b41178ba518a2035431f89fc826b0d7490a83a1073e0e3c1c6825703aa075c1368277026a30c2141c58d213904d65ee823b036206dc0c98165073e04d4141854f16990a0e1cf83a51626310c62a921508be48f462c868b16a618fc624822f18a104d611d8c4318aa17b4605921707420e949188105021a0a0c09a8b11054e236a141c3a5083504d622f81c50a36302c5cd839507460e9437b8777247a3164394868f11aa235c32a8829186a222c19d830b026a2c3c14181a8a47b117c6058487209630fa918c0890f721eec82c87ab047a0a9c0534c4387420e7c621923104f20e32918cc43189a2f7460583a1036206dc1cf9231187548ce32a82da988731345ee8c0b241e30ec0b581b1036e06441cf8c431511483e62683a1036206dc1cf82790e8648ca621cc4d181606c40db83a51876310c0c88a7d05522a32626c5a304f6437a621c3a102d60d841b58bdd04f62b9211dc3a107460e941cf91c5008630d411d8c4d18aa168c0f18c4304f2483c6184c4d989a08ec62c83a10ed21d8c1cf8605247a30ec3a3872116ae2a4491fc361169148f611d8605189a0e843b48763073e0e3c7f1c5470e89313611d83a30742471461a80430ed21d8c1d2839f189a078c2bb85a3049e31546188fe3031a1d141c64c4d84760e8c1d091c5186a0e941cf8c431862313462a8279241f30ec19b8b3f16220a9c4f84c4d87460e848e28c350476310c618921503ae095c0b28c590bda3f8c876818d17ba313404491a3918a43be4ff80ac9fc7181462c876907421d8c61d87470e420cdc5a44c4398b21da43b183a5073e09c41368c550e8e30ec3908b5708372c741548b6c84770e8402183a50b4e078c12b841b047604640b28c43186209bc5ee80ad0106022c91f4c4382ca095c20e80bd17b9107604480ac8477107462a841b0086169c0f1825708be12b461f859510f620b44189059114a08ec876826d17ba30c404485ed241d2dde1d48b3e883b010c2d381e304f62f741388c31011209e461d841b04ae02b40b28171189a12ac08c441b8086169c0f1825707460e848e28c35036206dc3d39059234630ec20e8c5504e209ec6188bdd066e43bc621841b189a065c0b88a86883b468c3d888ab0f4e416411dcc3b0086169c0f1825707460e848e28c35073e3f8c5ee826f18620cdc2f690ef0476310c20e923d189a1c945bb82a90c2548f6255818b0231107630287690ec610743a54fe39876010c2d381e304ae0e8c1d091c5186a48f46268fe3186212ac08c85530086169c1d083a50d1e160c12a9243803e046a7f1c3370bda3f8a920c337059d48f605186050ed21d8c0d881b70a3605c439281970e962a428d1c7b11156010c2d381e304ae0e841cf827904da315461885ed247a0e3c38791a30c2948f602185a703c609e462a87b1106e0e2491e868b08be12b443d8c3ea47b010c2d381e304da30c43d3905904ae43b45ee808904f231542f6823d0f6222ac91e8c490c22468e2ca91a3187d312661c9215073e0aa431f82ab18a208c436c8ba5189204fc4d4523da42a08b4117923d174a31441fb8c48a47f310c3008254a43f011490f523d87460e7c36e832ca477167482552398b361a3291bc63f16a648d658d82a713f948ce0c9838aa46306440b5922f95122a1c1b18a90a45b025412642cb85961f72915c4c5223548a626285b707c5489e32680e507b1489624c922381de046a910c5a509420f4290fc5a52345483e1d0839f0c2a02b43878165071d0cae907832aa43b01148255215a42a0e8c1d2839f16622aec1508b0ea42b0e8c1cf83292429486e2d283d0a4331924339521787420e8c06e80e105b230d290ac39f242230e2909c653225148469088309061e2942908ca3106162afa907c76307461db41cf83290dd1483601c920b8b4e0782904c3a107460b6c16c8579002a0782101c3a3074a015410151e789ce479a903c3990dee2242228c57f07c2114426c517d8cba45f28d6c025227a46b2902c67d0d0a440a901c293052a09140fc8588a40305843858514a3ff1dfc34086eaa3fb1e1437551fb8a8a47e63c291f0a3ef0dfc88851f58a8e1e04312837f0e9547ce3558304a3e3072c2b051ef8f0a15042b051ed87060eda8f5c32723c947a61b8836915f9479e0918695098147963c390aea157025485551e38626048434b82ec9ba305bc0b88dd0a3c304c426c51df8d2a1afa079c0f701e606ea8eec3a102aa) (ReplayFast.packedGroup 6 0x491614081f0a46f168c861523581da43f290bc0ef08ad42fe1e590bea41f09e48aa520984f247862d19176a38b015c1ef50878f02152c8f8505189860fbc3614cff8e1605841ac4cfb8bd633d62ca908699db12541e84c9d81e6123488b4c99866a094a64bc04f03e1323e37285de990715bc2214c8190ba1ee263cc16b20ed31be37f851098d7022c0544405811617ac2024c49989205ac45c87bf20ed319e177820898b316bc8eb478f909e1e3a618c2ef05b930963e0810a98271ab48f04c11811617ac82884048bc70e042f14c0f83e20b143fd87e2980f166c3298c038db21a325ffc0e50c9a110a063c0c711292fd62d0868e97cf2c4462f4bd9801a0b3a5eac5ed0c292f461b18ae6979b1b743464bc78dba1a2a3b1c829119507ae09a81cf0ed21d8c1d183a50cc61c843a38b1d210607ac59e4bb5806a45ba3edc2cf100e1f6a5d2c10d0f7a20cc1e74b9d986222e2597c4ff0885256e3c587b8916b083c5e6466f99da22a430a423b826a0e841d183a519a20b6416d9209003e160c2bc825504762fd46038c6f21da3274140866f190608b41178bd507ea33ea337c3a5073e485a11dc3a107460b6416d85790b060e9400f82550c8a03745e38cd117e233fc09a8b2f173a19bc8768bed04762f82337cbf119a22f1c1d183a105b615e42c183a505b2007c12a8b2f173a191406e860519fe2e943b487630e8e19bc62f8c6717a23172337c1350bda19bc3908c8704770a04243803307460e941cf8b0f04762c4a337c135039e0e8c1d2839f163a2d5c59e895b03d60c343ee88b50cdd2e7630281350ed21d8c1d28bd9181e43b43a38be718252cbe1d083a305b20b6c2bc8583074a007c12a9209178e18146688bf1026a1da43b18b9d17b2304460790ed045e1d1c6098c250e420a0431f8b2e973b0e841d182d905b615e42c183a5003e095406e9209178e18146688cff174a04d43b48763173a2fb462f90ed0e8e2f9c6434b9d8c0a04d43b48763074a2e748768747176a323c6338be785021c8458e4b9d973a2f9a5dac6050ed21d8c3a38bd118f208b41178bb507ea325a5e8c48700660e841cf872118922d245ab88b906c231625e3d1c517fe300c5e88c81026a0e841d183a5073e0b6c2c18579178e43b4635923519312f46904822d045e2f441fa8cf497ff2fc4626920f17ce48245cec22d045e2e741fa8bfea41f0e841cf923704f2483c1c65237a4ba2f8409a83a5073e2fa491ac281242f0ea45894cff99fe165c2c991c597da313465a4cff87420e8c5fa85952466301c6268cfea22717b43085087879e42343084ced906a41ea672c5990bb133461d083a324653316025813700e931262398647210d2fd6164923697e30e841d191c4979b0a041d482c085870a041614bc787420e9491a4bc188de19ca5dec5ed11892ebe04584ff080d2ea600f82e09743148482e42058276042a09ad113026a08145d78ba117fe495c0148bcc974304d492b8205175e04d46248ba100522fc25d0c135040a2ebc66085a9173a00bc5d08c5118922ef41e68ba9004e49a431f8bc7113a229492685eb17812ea6102813524ae2ea45fa842119833304016802917d933065dc803117392fd6601802917a12ea6211813524ae444c5fa802d00662f445d0827b0b4631445d44bf5826a495c8898c4917e908161028bafa48a2eba5fad25b19612ebe5fa813508462eba631c29d05662c9a5fad113084632c2102c205248a444c09a8c4924ce495c5fa8cb119822f3467a8bff008e16a406a8269083e10446768cd10bd6022c05487b1115623141f68cfb209612846724bf5826a495c6628c630bda17ac5fa863f17812fd65f0921717e92f0609a925713fa03545dc84111781331609a8c49198a0fbc5e84c6398c649362c6813524ae31245f8863f04d218425e3c58d0b5a412c5e38cbd8c7e174a631c1350442495c1068c491152228c3d78791175e011c2d48bf124de163431f826918c616b42e98bc72095318e09a8c49177a318c06a92170152022c65e4bc787de0fac92684a1178d49be45487af114241640448263047a02a41cf863f054e2d4a936c0552399499e922911324ce108465852678842499a5f8cb9d07de2fc2933cbaf0269081609a83a507460812922c13524ae444c09a8c4924ce4912935c0a9055608f2934c3a3074a08341024a4985560afc5245267a22604d462483f507d23302889c13507460e941129112a4cb194c88b52638e3e4172930c72506e9496636c85d8987f02240458c5f242e32925d7cc491942495c92c4ba9975e169c0f19257187e2ea41d2839f007e2e7412d925f93aa2b741538ae6975f495c5d7876307461db41cf86e921fd30fe1d083a3074a093c61f824ca4bb09c446b525b994249661f78bb8a4af088c1015255831a045a929c0e50f1549468358144a49f22b43395211a4222aea926cbd50d6a2eba925c6b5034149262c18688a48f194c0778499222d49165e683e7177948f6008801b02350cae1d1839f065548de1d083a3197248cc6395235812a0952918c0890151485e1d083a5242b180404f8254a1c317b43ee4c598f7e043262ac5f10809314611090c291a3302c8a088d09817163c60540c78ab2031c0d44c0b8c92302a624c3a3074a310e2e18061041530fe2be8019041530ee262805707c530e604785f1080d))) (q (q (ReplayFast.packedGroup 6 0x631f85770b16105c49b80011af23e747cb8f911dc61c7c2f580950c1a0944450827f0fbe4a52000c63f0aee162c1fa8d891afa360c9898d49090217ac04a860d04a22284454827f0fbe20d4000887a8ccb1d3c30487670ec216a42d3822d0e8e19941328d431b62109c6954db19c3636a61fa8d149a872db41b68371151a450c5a94d2b8b5208b433287670ec2169c3a38221041a0adc14f8dd51a563fac7f98723140134ae2bc858b07ea4c746e38dbf090238343f387e5106a22b483d8d2b07ce0fc42e58da31b7219b491586471b611d3e30489391bb21d3c10685770aea1d9c3b085a90b4e088411687471bbe104c6a18ebf1c3636547ea80d50052022c05487a70fbe4c6c94a4d438826350c1fa93191a2a371c6d48031011638ec7078aee9c7715e42c5930d08be11bc6d8811901de4baa707c82d106e1f7c3d880a90556383696e8049009e4ba46d14ddf9bbe386c6ca8feb1fe6035439189e09bb31d3c3b38761084e108c3a58dd90c7e2c2c39087250b4e08b47f683f51b8137663b38761084e1d2c3a785a7045a108c2138dd91bbf0fd498e8af29bb33fac7f9872315e52c1658282bf13c1375675f8d4387ea350a3a7c74f127318fc57749379d660fd469a48d387ea38123a7c5a90e9d19963328f9a8e9f3e6c116866587ea361a304c74f21c616a42d3931f0c12099c13288d31c3638ec6ea8aa920f6377c41682130fbe4c8494a92dd1a2a013c8518e248c134c7c2d385a90c12084c10f931704d237845548dd88c131d9c3b087470b164c84706863f04d224e456d8937157237847078e051b961824144907b1bb220b441785af0f22174c33287dc9c1b38347cd8fc31cde3bb483d8aa9105a3ae43ef9310a64315dc2ba931b84fe18d2988d29525ba361c02790a31f4d2aa62bb857526211d3e871874f26362aa2556c5cb15594c6e3b387610b4e1d1c98d8213043e4c8431f8b0b0e4228cc6a253219466350a98dd31f0b4e16a4555863f263628cc98c531f8086076a98ecdc70e4636fa98dcaab0c7e16a48f4930f81aa27028f4c3f51c352aa63a785a91552084c10f8a331a692aa6555863f1f360fd498b474fa1c62aa42bb85750ece1d842d485a70e9e28cc3a38aa5043e4c6431f91e9261e480a98ccd151b8e36546958031090e41ec0b588370f821ec4086800d01592aa687187670ec2169c3a385a90b4e1d3c554863f15562c2c10f8a331b1235e468593131a3a00c4209848719f635f2554c74f1f363f0c73784871552087c98bca331b0d3eee07092c495532aa42a08e6f1c1a06647dd816d14d54c5617792af18cd4c4e6c4871f1b0547a65858afd23d20d8c8a18b00a6230a24103801904a14c3e633801103b5480e3b3835506ae0a2404d825093af450c8f482bd1362275c1b489e0a3d329e48f48b0aa3df15e42ba82ef18ce006c17051bf89f247ba8c3d10324051ede2ab87b6998b032c8df4215842a3312624c593189144960e191868407080c89252ed8b664bb2597c46d165d31e60178c78a61b00c41e753098b2a4172980c26326114b8e1159300825b04b49714c5984323162676c5a519d948ae247922aa3eb1c048fa51a183964682879c3bd21e520ae0e8882aa5ef00e497b52138932484a8fdc4f923f54c2e1c6839302aa0d6a984c089260f17b411e525580864952982c7e902394c0e01b811aa3871ab48e153018b361b6489952f98b6616d43b851ed839247b229cc53925f10bae34b82eaa5ff167c11a52fd86fa090467f52fb812a024414952f9888e410297bc23121754bd601d8078a5e716042bd85d8a5e3017c1ef4451803604ac22852ef8bf2103a976c5f30b321622975c54f0a7a116a974c5bb07c14b9e3b7876b025e135c972c05b03754b8e0fd8302a5c312042438e98a5bf08b403f52dd8b5e07c23e6c2310f990cae8a690c30b3e0caa96dd17d05bd4b660e28144a5af0f1c2e190b0922f245c2c452d591062182969ca89169a040c52852d1818a18ac21b52cf839a1e242b052cd812a094a965c7610ece1d12964c77f0dcd44e60e483b4829305240da9138a58f088490752c58c920b32597c0e3165d4b0e42e83d8a583062404a8273235d4afe329845ca57b195434452bb806a01e295bc5a7256d4ae62d3803f256f08840f04c8389fe320c5d752b58af207825e6c5a717994ace22f88da840b038c23382048ce711cc33952b184464832957c01b05b94ab61168a62a5571a041c952a983a20964140882aa54f0254128418d831a0462870c1d10b1a4382952c0bd02314a8e0b880aca5430ef42408bbd211a43ca94fc20d21cd4a7600f811ca53720dc3d89230a13b17b484e529981da045294bc3cf234a02b294ac5af009608640f8485b8bee094a113c85b086901de01b822700ed4a4e2fb8626a52313fc5ff528f8caa4a3607682dea51709c48bc5289845a44ba943c5a7250b00e40f1528384c610748d2887a8d771aec940c8c311252dde19b8b76a4ff153c08d527d908e21ea93dc27724ad49e62d284a124391e563ca8832a4ef15fc16e43d189160f4293ac27903c52ef61318bbca4e7160c22e4c25984a20da938c09f0c02103a937c65505bd437601780e3078611c486e90f2a4d3006405f5267817a495a92ec8210e4d496e9048c4d0325495e2d390dea49b004c0f15141a28219d286ed0dd020d) (ReplayFast.packedGroup 6 0x3f8c406832113fa18a404645ef9b6e40bc6c7408d98c6023219ec1b5067a0a3a21acda51b8a0f9c6cb408d92ae2db40d0895514ae2ce45ad877303860e6c09091250d2e156406287c30f9220244298797112223241758435011a17bc32586f50f321b0a406c9fd055e2b0a14ec3ad064e203214cc29d139a0a644f5429d853a0abc55c52d193fa0a7458d528180be13341f1526b86920b7a934c8c71d3a0342780c06f21b13a765a982b313f9318e0d084ef14ad0a6e6318a0f053627aa554caa9055a2732463c0d11d3a0c1c780926906420adc2d388c69fc71d9c3b08fe2918f1d9c3b0862913de269c0d086970ef2172c27786c3118e22c4321860b1fc62802934c0d123df0adc15a89f29e03034474e82b7056a0c9c4f94eb99cf64b8474f4e9d8562383e15b89c4901b076c00a87670ec21dac37391bf09ee156c88b880d25964804820839095471a5c0908a3a93830044934493d86b60e2a466c8cd054a0af44e9489b807a226a49dd08d10f524e682681f0919b27041558aa290871ec493547db87aa43142618869108517368809230869b1de48f7433d869a026c5ae41d9869a094a068caef01a20ee479a40d9a6021fac87940d183b2173479a893906420c9c1168221060e167c2d481a101a2350451e81cf1b260ef42c586410c52275457181c315d2031419e40d1947a0c1c49c8327064206842c586410c5224f449d89d515c6034406c8ae9067b0cf426d84ed15d617a62a092ce867b1564090869707361b0c46688c9117e1f2442c81a9101222440a292d101be0bac2f4864b0b620cf43ed4dc7812a0a3a4d1ca3f057e268a49ccaa5057a27522e6c93903b300042e68aef03b2167c2d3876b0ec21ba46e38f891e6a42bc0d68e0f060607d45564e0f834228f41898ae29b8f3e240ed80391b86086c55241d995de167c6e3822d1b86076475c83070c523cd4193832111363a740d087791c1e377c4634e0f947a2b8c09c80ae9b8f167c0ed90e3007238dc71d8dc28b9b17345774aaf87de0fd47e745cd8b9a0ee45574d2b9eae0fd46ba4aaf8b4e167c3b587610dd23c046e349df857e277a556cadd055627522e6c5cd1e6a0c9c695489b8312226a553c01f017d27662a687448e9f1d3c15582a913b11d3e56f82bf13a51826079845c8b9b182455682bd0b9a277a304c5750b3e076c0088039154e0c8c1048aa50c0f087c87c400180021d3c304860704ce1d841d987670ed6169c2cf87470dd23d1c70783b3155d181e000874f0c12181a582c1f50605181e3b087670b4e1d1c577876107662c143b085a70b3e181c1d987211f16256e1d48ae68c0f0ecc57985a70b3e16a42bc860712b6450e15f8ae692b73f0438f8fb9084e382c2098fab01163e64018895b18d61e9c3d8878d106e101c87984fd08be11bc8948fae8c13169c3044ed1857a26c271cc7ab0fc502be34b86c2815702bc00180aa95f7015c88a4aa985660abc5684aa7954e276415d89c0954f0af415f8aa68c131d9c3b087470af215dc2cf8609155209a4133825d1c163f047758095259a450c5578afb170e0acc5114afb84ce09a4705871f084e3ee2557c2b5056e182c5094aa98ece1d843a38aa915de2abc3908afa955f2abc57dd0cf16092abe304822d0b3e37145548725204a109c71d8e3895531824116859f0b5236147cc802d1f822abc4f080d51552382a557cfc10e3e27547dc80d5084e382a554c4271f72105c2408fab10f6423498446098b3e1824134826721c6382a304c60913af2bec55282bb15dd18262cf876115522a944eb860903b600e46a18721155e2c2a6a1ced104223712554c59f1f82167c2d48f991a863bac5548eb703b6438c01c8e0b1b0a08449874d43a63e39b483d88370f6200cc0ed90e30072382c6c280d524612abe55782bd13c12bee5808aa7057a27624adcfc11f3239b438f803320f63ee441b842708261ec47058c6b1f551d3e000895b0b4e1d3c3b083b30ece1d1c2cf8f8907522b9c6a182b713e51d3e000895b0e9e2bea8a1c7670ec20edc8a18321035602fc8b08356a4074a0436151ef8d2e190c36188af918622ba3a7c7670ec21d1c2cf81d90e9e099412c8d431c6e3bfc15a82b713e6450c040474f8b3e08b46e181d915de1d3c79acae71e030afc4ea474f8ec20edc8a1874f01023ae671b8e3b81aa27523a7c1ab0ece1d841ac874e95f700044ad8afb04ca167c8718e3695f7000457d895a9bbf22c43214afb8ece1d843a38aef0b3e2a9415d8afb1d9e08445198dc295f72a942cf87611552182477f91ef13ae2bec19b8f3492b7167c7df40018b4e256c00089390ece1d843a385c70ed61d84374863f0766377c707cb530342383618c8a569bbf1d8413382690c7e0ecc7a58df116a60acc511871f084e3d126eac9dd054e2b824adc5a71baa00042e3876b0ec21ba43b3874712b634ac6a14dd9a4963c024adc5c70ed61d84374895a96532ca45c2829b16592ca615a829f1651375600085c70ed61d842d386e91a562bba6e3c5cb160536c614486349a57172c0d0495b9f86492c7a4493792b604323a7caf315ca0d8c1b48ae7228629ca332c3e71c0d183602b83e0859f192407082ce8c1315e42bb87671552480c1ac82ef01ea0b72000c6090e9e1994134826704ba08342d485a7044208b430684270001183670283f51a15)) (q (ReplayFast.packedGroup 6 0x1bdc34b8559018d1dee3bd83aa915f172c3bc88aea00316ec1f1429d8ef60a72325c77b0c9536e622584d4972f40046dc4a6994d20fc41fb8d7894d33e641f98d8494cf3ecc7ca83f51b01255e4ab84e509de13ac5cb495792ae299c26e8a68a723166c9b7538f803e0b7a9c6c5bb07b92dd65c38a9b06d22dd23a9d1b30ea54e2e2d78ec084ab09f41ab8254966f1a5459b52a9a0b24aa29beca8d06c22d129adc58126f94d0e7f6902507ce401a99ac5cb1b7a424680183e91fd1024e32a90e48123024c04881ba95571dbc144828b2669130e3b78aab26aa424202dc05b07c1069634a83d5034a130a99ec5fb04a13bb604d81ba8417447c1054e9da3ce10e490047d186321f425ccc31909da0512093cb99024e4b449b24c6386262c3a5ccc12726852aae2fd824e8c1700640658b5c824f182c0938e9d26c9182e09391ef26c9049e0938a57024e4d9415b89a6824f068400087610c52182c55581c9219a40f4857830712b22d6c5b68b45220615643b983990dee4d6c631844116721a5c9038893117e049c9b68b651c1e2d7a555c3b9060e433c305936515562e642f484f313fa2d6c9a48b6497330c1c1ae8b991dda0dec5a289fd151a2ce49a3814b014a4cf2776c30716722a345b68b5f0f8b1dcc3e24aab88822aaa3e2c1bd09da040c33492508c174d9415b87610c521f140e490cd215e0c1c9ad84410c151f1677683b9060e433c1ae9365056e18a49c5837b11de27bc4da89f1024213bc1a6814b0c0a09a49b387c5020627da9c5ceed07720c1c9b282b70c52182e4f78a0109de182c1a64eed800211040ee4edf82062b02040c03f010137866f0826704b23b7a6f0ced704ba3d224afceed1bc12446488831312bd277600081e2935f23c418988e6856327741588aaa855f26bc15743f9838601bc1fc53898e7e1a3a1fcc3d5024613ac56288550f8e2114436814307f211c425f53878b661772828c57f0b0618d23e8c1230d2a13bc0e2877b06de222c463882310da230c8284145820607141b785231116208c41387c70fa20512928c1210d2e49429b2d36515dd4e16539836115c94e0e0ae82508893112426a538183560eda9bfc4f723854df62c28634a6f7172c3615379807a04529bbc5f30c4d4dd62a7819882eb15343a4414582ea05129b9cf810ab63e1a9b8ce570ab639629b7c5b30bb102be2e580aea6cb4d949a1534989ce070c9a4536189e64d829b6c7730cd21afa9b5c5470e914d969b28aee9a4b39dc74183e91a494d969ad93651e6a4da60e691eaa6cf48140465365a6ca4d9c4d15365a6ca136c0d093670bd213a45205367834213bc9b2d3651e694d769ae925ea6cb4d6c22081a10b961de451e83b9060e27543cc8ae2824f230c093866323bd4d8e00b81e2a6c31124097c4d509a204bc1f051b387960f1c2684441864246cc0fa8440a6bf00440f1440d8a621442093c69b024e1d9c3b5886d101610329aec69510d222fc3614437818a10da9adc00103b93fd69a28a3c8ea7411c26b440d8982103421c82c90cc11b16329868c8d831b143a986c09f8b36647fa83f51f894d660ab845aa6af03340dd5355812e094221bc127086d4d4e3348ac0886f0f5434d8436a6a32b9c18c8a3ca69f16a42d38ff2a69b36ec2ad8dc0a69714fc87b534980de42a2928d2510d7d29c60988304855f0abc5385347951a040c5af534594e6040c5755343955a0a7e14f82b713c54d0619186e8855f29e415789bca67f2a140818b3495572aac4ee434d8b960d32457c643115e1b1299ec1210f894cee0d5851490fb4cec530443790fa10da99dc2b313594ce609088c6973313bc2758b98a66f16bc2e950a98246497c85481469d2b39dc74183e71d29497e277812307aa1a5426147c5837a1f140a24fc98a66145a0d2c1a5086d17be7e485ee85370a6c92f40018b46000299ac33d03751fa63f48132a6671a5c18986c2a66336dc31f8db8a65f46c40a2532d81ea06ea835d06b028d4cae39287211f0d4ca63888890a09b0a0464b904d10554c9e2d883bea64b05840ac845aa647051c83586bea64302242b5823ca63b04c4181531b89ee1bba98ccd071bca0fbc6f45317a19a1a2a989c49f031938961f48e24a3d334548f48e36a6234c0c00d807895c338dc5708e1aa013370c7f783e92011354677f8d5107ea3bda64bc5b1192d49ae07a926a838307041b7888aa61f40046dc8da307ca3652800d0011f9e0fb47f2500187d20fcc8004ed18dca1782707c4f3213d2b861f38e2482eb067c0ba49dd93ba2b0a555caef055e27f24eece0f154926be4d782b11da126be4d782b714d5233614c88cd155627741518ae093af0ab44eb5269a27e42e414751cb87c2032c147506d80c24ba2817cda5056e279a758c2b5056e282a6e3c2b5239503463bd88c68003000469580d09b4b06844d3831313dd34ae1dc8b47a3de3a72554c95504d229966848dff07ea37ca4f3c1a116720c4c52b429b85360ad415b829f13cd27664ec8d73042634ca4ecc21f04223ac24abc4e309d229924aacd2b1f11231e0e28b4685330a6415b829f0562270a156caa9055a0ad415b89c890a708b4519480d8a761d12103c061040d1e6634b906d22491d8e0648dc68c97071414ec3ab0ec61b0a046c7670ec22762000c8c70002034493485790b4e167c14e83070b16) (ReplayFast.packedGroup 6 0x1622a1ac5590aaa13cc5c4529d80264a72a19c03b22dd50c612b9054a85f011424b904aa85b00fc05f542b8902338aa14d413284f05b4426941d910a149a020c041209530ee5fc941d17e62e7c2bf8c3aa84b15642aa808f0be21022a11d209191130ee61d8bfaa8435054a039416a83f1a8437354138ab21554a09541d97f22f6c5f9922b17f5505e2aa9416a83715542ab864708794b562aa85570c8e11aca0d92d50879506e2aa871f08d61492a0cc095004942962aa855708de191c852887aa82f1c7c29250a5a14a10f2a0ac5590aaa17ac20054138116100aa08c8012815503e0b6940b25aa149aa06c16d0a4d502e2aa855701c610faa04c403280f1e3443f5405835a134a166c64d0599500e3c183b2a3b709c48ed53ff84ca0cdc1408238a2b317ac2035055808e4152897d12f0aea456277ac3a30d461dc23ccc4ef0f313bc627793329c4301849ff4d4b9de23bd41f78d4a9a2338cc71083ef07ce344497a8e16a80327140378a30a7ff170c1f053fd80e601c44d353fb8d52135a8e9c3cb089644f21a7c34f23a54fbe9f78290a7f345f416d53f79aba35641f28d56a7eb25749f88950a7e70a4414980cb04114fc633481a08caf196c32b877089b31a943b8865b09b14fbe0648252a7db09b49f5c22f023d193e328864f0ee14fa62d3868ea7cf1a7c34e85889643186c59053e586ba433a9f1c69509ce1b0a9f0c6a109ea1b9a9efcc6b20e610128eac1c323a94f763bf8744a7b7184c4ff80aa95a31d0c0c94ab98cf24b224e6c6a109ad14ae242907b275e14aa4e1c9c3157227341538ad0a7b30f749c693d78b7e1dc29ead2f90bb14f4e3c491ec956f08b487349c3956e0afc15489c2956f2adc15589c8a48f410c37f92470e894f4689f938d052940662348481203125364a682bf12b12b66012913d00aa0a52569cad3139e0afc56c53cf8b962b0a95fc4b9257e12c2806d00d204a13fc80c53cd8c4e10ba14ec5cb05393cd679a8aeea79715fc3464eb18b3617642bf9238960f15fc2ec4aff8b6e17624edc9db15fe0afc1598b0693b7276c5054b0994420acc58449db94360ad44ed4aff95fe3ac45c04b039606371c5c253c98afe016a9e3c5750afa189a552c9d515de0af455244378c5610da5e8cae517a22bca9e2c6250e994f0e2fa8626a78315343a6410f817a0662084c10f000a04229dfcb5f169a0afc4fb53bd8b6e1772768c2291da12b362d9925894df29bc56a836915992a861b18aa0842b00ac10a4c49805e31226d8c5fb1b61112635284489f931bfc7e4534f8b464d3a562c62f158911463528450a6971bfc9a5531d8d5a4c72103c5c3040d47661c091d883d7164c0f542278ab2089a284c50902c54eee2d98634a7732364746847d08c63a429dbc5bb0c194ed60d98514a7670f3c9d8c525275f220c4184e1388e6384a9d6d01908e23a7a6d8c5bd1b614eae2d9859f0bb94ea62dd8634a74f10943a44a6794d2299a0a3c073028d343e68783e71a25402e1fa83e9201531560478c54945728ac3f953a5890211a46d953a39c9e397c2378e54a7434e8424384711ef14e867ac84731e9d4e7e9cf8d1f1a4611bc696539fa73e121c2388db2a73f365c2398d8ca73b16cc2cc85dca5cf0f74974932d24a214249735251a5d24cb400d845a9657197c5954a2d86264942514ca2914594e0e079845694530c64514532d8ed616ec097938c9d1f3a3c2378e7892234cb418c8910a3c7204c1a24e2387d2388a25fc86d097d464609c8e4c94bb29749c19118952b09040aa837d06b1141637a814d0a421412516ca95061628b28a8c0ef0cc1377e38f8ddea24b168495e506b871242b258ec01b02c50cfe164833e9633255c2f74a1f89de449246ac04f03e502be50f8761024e02bc8f688d4961f048c83591de943f1d8409380af23da287a504c1cb232102be057911d136f0c841dc47db8a4645423e2c06f0b961a5409187da818f26dc4dc8369141102be0938a49223a0ddc1c280af03422cb40638b390c530aac58740c78c52031c1558a7d05560c4c58e87c505562c5c2a08b19259d02be4d389ef13fa068427781a11b4a26d43bc8a0113c627c48f188bf015d478e404881323c60a048824a49a19e23545245327835a1582524d0cf143d279652489e4936f0d8c1b789b6a047408c2ad9026a23b235450f50d184ee433a58cc4db0c5229f458e8b0f0f8a2c5c2798b1897070e145c14b218c421622524cb21057e29225c1c62521a12cb652382ab14ad26ce15489b2965703e422d4b25834227cc18c89a696332c5458c8437161d2c865908b7095030aac540429d8d2e0c3414e4a05809e4c9a4f2ca0313ca2812590c2ab16412c8e500836f1369292e2a084b694930a9c59149e58552279250fca1f13c5235646a82bf05562c4a50fc9fd055227ca063c0c702422ce2506c9ed09de26924f4ca1f141a27a250fca1f05560a9c5c14a1f964a0afc5954a0d941a0aa450f49ed949227b45c282a7165927b64f6911c94934e7451049a5949629244d482a91349292e53089ad054e292a9cec9ed14214e6e07784aea733238c94784b0a72f05c44df5395832e127c0c84a2b8f5e02a2514ca2b061a28a2996c911061a2432849cf5d21263df21cec0f12659031e58d8a8d16b62ce45b68b45073a06f40a58773018d4e4e3be83aa818f)))) (q (q (q (ReplayFast.packedGroup 6 0x26b415c8a609343268451a82bf147132e60958cb8a53b194c22d4db98d4236e26e3c76b0ec21bba5c2c6790cfe1622584c38322152c0e0d78292956b1e1c55a4ad385722b0a510cad314420af415d8a109443288415c8b8493bf2c0c5848dc713bd2e0681f82949437286c56b82b91701497e15e82bf159d483609584d4a34f39fc23b8e78a34b09b48844fbd84da214a6eac25d1ba93bb602b83c7006a50626eac2810bda4b74004823c99a308b49064cc1a1e600c48d345cd8b9a30fa65cc6a109a92c9e14a89eb80024dda446c4ab0319025e2fb80968fdb160c3f642a1911a0a844f54a0f835e0a52150c2a30542283a4f5c9eb05722c9a4e4cead05023b6a4e3c0b125390c364e4830d138d2f6613792a694e317dc138824e847f0cdc5ec823e812f216c12780970529213e3568a708fdb091446e42c58fda1fe416241ef842618fc13485af0b1a30fc14087ed109e1e443fc81ef0ba60c341614cb584fe4c02658c57f0af217623ebc0e70fad32a60fa8294994b3ef42438f9699431a54271937a990f0c4c277834c95ab15dc2c1868e9427284c4e882bf15a9284e15d82bd14252b4604592a283630e840d881b7073e09e41c58ad1071931ee240930c98e70a0494a4c5f8f4e416461fc2812601305e3a0842e97e31d049f441ed8ffe073c32480e10fba1e2c0f692c497db415421745df8afe15e42ef4be782621ab4842830503ea0cca5dcc391076d2ea62d092748fab0e6c09087d48bc71c043c085e3070210a43a54b7186660c0a58fc38528052c0671091c295fb4f1c2ed4af78aea15fc3474af5812e3bb255ac32315671a8c3774a938a0e115253fd3a1274529f69a98ac68fd32cac609478f8342253c92f8952859b0394166474f8baa175c2c4432b8fd206ea165d1a5015508ee2be85770bb107a63c781f083cf04d41d083a3074a0b2c0f38c5f28960cac5f6823b18e61d3c0f48bb9042209dc6438337163e2ad4172822f18f51d3e0f3944b14fe32d41d28cb10c7e2c6a0f4c1e9065608ec6398bed03ce512c62f82cb07420e9413b8231190e0cdc55a41e9826a084c0f4432b826a2a4c0f38c5f14fe32d4a2593010fda213c09a8c971942079c62f8a7f196a512c980905911420b2c2f68257050632c457d81e718be29fc65a944b26021fcc3d78c3f01460b2c12b8bb9198207ae06a80a883cf0b2c12b8a7f196a0e841d29215194a0f042f5874f17da079c19580d5177209b46438af518e607ac53e432b85960cac1368c8686572bdc0f3874f17da29fc65a813507460e9457a8c7314fa2bf4559832b289d2bf6165874f03ce29fc1ae8cb517da2bd46398a7d074a0e8490a8ca5187e17ac1e0825715fa02a40f58cc095fb0b2c57b81e704ae1e9c3d487df0ff25154a2682c094fb0d745f681b1036e0e9453e4af7826a2a4e1088213177207a63e68cb083cf04d41d1839f03d20a8415281e716e107a61d283a1242a329453f8cb50e9e2fb461f85eb07820b2c12b81e905560a9c06a8bb904da321c57a8c73152622a43d78adf03d6305a56fc02f02d602b2549ca7f196a1d3c1658257074a0e8490a8ca50bd609b464381b1036e0e7c82b82830c2632e4658870f152608c40c88a6e83d30e941d09215194a29fc65a874f17da17ac165825704da321c57a8c7303d2330456f8c6b19721ec4455905695eb0e841d18b9b19a22fc46548cb91892305a0f4caf5059609b464383a5074248546528a7f196a17ac1e0825703d207ae5498cb90c9207aa549ca7f196a0e7c8a687cd045a32c463d863f07522d4a0f4cc87074a0e8490a8ca514fe32d43a78bed187e17ac1e082cb04ae04d40e781b1036e0e8c1cf8c17032200bc070816b18d61e9c3d8878b115607a430882a915252bd653f8cb50b26163465c8cb119a231cc3e68adf874a0e8490a8ca514fe32d43a78bed187e0f041658257026a073c5dc8cc1009631ac3d3878d0f16456407280e109fa32a49098c168e9f09bc165ca7f196a0b2c134825d17ce2fb2165c2cb18f62b7c1d2839f0e9e375256fc13507420e8c1d2839f15be2bd4a2582e5049e0934639858317510b2e9f5945116020aa41d083a527fe093c2c183a3049a007c1708c7314fe32d45888bed04d2443465283c10bca04d40e78cb10b5e0a0c2c68af715fa0b2c4504b0194fe32d49ff8b1117da09a41d2839f0e9e0e7c53f8cb527fe2c445f68269160151461d28a7f196a4ffc5888bed04d22b729ffca7f196a317ca25825d074a2b7253fc3a528a229fc46b8c5f2896096456e4a7fa8a20d740d881b7074a09c413d8c5f28962fb453f8c7317e229f660b819102d629f253fcbed06ba04d41d081b1036e0e8c1d2833727fe2c7c3f682e5109e31eca2a832b182e06440b58a7ea8ab04d4116822f17724a546585453803e004c08a5451990e09e464383a1036206dc1cf9209071a0e2c6268ad0a89f0b9463d544d875231eaa25c1350502317a875c6d921d551260e880890f15511e34092c88887191c2214939927208f2a22c56b20b208f2a21c1ad215d5106341867b0b1150fe1d286330ee150f62db83dc904314cc83147298e5220843bd543b8ca2194c820543982c21c2c1ab54379142444a3e9c5230fa61f6a910c59b0d0d1e6665b922117a5113e22786a5025d1c1e18987988a33058428c453b8a761442381c7030e0e) (ReplayFast.packedGroup 6 0x1f6e1e383cb024604843ed4bc18d2e1f6a4c1c5cb12cd24a626e89409177262c609896489bb136c1e383cb09ba134c0d688bb23661d7c2b044df8f0a158226ec8bb09b6161c2bd85850b02137448b84df210e47e49e6898f09da260a26fc8bb09b6008c1e280170796517426e89290b0a16042bd8587122e22ec01183c5002e0f2c4c18117020640a473c84611ce9137645d84db09be38d426e44df9176136c75d9087279a2f0448a84df12392f062708bc09d7722ec26d91f8917722ec2a084dd89ca137448a48bb9d7622ec2a08ec1122922ee26d93630a8222ec760c4eb09b64d8c274891c9d7715044c185870af616142c084eb122d3a0e316897c9c3f0ee447a4bc189ce262245dc4ef13110b362cb8649059a201c45d8bc09b3b1a8c17f4945804225126c7cfa107ce3eca62fc5570aaa11125cbc7a712931e345d74941a8b20aa249ad347247d24ce1e283cb0a9e12ba154c3c505520f1c97985ee85530f141e385ef28be0f141548d8f07923f4c2bd8017045e08947a88ebb12663e540f190ed04ae09e41368e151fca3bcc01480d518be31aa154c3cb078e0aa41f48ff7078a17bc2bd8581002e1774979822f044a3d7476089331f422504741813708e2245425a8ba91269250615483e9078e0f142f792f30af616042ee822f1eba24cc7d082251d82482449acb97078e00b42bd801703c6095c876826d1c3e3be406a85cc92670d741d488f5101f1e1c1d942a9878e0f142f7857b0b020aa410685dc85530f1c6ce83c50bde0f2c1548225224e304c49a83d512650aa678c82a8863b095c0f142a9878e367469e88d50fca203c1e285ef0af6160400b85dd25e608bc6b781e30b0e008c4a482a90d460bfc4a082df048246a2154c6b1063a0aa44ac4f198b0e0b8c01182dd078e0f142f7857b002e0784893822f078e44ec1f48f191eba0b94760513b878a0f1c9fb8d6f05ca34f2893c01d0b0208941045003896a1d042584bb9895610ba4c8c62b12fd252e3b2875d0dd524fe27f8c3891ab16c446a48f19d2e11c480948eb8eca1d1a3edc96b182626423e5c4db277105360de895d27ea1f4c4a84021804205342a48920865f47b43c3832e8a2307248f5414d91ea0084288814d11d625220a6c90b029a4594477895d129604841cd81bf02960da44a78559018a1e5c3e587db0a822542475c44128bd20262ac8912876f1dac148414d829a24fa0bbc9190a32243a0a6c8ef0a3644ec22082b7014a05941e483cb12fa266c4b38371029a264c28c83b6829b0e6c0628559037e05340bb87cb0f2e048448d45118a8e00821dbc789039a2ee2175c8f1182623ea010c8f5004223dc47f862b0ab2007400b83c7076e240497987790b960d3447c92cf09e6136c47d88e700f20bac1ea935d1b42110410d88ea869b23fc2e588f70c5615641e383cb09d22a8c1ea88fb18260bae47886970736172c3bc801d078a005c1e383c9079626bc4738079069a3bc40909335117e202444882eb0de61c54164851112064e0447e86f911e52a8e1e283c70796400c7e684691ff50ede47f88f70af616041e381cd259e13dc8f588fb224e239c47585dd07aa01cc2e78da0804323d401090cd28c207248f58aa327460f141e585870af61a2425b91e5076e1d844a6946304de31448188294a8c7314414851e58af616141e283c907064792a30d3d322754f362c3857b078a0f2c34484ae95474e8c0e483b10b0e15ec2c283c507920f2c1c18aa30d1212dc8f2c18927992a8e0e491e492eb266c4ba8981132e267448f896b0c561de41cc814f0ab2031437c81c315454e8e9d194610af6437aa30d0cd0af616141e283c927994e8e05e83832745008601088f49c6b008c1e2801707965172010ce350042005c86880be9c6b38d4a2fc57b002e0782a27c3c9079631ba71ac3c5079238d4217894d0c4a25729c0c78306f64e0488c4e35878a1c3c2c38023003a15ec00b83cb26d2045403c8689096e4fd471a945f124f513c493545f8a46254271ace3501aa37029b1c6a1236525362bd936291eb253447a545d822a12c2a2dc4ff1b5d14ee1e483cb0dfe14ea8ddc53d2375516600e801700f1515e1e283cb1d0a3f642398e789d0b0f1c1e5945707ce3fe42388e84a8af40542388e98a01f403c7f0846f203d515605e842ea8a308c48a6544f921200741e2801711d201e40378dad289e36442388d26a89f11b42348d1e9b5b0f141e58d231b5a120c6c651bb82ae46eaa26c3c5078e3fa46c8944b87de3f2aa23cfa307d2360aa0cc915078e0f2c090812327ff258c6098982a747008c00b811b03314e867328e6b09fe399a9bdd26f11c603d483153538cb61152457c5cb038a0c6436088af11961c94414888a82930d8c37b8148a68f0dbc917523fa47e48ba975d2eb03251cee37f944708b5142e3b8850b268d1cc639d87310ee14d1e32b845a96f3015c03e4ad38be617d43b8409181224d5a507ca0f076d26865bc8ad28577268415e82bb13514b16329868e95a72d4c56989fca4932b0415e89f696f32de44f982bd157d2de615d82bf13892dd6311861d0b11288e51182b9170d282e15d8a0a94734d1c52b49ad935a28e2550c77f0ddd2a5e5ba8aa1152e0dbc5bc4aa186c22a82541c577249126f61a783af0ee10a9e4de82a715054a8e07c9074946b06bc3b08292935b)) (q (ReplayFast.packedGroup 6 0xf2c6d78d931b7a11a44a843c9864e2c7a1e3cf4d1eaa0fbc6b343bb9ad20f9c6b9434d87d20fd47af42eb84561772154c55b085d089e298870c82ef0fd477d40238d460c0a010c2eb004214dc011801d0af6005c1138915121e05dc1a68547022e2424979851f00f23a14a26422785d6151c154801d002e01e41dd83c70796304c175853b044e14dc011857b25e61c1c1ff834d022e0f24081840d132623fc28f806f1a4d10361e283c70b964cd42348e7a87ff0084113897107fe23ca1ddc2eb0042089c29b801d002e151c97980790776178c4b7897111e6243c1ffc06f0c850eee154801d002e0bac03c92f30a8e0f1c1e58c130042089c29b8023078a045c1e483bb122a05dc48d851f26690f260118017022e249a1ddc707078a0f1c1e58dad02063a041f48e74869b1c043c083810a964764887874885d70bac11383c707960aa4609891f133625ac335890285d70bac01083ff0a460f241dd840d069a008411383c70796264c154862b182605dc64389648777089c26e85870af614dc34382eb0cd2147428c83bb203d146611384dd0b0e15ec29b868705d619a428e840d084a408a206c3ff05d6147438a8523044e19a43b9834d0ab2161c2bd85370d0e008426e92f307921e5c4c9862b0b9633e435d43c987920f2c28c91bb12450ffe17582270cd224a42ad82eb0b0e15ec29b868700460f1400b83cb023644b21ddc3cb05d6089c33485870af614dc3438023078a005c08d855b22590d3617585870af614dc3438021044e13741e483cb12fa4bcc4c0896d0b9619a428c902112f6156c80642eb8a6e261c47c82bf055625120a6c82d20f5008629b83c707960aa460980210e0e2452010c2eb029a15241e383cb0552304c2c38585066a46ec386822707761dcc37b83990cd2103401088f5073e1e24979834d07fe4d6c3b8869310d2137435f88c9117e1f2444881a723aa2022206c6f7074e0d8c488840d038e0714473440d8cd21dcc26e83ab0e52208c28e88c30f2e4db20a6c14d12410ffe45d8e8312850eee1e383cb0776304c15443bb85d6053449691bb066a25d4481414d844e0bac0a683ff07761de44cd43ff87920f2c37986f9081a265a1ddc2eb029a2604175814d13360bac0a689030ab2089c175814d12660e64315814b037e031451d87db123d05361b4822705d61dcc37b814b0a6e053448542eb8a760e64113853711fa155437c814f11ee0bac1dd88fb11f2261c0df80c50ef218aca0c8a3a877723f417585470a3e4bcc0b285370b0e15ec34687c285d70bac154c53709ba007400b84fb05510bae1cc88fd0df223dc9798547029e15543878227003a005c1e383cb0976304c03c83bb0e0e0bac33383ff11d11c1e113853711f2261c4b1866b8ef2172c38342eb803a005c03c839909ba199c47688ff069a0bac4d785cb11ea1a5c1af864a8ccf03140e1806f0c86259c09083132362287a321c3c5078e0f2c2e593351b2611a46d743ff878a0f24312945487774bcc2aa82270a6e13741dd89151236243447288e70ef218ac3ad80c50b96215c4588aa30d762da432183d70cd6199c15b83ff210523de48082270a6e249447b908709f6244c4be84bb0ef2172c3838960920323f41138537003a0f141e389770a3e151c4be92f30b964cd47f491cd1d0923ee1138537078e0f2c47d48fd844e264c3bc8537130a0f1c1e5854711fa4bcc4bd85cb15460f544c58c1312ca1c1c48c48fb8d2a1a5c9ff48bb8c5618bc4a34797878e0f2c34a86971175089e29b89890b0e15ec97982270d0e26743cb8995237624ac29185310f87008c1e28017078e4d0c08b94568f2f089c4ce85870af614dc34392f3131200741e283c70796147448e87972686515c8e68f0112011e5e26e801d002e156c154422792fe151c29d92f31332264400e8017078e0f2c113807912d2304c71a4227923a00741e28017078e240403c806f044e1e3e6c88d9f07ce36f2113c90103860314090839b0a7626542aa85371312137428f892b0bc625cc0a782270f2e13fc3e18b6f1b5914de47d897f11f6240448e878f0a6e265400e8017078e0f243c08543129e263c03c806f07aa366c6cc46bf89ba1afc3608697130523ee2c28581129a1e3c2bd85870f02150c4a78917131a172ca2c878f0f02150c4a792f30a6e0f2447d8ebb00de369a4a7c3c7079613cca0285608aa3154425b494d929a242a154c079055114de29b944e929b23bc70f894e8f1f1e3c4ae4933878e0f2c34a8bc090d30c1c1dc478f929a161c2bd868912161e3c47a8023078a005c1e593d3022a292a3c7c1a1063213744a085870af61a2427989530fa2248449987c310d21e3a499c4dd078a0f2c2a28933096e13cc07e895302464b62486c5870af616142c083c707961a5434b8917182624323d9c7b301b538d61e283c7079638d475d83d51d82366c77c806f11fe3bcc4804ef9878a0f1c1e5891d12363bce2e5933509fe3fea6cdc3c70796367c27f8d9a9d83137447e899312321f144ca4ebb8b0e15ec2c283c50b020f1c1e58917131e23ec4c6898b00de172ca2d93349c6b161c2bd85850b020f2471a83d5122e263c47d898d00de172c6d34e35878a0f1c1e48fc49c3f01bc0e184dd21520c1c18c8e1e92f30c640e0417787920f2c0bb4961878e0f2c4b08c1312f10bae1e383cb05d5) (ReplayFast.packedGroup 6 0x3e9c1348e069c0b3e6c1348e049be7359479d83e91e7931766848df307d237d25f4cbe904b63172742ce851d1a3f0435b8fb29d1b1ad435c8fb69bd3341c6f183f51bd136b6702825b1dc5369e705825b1dd5368e703825b1dc92da66d68da716d20fd47464d4d9a9a3e641f58f8e9a9b0f941f88fa49a9745040864aafa0122abc6ca83e71b4505de6a58ebb02ee353275dc3e707d2353a332c6651c15234e5b4826911a6382a5b4cb691f7d309648486e896070ec467c8b02804300846128f8e9d1f0ec41d981af22e53a3612e8eea9d0b3d2c7a386b31e853a0e3a487651d0317144764e7581f6131c3574e35a2c2078a70fceeb04ba3efa6dccaa3164936b66c3825d1a91369e771825d1f35366e6c382691a15320e6418ee898c718cc6314d999a92096c6854cf98b464a4a650c575041126a65e0862690fb47bc20d42b593520ad443e4a619a3a04ec6c049a993520adc5304c9d826e39a264bcd6523223d0a643c1e5026a45f417d8ad30b11320e12d8e08921b006c4864c7b836a06bc0ca40958eca1d74374405d812a01748d74c638ed61d8400081270be64ddc00b86e891e72c9c14a87610ece049c3198017274d237e3b388b10e910a262cc85f70511017604a88df030201744794c259f4a0fd46bd46658cca3812144c627074a0a242dc8c2485af0b5c2c44c258bb22f0648488ee970b0bcc4ca4b7590024a425b7c64f0b112da61fa8f9a96c712943454b6187661e1c2ec4b3b81da0092590c5a5092a4b12583c9f7134e040c4da4ad98efe2b36476874495731c0c4c94a478342318c5234aab8e664be2551c2b3056e2d4a549c29500a24aea4f4c9ed09c627a2525c90321fd28ee01183030b6a17624c7c1cf131d28a67b9816d1bf1287e017808b0bd6468a50dc601121e1762505c8a12135270e11890e681cf039c44b49af8f1a21748ac800d087d26b647384d2933b243c4b9499b803e24424ccc079003624424cbd215240249c24cad17d05b9143e28789938bfa103a4c8c7250c25145e3818516931f17ac1e085930c8e428484d498d81c6223e0b6802f12a21ee4086457391c6454c85f44438b2617ac1e084ff0c8e223c2b9884b10c6110a0aec15d02b200920f5c02903d5262e6c083e91f41262619291a8889f0f7422792708497092c0ae91630525261e1a388e2930b1e042a38560930709bc92b49818942236a4bfc179037525f626a812b023525ee4bd897d1d22120473a497d88d211ac73f497b9d1e3a6a4bbc6a3268125d658386868c13195c304497392121baa4b8c17920bd25be02f83e092db1cac39a8619223e16224b5c78509ee507a4b4c25725ed259e2bf85790bb925961379193254d258e13790e292c32d3c1ea8b4a8937126c46d42758b4209d24aec0112369256602184ab233d254e24f930292a31e3442e8c82929f167c11290c2929b41ec41687ff01c219247dd859720f624cc4198313249d251e01b8114928b16e42ee4943a4e6103a13ac5f70e7e09d43134443a2b2003422149418cea15bc82b49358b2200cc1e74933a0f600cc61245df8bbe48e2498c57703c524b62bc81e28b0b0e843c087010b75070e0e18584925715248fc49298c32187c4844927a12a489a492c0e308e20f623cac59709021c7c3ca887a89a3134409584d2901b1bfc40649238d421baa490c5a12711247e2cd868e8e171664313405f80be4b920b0c1610e16480422c83568d4b105c0c944d189a2470c35282dc858b096c1629300923b219445447b38ed61d843744585818a048c03785850f65246e29784f30ac206b40a04045808a03bc24b811a9233166c36990710c9e17fc2c442eb8b720baa48bc26d20a916ee2dd93d6907316c40278281077e20e464b4017802e2e1248ac01716e9244e00b8b209223005c8de47ed802e1fb23a7c0170e9d243e00b94408e07005c381490d802e2b62485c0172311242600b93e69207005c59d4901802e462a47fc01726cd23f600b92ec91f7005c90248f9802e46b247bc017230d23d600b8b6091e7005c85548f1802e440a46ec01711b923be00b90c88337005c0cd48ed802e42c2420c017108123a600b904491cf005c8234025802e00922c4c0170b11239638f8612867722b43de833a881b11dc20648d9874e24d245dc37f22b906c662681b0916b1de4650444f8afe113a458c59b1599130e55584c28e2b1a9438a489189ea36e2404c65b15251f6e2cb8c7a8f97088c89747c98d3a2ae23e2c01722791f0e2dd92e6834b138c0d247b789ca4d723cbc3a71451130e2fd84c28c970c6432542b184ae0ac238ac57f26c1034618c80d08e0f096445a46f98ca63272379c39b0f6d1afe3c0916a8d7700c420e4693864e203a341c761231d199e42784fa8c8713bc3e245e38dfe1d222e7c2ff05fa1d7ca21458782aa0e340cc458587aa46122c0c32700fd15ee262913e8a771b2436a87708a6f120c2388f728a331dac3b086e689bb3a3446c87cb11e1103623d84651fb10ffe23b847508c23f7a1e5c36916ad0a8615089c2878b2d8c1b78a8a8577286c92f8a0b139501ee15d89ac804300846bc83ef1f3100861f483e71b09007600b867b0d06461a00bc01712b20afc47740178796005c00e820d00f615ec2c089590bba13744a0802111de13e42e780710ab60f121e5c8f500424da449843c5878a))) (q (q (ReplayFast.packedGroup 6 0x95c82a812705260324a1683ae8a9f095c82a81c904b601741c9854f235208d40fc85e905260324a16887d155117a60938631002e1eca2a7c05d04ae0e4c0e4825b04420a4409386330c62005c7f142658e1216220e4c05d04ae2d1c1328379039200e4111899a8393095c5a382650a2201741bc9055124e110412d83af168e095c02e826506f2249c82a8511219a072412d8221067a266c30580130086094c0c9857d15060f8455782690a9e099c6814265968e09941dc43afa05e2aa2132c25720aa2d1c12d83a500ba0ebc19381270102099432790e506f6257a132cb4700ba0e9412b8327024e088414a80c9069e33141d78fbd20aa096c132826915c22aba269c3a50b7642e2132cb4700ba0e9412b8327024e088414a80c9137a0d3c0408cc5075e3ef482a844104b6134c5708aaf190609942f4825720aa0e9402e8127052a03241a78ae11a06164c22f827f193a005401384f30ab612dc688865708ba13f438f852510fe22143ef8833079e376c68692951c31340e7138e1d07d2345a64ec257024e0a540dc805d067a078c4cd89110aea15e41a38e7489a7017412b8127052a03241a781b9074a43f48bb811901de15d42bc86af15c213cc2694c839ba6340c1fa8dcc98c712345e6499b83c615dc000899b04a5305e0e58192924f249c8764a7f92f64e7c09b8a7e97d311c42438e2a97c337346eb846f1b9d2f662a6842e970b2e1424184851eb12e167a984871f0d2da62408e5884b7017412b85a3168e2ca447a8c63052606bc857873d21da096a594c5a3249a2ca247ac221064e049c148425b84ae01742d181e300262ca400a801108824ddc31393c305220a4c2c192c7036a06bc16e91eb205e0d6c344839111ea099c12d4b2999f20dec42d425b9c06096c7704b27890e12147f04b0388fa11fc23c8fec95c316ec1f04aa3954639ec69483e91d0d2a8e55183f507ce3482551cd1f07de39ca549c6ab0d4e1622531c6330c62243c28c45fd8bfa1dc2519cac92575257e8868c16924f15dc96648d38d961b5c3b846e38c92249a330c3470cc1199604b82908b0b17dc2c44133803e04ca195c0fb0f8903ce0dd84fb065604cc07984b684cf099c4fb82b716bd099e9f88b6d056e2802132cb07056e28e212cc7330e7a1dc20efc6d10dc61dc202ec25700ba09640ef82650b3e42ec859801312be09442be85dc84cb095c02e8a3303be096412b805d21b609945b488d317b215dc85941df84ae017408f825700ba19940ef826704b21612332c05d14c6099c12c825700ba161686d90e311a5099e12b805d0b0a099c0efc03903be0004891891084cf1614133825904ae017486d8665155e42cc2ba800100b7016c14a458580ba298c132c25904ae017486d90e30cc9096612b915500bb095c82a805d04b22a8c2cf92f703c600441328e051526366a132c2570b0a017412c895f1546167c0f18013049a0e8412885ff0afa4cf497b905504ce099470d8d1507e641847174aa3954600e42c2805d04ae09644af81e30aee41f41284aa384b2017412b905511a61996133826523d109662c2805d04ae41542d181e30022004c01c91db0cca09645f48dad1b320fa41f98da31546320a12cc05d0b0a095c2d181e30026476c33280390022415412c826517c2341c6f183e907e637946f38aa38b6e4ba4479cce520c217d44d446658b0a095c2d181e30026476c01c805d20aa19946d68d9907ea369a332c58504ae168c0f1801323b600e402e905504b209946f4458580ba095c82a88f30b0a3814332859f25ee078c6cd8011152744541f48e068ccb23cc02e825720aa16147028a930072078c2ba860d1c0e0f9c33282691f7d2a4e2c2805d11e6095c82a88d391a6366a2c2caa304ae168c0f18011044a44542c28e8f007223cc82a8a931be52a8e2c282570b46078c01c823503f20044479905512ab0f840104585844208bc12b85a303c600e400888f320aa008497483e10522025c2c293c691e7017412b905504ce09944aa8e1b11e6167c97b81e31a2a004488a8e2491e70994133805d12aa38dc479825720aa2a8c11a803903c615d43068ae0954701744aa826704ca095c82a8e1b044636a24aac95504ae168c0f18011044a44544798e8f0072099402e905518ba2a4e5328295164e1d843b381270c6618c400b936a94cb06e451d887c92ab23cc12b85a303c600e4132805d20aa318c4aa8aa314ca0ea44f94955a8062c0a479c26504ce017412b9055045e08b48f482570b46078c008822d044208bc132825900ba255431892e926320a2c479495584ae168c0f1801504420e9414a8291036a06bc67c80970e0244644c2855d170a1dc202ec25721be313492b85770b3e017495389551bc22a4c64e8e1f219e2ca435a8fc304ba3bba64ec25904ce376477f4a93901e0a6a4aac25721be15dc02e92a70b3e313482a822d16d209641338d508af73884010405d84ae437c0008a9304ae437c00092fb007e02fc82a8c4d0aea167c4aa8c9d22160e9492b92ff16d2008453381f5050e0174213857b096e21f453f89da993b0884116829500b600824aac26704ae437c00089551527088c549495584ae437c00092fb007e02fc64e910b0b3e313482a92ff03ea21f44aa4c9d84ae437c000859f0aea313482a8221045a0a5402d8aae94c3298409f8c9c9c0f) (ReplayFast.packedGroup 6 0x1fee3fd82c09e9b3d3484947b78ef21eda552c00115493f662d08ad30e56189a7e9c6251b323f2e3958e770ee13f1e39686ff132610ba7e2d26b05be0d4413e45d1834217449e74fa1960e0af451c4ee18efe1ba275cceb91f423b827e1c6550d1d17f65a68a55062a2b022fcc5f90bf90b5616a83049ebf264c9778ef49eab49245af4b1b8c4a1cc673b873090fb21f45188abf063206821b8c7c911e2378a1b5c37106d62d5a558c78723d90a961518ac3138a0aac55842a3854a0a8c15e8b1a854b27f415289e289b3452426c4f4d9e9a3d541f28f5e9e9b0fac1f88f4c9f433ae4970848320493d863bf8c249eb31dfc3a44d078746341a716ce2d02d63a4a4a6c48712993d5e392817127b53c663b2875d0dcd3bfe77f92149e03206c4554effa87249c277dc54109713be623490129bc71dfc6f14ef38af2189a777c8f105293ba679e8f4707ce3cea770cff1090a3fa2572ca93120529ce10385c324d125b6415905318710da65398af306d22b92227c57f089d18be30f896c87f318bc1fc473b8df61cea161c001058527ae4f59384964f11fc5934d5184ee3542493c273124d1fb62bb87ec9ceb00c4941428380020a0a160c00105810b1e00082c69123010c73a408184de0202125c27119f10326064824a836348240d8412b82562242760c3470af209b42bb938f04a504d60f28134915f13bc45741e9839e07a23e9c1bd0fa51cee3b2873a981f0004607453f8a7e491a75dc48d17b939de000936485af056416b4de988ea37a2581ce771606469a73bcfe11fce121473b440b88164afa75accff217d37a623d8de89d1f455c00890649d1b23a41804e75a56a4a32486c46d121a3f7a394c7730e5138de1bf88e3200538be1f68f4c9c573d446b783e91eb9389e80383e91b81389600b86ea85af0b5c1ac4e2398d627fc84d4e1f9e8e087c6b242c585020b12228c2d908a20b6a708c77724ba222a16bc24905ae0d5a1e5c3cb167d239e47384d49c0f09bc87893e891eb44b447a913712f529be46c8a6e95431a845504e05a6a206826f2d1970469133e267877096bb2bcc5ae8ae69bc724246d4872b0ee1376e1a592da9a57193c91c4b5d86de29ca5a3c7670e9504d609a911e965335e479d81371cc12c06236898c94ff06cc05088e894cb2a241b68a9086cb0d9454449eb86be0dac543496986b205644ca8354927b0b7498544d989b24fec2c4487d90fa0682354c6a90b8921f618d831714a1114e22990628e8700f498245db8aea15fc3434511a22a0f7400884f52095093e2ff824e856b01340258eb4855b17fc3b8429f9f36361c1fa8fbe8533257c0bb8263155d049e580884e80c7421487f405d80c6242a000c25700ba0004093829f05320ab42ed887d1a560c8c9ce851084d313e427b8268853f00044b4887d024e01749048001044a095c9f58599053e0e94148828f067a23746f1876b0ec21d9c4f581af0e7e1d0c85786eb056a31340c984f913b6236c53f865f127921f612b805d024e2ca45a34269882a157c7e4938283b32a4c180409b81360762093c001024e095c08f4127800208bc1dc8ddb053e0004112825700ba049c2eb92f703c641540088013222a09a443e8a65235236741a38b5c8c2f122c46d434f874a0a54148861701920d3a6edc05d0002376c0934d91890a3642093c001045e049a6dcca930609049e12b8127053e000402e92f7044a0a540658db90882379482a902f222a09a26dcc00104ae4bdc14f8127044a0a540658e05222a36e482a82689c0b095c00092f7044a379402e4933890e24ca0e4c64f03912bf630185888bb72bf439e89d7073e176c57e4aab8b32369a2edcaab0bb537ce2cf90b28d871de436147058b361cbc9ea426586b61c141324de996063a6a6f3c59f22ed379697f90ec9bc7166467293c70e7a1ccc9ea4de18ed61d843754ddb8bae43b2384c7050e121d3a6ecc59f21d9373e95190849b5b4b2c4774da38e0a0d6a62ec7651b4509a662e82691eae35d41f48f609b5324243734da795a6189a6d1c6031525366e2d08a830c4d366630f861915253546953857721d904ce00c81329a2f421489f4d0f8cae445a498cd0f13290936126824f002624c2000c001053f0a7c96849778f0e25da68ac05f07c5344668881e30022005493b83e09a2315d42bc92af07c1343e17d82f3046934368448fdc9a0f2a4c3b84cc58eca0d2c180451180ba095c28887830e6601661d28291052601644cd4511a78e27ac9f942b180321442000c0010561257e4af8d0f07ea388a64ec7b305292aa60ed81dd002232824eec425259d26f614383049337447c104495f9c2238641f78d0c89a34224268490d890625ea47ac97b090e44b22f4c1af036a496a2a7c5f50e0a1622288c0111219133e8bf86a90b110ebe00d909686f327cc4d3830b13dd099e2c1825284bb0fd41f78fc71fa211ac7e540f38abe156c27980f284b713ec2af84cf0375072632b84b68003017412b825b0392153c0009055168e110447a851106f2433411a81f9075e095c0938293037206d482a805d007e49ec87681890f8a15e416d902f01f6097413391d324d217a212ecee104ba3e322f4c17704ba2aba2a7c0390446277414840018392096c02e82570a9e110447a823503f2257c8f581ab035e0a4c00087b311e217a487a839092bf)) (q (ReplayFast.packedGroup 6 0x5d63c0817488a71d746ed41c389ca070a0adc15b08a50f1e3c283c6851717ec145450f813a143a079c4f901e5286e2cd8a1a92631d7c4984e0784ee381a288c5b70a211c1639c870491bf1d8446f444388d6110a4bac59b12e925c60d58970961f139c5874ddb8ece376a88dc8ad0ce1057e8a986ff02be216a537ca6f0af2446a549c0ed24fd28d61d98a35076129fe5498a7ea23337c40b8816f1b91440614a8665036a4462088c089083a440411e40a1814204428abcfdb02a64e52088c113022200927fbc2dd1fee0b6a71ac5a31c692ab60008aad15dd37c67268f4502da37c28a8ca4713ce0aac6d24a7f94fe0c024f5ce770cca0a6a2f1ce7705220a6a1b2c9eb167e0d9457345338f0214cc2f14f3580023cd2145c28b26a945260fa931c80bb40c4819805d032d43663e288f1052507fe0b981ff0ed6240a3b6c75f0ed9414608a801f1d193e562a7835899ff33fc86c4e0d9aee359c2378d6c85fb0bfc17e875f264d0b5e16e82d705b5280e8288f66862f3e1c7bd86b31f050c4618b83111405363e021930495b72a2418c8a26950338345a940a182a602824b4c5f50742416c4b483a305e62b4a511c2bf1501284e5098a2315b529be90b815714dd3536210802691f307dc47c4233846601fa013c027229201fa633cd4d1b1e3e52618c015186215fc6334da391ba0a3c0da8da2a29308b401346678cce0cb20c1c18302f62b228a0c03709f2046a7f6c4851fd9447e34b8121264540661d082d89ab3090c87a435386a60f2a59bd13918852a5e34b8b36804f09e4013418587ce3562013c0270b32433c0c285e1273a25143c286e5084a15840d7829505411176257911f08b908e62409446830b08bc01340c7952e0662013ca492282189401380c7084a48dc0874027a28209fc12b8335048210a43119019246e0784010895f02ee2a8c0138089047205ac88080ac818f433c1e580c7004206148a3d3d101960f7a8a0d14108524674138918ca2831894867862304e24064010822103aa0f2c89ec8dd22be43d2063c0c714cd44ee89284b69d9b36f41088ecca27340647108575239544de5f3832ca25f13cc8e0512d835e1582803c181200d1a0e147868305210d6e11785e08693153c1a482d306b5449e2cc897b0bb1448e395873527a9447e9cd84b8a20705b40b88e6ca1eb1f141474d458426087c6a24da989f236a25f0d39f01aa2f82864c1cb0a92472283cc0ef21f940862a481989b531e146d44a97823603ac0cb40b7816e00921a9c03d26f24a64075835294df446c90b857f0a2d0bd681582f526ad031e54b8a6f14260af406350199c4223749e4828ea02b010c6288fe8a01f010c8cf43c5878a0f2c1aa88f49fdb12047304f9d9ce2120c7ce4db9a46a43f40748304876f2a0c6dc832c86570a3c0da81b9065506460da81af03210b561db82d4869306cc1a483049fd30a4446e828f0ed61d9c3e280ed22a123667ed811b11d203b418242d591ba0a3c0dc82d50f890f2e46c83cb245d2a7654e877083773ad4471418589ee0cca0bec18502fa06ea7edc01324852a7609a86348c43188454cc8ed0e91197632e91c693772a7454c82bf1375387637f93529b9b44c470e8dcd07ea3a64719c16b1c653e5e27b83de9df30afc4e54c8382de05c46414e1d9b063e5c1fa8fb8881b406470e43ff87fe103270ecfdb08d63fc26c6d0251fd211bc80a4cffa74a36342358d968cb741e482043ff87fe196c2408e1c8cb70ffc77c8fe686ab33fc5958354881b403c2068fed08c6405a1aac35506a6196c9924ca5994a39aa805c1570a253f467e88b2a9faf0fd48104fd199fe238a3b6c7650ed61db42674e1d88d63f5a709c5bb0b110d8655e8a6d06c22afa21ac43520163f441f78ff094fb29f40d04be197c22fa65f48e131c393b9e2f685eb1dcd42ee06a93dea167129491c4fa787d23e9a83fc033005a347249dc93b0c252a9e00a8aa69c5f03b496d43c78d424c6a1ddd07f1bf50d361e3834d0775142e263850a9c5738bc715439d803603341ce50b18e5e14ea79dcf3b1aca0fd47a350aba6563e343918f84970b1ebc0554b69882e3d9a591cb2313e52c465c28e4f16d2397a156cb11055a4b323cbc7971511263e2d7898ea15300c467a50a18bda33d253fc1b914fd42562378d7ea1271c041c55007822205e402f8024973719f4342858885c30b845cd920c816302dc05889029c5f401c7178d669317262c7ca508b807e4192829c59d24390c3e187921082c7006c0b150519ed61acc7b750478772275a822c41f259d40be052895ea02738848094d8b87ee362a5dcc4ad17710c3618689cea05313fc4b65023a5f21622809d31d07ba4bc42df8302a01b45b42c445098032006c284805e82c700640b1902aa0132a4c17f4677805a00cc68d45ff8bf617fc83846718cee159c338430f861e29441848a4c861f0c541878b30923f1b4c36388ef0c9e247a803c3f307ca35a2801c4211ae93fee6b8871f1ae93fde07a83589fc71e1c89c43c5878a2d326f4cde916053bce2c18ef29f2711b47c94e118cd23842740d3dd1c2f4b2c74042f185e20d240dd4dcd9fc6385c0b78dcc9fc705c40b58e789fc31cd43958d06830f061c8454c5d8ed631724bdc575228d243616f905125b523d647a897b090a24327efc7850f021a2a559c7851565) (q (ReplayFast.packedGroup 6 0x238c609845085eb166c36c849d01e64882179c7710a7645a214bc057212d07262529302836f010c8d941b18086488a058c0b120660c0a0c3c6a3016240cc011417f94aa068418c8b4c82a71d7c47540f38e6e1cb43279022819736541088ebe813345f42d38b6e8123024404c838920a9026604c854b0846066205cc74d0e9645f42d388ec812302440d8854b0e9a02640cc810f24ad02460798387071206c404c90870f02152c04884f909ee1b743a2880d26a614fa048c0f3070e0e041c481b10132421c2af87810a960cb419983a301721d140658091085d032e28786a4817303cc0d88099210e157c2a580cb0172064c217815302ae4bba05cc387065a0e8c1998381071206c4843855f0f02152c048c17f017202cc04840cb81e60e1c19683a30e5e0e041c481b101321e04843854b0ee20bcc35582f90d5a13ec2468b9b036e10bc30180b90166061c48580cb245906de1c38333065a0e2404c90870abe152c20b8193036a2992048c8e9036e49ec9658a5f0e8a0ab404841b783ea0bd2048c3050522114c00d809081e70e2404c90870abe152c0e480f30326131c0db82971bb20d3214bc55f146506de4b7857521bd03ce1c383890362421c3c0854b036e03cc4eb82970db2175c2ea86cd1b590a5e8dd8e77216103ce1c3838913ae05fc0ab8153036e06d41c3838903621e042a5842f01e6103c97791930afa15dc2c185f90d1a383c3578297053507261c3838903621e04843854b039206dc0a9815702fe10bc079840f25de464c2bb90b10e0a43fc7029013250a0a620e4c387071206c404c90870abe152c0c981c921821e0493d85518e8a46ec37e86fb0e9d131e0d887810a961da493d87448393000470241b1898e02642a590870712168c0d884210f02154473b85830afe26a439e81c909f5154626380990a96421c1c485a303c60054210873f082a4d2c897845b098e0e24210873f070e02642a585510a7f23d44ed44c78132152c214819881332fb420a8bed013203ce3c09271215a41ac1c0910c81332fb42a590cd01322d1c20b903104fa0a4c14d4099898e410c86680f317da1e04843854b071239dc14d83a5052614fc3b880990e8a1b248b9453f852602644c944c781e61e042a5853f098e42b229fd21322521bec3a244c7871243343c090870dfe14fc2639018a36b4ebc1e740f397da421c3c0854b094612948da8389070e05ec8de87450ed2464c00c809901e6299498f51bd882a2fb28dac54b082a1d325f6cbed0712421c2a591bd017a46d28dec62517d946ee04a8744a2f7404c6094beda10e152c8bd8bed23c246d25f6d17b0a9648245f6517b8a960624214917aa36b1d3493c842ea0df1b74887441d883a27fc5ea4d4b88be445c1ff4a7b82e20aba53cc037262129de2bc8575262929d68449201239d09a61348ce4944b209c1d542af855e2892535c82d079d26c635191aa90ef19240708d4a90d7208c3e3812309ca47520a3c12309ca051a157c2af13611bd6809937e855f0abc53d8a79057e29dc0e682bd23d629aa157ca79055e29dc15f89b0855f07343c490af14f226c4157866b064229d20d1c6950dea10ec8f3886b10da21dc44981a320dd46ce2479222a36341a4252931684cf0b6416d801f04cd46be249922285ff0bfc32a85889c4b1dfc49486191c49431673b89a8a17b139486249398b6224e25a3c761168d2f062cc8bc119c9246e2978447123615843b2933a85e71dc417993f89fff1c9430a4da18db225d22a9c553033133fe26286a88b5b16b49c58ffe95f30fcc1f28da0881b19ac57c425d99fe0974206502b8abe40ac07946078c0e42f2703ce07043e084c69a50b38aa61d32716c49f094610ba105c77105ee082a704cc5d060937467048dd11c5938267348e0902da3ec23fdd24505021fec3f1473d8e7a1ccc85951ad89e62caa259c4b3083e12d228bcfc9278e145a6dec8f50ab61372304c63f1b7913262648608a34f05ac70d51a398b23afa49cc281009e24e22d6c5ad0b623b2a70bc74514be385a5ecc54d23262f628cec5af03e546468c88a40a32720344c98744a3234d1455145df8db2177a8c7c6d91d611d1e3b087670e8d46362dd83e2a3170884137828e859b0b9416651898bda19ba8c3ce411d8e11c475e47e98fd242128c2d3f115e524b600a892c9f27120c7c9406180c2009231ac63511dd3d4e7a985371cb1424e3a290930e9945fe36c85e0a2fb15d49e54f5991da3d628b9d19b081d45ae11a9163a27e008285ecdc304223b3a337c5930cdd3f6634093c096bb00b41e790bd00e90dae1b58b5c92871d7c3b28b5509561d1a04ec0f7013914363b2875d1fb1027604e850d128519b62c7866ca2c305b4296466d8d6619b231bc6372651457628483e29d9b00fc0f04d3f9dee022470d4ca99d9a087c1098d3e8897007c22588e689a3470c2684a659cee32a414d436b86d62992859c619099d406673b829b074a1dc2485c025121602fa4cad0191329384e5698e128e631cc447a4fad82f60452269c4d305293d3e2368f4e9f53005c484943e9f4700f408d40a1a0620282703cd8504223ada386c54f0e1936367d88fa307d63ee256dcadb034110362068d8c96033ec47d68e091f522c04734490b921603ea6f4ce0724ad25c60db89709bab084c6ea4ddb89b637a22fdc6d92165) (ReplayFast.packedGroup 6 0xfac1f38e971cfe1084211841f08220f447508dd71d363a2c748858d0c7e426c2f5894992922282523c00115de1f3474f863f232e3a82509c25704f609c411282791bae39247218e7101aa022416349cd89ee27324a9c3af12a5271e0da81af03250e7e1c58391073e09624b8d085190e4c724a7c199055d250e252811901222f1a33dc76720824bba226c6df0baa2a643fc435383a6494a16ac25d13b50626116910a81d70b540c490cf01d50cbe11085e281d703ac79a40b381660b560758aa721f903ae13b90cf254a02c4075822103ae09bc13d803d223a462c80a82d511ba0a443b180bd036a12ac81b867b089a4bbc532412b807a06d44b840eba23a02f413780b103ae09ec13b803d21fa04644e380eb0256250c9e0867d20d212b446e844b230244fc1a6412b938e03ac058811903ae09bc13b803d0256253c7f49069095a0cba095c423025503ae058811921fa03ac07780e912ba514c137827f03ae09dc12b803d229e08c47f488dd052241a4255867d089a1124977900106a63cfc6c68ed720523d024e3c0b1023209bc8d4827b04ee00f487f89c71fb246dc8d490ff02320d4c27c8aaa938f075c4a785d51fd21fb4487432f8162046487e80e904de09dc1a981d70256253c46e828f148e15fc22490b88163453413d82770162271c0c5874d065e0ca4187899314250cbe197910a938f3b34058857521ce419c8a6826f04f609dc08c895d04124f044e3807f06520c3c09549c78d060a92058c277219e439c833914d04de09ec13b803d15e602c443e89c7017a48d482849c780fe054c05e812b86a63cea058caf320ce453413b86ed0d463b844e3849f025602c46dc49c7807a467c4e38e8c95e7453413d827706664a9457993c102552bce19986a3017a36e2095d0e720ce01fc1378277017a43f41a9812b14e60082576c3f51e4d2ba619683330442236254dccb121c926e654d8a2313712aae2118a6694cb43f419680e91c11291e7a18d6507da3cf2519c75f0eca1dac1794a0b8946236a4ebc3a5073e44724c9d0ab1e963d1438f8f4887430e840d581b502aa363a4adc031252d242e24188eb80662e92474c5a122451fe62cc93c70ff217623b7c76f0ec21dac555484f89a211621b3cae913aa2b8c577843715d90d7e1b38b5715e60d7c5a443678e1e2f441b3836d167d1ff684d808b21dd1fe636f86cd15551f2e7ee8ff308e639f23d0c0eb1f591da62fb8af504a51c1e8d38e7c8d4b1274347467382ba44422a5cedf14d904ce0998af4898f387c10e821b1b0910ae3238672844f15fc2be8985044e1582020c5a50942010220cd07b223620ca1d8c42504f90da6112894486af16dc1a7c59b24b10b0623c816f021108ae2d093c326ee234c6cd4215806e41220c7c22b00fd02a60c780a904ae09e413b826d1e7237bc76a85ed042a358c01480d524621e9c3d89059115630fc98082831d5209fc3b48f36842b063c05482791e7209b476a85ed04ee37bc2a58f070f9a3cdc0f782831d5222843e59059196902a60c790551e2e02a46f7803f1bb23cdc10a8d6307ce45bc78f4215831e415478b80a91bde37641fa8f368153415478b818f0a963c1c01882c125ee167c08f8de7044a358c0f18e4b1d52004c0008e7701aa08541f987a11e621eac054923101163b54790860104a240241a78da48583415478b8f3705820fd46b142c19e6e415478b92850aea0f9c3068f1e831f063c2a58f0f058200041d883b32216500c0d5875d06ae0da2160c18f1e1e152c783800112b5063e1608def04de106479b908b044a152c7838ed51d520a040c7880f146a173c523418f858237bc20c8f37211609bc112859f0f9a3c3c01f911d1ac6152c78383a91fd2063c72544199e1e152c78382c11bde0ea41378ed5189a3ce431f841908563c5c1fa83e71ac63c7c8a791391d520a04589442b858237bc6268f390c7e152c78382c11bde106478783a9189a3ce42158f330e9a1c945c344198762203c1d981ad0ebe0c044f342c18582358c78787cd1e6e095c20c8f1707ce0a5c78f44198f9a3cdc46d84210822107c79c8f211e66163431f85eb0116426c45088a90f1a1ebc5d78adf1e56125c72542c78752086c025870705021feca2287f68583213c1388f390052095c1638f1707ea3cdc2cf8f0f0a963c1c1d4821b01aa0fa43528f1f0b6e176434984190f521fe4160827f223910660558c6b02e23c842098f32858f03540148f0f0a963c1c87382c71e6e089475484190f421eac0558c6b02e2131a20cc04b04360354014821500ea392c09f905309463cc2163c54b1e0e0ea410d80d5005218fc7ab82c71e661ff43d78c6b08323c82427c0a3109e3c5c210827c909f095c76a802901aa48c43d487f91e1e152c78383f51e6e086c1d4870705823aa413f8769844a3a3a352c3e90bba16dc78f454b8a961a946a690548d4b4b7c6b186a51e6e0fd478b46a58a9608bc08f90e7004d152e96f8d630a963cdc11790e71e2e0fa41f98f1f08a63cc22a5d2df1ac63ce42c683f507ee3c5c798905511b6185c2088423083e095c22f8e2d1e563c846f78f330c7e392c0718951141514fe1179064898f3c8420c8f3288a7167c11785b7191d11462288dc51b2e0fc46dd445188a20fcc7eb44519fe20fdc7f34389899e46321c3cd451a850c16471884e85f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c2bb8579269e004c00a8253066a1b7c1678fe5100a1efc83b810d1fba117c3549116840f365438d8f1501c2430470d802f07363fbc77b8d3f0002035405387a70fbe31cc75f823d04fe081c557423d9fde3bdc3ef8c731d7e4164000802f047a15c4a24804d1c423f3a38dd0c11c360e6c3b6885303ba3b0477b8d3f00021c6a3b6d0c11c360e6c12b826d1dee34fc03f871b805e3fbc6ca80d5014e1e9c3ef8c731d7e42dc55747119fd63e6c7f9874d0e462a422f3cfdd0f960f0c07189368b3b179411e439b845e439c2cf87cd0735032e75f80cb00960a0403a879d20b21f7c11e856b24890e6e2ee85e10b6e1b9498742ed87361a5c90141ed81aa029a0b3c48700660ef432480e10b3a43cc49988eb0e361c444168833037a059c3ff88ad1f760b3c90c8121220a1a5c40b8819102a202c0d4889705da02142f381ec8ed309ac2f5808b20ae27fc56f46df81c22342354c4c507de3f3a34cc63f01aa388a33ac67502de05b470546759c663ee2336c4ef1b6d19863ea88cb2665089e777943f035e089a320cb03164e376c241901e8c431c842c989408c1716742b7866e8c071c8c9cb459d8b2619d48a290f2847f1c842c985ed17aa228482c87ff047d15a611790b4847f192411f45538d6639a2288c5eb18d61ec445588c5083e39aa1cfcd291ac20b3c6e243918722514c1cf850ba32610ba281ca5f25911406359866d0ada174a1d1c58911da2b4c3a5425b8746096a1a9c3c306a5133e2ca909a8897005422544cd8f022032265c4f312350f160c089d712fd0ede95e83b6874b0d741e243498af20d221b8c59b123d0bce1d2837085ab1dac498428b8be625a2143c03d200d09a62858d0e84b71cd47e9424f8e563f1a07ac0f51f890806310874c83bf151c9e241618d024f720afc4f909bd04ce80991c2813714d41be8160812f025c73b8547013610540af84310abe108427982690f02187c46b873d049e433c710828b05a9026e46b85f70c3e1db43c08fca812f39dc3c0861f0862235c2fb809704a2431c3808d070abe04ca04bc61f0862235c179855f012e0a1c04d870111da216c1008132813710842a387810c3e10c446b85f70e921dc468381df013640ac12d409785e6451c13485470f02187c2fb80971d060dec3808d0703be0cb411a915485e7451c13487810c3e10c446b85f704ea1cac7d48fe1219e0bcc87f832d09420d32127c7810c3e235c2fb84cf049e1aa438084cd0abe1da2264d1ad217d0a2e46b85f71b62195c2c481350e021da481c84c883bf10c446b85f704d2187c7b08e7703bd0a262358d2284d3235c218861f0f02140414485030a8e02442fb84cb0ed61d9c458828b11be23f42d983b901360e2c13486608997235c3c08501051217dc5e084cb25f1140e37293d526de132e38086648863235c2fb8431035e109467c861f0f02132c280828923724f5497c85031f524fb47ac45038c3e4f5497c8e248a03235c2fb90c727761c0497c8bc08997109467c841502be10843c0861f086206b44ee84ca89b336c411a44cb91ae17dc14d8371232a010c0088013002a216c3808ae109b24afc58c4431930a33e2216c4cb228d0b9e816858903fa0b72156d1191be237f40b58e58849f187c47684ce832331ec2168190824b43ec6e3860281cf049474b80e71cfe0fcc1f88a64824b039c73f8a471a5a04941738e42824b039c73f8a471a5a0fd474f859f03ca04946168b6f07d23a242db92810bba176451d824f04da1a4c2cf85d9148e34b42ee8c2d024a0ab46eb80d506f2397a127c5b71cee4184384824f0c164452156c6df0d9a167c1378e7720c21c2415641259c9210c472180e71cfe291c696802d024a3a8400083f505023a7c28083e91d1244e42818dd701124c0406a8a2a8a07291c69680e71cfe0fd474f859f07d23a242db85d921be09dc349911c8a03167c0738e7f0bba16dc5554431948e34b40738e7f05cf0fd474f82c78b3e0da209fc8ed20c104960738125148e34b473f813f045e2bca09fc0e7024a04f60139154824b291c69685a30002397c0928c4d1bae035409e8a1304e209e47248e7101120b1c5d2413da2aa39dc6268dd7024a291c0008c2d044a04f472485f704962f042da8259163639c42a98a7b1d3504f67218e771a5a375c06a8001046e0a0414889d2824b039c73f8a4715e634b2073cb87008e2bd42108ea108223a2c2f583c1170e108c6eb808b0f9a34b4014841f1d3630bc61581251d1201345e88bed01ce397c11285691c86000406a93df18d610c43d387a90fbe1e343c5879f11aa45645d7807505ca0b9c281813d0fad04965c387cd1a5a108c6eb802908223a2c2ce85b70bba176411782251cbe390c025800101aa31ac3d485110f3e3a5c09f807481cf108475084111d1617ac1e08b870846375c04587cd1a5a00a420f8e9b185e30ac0268bd11cbe2fb41128e43039e16c400080d51c4631ac32086390f4e1f7c3c6878b0fba23548ac8baf024a1a6417285010a06039a5f6c04720ca2e1a5e8c0470a7e2e1a5d2c9451c852e1e5c38a471a592e1e5c384231bad2e1e74f8b8708423a825c3c63f0b1a035401480011c4610447454b6f87e60fa474b84531d112bd6106906495e70fd474f4aab87d23a22532cd2d0f9a3a7a523ca4700fe075c53282971d11299600087cd1d3e) (ReplayFast.packedGroup 6 0x84c8608d0487a308348608d12878702c4000820d0786344c565803f0c0e482c1c389630e4246246a743c3816200041068591042624d46828831159622944b18607213a34ba058c001041a377410f8211159600fc8608eb71d9e076c9058963070e3a8c39085ed016219bc72043c18ca6318a1d8c26b20ad0eae873813c873702c498f4381819207440fc854e830f088453b81e0802f275c2cc86d30d8e175456980171b4d024e8a691790086169c32a903701da256486c8093003204b40fd8ae50d46439430d8b548127256407690370caa4a348a691790086169c0ae867322da024c173818724690d8648081fb03750d4e4c5833986720fb41f28d7886733e3c1f98d7a85df259c77782a083d311dc28041e783d239841778e6d1386347400081e71cde108c20f8dcb0822236c73580d5005239942f5851118d6039c3d384950f1a2ebc7334337892a039a177c1e91cc20bbc2118dca85df0bbc68e81e71cde163400081e91cc200a420886991cc90bbe0f38e6f0c7e163400081e91cc216a4208914f0846107c7328e3f1b9617ac84d808b042616bc45088a30f1a1e4420385d3274233b41e8855301cd091e82c87df1ba907a61778d1d03d239b41f3824683d307a4177c3e907e60fd47318e691cda16dc229859f0bb2203c88e825f89ee451a124c48101cd08f6112913283cf10841248e6103ce08f2124ce61004e10a420a8e6503ce34741388dcb011639340008e470be2453c71f820f1272091e14b8e62847b465c68e41e98f9a34720f3c3f507d20fcc7368e631cd216dca1e84f719c907964eb88f283a3090489e41bb8492091c5724159884e0ec2064c24101920d640ac81d5004a03fe0fb90f481a708946f940619b9e0182065c13702da0422061cc3f0fe641643d7883511421aec1e785230c2902fe070810480fb4be4377406d898a4992035c4d10375019e24a86c4809305748af900c801f02fc06581e5001e01248e3875d207a2682024c1e51dee032c05f8f9b00ce438c70d825f0091019e0078257009202f470d404983ca3bdc05f8f9b060e0e6c06581e9001e01b478a88e300d603fc19c8ff31fba191c73e80e30f9605940e88fef011200bc63c85e70f721eec02487df10ba1eac1ec80a7018601f46ca806701a60bbc3798aba81ff3fcc3e58b410a8a08f2036c1e51dee032c05f8f9b066e2af44f882bd168901ae905801524dd003e0f38d95001e02fc7cd80cb07363fbc10f90cf06c1003e065807f03d202fc7cd800f0e0e289c0f480bf1f36003c38381e51a7e0e0473e8d9500563bdc0e880cb02723f9436e83530e2229b4545848900d6179a007c3810d6207a473e8d950056079405f8f9b01963bdc0e8839b1fde00fc766920b0b164d3c10f8353125e29b45608a3102de04e407f8feb1fca12247ee842b00da22e420b800f011e3f521c0c0bf0196433c19942ef85c60bbc8d1435388be0d543e5423d9f363fac3a68723169107a6065931f03ca02fc058827c83cf032c03f41e5a5be365406589631c3603546ca80cb07363fbc10f89c4819702fc7cd839b1fde0834110822d1d7e3654000804b0b5e032c07e802b03ce08f413f81f10fce0fdc5578fe5228e13147ee83c301c607a41a98fd50116079470d4353882e386c3838b84847b08f477b81e7045a032c1cd82211d7e000410680bf12ca03f47cd87071c3636540158fef0b5e012c0e780ab0f4e1f7c8eb82e306a63f541e0808b0f1603840718d0d1e290d4e04f86010826103c53a8efe847b08b46ca80cb07363fbc1108ebf000202fc7cd8237050231cc3f187ef10563f542098feb02de08f420b8e1a83cf032c07e839b1fde088475f85af045a36540258001041a02fc06a8e1b03ca259438d41e59d7e09fc0f887e30fde079477b808104de109c73b8c7b0529079613f80010dbd032e73e80cb03ae0794116839b03ce081c6ca85711fdd081e02186dd094a46c45198ae883cb39f41168d95017e3e6c1cd8fef1fe603ac70d80d503ca0fdc7f28deb1fd61d3430141e5817e42cc1168d951cfa03ac70d80d5019602fc13e8f9b1402433c4f9836313e2090488e40cb800208b46ca80eb1c76386a05fc0cb1f7a365405f8e1b01aa00041a940cb81964b7c6ca40cb80020e6c0658ebf00ca388455740cb817e386c69f820706ba0e6c1838fef043216bc02581e50052019477b80d5050231cc06587fb181e1f8c0de877d075618ec3f788271056216455783ef086644e458a40bf840e05948608277007e088405f8ebf01021d8c0008ef705022b72103c39b1fde081c1168d95070215c61fb8fe48703081c1168d9504423afc000839b1fde15c47f9927b0dba386c06a823d04da0abc8848013170a1f9c94a827f049a09441c08a828ae3081c000822d1b2a088475f839b1fde15c470d80eb1cfa1aa438dcef7050231cc3f187ef0dbf20ac20b8fd48d5343b46a889271d8209fc19a8f15252a1f841674571840e00041168d9504423afc1cd8fef01aa08f41a9c26d13a908f601480d50146000477b8d3f18e638e4053420787363fbc8608e1b040e39f498f80432186095c136807f269e3bdc69f8d9501aa00a405387a70fbe21746398ebf14ee3c541fb8fe5262646cc7f58fdd08d60d4c913804d097629cc7e7420780fe1c6c78a80e12182386c017839b1fde3654103826d03ba)) (q (ReplayFast.packedGroup 6 0xfac65d8ceb0822236c211849b0946122c66b845f18121fbc679420f999215642ab859f0ff230242118cbb07d22f5c97b818f251209bc62d8c8518e2083c41c47f9999215542ab87cd17ae0fa41f68cbb19d6236c20f84110946122c22f8cf319ae1fbe0738ce102da26bc3f1c87f0a4d180e20b8cd682ab1f741ee860302aa43523f0ce7307d639ea2f7c5ef0fc20fc457c47e18fc20fb41f58d928fc3362c7e647dd80be0f7a3eac4390a0916f62de8a548c1318246df45bd86162cd22a9c26d051d0d6e36d835a83bf077c2a9868111b5154e82a81df0b52151c13487810aa615840d785bd0fa91f5e1ef83dd003649bc8f9420b83fa07ec476820a8fab181c87388f7223917165aa85c5074516f60ef88db11f602bc87345539302077a169c1f90aa5099668387070b7a36c447882d304c91eae06a88ce83bf09a42a3878120aa18940ef826d0f564472144d0d701ce0a2469347cb95ae3be4567443796962d4c5988437169d1efe04881188f574b2c873829103ae07e4566420793ae081a03ec9d700f90e8e4eb83a28f3b275c519477d93ae1fe209fc9d7027d1dee4eb88e8889b275c226418393ae060a04cc9d7013103ce4eb80f28713275c1c4422b93ae08aa17ac9d705e91cf64eb873c8ee3275c862476d93ae4632178c9d705e1082e4eb820a8e87275c3a1463593ae18d2398c9d70e611c6e4eb8e128e23275c8ae428793ae0a1a383c9d7153905f64eb817c8e0b275c71746f993ae34aa1b8c9d706e1058e4eb81628a13275c28446f593ae24622ffc9d70bfd1bce4eb8da68a1b275c28645f993ae17e212cc9d704b11b864eb8de28dbf275c38246c593ae345216ac9d705a91aee4eb8ae08d53275c4cd466f93ae234a332c9d71351195e4eb896e80bf275c02f45bb93ae16ea29dc9d70a75193e4eb93f88c77275c569462f93ae4b6a30dc9d727a9182e4eb86568c0f275c327460393ae4f622f3c9d71591162e4eb86e08b03275c477450f93ae41c2285c9d710810ed64eb905e873b275c3b8437b86f622c426643918db212344ba437b93ae157437f84cd25f2166c83041418282111c9da426984d20ee2124c4830491056e00f919b0d1a056c207433d89422bc214cc9d7121a007c1ce4269876a0d6c86783851cee433c134838506f64b1c3328aac84d3160419e90cf070a0dec0e689850a8e02443c48745099a297c37d850b0aea214c1c88269154e2704897845b07c223d4000919084d3275c2a387890e8a1bec26690cf070a0dec0e68985012210bc8c9910d0a1e007c4b7912f04d223d414c91908a171e242a390cf070a0cf42c081e321be004c285439191360e422c0d0cf070a41522b8c1a113aa2bbc571866b14790cf6867838520aa07344c290cf0e7e0e141bd854723320f0488492570442004c217910d0ae24bbc410833d155915c61488aac876b0ee40e68985076a160419386e5039a46fc048811909ee15c4466914721b62a8a2b8c0011fe90ed60e689850f120e141da86dd03bd154e9f78eee8a9f275c317421b8436083c68c45118ac214062a0854902310f66009801f05950e1e00983868183204c060431986321dea1e8c22103ae07540e843c3917e172c778439b8dde175c4ce40b7839615148958b6b016e06621c3c01f1ab10b2e47c8910843b0c9437a421393ae4be409a823483b70384485410d93ae131437c40b1841a01fc1068001078602c4018839b0596043410981db241e181c31f90f319f620b48508d390ffe34bc136931f233207748868d19070e3b0419a82cf1a61076e086821307860b2c1cd80b10062000470381db0c0e18fc8798cfb106234e445286130e4a0f420edc10d043a27641e183cd041a04f2086c2cb073602c41e1820d1a82083c4ec81db021a43e48aa83cd004d043670380310146000410690f3106e1f043d883d9070e4534694913515be0034086443385c640d21ecd0f31062229441988ad073f000431041db859635041cd80b107860834907860721e620b482c87ff187e353c136931f233207740ed85771d82004c64c839e85970e6c1e180b100620004106821b043e035410889d908660e1c8cc82cb241e09b47678ea3253643ca165c21f042203541ec8e41079a00041068e0702d6140476782cb21e5140601391988867087c10883c301620e6c06a821b13b20f6472083cd000208342198e0708a604f476744538e42182a219c031241e3b3c879882d106e1ffc3d8923118d63a8c761826d221a0cd41a382cf1d4d0f660188001041a48dc98f8ecf21e620dc3d89231015631ac7518ec304da381c0b883d1882632a21cdc3c3041a0e6c10d821f042227641e88e41008645341c3847b08de3b2c8d98ec687a30f3407e848708fa461c1c383c11d950e6e1e1839b1a82083c4ec83d11a52121c23e8471070e36dc1e08dae87a30834021914d070e11ec2378db7236636ba1cdc3c3041a087410989d907363464021914d070e11ec2378d3d236634ea1cdc48708fa11c41c38d3d078234ea058c3c3041a0e6c05883d104260f646828487007e482c1c343d181620f0c1cd820d1a2600fc905838701d6121c69440b181620f0e10683c3043e08448738ebc878708341e1821321ce34da1e1c20d21ce364a1cdc20d01620f4470383c307b2344c1cd8d2887b308341098d05073634621e8c20d07a2) (ReplayFast.packedGroup 6 0x505c416800708b611942098ce307e233bc3e683f31795119604e8413197e0f9c1f4858319de2f2c0c78c4e88b700c42c983cf10662214a0b880b199e116c2ad8ccc88b7164c40583f119a61f341f98bc283cb0b3c20180ad0aae116c0f284650822107c667871f282e220444388731172163c0238617199a16c466989c3178604e427886b70a7e31fa2d8c6b30ce1163e22d81e5082211940228c1c88cb079422d82cf080602b42328ccb283621844419417083e333a232c41103cb116c0568403194e079422d8ca7059e100c00180ad0ab2155c2328caf0e3e505c44288a7177a318493884cd1726111c5c6446588b617ca0f2ccab25aa079222dc2cf015a100c2ac8405109a2214a0b845b195e15042ac85550a622e2222dc41f0ab210144268885282e218ca0d859319b6236c24b8c23005e1da464990550ab210143c688a110a21fd42f5825704da4f7c3088c69055620aa167c0ad08be116c16784650ffe236c6574465859e100c05684650b1e16c420f80ef0bca17ce2098ca68bcb117c2ac85eb080a1e344509255076232222d8c58f0b6211fc20f8c188b63107c656458f88be164c2ac848708f6308407785b10826333460887210b1d16c6135858fa4aa3242232c41f08ca00c423d90a519b11196656846519550b3e2ad82ce8b0715642ab8a04859f4acc22d845f015a100c657820f0062429466d80ef059e00c42ac83e9197e02743fc8cce88b7117c056848108d612142c1845b11b632aa2c1c4770902117c46d8cac88b7100c056851b0146116c46d800319460274217445b8e3e155446d8c1901de160c294887f000e03bc22d88048b07010c840445b809a15642ab83ef077e32cc2d882c71881100e001845b196e4acc201448f811615642aa940904a5100e001845b196e104466a85a90116000c22d8cb7015a15642aa8403109a218c442941b19be50bc6148253083e33c222dc00308b633a41f88cf707ca331c57d83f317a5116e05685970006116c663848f19be027466a880b0902156c678409d898a0f7c04e855f00bd123e00180ad0b2e11bc405941b19aa218c20988330fb633c222dc00307ce33dc1f487cd17a507962098cae8107104c0148ca70ab21fe2027c4152826329a001c421000602b43fd84150b1e17942148bef010630642128caf282621344248863110a20ec0278cab08d6506a027c48f01de180c651845b0c06328c6578583009e079222dc59919660fbc40241e5891e03bc22d86031946162438185f321ee079410a877199660fbc5dd404f8ab2155c2d583bf009a013c5dd8c4100fe07f489045838aaa160c2bc8771177608540b285290e1e189a3b8c5790b0615fc1f78cb30ee232c2301d22b098a15fc1ee40038bca163c20a80ad0b2e000c405845f08de1204212820f19b603bc3018cbf245613142bf83e314de2382301c3e9059f4c0c5e540038bca163c04187fb085202b45ed8003090210945fe40038006156c5fe40038ab215542ab8003105a20cc003878d10ba2214201840128361494004856b17f21c3c1df82cf17e5000e2cb85590aaa0f3c001920908062fac4268723110a180a2f2c58f010610843fd8429015a10942f285970ffe202c5fd83f118020fcc97b8b9e8fff11eca1545e58aaa2fbc60c8cad195e11dca09884d110a149c0b894228b1f020c2108415085202b45fb8ca7183a163c2128cce8b1f2084391920919190b3e779922a8107108420a87fb085202b42aa8083059e329c2438846859f02b421487fb082a1084041885b0b1e210444d885b0b1e020c420885284a71554a0640838ab215545f78bf7090e109483d8bfd105a20cc3ff878d110a509420184010a4e2f8c04185e502de094c5f58335068e0b3c5f2485b9162216c5f78bf718021664212907b17fa20b4419878d110a50943018be30e1e4a4a42dc8b10aaa216c6538847884a41ec6678847106522c6243889b890a1094657485b90a6165c40548538aaa1094a099427195d211e0b6941c9083121c40548398aaa2f0ca148bca904315543ed848127611fee21087fa901b022ca09907303d5202ea09884726191fee4058027015a1fec63e8425082a32bc653941310a2203413c8c888ff7202c3fd80ad0aaa2082406c72302e22032410c5970062109420a83cf105a20cc3c688852826333c293827902e2323240bc7cd173d202e05684290ff609c413c8be317d6109420a8bfd17ee1c8ca1294070c051fee2128429015a1fec5f7845f195e12142358c19101632aa406c257103609e4644837587520dd2405c0ef04ae1054653808b282621443d881eb100b4c0c5dd47fb84ae11ec240846f084a083c6718bfd19b600c420a8ccf0ff609c463447fb8ab2022462a88510f6230d40f58165042a2f2a3f7c4f70f0a248a301c5550a49083e2408487184502b61078d01084232ec000820f1a021094214841519e6302466b808b0062504c42887b1015a2b440b68c9f2412039a107c5590c061f345eb820f1976108c2088c0919ae00a43fc420f841e180c3e68bd70b3e0fcc3f78cea8ff3000485d47ef8b6e176427b83dc8c0733f43f784231976000431f8603099f133ca0a47ef99fa18142ac8c090fde2f5c1fb83f519d632ec208861711b6335c670845f1c5a1014a0880e68fdf0a5c10744cfa09e133a107c5550aae33241078cfd07ce))) (q (q (ReplayFast.packedGroup 6 0x16dc9db8ce50a1e19442fa87030e19045e0278cb30006166c1b440ad8f5a20fc4269413194e02b463081171c42328c001859b03de0bac5dd41ef8b72000c1f68cad044a43aa08bc601013e0004001859b195e31042c18ca3222a2bec2db801100362eec5b9840f01aa50ec4678a1b022e3062056c84d2826329c3f881ef188230fc05641ef81121eb4000818f03d62eea027c083006a07bc10b8cb70432213402741ed800200a40f64219995e218c442821f195a0fdc10c8bba843f000c252848d18320e24655421988be32bc0018555082a329c2478527183205c401b8ba9191105063ae8140842f07bc22f8083195e00d400185550aae085c43188850a4e05940b68c19093212946558cad087e0fdc06e89471775085e01a88a70b1a020c65780030b4e000431f90990c2631843928c8904da4a145dd83f7042d07be0418caf006a0f1465b81ef19121c9413581e5110a229c31f8612842f1f941f78ca31c42310402585af04323164014889f0f5a1e8c2c680030cc606743aa80010c7e03542e988cf145a01d20f7c565194e0f1465b8217010600d431f81ef17760fbc06a821f1946388404e8c41009616bc1628c0f18c209fc4cb41ef878a32dc01a80030b4e4a1c94492b104da31f462081ef18c115960419107078b00d41e28bbb082a1494653452980061554387873f0a5205c46444525800220321e2c217010632bc01a83c51946013c424883b0b0631049588002878b015c1e28cab098a0f7a1e2c04f109a218c1e2838988da502a10bc003195a0fdc5dd8cd1195a0fac65183f7177600d463e86b9071221fc440878d0f22013c65b858d1c42183462085ab042e32f21c4ccad07ee2eec1f58ca30712020c6578035000632dc0f28c890c1a149439787390b7514960018af70c190e2665683f717760fac65180350006015c9db8415071214949e3860c8a4b329ca0988510f62022c12b827919122b7c1e2d1cd18310e262d087350c321cac1c44083878a00d42ac80831776104c65384050bd61e3445087cd050632ca235c53502ae305a200d41320e630d21e2c425196d07962aa81710e4a14a2056c415196d00d6001803517b602b490f8bee815b02b41f883f3102e3002072c64d01ca317a056cbfb000600d45ed84a5015a368460083e703ca2e7c01a8bdb17e6015c8e641e597f6000c01a8bdb094a02b46d083f5180102b601a8bdb000612943df4035800615642aa803508be02b45f78033078a301420a8bf703ca2fec2468bf928162184431884b106610042b283ce83cb02b40f28bee878b02b45f78033006a117c001887b105a2174a058bf9091a2fec0f2c3f1180202b45f783f3102d02b601a845f000612545fc940b10c2212c2088bf7282a10846024035800600d45fe80ad03ca30046d086d90e1e1dec60283c508cb155424180330b2a4eca0f2c1e517e611941f38bee88cb000c90d83ef173d100e41e884b282907960f28b9f07ea0f1646d8bee83cb02b401a8bfd0006486c5f78483126a20b442e940b17f2053626291c4815b2fec0568bef0be61f345fd80ad17de0fcc5cf40ad8006486c2d28b9f07da2fcc825801107ee44546004035806a107c5f74035806a11f42ad8bfa806b107c5f7803308262fdc212845b1809000e0f28035029a000c20f8bfc800707940a683c517b6000c6028035015a1214a10841117ed0f160a681e5078a2fe40018c05006a02b420f92d517f90f1601a849711b600d20a6c423006b07940568403006a05345f78caf090a03ac60c420fa82a329a0a6c035080607940568481041e03ac5fe40358806053401a802d0b1e0f14001841708ca33c422d8cce88cb02b42cb83cf10662214416878d00061554232852519aa1c8ca128c9b258231b21e2c403029a00d4016858f000602b42aa83c508d60fcc1f4878d10ba506c20b85b120f633546788833284a2214636852702ca0202235c14d006a00b4056859714d50f1600180ad18461194614414d8806079400180ad17de32dc1e28cae806b100c0f28003015a00d45f78cb7195e05341e2d421042b105c653414d806a2eec2018caf03ca2fbc0568477090a11ac6568c19029a32aa01ac403015a180c01a848108de083c3ff8bcb19b605368e6821500a601441e240358c06100c01a814d01d6308a0a6c003080633c4019845b0bc900d63018003015a1844019846517a6000c056803308ca19c467b818f18ae00d48b78cc70b06001c0a64671806a02b4019846500060f9c8b78cc68c23180c00180ad0fea19c430880eb184230a4a0b92d510fe307c3c683e7282a306c04e8c1c8ce319c430147f98f9a2e8a3fac3f10c2219c63e680eb174518460758c268c0702b420181e5000630145fe8b9f09024b54a0b858f10fe00cc003914f17be160c61d8bf307e22bec60045f387e230022f2c417199d11962cb84648b6302b42cb83cf1066221422d941719b6333c65f809d19c5163e056859703ca000c6028bfd08cb46d4a0b445ba4fa5052201c1e5000602b42138413180a2fbc5fb85eb282a21343c68863105a228483d8bdb08b6506c5fc84930805116e0f28003180a02b422f846f17f2100e077925517d6000482b42cf81de49520f2c0ad0806164c16781e5006242941e7880b10662214a0b845b1996104c66d445b815a100c16781e50062164c1e78833110a) (ReplayFast.packedGroup 6 0x83a08bc215009a045c65384030391045e10c821507ce334ca0a88491076160c08b421984320f9c1f48bce843301343b8420f86d232da002c04d000a00d40018cab07ce0fa466e8bc5013a4b8c66f8c470b0620f44259415041d085620b8034841f105c66541e5806a10a420b820f196d05362468c0681cb105c669404d884600d2002c035084608540028003195a039460c84a5009903960728215000a32b4a05885f1076160c62081c9029a000a0e4c583188232cc1f7914f17750396002803508be01340e4846d0431013610a8005195a0794072885f1076160c620804d24da2eea026c0030ab2155c02683ef077e32cc2d5834e83cb03f463a80ed03c908560028035042a11842118219884e32ba10ac21510be20ec00280350846063e2c18c4107da0fac5dd818f196508560028035000615642aa8557281610fc21e800d001615bc2b683bf107a212c20481c9243e08520f2c0351f46072601a800788463062002c3e5006a00142348007015b109c6714007800a11a423883e9015a00d400383af039102b601a84271795001e2138c22800b0014416800710ba502c0f240058aaa155c056843f087a00142b383ce8393072400140ad90be20ec05681e587ce160c0f287cd184e49b462941e58b060fa45d38ba303ca0f9c5e741e5a302000a056c85f1076160c1f4800307ce013c0568bcf174e05362cd86d9047902b601983e710be20ec2c180ad022f453c62940ad8b06063c04e887b18ad02762148034809f2f24625818f19cd00d60a68413006a4b3c0f28559009e02740a08b7b142a0afc5c5409d806a087a027c035259e15642aa8274806b07940a68035009e155410c80ad022e05b4293887f110a2174419838921e610540a68cc7013a337a08bc117009e000c60d825317460fd41ab8c26815b00d4027814d022e000c0568361184e105461490f3072220b21b0c035009e15642aa855702da149c43f8889110a001c3d88833261a158c1df8009000245c210cc1e5029a013c01a821904a632fc1f38cef0802001c20a882d21e633c2129c55d0006015c97491c521463e5c35d860709e650d437f868684332f2c027821907ea33ba10cc0031796169c02786d90bb216dc1f48cbe83cb013c0f28253090611c46718cdb06c232fc10c80ad19dd0866027825309060794671847119b6000c32982188803000c1f4858317964b8c627425383ca045c0278c23184211a460f8361183602b41298c268723001c1f4858317464b8c6064361813a0532129c003022e013c6118469183e194c0f28c210433117c2cd8c0283cb045c10c804e829b045c02783c5029a079410cc47d08ea308a0f2c035078a0864a09884d110a053408b804f04a60fcc0f287f88433053426d83c5022e013c01a8555199e30741b0816d0a4e2214419893507e6334c0f2c7cd107105361e28117006a013c0018555029a333c60e8ccd02da120c10c8527110a20cc49a90f319a6335436c877b072105361e28117006a013c0188003282621344428401029a116c0f282530db210163bd912684a7013c01a880b0b22045c6778253184d05361e28117009e117c2028c2308d2307c2478c2707ea2e8c1f3814d1835123e1e2804f079a123c001440588be0f1402783cd0006120c2388cdb080a33bc247cda10db21dec2174405878a013c1fa8bcb07ce053465f4401822e013c01a8ce31842120c12943c58a620f121b0c117009e0d8460e43c58ab215545ac43a18b421cd430c85bb0b110da61f38cf686c311f466642c59002039208bc003022e12ac25282c50282087a162c1170ab2155400184ab094a4b3c13a41178a020b1402783cd000615642aa8557085e0d8439f81171fbe0464345900b23e213dc5c743618ab215541b08b9514320afc8678b7e86c3468408c42c5858a04640018413058a024456a8fdb081e50ec9f442eb9fbe1efc3458f9723e20462162c4130006129410f85590aaa4b3c0a08275972a2dfc15f8a188283132c3af8140843f4b3c2ac85571722285c15f8b7c842f4a3c32a90370b4e45348bc804327d20e84887832506c247da08bc4990ca62482056c3e7009d020e404876c809f00d402780ad0006487c20f84110842020c08b921b19da117c10c821703cb079461442198aaa333c60e940f1995085ea0985eb0f1a07be4508282822f000c90f811717460fdc4c08c20822f000c20f92b3022e011c19e8ccd091e338a0f2ccf1091e3352041c003243e33bc613808319a5045e001921f07ee2e8c2088838815b013c208804f006a02b408b8003243e307420f8ccf02da00042aa89c31786035405587ad110a4acc29341178006487c08b852513862e8a08bc0030ab2107c46d845f092a123c66d940b10c2212c202942519e209d463440ad809e107c2108003009e487c01a80ad183a333c66a8c8d03ca21fc42e838911b6125466540ad8006013c90f8035015a33c46118c93005e05ac1358400815b000c027921f006a504c4268885015a30a40f28c14815b00d40278083a566123a027c04f1966020c01a8117015a22144318caf082a32dc0f28c890f9a2eec00181ef19460fb4656821f231d07be2cd91150b6e0f7400885d90d424424369826d0bf244e42854117822e310401a8083009e32cc05688850006166c6578ca7282614944248bbb085e20ec29485831946)) (q (ReplayFast.packedGroup 6 0x19e433f88f08423086c68d82111c790d8685783b3035e154a151c3b906460d843c391ed041a0a8c058838918a22574650438986c2083415180b10f0e01fc71090e723da17bc55184f91f410a8e10683610f0e0b1c9d582a306d30a441368a0e86c30ee4106832327d62aa4058431da63a07f44b842f1a0fa0bb618381d50446292a175c72d0e6e0e72170c70921f50b4622c931d211103465a980d114ad0b162c985d3113a229418e88e4823b010c9f4809102390b0e00087aa858344e49db84d8851b1efc56a42878ca64fa213ac65527d109962df83db0896009212ac7ed15c9085e692821707e60fb47394253a0ea0b8210fc9510f4e30d210cc037239a060c08a42179a3e0f94690420f88223d420b0ca231365056e88e82411e69033606687390e5e085c77a8e770e821cbc39f80cd02c2236c33f90ed042e0dfc0ad842e819b085c2d381df0e72087c3978d070caa1a34056820f019a1d0439f821927320d1c1688c5d22ee102a10fc65503be169c3468e77043303341bf928f1c6d083e066907511c60dfc39c872f23861aec0089108819b1cfc32a80cd06fe0b7c00a820e819b1cfc1078015002600443a0927b03be10bc10b87390e5e169c94291990abe033436c861a819b49bc32a926b0e721cbc16a80ad0bf209944788235019a0bc210bc65505ba005410f420f8b4e083a0adc7410e72195416f937b02b5083e39c872f0caa087c1078ef511e2157c10c8298841f19543a0927b03be10bc935868d091a418c10792ef003e0864937420f8caa1d04346927b03be10bc3978739043e083c0488d07043209a42af82170715087e919821986fe442210bc7ed0531083e39c872f026a0bec2fc8b9a82b7007c2078f5f0aee056a103cf9303cd000e00182ec83cb000c33041678006059a0d1c0030345072600186368353000c99741a78006481a067c003019d063e00188928317000c0d4416f80061d6a072c003112d02ce0018894815b1ce4397839c813b143c37c406d8efe154202fd13f09a5013e22b892d08a901364a184a50b4e1e740218119247a013481880910db21b5435280790ca245e408c809115aa3f6c10b81b9229a06bc0da8255051a08d2026c0910d1500f67f68f9c806b376c581864104923a4a003c00103d500162cd86070b11000e00180070b3600142db803524b2063a01ac03d006a0134056803d009a00d40e48003007a01342ca80350002105c66694150bd61e344508fff24f63242026c007000a0d5c00140058006001401a842319460274663927b009e322c60d818b041d0106246806c800f00d4001927b009a017c059818f0082322463e8007078a32bc0b780e503ca2144000809d0752206c930879881cb00d4001927b031e01046448007078a32bc0b78c7d026e00041d480e504de09ec6308cb70bda163431f87250c1e3c041ba40e5855e442c51f405f80be0fd4072419d9a2e2cda072c0e50069062e392846480bf00d402f80e5809e105c6138cd3006602742138cf719de120c22d405f800a017c0728bbf1c422e9a072c05f013a453c01a8c57082e0394622405f813a000c01a898300bd0396000863f099d017e01a800100be31b420b863f099e319202fc001006a1554140805f082e25b466a405f80021644123863f286d013600185a7006a49ec01f803d0cc61d640ce81a70eaa0c1c668920b256e08344c18c4d03c6095c0268bc9179e2edc10c8ba717562f4c1e08207008216bc3dc87f7113222842c685ed0c7e2f145d18bbb0586174c307847101c600cc991836f020d010600180410069013607280350006260c01f92b70b4e49ec2aa855700be117c0c580b3031e0f045e6906f0c8a087c071844510ce1e6c403804d186e30cc9208c3c809b00d40018983007e482c106804b0b5e01349228c60843f00d42118caa831f00f401a84231959062e02f80e5007a000c23883f519ce0f0466e405f80be0396027800707ea309a003c035009e001a02fc035189a017c059804d006a000c4c1803f256e00f46568c4118c20f046398cab0fce2194a0540b3806a108c659405f805600d41fa8cf708b6039201ec05f0316063c01e83f3179d00f601e8035000600fc117920a807b00f40c5805f08fa00cc01a800324f602cc5d88bb70276295410f8bc528163204102421f831600f402f847d000615542488bcb058205bc3dd88830a4d086601a8003007e4adc4c18c4d174e2eac1238bd2831f0fc402f418b806a2ed402f800501662efc1f887cd198502ce1f9805f800a00d410c8035009a017c5da8bba80bf00d4001927b219e01341fb8cb3007a04e402f91391349017e01a8001000649ec644856904de31f41d48a3e807b00d40c78007031e017c01a8181007a000a02fc18f006a02cc001805f007b487c01a803d0006489494c8cab18ea0b140f2405f843e00d400181790316017c14382ea843f001401a82198846328a10ac0ef007a48f4012420f884e32fa0c7c005006a013c60d8bb5009e0fcc5d141178b362bfa027c0eb0069001608b804f000a063c1f38ce6839310a4674418f87ca045e0278005009a32cc1f58cac809f0014026804f195a0794424883b031d013e01a8417013a0014027883d10960f9467494151999013e2e3800507d2160c1f2804e800b000c0028653022e1b642469238822f00d408b8429009a) (ReplayFast.packedGroup 6 0x3b6c4e4859c820337ec0328101077641547a8820f1efa0d541f48edb1cee3d742db86f10bb21bd43f7943c820337ec03283bb067e3d741a58f5106aa3b6c1368f430052040463580ab1ece05c42098f7a820316541de820f1efa16dc01480650de21e9c3d487b10f3e20dc1e7833d041a08940ea8ead039e012c03a81010f16022c7b38357889e2dca080c45f01ba040408d81ea86ab00a41078f7d24621e9c82c82c7187e3ab21a5c20f1efa01941dd8dfb00520cf41128ead069609b42e68eda86970d547a1433f86963b6c1368f431bf600a41078f7d067e0d566fd841f008e10447bd923b1ece05c42f58c350f4e1ec43c688ab175e415c7b884951f010d2e0328dfb041e3df42f68089067a083411289391d590cfe1f48f50841f0cfc7bf858d00020fd41078f511ece108c1ab8dfa867f181419f90a6868705b40b881eb24123d0a107c3f5041d0cfe2108f7e867b439c6b78f510de20fa41fa8f5d277a3df219bcf530a6e3d3a0c5c225208d058e58392d3057e28e20a7c4f712550506136917881e314bc0a0402388822d4c1cb914916ca295c0e2812301e22a344fe814f15de008c8d48b5b046e09040628b4526fa052c0b1818b0ea228920a7c0f1151a27f40528a5722922d940e18b5a81e3110479a802308822d4c52b81c522922d9404891a916da27f41208b4506c621ac445402393fa2d6c062844116a6071c8d48241168a45245b2823703ea0cf40488b6d06c62a0419b81a1029e36740118b6711c603c429e865a867b27f45ad80c508822d4c0e391a904822d148a48b65046e07d4546937d02960cde5a9839714ae2a0409181a10316367440c833e862f19ac5714311a7fa500207bc0f726b10c3616c865d05b90c261ce834b0c5d087e548810314b5084600d9116816721bc05942098a1a1cd430383a083d300bc0158d0a820f0c34188810682c7052c0c58819068504e60b18208820f273c5088309140d03e6210803b03d603e4083841f067a486c676842308be10444e181e9005e08440008138842300ec19e82111ece270c7b5943307d63d6a108c1eb005e270c676803b0bd608447c180010506228445490590fbe1ebc8a78c351d5e0ab46ea910904da3b72108c5eb005e05b4108831701c650c410f431785063dd2108c8a90f5e000461a41e99bfa37dc7008df91bf637fc2f584ff050622844d784bb097a47146fa41399c023db47bb8f8501c6084207cc663286210442118421020e07ac0f48e011eda00bc20f81391f0a05b461a87ad115a270c30b8f891efe302c78280f90cbe439c2b982dd04464c720f4c41f020e108c21081eb0272164c0f48f690bd6270c30b8f83062e18fc14188a30f22453c05893371d5d07a60f4803b0b52270c30b914f1ed6280c0588eab0c7e16bc16241e98e3e164c82e88a9114e228c3d788ad0f2207a40b6802f186907a638f85931386185c6ff8dfb0c7e4a7c0f4413983d604e46fc8f771ee628a47b28001143d04e60f580e308e604e47c28e01111e3db2124c02f042305b410f413983d650c44e181391f063da431f914f131e3aba09cc5930c8e1c7c09c8df720ba247459741398e3e164c23980e3005e05b420e8c4920aa04e44a88f3f04da3b6209cc7a7114230d4472863f1ed5041e0838d7703d6107c7c384211f1a108c4e184111c063e2c7b7802f02da17ac0008c350f6222ac1414107883e3e1c0f584231c060b0c20f84210846236c2088f6f03d63e1c701816d1f1a17ac22f802b0f4e1eb43c687bd175e3de42458f810272041c07080a921120fb48098f6283d707ac108841f1c9d08460f58211084a3972108c1eb0422109c6e442118c0a092419b821107ee346a19bc2491cb60fd468d8b7907ce3942124c7cd1a3608460f5851b07e64dc20f5c2491b923964000821106aa39742088e53011617ac1df89c311b6346c0f587a70f621e344558baf118a0cdc72a43bf8822394c72e80011cb60f6c2c68d1b06af00a434c435588420846727835706aa346c1fa8e5b058e09246e4800106ae0d5468d84151ca6022c0f587a70fbe416410843579c9e09246e483571cb60efc68d80d51a36167c72e8e4f1cb20fa41f98e511cae16dc1a7943d01ce2c442ee85d909ea1c7c0368a1c877f10041abc2491b92171c1fa8d1b07ee01fa124c429078a108c7278e591cba000420b8e53081209242f58e4f0b2a41747ff871f1c9a0efc0734249915220d43e68d1b0cee21ec1f4824906ae3942204ce5b07ea346c1f38bb51ca10f162118e4f1cae0f1472d87cd07e6346a1e2c4231c9e0fc472b42119c7a084402583c51c8a09c4201c09704950d562108e4f00720d5420080010072168c2148dc9082a394c04584250b22256c93a82ac86ab00042d184251cb210a4727845f08d22c4472a8ba91c9a066415682af0c4a09c45ee8355101e0f2a200c7cd1cb50fde1ed8e4f0062397472d82230072000431f83f107ce395c7288057276e0fdc209860d1cb20f7c67f84bb1caa11a483e90f319ea0094416856f01ba4b0a1fbc3db1c9e396c1f88e5701460aa21edce5b1cba1634208841f1ca639642f5807f041a236c1118e3d0c7e0a0c2d788a111461e343c88baf0ba63954676848b01ce1acc72b43c5800249141409320877f1b641a786df12f5039640a80e487230464073438980022bba10dc6cb015a)))) (q (q (q (ReplayFast.packedGroup 6 0x2de442740e581fa0f3423e84871b76039408f845081cb0f3426e845f03da0394718415981be00cc3e08105001a04242388487080a1ec41e6812d037636cc0ac81ed17d105662388487202e438c137827702b106ee09680df00661f04082800d0212117c3d881bb01ca438a0ddc45f08b21314552848704ae0f348b88d02825b037c03f40e584de09dc7e840df80661f0408280dd001600340848471090e02fc3d8879b01fa08340fb821101be02a407293ad04463b242d792451dfa00042388487079a04b47fe8eed22e22fa2096c48701fa0f9c9d640e588be133a06fc2d1042207dc10680330f82041406f80dd00160424238845f017e206c3cd822d044600e409680e5097a0a1a072cf2718ee3a9478180010b5e467496e924505d209fc1428ed3234a3c241d480e506e63ca419a8a7081cb00041d4837506e61c5c38e80e5068904b62d38275041e44243ce903524de04b40dd867285a308440fb80330f82041406e800b021211c423e8487080a02fc40d88110f3603f41e684d9041a117c116822309a60b447918ec508664672168c001005a169c32982d11e5a2fc478583a906ea0c7c38786b10d0d136622f80a909ba133e116822305a108460fb80330f82041406e810908e211f4243845f017e0f3410884510b4e134c1fa8d5d099e36aa269c5a71e5e4044267c2750caa49943469035064a2a82108c7c1021200cc05f810503ee084406e847108be132c2678041030b06141f483f51e39133e5768d5a899709d425ec091144d0846238848708be03f40548211275a0fd46d94211879a1164262843483ef08c401987a50f8202fc202810908be121c082800b01ba083407e83cd03ee089411784bd00ea463c05482d10422109c5f0421188be0f3471388f50cbe084225ec45f231e02a4168939e83ef117c23e8471044a08bc0fb8d5d05a236aa0fbc47d08e208340198075097a00fc596876303ee43d41378e76897b117c06a8e2905a237b2202c4830211005e2cd801715361b1c36986f304f2005c54d86d30baa1b1c31d874f0db210142cd899d0de609c4878892b0d2604641e584a982c6079a00bc77b0c4a005a1abc5b706ad0a3e148828f0ec244b2253d08911c64c7475a44a389ba05fa0d4c12103510a9e3188de10c66243a0b0c9b902c20a9a108c4c5042248a2250c49d0bbd123e07184ff12a21f8a202c6db080908661d78218891718fc1c44255a352090c12a43858dda0e12232ca61192d11861ee83df0afe084222dc5b719c9061e0c3801118611156189911e889f168c379444d8a9628c2123c5ed0506091c450433191660cc4016444596a60d8c5a241f7804a07dc48843a186420e8221fcf35064215c2028c0a300a107fe00881fe81ff004407f407d8d3e01f20c5c4a103150b3e24982ce847b167c11e4319838a0c6208ec499023903c627980f0887b1664226441d94be3a0220cd12f09710d262bf8348834714740d1440d84c610720e4c63d0391102e8ab94528813121c20c40f38b3603ca184c77f23750a2e30f873c830717dc145405580fe4b7c8db8091239a0154184818322160ebc01b827121ea4472184c77d1bc90bee4ca82fb061110061348ef2870b288406cc0d9034217442f0807f062219b451840d98ba201fc18890cf0bc22a941c2838301b2117c345811921ce156c75c40d9854a09fc552827704f209b48738d131b86353c06c8d9282a703ac0f3409d8eca054c5aa854d01390fde1c6809107150fb68428b3687d700b423e81ea87b7124494e43cf91660d321e2c1b9137906160c28d60877f13dc8fc43bb8eca33143828300874327845228b0b081a2c321cec7850bae143c4b943918efe24a41ce43558baa0dc21a5d09307250d0e1ce90fb0dea1baa030d31d00c21d4a178cff507210b1600089a3148504968c28aea80a303f428d816d129d00ee55b90d311b6014425180f9024a00ec97a907d03fe4472092c4f921fd01464e180510dda104421188db095a129c24a8b011386014437685a5082210843c286ef1212049446d9045095a03e40f3813b20aa09144d24051858a473402842c5807610844e188db00a212b42548e850b52453c02b8497003226b403f820d058a006c87e8189213e1d8448889e8858b3ecc7da8fb11f6e16b431f82c480a300ec178805100f10bc603f90d301f244748a782950ed60bc473b433f8daa1cdc75d433d8b361762107c655019a1a3a033c5a500cd047607786530239062e36c834f03be176a088c59f15fd040613c9194814f04647fa8e0503d501ee34593f101cd019651084ef00f500b60168d6f00ca1bc49424065805a35bc3e680651efe3df40168d6f229e3ab42d781cf00721bc403c80571e9a104407c841f1ece487ca178f7b1f02110c7b8406584ae10843128429084a10547a88dfb1ef63d9c01880650686092c76d89c90be20442032c02d229e35ba016c065014e09bc01640a780ca1bc486f402d96d204047bf8edb0bda083c7be82c71392029c7a88595005a0004032882b12da1fcc82c8427106a22847bd83cf0a3a1852080c42900c9029e21180658002083c7be81011efe37ec0148065014e09e413883bb1e863b6c1638ead246210543d392a91ecd029e1078f7d02023dfc6fd802900ca0eec0c586f1084a10547bd8f670686022c15780a701221e9c949870b20b2) (ReplayFast.packedGroup 6 0x9649e3420f80862cea0fbc48708a507c6075821904f907b61e581d1223906ee73b89990535064687f802c81ef0e3c07b418b805a07ac233847f1ef105663bf8158827b137425a81088253046409e40f39512289c1858a8480d704a405d835b005a166c11d936f1536024436f8b1f01e601ac6e88ada80d7166c9b7823b153603cc1ad8b1f0dbe3ac42ec85b9022e04a405d802d084612c4137806b032104a60c5859b0bb216e405d835b005a2a6c58f812921fd062e1ad80bb0d8e06ec8a680170d8e1b4c075818b0bf22ee456a418b831609b48a685d5230202ec1ad890f111a0464147814d2239062e8a685d5002e04748c094510d8e1b4c0758043243e02ec1ad802d0b362d8413e85ff03160d0c17f897d271a0d4c1d4843706f106ee04891ff023106e605d801701c904a609492bd012248d2094c5cf0252064c04890fc83274af454181908317175436386d306b602ec2ff839a829b0e0c7f141418cf223c42c040fb80860ed205dc0bb0b361b642ae861b028245fc9b78cb104760d3c8a5870105a502ee0c9859b0db2157430d917f02820d3c2dc936f196205340c583d911ee23740da81b90482452c2fd9233049e03ec05d87c483370cdc0f541938b361b648bf8141069e16d49b7822f2355064680490fe8283447436c82691535030e73a8d46800b030c0c88005028234242128d751c56166c2db85d91ace0b1c699819325d24cb400d853107b5064e01883710dea117c6a3887b0fd630fa002c191018600146ba801701ca1782002c0c30282181400241918186050436c834f047617842bf85b3002e0bd40028d748187107c2088d711ad626040614005800a10ba0a0d08b1ace050400b8d7524f603ac6b28677000221ec41888a5084e35c43929309082e35aa0a0cd67028200b423a84271ae1050622f918e818700b490f842303d6342423c921f03d6236c004c495131a35b2002cd090822359c2ca859b082635c40618601013e0644986882d10ba00242dc8b730ca619546b68d5317fe13f49778004801310446b385951a12104c6b88191261a20dc3d880c3000205044ad8009015634cc2088d670b2a104c6b88191261a20c4452882d0fbe030c2cd819306ae38aa0c9c0010db20d3c2f085ab041a07c415586130e1e2a6a0c8c469090635b408e81ea828334240b8816d1aca05040f540c38002105c68480310b2a351c2f682c7018634ca0c1c0e3049105ee6a583ff01de00d20bac37f230504261dc832702122b020accde10dd6252c1c88a5e82130a8c15d4105a2a643dc1c540f7879600ea05fc4c508c1009e6a68027017e09a407b868104b60cb207bc0bf0c3209a43c080270a1a16840cd9018817f08ac013c4210852009c0ac80bf080209a48f0810507560c9c0f681cd0a92064c07b8dbc820b05641d580bf064e0c8452a8b5f13ee2cd433581a0817f060c05f85470212056401387bf02ea36f408293eb1d7210d45518487090a512c0bd4183845a0eaa0bdc4351b222a8a0bac159004e276a082c461098a041419640bf804e4f1c084832d02ea02fc495896b07260dac1ee8c6682eb04241968785004e1b44227410982b2009c1d5832502ea04c40bd819103764f1c3be818303da042491e91cd12a904260e5810883db000406f41bb83220eac01387810c3e151c54c874903fa1c044f5419182f605d409886ad0756056401381910f02024430f86190a8e1ccc145838b082a157c8a984c3037607d438341bb8d5a0eac19286670692132438d8c128323009c0ba8131071a0e4c0e585490bd247720c1c36b06be072c50491dd01d606420bdc17502b241d409388e3165614c420a915282eb05641d5832509f6009c1168431065d05660bd81750376157427984f902b2168c01393c70756189c37981830d5e0bdc19089ea8377009c8f08efa82f7009c779815909f204120bac541004e0eac0ba84f30b463bec967817b072618640ac874f1b5105ee013892b039602440bd832d278e195c8e14175882a150401381750b464b3c22e91530a2e055c1c54175804e13e41d58001087d05666a683ab02b208b404b41598c3e077c1348d4d02ea150c048832d0716366420a9153075608841a4815882eb150c6a6853302ea1bec0ef861f02b347840f18015083104f653e844d01cd01ee387807a824b1bf437d874f0129047e08c8b0703d501ce0e690ae80e3047c03980711355047e4e5806f146d001600286d30679042621484250b0e064a082c105004e168c072832513ba047c08485ef024a186473b86e0824b3bcc9e18627024a3fdc82d835f18cd04961d7893c823f009c2d180e5017e17543678e770b01041601393eb004e039419285a3020a1094084828f023e15f49af83e0823f168c31393a90dc104262fb9293249a0bcc12841058b8641b459b85f70cc9039621289dd027a2a9430e862312121e1426f86ef035e251417740df824a0bc205fc70b0ede17d42c5823a815304b43e08109090e00cc05f80e50152037c238847d08be04147918d5b07ea177c793410580661f0405f84050212117c23e8471020a037406f80e5090e02a408f929d0a0e194c0ac8d5d0b4e0fd47979239270e143a0acc0410942061208fcf2d1abe3c9402083e91e35039607287c10212117c26540e581be00cc3e08105001a04243d880fd02b203941e684dd08be)) (q (ReplayFast.packedGroup 6 0x35941128d35041a282c0758d791a1601a446a87e7106a1f6c2ad8d8280d30b8c172903b1aa9019e6c0805500c208bc6b280671b121adc0d040679b02015408b8a9b03be0ce202ac061045e089486785d500ce01a40f38465058a269402a87ed1b12243c495816280d3019c03085d5045e379c07580551b12005c08e921f0da61b1c13e8353265a0d0a02ac06700c21754867822f1aca089469a859f0cc637844a5878523fa0e7477a869d0fda279416b805480cf0184867822f1aca089405d86cd1b12019c0218a0b1af213e42ad923d1f2e236411c803a80cf433c0f38f3509f2156c087816280c3433c4d0405585ca3552025c1851e263c441f78d56807716f45a6403784c208fa014c6050cc61c7c3a68a9e801711c423e8d7f07823602003c00b1e8e4b7c0038fb9005200362ad8a66800f002c7a38029006e079c00380770af5001e0058f47004e3efc006803b1f821c7c28d874d1d6e001c058807f13a203546c2400780523e64006803b1f821f6c41888a5106e1ec43d2882d0fbe00dc0058f47004e3efc0188c95041a08b46c28001000e035402588c5010e021405580750ad605a41f981a903e500ee01b81e700163d1c014894319a2299a01bc0371f82002c7a380271f7e00340148f99090643cc41b87b119a20b0c6c2403780163d1c0138fbf001a00a47cc84830146146c21786751cea3bac300809f0e3e14ac27e840e80530034051800b1e8e009c7df803b1b0a107c7dc80290332440c01b8fc10e9a1c7c06a89be806f002c7a38027001a107c7dc84111f5600a40f380331f5e12540338b210dba1b5c3a5873b002a2bc2019c46d2862060a014c4111f56107c7dc800d00763614014800b1e8e009c7df800101aa05e2006ce0b082e00342118f98801b0bbc21381531f723bac0058f47004e3efc019848310f620c4452882d20b216547d5800105e220ac7e0828125723ada005c061006e003402a8fc10016299a030c03703ce01a402a8f99006600347d9847d10f620dc3e0813b0216038478680a902ca03741028faf0c0a0c1c2d390350126382c20b8427010200fc92b857318ba02d40304093806e079c03480551f3200cc0068fb308fa21ec41b87c10276042c0708f0d01ba08147d7865f05be0cd405480a321d219d4775841309220f6c1a88fc91f85003602a8f9900d2165401b81e70066024c705855b1f7219d4241887b106e1f0447580cb001a36144ad812d0072095c8848fc08127109c7dc806900aa3e6401b81e70066120c43d8831114a20b43c684171f56028c2ca82f31f82499c4c18eeb127e30e47d784fd091a2cac94e8f0d154e076c12b8ba080d301540348fb314d20a5c6334069860e3efc212803703ce10a433a819900aa3e647dc84831c1610547d5855f21a6123c4dd8faf237e12343cb8fc12026002c0104055806e079c01d8d85026e00ac2108fbf0846236c705841f08224dd47dc86751f562414483899f0bd601a402a8faf092a3f043a6871f145d015604580e30f262eba01bc307006e041c02a8fbf1b0a03ac7058029046a000406a80931f7205e47d584110af505e60758e0b0bd631ac11d87b11f5e22ac08e88c51f81024e049841f1f31024e1e6857a80ab041c01b8d85060e08d402a80eb1c1610847cc84151f56022c00387b1106e0fa43ed8fa51f8244fc945809307d9041e01b8307098e453401b830705ea282c0108307229a0bd40758e0b246e00dc6c280d501d62a9413e8043060e0ee41508241085a090c4488e8d04be041a01bc037236d01562128fb8806f00dc0c081790bce473201bc30700fe00dc01d914f0312064c4a98055037640c40f8842f03ae180453c82d1094a447464e90fe83270c1c03f8189229e024401b82550b4e064c6e3911d006e266212ac3070dda3a144ef89ed03ae095487f412d865e002e0f3803b1f3241ec41687df106e121c2cb803305ee3ee4179831f02da3efc09688eb0f2a1c7c005856d0812453c18d831303e63ada17bc03b1f320bcc17b81e7063e0bfa17bc03b1f320bcc018830b12a60cdc17b8f0c866f0c1c3318fb31d0a11ec5ce921885ff3efc01d8f9920f620cc43a882d0f1a253478682ff1f5e121c17983070cc6104c7d585eb0116101c27e855b217e3ecc74284bb027613c218fc48706160cdc006800101460c7c4ad4337814623ac18fc4250ce90bfe17f8d85063e0cbe96f8f46863f0c2c17f8d8500763e6483d8833115a20b43ef8033007211cc071864712660cec2158313229e3adc46a916f1f490c2e2cb859306163e6217fc2ff1f320cbc06a831e865f0bcc7cc431fa0f620dc3d8831f000202aa18fc0a302ca19d42a08b06861710847df42ff8cc603f417f84390966236a17fc47320aa095c24d8fb90846104470581831f550bde0768043152643f217ace8507090bbe2148fbf0b2a260c7e082f1211a0bba179ce0b01d6079c2cb907b10622294178c001084e105c2148fb91f56498c7df42efa0f6054a04cd19b0131061e110818685d3000482642d38f1e42441fa944a85a341f457242bb804e08d2147c42912bd0a1e9e1930a850b07540eb81f504a9084613c821084eb4c7422c8d9c84b70e3c1e581e684b3404c62142518b3217543668634849338841a640c39aea359c0618d08847717ac5cb8c6a8457255c01642198c7e2b0a108c5b50b66) (ReplayFast.packedGroup 6 0x168c16e82db1fee005400f876503c2239c1c082e1001901e67798e3480cf1bb40c584b300cd01de01383b880d3277401380611566108420a8425026615cc25783ff00cd018601380690d4647f400b806080d32774034407592ae0464251802c80d3116c26885e1002e32c40138421082a10940bd8573095e019e0bf822a80cb067402c405b804e016402d8c4280c31084072405f80ca0cc202dc02700b20c7489f4059805208d202bc0350bc101363b9804c806b00d415240558d960d6c01387c9043619fc478827d0cde0bac12182450dfe45d201ac9a100ae439c02a8aa5156201641ad86cf219e0eb402d85b3006a04f402194530f42239c362805e806b016c02c85b300aa433c1d6835b154a4594558805721ce41e4030805f00ce042401a85092229019e22387110971018602d805500b2433c1d6805712ce46fc928805e80b70154191805900b6017e02b90e700fe015486783ad05461e1c5528ab10a2246fc226821680b740fc2db805a80b301541918787154a01fc02b90e70bde40fc1b480570f0e01fc87385ef00b2298c99686530bde4b3c0e687c280b31b9c78c85190d42017a02bd0e700aa2a9437289a100fe2ac415184f9089a046412f8aa280ab268402b80550f0e42bc0d7825f1b8e2ad45c0405780b201fc02b8055154a018436486d50a7650fc318890f21ce45344d08b0905461134551406180aa01fc87385ee80b3015487d84f900b2015c32893e880b32a9458f89a080af268402a87b3012a2a943c383b312ee09b402c4055954a0b1c4d0878706c1014e08c816303d501465a385c4809b19a43e940458d420f1c3f784f7003a166c2ea81410d1e194c097401d8f0a1c548df81af11ee00742eb93e080833a543f083e507e23a1a01cc5f9081d00a696f83af20fa00e403c807f229e00a40ff82b121ea1dac3b087671cee09bc138826d07720324020855b0abe1d2c02282ed09f24504063816304b5011601c807900520ac473b83af229e43d4138876704da1d8496f907d03fe09bc03f80c90082156c3a581d70772015c118804505523ba497791a103d9011650580f880834b7c1dc87610ed600e403c805700a601fc1188dc709ae43fc0168f4d12ae077c84f80f680534b7c1dc911c801b43fc4f4802c8017002c6bc800d0842361a006c055000e18fc000858d001635e40308d0b083e10446c18d7d0bd6426c45088a90f1a1ebc5d78d7f008a079c89881e91869002e1e680550042388402a80071a6a16bc0308d0b001a009c6c3800b21e620bc3c880290b2202c465e400b801a01446c0800b03ce250c0db90951b11002e006848700163622014c06700c201040268029008604642af80c6805301346c1804100c2342c00680271b0e43cc41988850d62079c0cc913100523624345870f22c101360308d0b001a009c6c390f31062229402a8007082635f42f5828280830184685800d004e361c879882d106a00c41de8055000e010424f849d0912079c6c48d7f0c8e01346a4826321421724870404d801a009c6c3830700aa001c2c883bd00c2342c5d9823702ce35540c38d35039e16bc3ec85eb009901060308d0b001a009c6c390f3106622146c18041036e0f040f38d890e3e4582020cd8300c2342c00680271b0e43cc41888a500aa001c6bf80411b12000431f88e48083360c0308d0b001a009c6c390f3060e01540038663094a079c89890dd1062229441b87b1105a2174000863f0506233c309856f01ae1dcc5878924801b003402a84c700ce01041e68ac309e645aa006c04108be003400080611a1600c402a80070b2218fc6c38271082a35246be80890be24c34416883720b2210a020c04100cf01541e68a6680a3118c23e847b1afe079c08e8d888083156c0208d651b06019c6c48051090611a40f3811d1afd01466b2804100ce3624834806100820142033cd8300aa001c2c880611a161ad424087db106622b490c8d55201e01468988a8a809b104c6be40418082079c8078d55009a010c00680911aca46cc08d8d7f01d2019c6c485a716c60a340ec814d0075013602081e7008601346c4846f090235fc8d78d82809b01040f3804300c2047408d8d7f01d211a46c18425009a05f2020c06101fa156c0cc400d800200340f38069008236242438aea808301d4034800d03ce000403b85a700c2342c0288d8300aa0f342388d7f067e008402084c50036020a03bc06900022baa03ac069001a079c0008d8108ca11f4520406980c2342c000800d03ce01446c18069084a361a034c45f00c2342c000800d03ce01446c18055000e16441e690f3106622b4034849d14cd01a66b28055000e362435a924b0dda10ac2448d7e801b003402191770af24a34076806114120452006c0611a1600c48bc8d891aaa47846c386490f2a360c02a83cd0019019e02a80070d6a16441e6846f0dc60b3425d91631a69018600084291b0e03ac02a800700c209bc6a4863f03ce109c2118d831af2120c83f90a080c310a46c380550916001a02ac59f00c208941178d351aca015403380bb1b1204446588d7b00d2079c03b807505ca355416e82db002a078c0e8915080eb359469a820d11aa01d43f28d5510063eea03bc59f0bb216d49b7822f2356292203ac00115c6279c16d89ef03aa0744314406980aa019c0888d7b00c232c405d8d89045e))) (q (q (ReplayFast.packedGroup 6 0x2d3c22f8a5116a627cc0488b5700b62d4428e8549029e068434593f10b960aac335806f204a2c4c5988dc100cf08cc8a4405b80aa2d3c29a83bf0a6a055c0488055169e117c5288b5313e6068434582ab0cd601bc5898b311e6a4bf45f3900f11c647441d7828880ab016c55f80551e69016e5a982bd13e501560488b5700aa2d4425d845f01362cfc37b839916a61dd452884e102462d2c315805b0872019c05984c080cf117c5288b4b13e61a5434d81a116620c9413a81f507f22c4a02dcb5301222d5c3ba853502ae2d2c31589f30a260ff452c885702de1a5434d81a1166200ec88e405580aa06845a584fd087612ec22f8a5113e602440e585490f0a2d5c0aa851d00de0f546cf8ff9075e115a02aca5116a62d2c315805b01222d5a025c0130efe151c1c88744808f000402391430711011e88e8015006a004c023896b228e004c0eb8547083a07e456c4047802600d42ea85d70a8e2b6200bc013002e009c2a3874c802f00d4009877f024a4daa009c6810a8e004c05d8017008e2d1c1aa8034808f004c02386790cfe1b1c04e404780260d6c1dc40138d02236c33f801303c2078c1e485470efe011c0258017168e1d2c87d92b7223a01544c182908097011c33f801303c200a42a386790efe1b241d1804b0e9604d415d404b8d02012c27b8e1c80971d9c3bf87010dba19fc02385470cf21b241d18091012600a400981e103c60f2404b80a100ce193c0cd80f303361c0404f8983046a4b5c02540a18596447204fcdcd1906081a023c67f0026078c0f083c9005219e4023809d815a23c488e40478d421b243658235227e17ba009c0290022011c009869f0d421b241f185ee8027004c056803503aa39da009c0150a8e011c3bf874b002600fc127409781221a0408c40938d0204249df40778ed601da043c325136101ee22f807a80c71d74031400586b6001200dc01b01fd003e013800e810b02bc15240838aea089a040c43713e501f671087d680f3164c0b340778ebe0272034c1f50415018e3b383ba80bb172c3db405b8ee6068a027c26b03ed00f645a8307050900ee192828480434b4c73d4015807a003401385a3189a005413c8029084a157c010803b201e03b402190c309f243f402c811100b900ee138802704f200842538625084a10848698c4d0b46408401d8fc3074a12a201dc00d09f244ea010c2c71c42105400684250842009c13c90d3005209c462685a3051e0d3401082d3075205c401d900f01da430c27c90fd21fe07ec050403ba0422a2200ac04f0b464a148aa9055007a0034013841500020ee42af855b0aba016c70291bf09ee100c00a86cd0baa00ec3be863b235218d200ad195002a168c9429155004e0b546f2844f0dd219542a7405ba0263442027c077232a005401e800d0aba013c1fb83471cee0bec2f1404f989a009c006855b23c206641568001055d00f601383b9007a00342ae855f084200a42d18027009e46fc27b805b04f209c4312861d00c630945fa8af721e20f74025c04b02ee2ddc010405b801a00a462685a3232a4784201801100b63e5c032c1631545018e014802700c9013e01e8415084200a462685a3004e013c138861d00c601961a6913900c9018e43e90ff03aa29fa027c03d084200a462685a3004e46548f080110806016c02780631c0a2c9456d83df205d016e04882872041013e0138001001a029c27983df069900f6006855d0abe108421285a3004e0b1c1dc803d09f23394658936f0422013a01ec027077200f41638ce50422168c9b78cb1001a013e027877d22024472027c5a304e2016a01ec02707720b1c006802909ee1b34a1e863b009e00d400680bb0baa00f49df404f801a009c1dc82c7017600a42d191550efa10f41fb8251012e368a01dc00d0d9a0b1c05d8029061e00ec2ea803d23c21df421e87311c3a0414027403d989a09e4138820103aa017408c83a50079018612e8a791b7900f601e8ca4801b009c1dc8017004e018400682c70b3247f434e869f0b0a016a030c00d0f9a339410890cf00c209c42184061801a08f42cc8cb100b7237488e400d80b6009c00683b900c20196013829b054a09c403240618052018202dc02900b609c489c8061884217ba02dd055004e411c0068059086206742f7401780ee016c39f8091001a009c0309055250e466400b861900d20d9452e85ef05820822034c05b00c2466400b92870e7e01a2030c62500b7168402d868919621084345871512f60f7401485ee80b7016c21081b880b7168401390fb1b8e1e14495807d0c0e16145fa891525560184823836b084200a402d835280d341545334061852606bc8df400d801a01840138ab300f244940344079801a01e432a806880f31e040138029001a018455983b90b4601e482391950a8e004400a856105be06b416a80270c762c14173830280f3168c013891304f209c4355806705be1c048888213026a06cc5b840678d56005400f81e103fa240a006c5a3001a019c16e82db002a006c0f1810104e219ca033c00d0122422401383b90caa19648fe806720aa478425a8001014d019e312800da112009c1dc85a3049601e413c800d0afe195432c91fd19ca020416c830d1f2a06ac0d981b509aa03ec0334081a3fa42241dc8015003e03b44738067a1fe019a006c07904f2092c84480270772) (ReplayFast.packedGroup 6 0xfc9058277009e005c023805b810a44743c18098808f09ec13b801704de03ac0238427168d01563c080b8809f09bc01f827701d602f401e81d7009e01543498163223a079c12d801b03da0f440ae8225012a0d6202ac04f01d609dc13780bd007a00fc524801b008a011c0b1876704b605743e7404f81d609ec13b826f017a00f43a380171492011e022829102c608840fa90ff03d501163418221146900f686889a08033006458e403b8026140a01bc30520e900ce81f83ce80630cb40c8402f80fe0012004c029000b00c46b390030062359c023803b03d600c46b380451ad600146b68033006d00160188d67014600bc6bb80051ae60024699841f007900be0228d6b007607ac01786050062359c2c987690016107c6b88ffb02da103448b8d46807700c46b3803b0062359c2d4841f1ae203ac68485eb009e35dc02a8d53201e45dc24b82571ada252446240558062359c2d4841f1ae2282c016804f1aee11dc2f580eb1a1250bc6b68b75175d013e018921f1acd011e2118d08808b00c42088d66806f107c6b84031806200546ba4031806200dc6bb4031800201146b88481006100de1e68005049201e2018c0811a1200c40228d7110f620c44528833110a011c1e680370c0a3fec472804f001605c42964045808e03ac2098d6b0bd6015402d8047079a342401b804521e635dc41888a50762002c1368de70492019a022c4ab008a01e202ac05500b7011c2ca83bd092603bc0408d0900b635dc044847b082600b46b585eb201e49546a9800b03a6192413587211822420c1eb80bf1ad10226040805b1aee342402390f31062104c4528d6b0bd60ec4167800a810303ac023405b823a011a02acd6d08c6156c016404f84da379c31f8d72808f0f340278055006e011c005826d154a08941244055879a0202023c04f03d6359c2ca8d0900b643cc0b5826b1062256c452808b00aa35ac4c88046809f013c6bb8079800a019a027c1eb1ace2eb4027800b0102342401b823704da01e46a9834704ce093476081dd08820fda027c1eb1ace013c68480819ace07ac0408067000a35dc243907b000220cc41888ad114a3764310800a810307ac6b380811aee121c83d8833106222b4452839f001609dc069848b1ae502066b3867703d6109c93d8d710016120c00080550e4a24ea033cd73016208d410c405b81fa359c24183eb0ab635c201bcd091a8e17b401b8d77000a35cc02d930120b207ba02dcd671a12351c13180310b2a016c3d388a124620aac84c405b9a8e342482c80371aee00141248c3f1a6500de6848d471ace4a846b8806703d600dc6a38d671a1202242f6826300b643ca033cd091a8e02242f682631ace121c83d805ba1523304416905905564c0201bc66308be383480782cf1aa600dc0054045808a015631f82c71ae501160228b5e808f104c6b840459c1a0014124403d8b4e34246b886050b8e047432981eb02da00f46b38483018610bc5b985c3069900f6684811d03d605b4017858d000218fc3fe803a8013236c20f845f1a1200f40f585af039e16346b884111ad601140048d76808b35c40b6802f0c0a3fec3b4844310ee10340058d6d1aa6261c6a3403d8b5e073c20f8d7111b612b424b8d771ada110c01dc4111ad5008602d8b4d13e60154544801516a600840528ae7007a2d5c29182bd157e447406a802900ce011c022803b0b8e020427b933080cf016c0498b4c808b015401e8a8913e600840528ae7223a00a406a8b5316ae0af455f805b169a148c023803b010213dc022822f1b6d011e34593f1269900f602a8a8913e600840528ae7008e06845a58b53057a2afc01e805b169a13a42e580a3002a077c2a391f5085e0ff452c8855223a035442283fb07a60be45288be70cd62cc2010c05b169a27cc0338047034213a45a985cb0a8e008402a8b4b002a2944969811900de070c3358e991d26349c5a78b3106f608cc57d87e880cf016c5a689f300aa2a240df8b53169603145ab82bd157e2944969811900de13ac0e1807b01b62d3c3da821d0f8e2cc40908142804300841e6805b169a0154544801513e62d4c28d851f0a46120c5a88b57099a1afc02386df0342172c03381191ba5019e20b8fc918de06ac0da8985021a1d0c0148aa28043016c5a68055151200545a989f300ce147c2918b5116ae133435f81df008e1b7c0d085cb1c32105c7e4812b0041019e02d88db00b62d3403384270ab63854049c4eb14a1019e02d805525a6046473c405b8a822d2c00a8b5313e6016c5ab8a51008e0684321866b05562d3c5988b131e6a13cc38a86ad024e23fc45d844b05bd016e4f98055151206fc5a98b4b018a016c2908b5101e22d3c86588550f8e29440378123038613940b6814280b727cc5a98b4b018a016c0338b4f219621544228a5100de18fc85e403d93e62d2c0628b53169e432c42a88c309c6020401e911c80cf2d4c4f982bd157e0adc57384f3012e06845288b530b9627cc03784ef0cd60aac80d8db51662019c589405b96a627cc15e8abf056e2b9c00a805b09e6407404981a1012f007488e409389de294202dc01512c240148a3911c80ab01545a691fb00aa2d345288b4b002a2d4c4f981a103960aac335864316262cc45a78f3517ce1ab42798715017a432407a928d04a6112c975405593e62d4c15e8abf00aa)) (q (ReplayFast.packedGroup 6 0x28043ba862d0002269c4ea837713e2069c1e1403387720062015ce9d13f100a69f28018803f006400d93d3136a06f44d3401b8002275200ccf35003200844da81a1134e2c9400d832d003e26d2012c005140203c483a87d513f5007e88e89a103ea00145008021173227dc3e889f909e600dc8e1815b2271006e0028a01173227dc27787d1005a13cc4fc4019804206844d38b251342447400c801b065a13bc00d89ef134e07144fe802d00720d7414e401b8a8a269c4fe81f513ea00ac279805d13f100664d381c50342001450089f70d164fc4276937307a227c437b83630e51005e08c80248027117c08c86b100f6117c08c816300230014005845f00222c1c03d8a008023001400580110772433c22f800101be0ddc1ae81a1060e0af4094832100264fc452d8a9116922cf40908103019d004e00280110ef20d74183845f01ce004c00b86970d7a22fc46088b70036006410f401b949e040c54340198dee069c31c8726802f4cfc5264013800a172c008c45f0049002e0e68789215e0c9c01a40058a8e0012003c00704f9001600a8005002e002c02a4005800a189400280110e66002c73b804b051613ea008c00d000b00140098011255a006471081df00ae17ba00cc0130022001411492ad1c42077c2f7401383be09a404880050016046400892ad1da2388403240118022004c9ee86fd0df6006401d874f00ad006600880130f020244002800b0f7e133413493dd0e02157c27b86e51c3a077c47a80b10f96006c1ef80190fb9006e1a581d71c2d0046002800b0f02024413480110abe199c066874525960d2c380829904da0a42008c00504d20cb43c08091002200dc0938175019a424a008c09100161efc13481df0f0215840d78163223a451c14a804127224b2a002c00b0122046400d81df00161e04002801302b213dc022400584d2004487f801b03be00140058781263a13ec02280cd05f9006e1348011001605fc009806d0bf90046005809104d2014a002c011000a09a400d81f92239001600f800503d61e04005809100e6058a002c0050f0201cc00990fe802300140058781207e00a4009872f0dbe1aa4101801115e209a41e740298f0201cc00287810e8a1c0426681df0052178403f803280531e0404881590b82157c09c400580161e0400281ad0262158427d801306121704965859f027d006e3c08091159a075c1dc9092800b006c18080cd0f021d14031800b099a2cac014826900fe077c18080cd11ea01c42fe80048053006c18080cd00161334595809100da077c134917b09f601d200dca5f0b4e006a00fc00b0f7d006e52f86a30d4e1a34005c1df04d2002c00980290036007c02184f3008e44fc1a690ff10fa07d488e404780b22682021c5ef1c42404c02c805e803f002c0098269003e47d4312867d0f0202ec36f806b067a01dc16380831419006e00585430052007c8fa862503be09a4009878101220ccc196804300360d6c342867d002617bc246804703ea0214034404785a62a8c028800703aa0334136895f065605b40b040439c42010c279803680874bc403e401f84d23cd2005c7810122077c005801f008618940038bd88087007c553801517b1002e0ef800b002a010a005c1df0f020244005862526f2514c5ec40458e8a387447a40438a861e04266808d096e182c20c403d8122000401e83b927a62a9419383a0807300542a281cb16d600e41658011008602da01cc54503961dac3b080bd021e102c8d080391c5900fe0d88fdb002a13dc8a381d711b60634136842f0cf60a440fc82c7157214ec030403d8042024402d8b6c80570e1c8f8875f0ec205cc1488295078a083c63d8273138d003e5e3800e804b28e403d8b6c8037009496f801b12860d6c08c84ad0bdd009600d80251286047408c8043022a03a4015895d07bd00ae2248cb921c9009600d895d004a12ac0099179023a169c021801b12860f7c83a802b11da2e0c196402ba8a60992012c1190037006c0898499095612b4048894306b64b7c95b85a723f6072c967897b065a0edc83a81b30d8a17ba00dc0911286003e495868a801702442a6878104d200548494007800e09dc13d80470a9a2d1c01f93c1241619f42d3826f082e002c007822103f2500c88e400f8a9a2d1c1488a48801723b457e400784de00fc13b803d016a02f4003800b03ae011400d81ed079600940fc8048801709dc5244007801e108c01e81d704de09dc13d8257000e08c4005802b1f36019c7d3402b84ee00f412b827b04de011c0eb8423001e001c07581e70462002c0158225041a117c20b84271dce019c15a804f00f23b8c7598f9105d23e3a03ccee70b2a21ec67a8b5d105a0fa415590591f3e20ac772404f83ce002c0158465165204dc05d8993009d019e2db913916c24472003c00700b2088c005829f0c7e16341fa8ee3082e444c7c888a1011e416498383ef04fe09647c7400f884600f4137803f04ee14fc110822d00ce002c003800f07ea3b8c1238eb280cf09dc01f803d03ae02f411090cf03d9003e1fa800e80b70afc500404f8b2a423c43d4047817a013c2d3826f007e09dc075804703ce019c00b868d0ca6195403c92b70656016a03cd40302c5019e027803f2416013c13b80eb008e079c345869302c5011e027803f04ee011c905868b1bd21a4c1e54047809e) (q (ReplayFast.packedGroup 5 0x3e1d3811914722d7c12d84eb048205144c4841a801b0e9c88e40098006001c56183a700120c1c20d80230729002652b91fb16be13ac001806f000e2b0c00483a7223a0e240028b6d0eee0c941e88b39088a4ce2003c2b90007000c0058021134e001c00689c5062a0c44017400d934e000c0058005140200348fd892b029e27dc26d89f913ea048c1ea8f35223a432405e89f1001e27ec28e88bd087612fc43c400fa3f6468401f846a801b001c001800b1e6a447400684f9054e021c1bc802d134e000c00e84e513f10036001800b223a001c00281630232047c12d837902b62622003c3070006002c01089a7038a0014500800723f613e44da81c11046209c3e3881d001a27141948147004900361838003001600840028a01000e47ec4da81c1104e2164411886d064a27bc00189a70a82057c4fa81ad0002275400689f9139a00741e98ac513c500362728a8e800f009c1838003001600844d381c5072e27f40028a010eea27dc2758145136a001c19289ef029e003c2a489f913ea1a6c3158a8f10e221b4414818f27261c5c3898719204d001e01a8003934e000c28d81a113fa00145008775002a00349678021164a0e5c00c8007136a2c8c29189790a4227dc411881f13f6230c07889f909ce1a549f191df03923ed2003c0190006146c00a92cf0042001450091f1000e0db41b189d513e2459c88e40078006146c00a91f10ec21d740e58019259e2c94010800d034200145008319103e204c79a911d000e2a54348823713e2456c00d814913f627e428a8197032a14e410a40198006146c00a801923e21d740d092cf00420d7418c8823118607145928005140227f400089d506fa27c437b801b13f2007c4fd853913ee4fc42768e110c7e1b0200fc1a10006146c00a92cf00422c941ae8019000227541be89f1003627e418c881f10260d04164812709de00c200dc3191046230c45a89fc80330684001851b002a4b3c010835d0632208c4368005140226d41c785230a4227dc4fd80f10055005600181a1000a28044fe8015003226d429189f709e627e44fa886900b900669e9801a802b06844fe8005002a136c0018a0100423cd488e801906ba0d8c003824113e100662e587750c960c643ab88251bbe22ba001c019219e06844fe8003005200640028a010066009c00089a713aa4f4c1bb89b513e21bdc0a5804d003e27da012c02513f1007e03f85410bc20c4430440038052007c00c8789034227f40028a010eea433c4db89ef006e278c0398001060e269c4ea93d306ee26d44f886f70296172c2778ef10006079406088be806f068400c89b713de1a5c86789fd000a) (ReplayFast.packedGroup 4 0x240008b5f000e008400581a1000615045ad8a57259e13cc5b288692691000600480070042002c0d080030002001452a82ab0cd62c5c2208b34800b00040048f548003001c010800b0006000415e80d88003001c01083b9060e433c0008541259e13cc26d800b0342000c1908367152e0ddc2e586c3119222fc4378859000a294c3358b32800b001c010800b034200143b9862b034a069c5a14005800600145b6800d057a2b1a006c005000e00841dc8b6d00160684001832114b619ac59e4009800e0084005800508be1a2c004803d02320042004c00300120af400380210772000400581a1001a4f4c06c8a3d06420c5a006c0070042002c002845f0d16004c0d04009800e0084867845f001600141c48383002d001e00182bf0012068452b84ef000601bc1d38a81000a2db43bb80071586071c5ad9349071244745b2800d151a003c5af93f108aa2ce40118be707a20b2417c8b45088a44e437b80d1063208dc0cf91e3103d003e0e580050a8a13cc38a91c9005a054416f9136801b295c1d38a81000a2db45cc836f03822d7c068882709e603c4090881d16ce2ce4282843920e900260028b6d0eee001c56183a70006295c0378009151a0dbc00682b315de003c00a8b390836048446384e5003a2d9200ac3250045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31237 : (runProg 6 (evenMask 217) (s31237,get4 s31237 0) p31237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,Z7789,(R u1 Z3 1)⟩,⟨Z961,(R (R (R Z4825 u26 26) u72 72) u90 90),Z961,Z961⟩,⟨(R Z1892 u38 38),Z6091,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6980,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3743,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1130 24),Z5091,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2153,Z6486,Z2153,Z2153⟩,⟨Z3003,Z7139,Z3003,Z3003⟩⟩,⟨⟨Z463,(R Z4044 u72 72),Z463,Z463⟩,⟨Z1390,(R Z5370 u120 120),Z1390,Z1390⟩,⟨Z2303,Z6711,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z7488,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R Z4648 u103 103),Z708,Z708⟩,⟨Z1536,(R Z5735 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6834,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7681,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7847,(R u65 Z30 65)⟩,⟨(R u82 Z998 82),(R (R Z4901 u72 72) u120 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6151,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2797,Z7005,Z2797,Z2797⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨(R u24 Z1187 24),(R Z5191 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2176,Z6534,Z2176,Z2176⟩,⟨(R u127 Z3050 127),Z7172,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4136 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨Z2358,Z6739,Z2358,Z2358⟩,⟨Z3195,Z7611,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4734 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5958,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z6853,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,Z7700,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z4945 u76 76),Z1051,Z1051⟩,⟨Z2107,Z6255,Z2107,Z2107⟩,⟨(R u24 Z2874 24),Z7065,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u24 Z1203 24),(R (R Z5228 u26 26) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2212,Z6590,Z2212,Z2212⟩,⟨Z3095,Z7365,Z3095,Z3095⟩⟩,⟨⟨Z586,(R (R Z4316 u26 26) u90 90),Z586,Z586⟩,⟨Z1470,(R (R Z5525 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6776,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3222,Z7637,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z761 15),(R Z4768 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6880,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7731,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,(R (R Z5009 u76 76) u120 120),Z1085,Z1085⟩,⟨Z2137,Z6311,Z2137,Z2137⟩,⟨Z2961,Z7118,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1287 u81 81),(R Z5324 u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2246,Z6671,Z2246,Z2246⟩,⟨Z3115,Z7433,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z660 79),(R Z4440 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5570 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6815,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3250 127),Z7658,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4798 u72 72),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6042,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6935,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3500,Z7759,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7794,(R u1 Z8 1)⟩,⟨(R Z967 u81 81),(R Z4838 u72 72),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1897,Z6099,Z1897,Z1897⟩,⟨Z2762,Z6987,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R (R Z5104 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2163,Z6495,Z2163,Z2163⟩,⟨(R Z3013 u90 90),Z7144,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4052 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1399,(R Z5415 u120 120),Z1399,Z1399⟩,⟨Z2328,Z6719,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7582,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨Z1546,(R Z5818 u103 103),Z1546,Z1546⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6838,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7685,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z4908 u76 76),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6163,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2806,Z7022,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u38 38),Z3816,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1191 24),Z5201,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2180,Z6546,Z2180,Z2180⟩,⟨(R u127 Z3061 127),Z7331,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5462,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6745,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3200,Z7621,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4740 u72 72) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),Z5970,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6861,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3373,Z7707,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z1058,(R Z4955 u76 76),Z1058,Z1058⟩,⟨Z2112,Z6274,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z7081,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z2219,Z6599,Z2219,Z2219⟩,⟨Z3100,Z7387,Z3100,Z3100⟩⟩,⟨⟨Z618,(R (R Z4372 u26 26) u90 90),Z618,Z618⟩,⟨Z1479,(R (R Z5531 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6782,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3226,Z7641,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z787 79),(R Z4773 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6011,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,⟨Z3437,Z7736,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3716,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u24 Z1092 24),(R Z5045 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2141,Z6335,Z2141,Z2141⟩,⟨Z2977,Z7123,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1350,Z1350⟩,⟨(R u36 Z2256 36),Z6683,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3119,Z7439,Z3119,Z3119⟩⟩,⟨⟨Z686,Z4464,Z686,Z686⟩,⟨Z1510,(R (R Z5579 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2513 49),Z6820,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3256 127),Z7663,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z934,(R Z4807 u72 72),Z934,Z934⟩,⟨(R u36 Z1822 36),Z6058,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2705 49),Z6943,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3506,Z7763,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,Z7834,(R u65 Z19 65)⟩,⟨(R u24 Z976 24),(R Z4857 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6122,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2776 u38 38),Z6992,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z5114 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,Z6515,Z2168,Z2168⟩,⟨(R Z3017 u90 90),Z7162,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z492,(R Z4080 u76 76),Z492,Z492⟩,⟨Z1403,(R (R Z5419 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2342 u111 111),Z6727,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3182,Z7588,Z3182,Z3182⟩⟩,⟨⟨Z718,Z4692,Z718,Z718⟩,⟨(R Z1551 u90 90),(R (R Z5825 u103 103) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2544 49),Z6844,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z7689,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1012 82),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1990,Z6234,Z1990,Z1990⟩,⟨(R u127 Z2847 127),Z7030,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨(R u24 Z1195 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2184,Z6558,Z2184,Z2184⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4200 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u76 76),(R (R Z5510 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6766,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3211,Z7626,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z745 79),(R Z4752 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),Z5983,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z6872,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7723,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u81 81),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2125,Z6282,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z7109,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3874,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1273,(R Z5265 u120 120),Z1273,Z1273⟩,⟨(R Z2236 u111 111),Z6618,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3107,Z7396,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4396 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R (R Z5537 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2393,Z6791,Z2393,Z2393⟩,⟨(R u63 Z3232 63),Z7647,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u100 100),Z6022,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2667 36),Z6896,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3456,Z7740,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3724,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1109 82),(R Z5070 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2145,Z6347,Z2145,Z2145⟩,⟨(R Z2988 u26 26),Z7127,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4000 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5338 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2265 u48 48),Z6695,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3123,Z7444,Z3123,Z3123⟩⟩,⟨⟨Z691,(R Z4504 u120 120),Z691,Z691⟩,⟨Z1520,(R Z5605 u120 120),Z1520,Z1520⟩,⟨(R u49 Z2519 49),Z6825,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7673,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z940,(R (R (R Z4814 u26 26) u72 72) u90 90),Z940,Z940⟩,⟨(R u36 Z1832 36),Z6066,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),Z6971,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,Z7767,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7841,(R u65 Z24 65)⟩,⟨Z980,(R (R Z4878 u72 72) u103 103),Z980,Z980⟩,⟨(R u102 Z1955 102),Z6131,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),Z6998,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1183 24),Z5141,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2172,Z6526,Z2172,Z2172⟩,⟨(R u63 Z3031 63),Z7167,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4104 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1413,(R (R Z5425 u26 26) u90 90),Z1413,Z1413⟩,⟨(R Z2347 u111 111),Z6732,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3187,Z7600,Z3187,Z3187⟩⟩,⟨⟨Z722,(R Z4724 u120 120),Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5850 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6848,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,Z7694,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3642,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1044,(R (R Z4934 u76 76) u120 120),Z1044,Z1044⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u24 Z2863 24),Z7035,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3848,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1199 24),(R Z5219 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2188,Z6566,Z2188,Z2188⟩,⟨Z3091,Z7351,Z3091,Z3091⟩⟩,⟨⟨Z580,(R Z4243 u120 120),Z580,Z580⟩,⟨Z1455,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1455,Z1455⟩,⟨Z2381,Z6771,Z2381,Z2381⟩,⟨Z3216,Z7632,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),(R Z4757 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),Z5990,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2624 113),Z6876,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7727,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2133,Z6290,Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z7114,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3880,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5310 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2241 u111 111),Z6655,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3111,Z7426,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R (R (R Z5561 u26 26) u90 90) u103 103),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6809,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7651,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u82 Z906 82),(R Z4788 u72 72),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨(R (R Z2694 u100 100) u120 120),Z6921,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3463,Z7755,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3737,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u82 Z1120 82),(R Z5085 u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2149,Z6450,Z2149,Z2149⟩,⟨Z2992,Z7133,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R Z4024 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,Z5351,Z1377,Z1377⟩,⟨(R u112 Z2280 112),Z6705,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u63 Z3140 63),Z7456,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R Z4628 u103 103),Z702,Z702⟩,⟨Z1529,(R Z5706 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7677,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z950,(R (R (R Z4820 u26 26) u72 72) u90 90),Z950,Z950⟩,⟨(R (R u36 Z1840 36) u40 40),Z6079,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u113 Z2738 113),Z6976,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,Z7783,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z7791,(R u1 Z4 1)⟩,⟨(R Z964 u81 81),(R Z4827 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1893 u38 38),Z6094,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2750,Z6981,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3745,Z194,Z194⟩,⟨(R u24 Z1132 24),(R Z5099 u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2154,Z6490,Z2154,Z2154⟩,⟨Z3005,Z7140,Z3005,Z3005⟩⟩,⟨⟨Z472,(R Z4048 u72 72),Z472,Z472⟩,⟨Z1392,Z5371,Z1392,Z1392⟩,⟨Z2304,Z6713,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z7572,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4652,Z709,Z709⟩,⟨Z1540,(R Z5740 u120 120),Z1540,Z1540⟩,⟨(R u113 Z2534 113),Z6835,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7682,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7848,(R u65 Z32 65)⟩,⟨(R u82 Z999 82),(R (R Z4902 u72 72) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6155,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2798 102),Z7006,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨(R u24 Z1188 24),Z5193,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2177,Z6535,Z2177,Z2177⟩,⟨(R u127 Z3051 127),Z7304,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4144,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R Z5440 u120 120),Z1427,Z1427⟩,⟨Z2367,Z6742,Z2367,Z2367⟩,⟨Z3196,Z7618,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4735 u72 72) u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5959,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6854,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3355,Z7701,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3652,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1052,(R (R Z4949 u76 76) u120 120),Z1052,Z1052⟩,⟨Z2108,Z6262,Z2108,Z2108⟩,⟨(R Z2880 u40 40),Z7067,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1204 24),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2214,Z6591,Z2214,Z2214⟩,⟨Z3096,Z7374,Z3096,Z3096⟩⟩,⟨⟨Z587,(R Z4340 u103 103),Z587,Z587⟩,⟨Z1471,(R (R Z5526 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u112 Z2386 112),Z6777,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,Z7638,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z763 15),(R Z4769 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5999,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6881,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,Z7732,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨Z1086,(R Z5010 u76 76),Z1086,Z1086⟩,⟨Z2138,Z6314,Z2138,Z2138⟩,⟨Z2965,Z7119,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z5327 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z6675,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3116,Z7434,Z3116,Z3116⟩⟩,⟨⟨Z669,Z4444,Z669,Z669⟩,⟨Z1504,(R (R Z5571 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6817,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7659,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z4799 u26 26) u72 72) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R Z1817 u103 103),Z6043,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6936,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3501,Z7760,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7795,(R u1 Z9 1)⟩,⟨(R Z969 u81 81),(R Z4852 u72 72),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1905 102),Z6106,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,Z6989,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R Z5108 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2164,Z6499,Z2164,Z2164⟩,⟨(R Z3014 u90 90),Z7151,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R Z5416 u120 120),Z1400,Z1400⟩,⟨Z2338,Z6720,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7583,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R Z1547 u90 90),(R (R Z5820 u103 103) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2541,Z6839,Z2541,Z2541⟩,⟨Z3317,Z7686,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R Z4910 u76 76),Z1006,Z1006⟩,⟨(R u102 Z1968 102),Z6165,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),Z7026,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3817,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1192 24),(R Z5205 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2181,Z6547,Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z7335,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4184,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u90 90),(R Z5496 u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2373 u38 38),Z6746,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,Z7622,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4744 u72 72) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5971,Z1629,Z1629⟩,⟨Z2594,Z6869,Z2594,Z2594⟩,⟨Z3375,Z7709,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z4963 u76 76) u120 120),Z1063,Z1063⟩,⟨Z2113,Z6275,Z2113,Z2113⟩,⟨(R u49 Z2930 49),Z7106,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,Z5245,Z1248,Z1248⟩,⟨Z2223,Z6607,Z2223,Z2223⟩,⟨Z3101,Z7389,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4376 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R (R Z5534 u26 26) u90 90) u103 103),Z1480,Z1480⟩,⟨(R u112 Z2390 112),Z6783,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3227,Z7642,Z3227,Z3227⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4777 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6015,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),Z6890,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3451,Z7737,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z149,Z3718,Z149,Z149⟩,⟨Z1096,Z5057,Z1096,Z1096⟩,⟨Z2142,Z6342,Z2142,Z2142⟩,⟨Z2979,Z7124,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5333 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u36 Z2257 36),Z6687,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3120,Z7441,Z3120,Z3120⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1514,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6821,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z7664,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z935,(R (R Z4810 u72 72) u120 120),Z935,Z935⟩,⟨(R u36 Z1826 36),Z6059,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2706 49),Z6944,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7764,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7836,(R u65 Z20 65)⟩,⟨(R u24 Z977 24),(R Z4858 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6126,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2777 u38 38),Z6995,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5116,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z6519,Z2169,Z2169⟩,⟨Z3018,Z7163,Z3018,Z3018⟩⟩,⟨⟨Z503,(R (R Z4092 u76 76) u103 103),Z503,Z503⟩,⟨Z1404,(R (R Z5420 u26 26) u90 90),Z1404,Z1404⟩,⟨(R Z2343 u111 111),Z6728,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3184,Z7594,Z3184,Z3184⟩⟩,⟨⟨Z719,(R Z4700 u120 120),Z719,Z719⟩,⟨(R Z1552 u90 90),(R Z5827 u103 103),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2546 49),Z6845,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7691,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R Z4924 u76 76),Z1016,Z1016⟩,⟨(R Z1998 u40 40),Z6235,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2850 127),Z7031,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1196 24),Z5209,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2185,Z6559,Z2185,Z2185⟩,⟨Z3085,Z7343,Z3085,Z3085⟩⟩,⟨⟨(R Z562 u76 76),(R Z4224 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5513 u26 26) u90 90) u103 103),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 Z2377 112),Z6767,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3212,Z7629,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z747 79),(R Z4753 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1654 u88 88),Z5985,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2621 113),Z6873,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z7724,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u81 81),(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2128,Z6283,Z2128,Z2128⟩,⟨(R u113 Z2946 113),Z7110,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,Z3875,Z364,Z364⟩,⟨Z1274,Z5266,Z1274,Z1274⟩,⟨(R Z2237 u111 111),Z6619,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3108,Z7417,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4400 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1494,Z1494⟩,⟨(R u102 Z2394 102),Z6806,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),Z7648,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4784 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z6023,Z1765,Z1765⟩,⟨Z2669,Z6898,Z2669,Z2669⟩,⟨Z3458,Z7743,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3726,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1110,(R (R Z5074 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2146,Z6410,Z2146,Z2146⟩,⟨(R Z2989 u26 26),Z7128,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4004 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z5339 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u112 Z2269 112),Z6699,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3124,Z7448,Z3124,Z3124⟩⟩,⟨⟨Z692,Z4508,Z692,Z692⟩,⟨(R Z1521 u26 26),Z5606,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2524 49),Z6826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7674,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z941,(R (R (R Z4815 u26 26) u72 72) u90 90),Z941,Z941⟩,⟨(R u36 Z1833 36),Z6067,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),Z6972,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z7768,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,Z7843,(R u65 Z25 65)⟩,⟨(R u24 Z987 24),(R (R Z4886 u72 72) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1958 102),Z6135,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2788,Z6999,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1184 24),(R Z5145 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2173,Z6527,Z2173,Z2173⟩,⟨(R u63 Z3037 63),Z7169,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4112 u76 76) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1414,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1414,Z1414⟩,⟨Z2348,Z6736,Z2348,Z2348⟩,⟨Z3188,Z7601,Z3188,Z3188⟩⟩,⟨⟨Z723,(R Z4728 u120 120),Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5891,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6850,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z7695,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1045,(R Z4935 u76 76),Z1045,Z1045⟩,⟨Z2084,Z6250,Z2084,Z2084⟩,⟨(R u24 Z2866 24),Z7036,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z292 102),Z3849,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1200 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2189,Z6567,Z2189,Z2189⟩,⟨Z3092,Z7357,Z3092,Z3092⟩⟩,⟨⟨Z581,(R (R Z4257 u26 26) u90 90),Z581,Z581⟩,⟨Z1464,(R (R Z5519 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6773,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3217,Z7633,Z3217,Z3217⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4761 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1659,Z5991,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6877,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,Z7728,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1079 24),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2134,Z6291,Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z7115,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3881,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5311 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2242,Z6659,Z2242,Z2242⟩,⟨Z3112,Z7429,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4419 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),Z1499,Z1499⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6812,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u63 Z3247 63),Z7652,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4792 u72 72),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1811,Z6031,Z1811,Z1811⟩,⟨(R Z2695 u120 120),Z6922,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3465,Z7756,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3739,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u82 Z1121 82),Z5086,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2150,Z6454,Z2150,Z2150⟩,⟨Z2994,Z7134,Z2994,Z2994⟩⟩,⟨⟨Z455,(R Z4028 u72 72),Z455,Z455⟩,⟨Z1382,Z5352,Z1382,Z1382⟩,⟨(R (R Z2292 u76 76) u100 100),Z6706,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3151 127),Z7458,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,(R Z4632 u103 103),Z703,Z703⟩,⟨Z1530,(R Z5725 u103 103),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6830,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z7678,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z951,(R (R (R Z4821 u26 26) u72 72) u90 90),Z951,Z951⟩,⟨(R (R u36 Z1843 36) u40 40),Z6083,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2739 113),Z6977,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,Z7784,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z7792,(R u1 Z5 1)⟩,⟨(R Z965 u81 81),(R (R Z4835 u72 72) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1894 u38 38),Z6095,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,Z6982,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z195 1),Z3746,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1136 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2155,Z6491,Z2155,Z2155⟩,⟨Z3008,Z7141,Z3008,Z3008⟩⟩,⟨⟨(R Z480 u26 26),(R Z4049 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,Z5372,Z1393,Z1393⟩,⟨Z2318,Z6715,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7576,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4656,Z710,Z710⟩,⟨Z1541,(R Z5750 u120 120),Z1541,Z1541⟩,⟨(R u113 Z2535 113),Z6836,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7683,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3617,Z7850,(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1000 82),(R Z4905 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6158,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2799 102),Z7007,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨(R u24 Z1189 24),(R (R Z5194 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2178,Z6538,Z2178,Z2178⟩,⟨(R u127 Z3056 127),Z7326,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4160 u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1429,Z5458,Z1429,Z1429⟩,⟨(R (R Z2369 u38 38) u48 48),Z6743,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3197,Z7619,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4736 u72 72) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5966,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6855,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z7702,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z4951 u76 76),Z1053,Z1053⟩,⟨Z2109,Z6263,Z2109,Z2109⟩,⟨Z2912,Z7070,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),(R (R Z5233 u26 26) u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2217,Z6594,Z2217,Z2217⟩,⟨Z3097,Z7383,Z3097,Z3097⟩⟩,⟨⟨Z588,Z4344,Z588,Z588⟩,⟨Z1473,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1473,Z1473⟩,⟨(R u112 Z2387 112),Z6778,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3224,Z7639,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6007,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6882,Z2645,Z2645⟩,⟨Z3433,Z7733,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨(R u24 Z1090 24),(R Z5036 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2139,Z6319,Z2139,Z2139⟩,⟨Z2966,Z7120,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R Z3898 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5328 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u36 Z2251 36),Z6678,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3117,Z7435,Z3117,Z3117⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨Z1508,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2510 49),Z6818,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z7661,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R Z4800 u72 72),Z917,Z917⟩,⟨(R u36 Z1820 36),Z6051,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2700,Z6937,Z2700,Z2700⟩,⟨Z3503,Z7761,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7816,(R u1 Z12 1)⟩,⟨Z970,(R Z4853 u72 72),Z970,Z970⟩,⟨(R u102 Z1906 102),Z6107,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),Z6990,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3763,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1174,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1174,Z1174⟩,⟨Z2165,Z6503,Z2165,Z2165⟩,⟨(R Z3015 u90 90),Z7158,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4072 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,Z5417,Z1401,Z1401⟩,⟨Z2339,Z6721,Z2339,Z2339⟩,⟨Z3175,Z7585,Z3175,Z3175⟩⟩,⟨⟨Z716,(R Z4684 u120 120),Z716,Z716⟩,⟨(R Z1548 u90 90),(R Z5822 u103 103),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2542 49),Z6842,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7687,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1010 82),(R Z4919 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1970 102),Z6166,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),Z7027,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1193 24),Z5206,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2182,Z6551,Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z7338,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5506 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6747,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3209,Z7623,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1644,Z5981,Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z6870,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,Z7718,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2115,Z6278,Z2115,Z2115⟩,⟨(R u49 Z2932 49),Z7107,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3866,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1259 u26 26),Z5247,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2224,Z6611,Z2224,Z2224⟩,⟨Z3105,Z7392,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4380 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5535 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u102 Z2391 102),Z6784,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3228,Z7643,Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4781 u72 72) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨Z2665,Z6891,Z2665,Z2665⟩,⟨Z3452,Z7738,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3719,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u82 Z1107 82),(R (R Z5059 u26 26) u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2143,Z6343,Z2143,Z2143⟩,⟨Z2986,Z7125,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5334 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2258,Z6690,Z2258,Z2258⟩,⟨Z3121,Z7442,Z3121,Z3121⟩⟩,⟨⟨Z689,(R Z4484 u103 103),Z689,Z689⟩,⟨Z1515,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z6823,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7665,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z937,(R Z4811 u72 72),Z937,Z937⟩,⟨(R u36 Z1827 36),Z6062,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2707 49),Z6966,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,Z7765,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7837,(R u65 Z21 65)⟩,⟨Z978,(R (R Z4876 u72 72) u103 103),Z978,Z978⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6127,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2778 u38 38),Z6996,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z5125,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z6521,Z2170,Z2170⟩,⟨(R u63 Z3024 63),Z7164,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4096 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1411,(R (R (R Z5423 u26 26) u90 90) u103 103),Z1411,Z1411⟩,⟨(R Z2344 u111 111),Z6729,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3185,Z7595,Z3185,Z3185⟩⟩,⟨⟨Z720,Z4704,Z720,Z720⟩,⟨Z1553,(R (R Z5829 u103 103) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6846,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7692,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1021 u88 88),(R Z4926 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2001 u40 40),Z6242,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7033,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z283 102),Z3842,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1197 24),Z5210,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2186,Z6562,Z2186,Z2186⟩,⟨Z3086,Z7344,Z3086,Z3086⟩⟩,⟨⟨Z568,Z4232,Z568,Z568⟩,⟨Z1447,(R (R Z5514 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u112 Z2378 112),Z6768,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3214,Z7630,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1655,Z5986,Z1655,Z1655⟩,⟨(R u113 Z2622 113),Z6874,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,Z7725,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2130,Z6286,Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z7112,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3878,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1277,Z5267,Z1277,Z1277⟩,⟨(R Z2238 u111 111),Z6623,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3109,Z7422,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R (R Z5540 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6807,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7649,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u82 Z902 82),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1770 36),Z6026,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2682,Z6899,Z2682,Z2682⟩,⟨Z3460,Z7746,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3729,Z162,Z162⟩,⟨Z1111,Z5075,Z1111,Z1111⟩,⟨Z2147,Z6411,Z2147,Z2147⟩,⟨(R Z2990 u26 26),Z7131,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4008 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5341,Z1375,Z1375⟩,⟨Z2271,Z6702,Z2271,Z2271⟩,⟨(R u63 Z3127 63),Z7450,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4512,Z694,Z694⟩,⟨(R Z1526 u26 26),(R Z5660 u120 120),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2525 113),Z6827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7675,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z948,(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),Z948,Z948⟩,⟨(R u36 Z1834 36),Z6070,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),Z6973,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,Z7773,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7844,(R u65 Z27 65)⟩,⟨(R u24 Z988 24),(R Z4888 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1959 102),Z6139,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2789 102),Z7000,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1185 24),(R Z5175 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2174,Z6530,Z2174,Z2174⟩,⟨(R u127 Z3045 127),Z7170,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4116 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1416 u26 26),(R (R Z5430 u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2354,Z6737,Z2354,Z2354⟩,⟨Z3192,Z7602,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5954,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6851,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z7696,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1046,Z1046⟩,⟨Z2104,Z6251,Z2104,Z2104⟩,⟨Z2870,Z7056,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z293 102),Z3854,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1201 24),(R (R Z5223 u26 26) u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨Z3093,Z7359,Z3093,Z3093⟩⟩,⟨⟨Z582,(R (R Z4259 u26 26) u90 90),Z582,Z582⟩,⟨Z1466,(R (R Z5520 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u102 Z2383 102),Z6774,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3218,Z7634,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4765 u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5994,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6878,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,Z7729,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1080 24),(R Z4980 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2135,Z6306,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z7116,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5313 u26 26) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u36 Z2244 36),Z6663,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3113,Z7430,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4420 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1500,Z1500⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6813,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 Z3248 127),Z7655,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z4796 u72 72) u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6038,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6929,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3467,Z7757,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3741,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1126 u88 88),(R (R Z5088 u26 26) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2151,Z6455,Z2151,Z2151⟩,⟨Z2997,Z7135,Z2997,Z2997⟩⟩,⟨⟨Z459,(R Z4032 u72 72),Z459,Z459⟩,⟨Z1388,(R Z5360 u120 120),Z1388,Z1388⟩,⟨Z2295,Z6707,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z7478,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R Z4640 u103 103) u120 120),Z704,Z704⟩,⟨Z1534,(R Z5726 u103 103),Z1534,Z1534⟩,⟨(R u113 Z2530 113),Z6831,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z7679,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z952,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),Z952,Z952⟩,⟨Z1871,Z6087,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6978,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3550,Z7786,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,Z7793,(R u1 Z6 1)⟩,⟨(R Z966 u81 81),(R Z4836 u72 72),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1896 u38 38),Z6098,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,Z6983,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z199 1),Z3747,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1167,(R (R Z5103 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2156,Z6494,Z2156,Z2156⟩,⟨Z3012,Z7142,Z3012,Z3012⟩⟩,⟨⟨Z481,(R Z4051 u76 76),Z481,Z481⟩,⟨Z1394,(R Z5400 u120 120),Z1394,Z1394⟩,⟨Z2327,Z6716,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z7577,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z4664 u120 120),Z711,Z711⟩,⟨Z1542,(R Z5751 u120 120),Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z6837,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7684,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7851,Z35⟩,⟨Z1004,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6159,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2801 u120 120),Z7008,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z268,Z3814,Z268,Z268⟩,⟨(R u24 Z1190 24),Z5197,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2179,Z6539,Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z7329,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4164,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1438,(R Z5461 u120 120),Z1438,Z1438⟩,⟨(R (R Z2370 u38 38) u48 48),Z6744,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3199,Z7620,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1606,Z5967,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6860,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3372,Z7703,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3661,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1057,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1057,Z1057⟩,⟨Z2110,Z6271,Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z7071,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1208 24),(R (R Z5234 u26 26) u90 90),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2218,Z6595,Z2218,Z2218⟩,⟨Z3099,Z7385,Z3099,Z3099⟩⟩,⟨⟨Z590,(R Z4360 u120 120),Z590,Z590⟩,⟨Z1478,(R (R Z5530 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6781,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3225,Z7640,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z766 15),(R Z4771 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6010,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6883,Z2647,Z2647⟩,⟨Z3434,Z7735,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z147,Z3706,Z147,Z147⟩,⟨(R u24 Z1091 24),(R Z5040 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨Z2968,Z7122,Z2968,Z2968⟩⟩,⟨⟨Z429,(R (R Z3976 u72 72) u76 76),Z429,Z429⟩,⟨Z1349,(R (R Z5329 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2252,Z6679,Z2252,Z2252⟩,⟨Z3118,Z7436,Z3118,Z3118⟩⟩,⟨⟨Z676,(R Z4460 u120 120),Z676,Z676⟩,⟨Z1509,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1509,Z1509⟩,⟨(R u49 Z2511 49),Z6819,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z7662,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,(R Z4802 u72 72),Z922,Z922⟩,⟨(R u36 Z1821 36),Z6054,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2701 49),Z6941,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3505,Z7762,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7833,(R u1 Z18 1)⟩,⟨(R u24 Z975 24),(R (R Z4856 u72 72) u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1923 u103 103),Z6110,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2775,Z6991,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5113 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,Z6510,Z2166,Z2166⟩,⟨(R Z3016 u90 90),Z7159,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4076 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1402,(R (R Z5418 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2341,Z6722,Z2341,Z2341⟩,⟨Z3177,Z7587,Z3177,Z3177⟩⟩,⟨⟨Z717,Z4688,Z717,Z717⟩,⟨(R Z1549 u90 90),(R Z5823 u103 103),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2543 49),Z6843,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z7688,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1011 82),(R Z4920 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1975 102),Z6167,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2826 63),Z7029,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3828,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1194 24),Z5207,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2183,Z6555,Z2183,Z2183⟩,⟨Z3068,Z7339,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4199 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5507 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2375 112),Z6764,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3210,Z7624,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4751 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1645,Z5982,Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6871,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7720,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1071 u81 81),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2121,Z6279,Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z7108,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3868,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1260 u26 26),Z5261,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2225,Z6615,Z2225,Z2225⟩,⟨Z3106,Z7395,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5536 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u102 Z2392 102),Z6790,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3229,Z7646,Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),Z6019,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2666 36),Z6895,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3722,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u82 Z1108 82),Z5062,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2144,Z6346,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z7126,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1369,Z1369⟩,⟨(R u36 Z2262 36),Z6691,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3122,Z7443,Z3122,Z3122⟩⟩,⟨⟨Z690,Z4488,Z690,Z690⟩,⟨Z1516,(R (R Z5586 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6824,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z7666,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z939,(R (R (R Z4813 u26 26) u72 72) u90 90),Z939,Z939⟩,⟨(R u36 Z1828 36),Z6063,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2717 49),Z6970,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,Z7766,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7839,(R u65 Z23 65)⟩,⟨Z979,(R (R Z4877 u72 72) u103 103),Z979,Z979⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6130,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2779 u38 38),Z6997,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R Z5135 u120 120),Z1181,Z1181⟩,⟨Z2171,Z6522,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z7166,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4100 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,(R (R Z5424 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2345 u111 111),Z6730,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3186,Z7596,Z3186,Z3186⟩⟩,⟨⟨Z721,Z4708,Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5841,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6847,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7693,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z4930 u76 76),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z6243,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,Z7034,Z2860,Z2860⟩⟩,⟨⟨Z290,Z3847,Z290,Z290⟩,⟨(R u24 Z1198 24),Z5211,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2187,Z6563,Z2187,Z2187⟩,⟨Z3087,Z7350,Z3087,Z3087⟩⟩,⟨⟨Z579,(R Z4241 u120 120),Z579,Z579⟩,⟨Z1452,(R (R Z5515 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2380,Z6769,Z2380,Z2380⟩,⟨Z3215,Z7631,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z749 79),(R Z4756 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1656 u88 88),Z5987,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2623 113),Z6875,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3403,Z7726,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z1076,Z1076⟩,⟨Z2131,Z6287,Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z7113,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3879,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1280,(R Z5295 u120 120),Z1280,Z1280⟩,⟨(R Z2240 u111 111),Z6627,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3110,Z7423,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5541 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6808,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7650,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u82 Z903 82),(R Z4787 u72 72),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1771 36),Z6027,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2688,Z6900,Z2688,Z2688⟩,⟨Z3462,Z7754,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3735,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u82 Z1119 82),Z5077,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2148,Z6425,Z2148,Z2148⟩,⟨(R Z2991 u26 26),Z7132,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4020 u72 72) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5349 u120 120),Z1376,Z1376⟩,⟨(R u112 Z2274 112),Z6703,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3128 63),Z7451,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R Z4624 u103 103),Z695,Z695⟩,⟨Z1528,Z5662,Z1528,Z1528⟩,⟨(R u113 Z2526 113),Z6828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7676,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z949,(R (R (R Z4819 u26 26) u72 72) u90 90),Z949,Z949⟩,⟨(R u36 Z1838 36),Z6071,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2733 113),Z6974,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3545,Z7782,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7845,(R u65 Z28 65)⟩,⟨(R u24 Z989 24),(R (R Z4891 u72 72) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6147,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2796 102),Z7004,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1186 24),Z5177,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2175,Z6531,Z2175,Z2175⟩,⟨(R u127 Z3049 127),Z7171,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4120 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1420 u26 26),Z5431,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2355,Z6738,Z2355,Z2355⟩,⟨Z3194,Z7604,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4733 u72 72) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5955,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6852,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3647,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1048,(R Z4941 u76 76),Z1048,Z1048⟩,⟨Z2105,Z6254,Z2105,Z2105⟩,⟨(R u24 Z2872 24),Z7057,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z294 u72 72),Z3858,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z5224 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2211,Z6587,Z2211,Z2211⟩,⟨Z3094,Z7360,Z3094,Z3094⟩⟩,⟨⟨Z585,(R (R Z4260 u26 26) u90 90),Z585,Z585⟩,⟨Z1468,(R (R Z5521 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2384,Z6775,Z2384,Z2384⟩,⟨Z3221,Z7635,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z760 15),(R Z4767 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5995,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6879,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z7730,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,(R Z4989 u76 76),Z1084,Z1084⟩,⟨Z2136,Z6310,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z7117,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5316,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2245,Z6667,Z2245,Z2245⟩,⟨Z3114,Z7432,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z659 79),Z4428,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R (R (R Z5569 u26 26) u90 90) u120 120),Z1502,Z1502⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6814,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u127 Z3249 127),Z7657,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z4797 u72 72),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6039,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2697 u100 100),Z6930,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3498,Z7758,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3742,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1129,Z5090,Z1129,Z1129⟩,⟨Z2152,Z6463,Z2152,Z2152⟩,⟨Z3002,Z7136,Z3002,Z3002⟩⟩,⟨⟨Z460,(R (R Z4040 u72 72) u120 120),Z460,Z460⟩,⟨Z1389,Z5366,Z1389,Z1389⟩,⟨Z2300,Z6710,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7486,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R Z4644 u103 103),Z705,Z705⟩,⟨Z1535,(R Z5727 u103 103),Z1535,Z1535⟩,⟨(R u113 Z2531 113),Z6833,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7680,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z960,(R (R (R Z4824 u26 26) u72 72) u90 90),Z960,Z960⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z6979,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z7788,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31237 ok31237)
