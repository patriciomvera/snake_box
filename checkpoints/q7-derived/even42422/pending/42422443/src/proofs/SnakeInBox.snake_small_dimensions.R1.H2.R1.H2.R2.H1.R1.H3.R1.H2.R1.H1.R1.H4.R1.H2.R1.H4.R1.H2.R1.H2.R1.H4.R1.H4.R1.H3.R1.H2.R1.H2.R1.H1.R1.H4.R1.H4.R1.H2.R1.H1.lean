import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s28375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 8117540261217354580006) (lf 90117)) (node (lf 1319057) (lf 85770228891676) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1004423672310235144) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 878297596123529256) (lf 1098992666072973368) (lf 9731907717)) (node (lf 92919941079177) (lf 1116985074618368040) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832672909) (lf 1044916484390510612) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 8560262102494514708488) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 107214598537270) (lf 8560262136579375169606) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 7084387489496965791790) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076869) (lf 860290894866645042) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056431) (lf 6567779561946705330196) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 864770297587662864) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 981897974504915022) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 1004423676336767044) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326259) (lf 7305676355290286866468) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335435) (lf 3187075) (lf 8560181056392919564330) (lf 1335435)) (node (lf 29140078338053) (lf 981870488995971100) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436399685) (lf 122604942196748) (lf 5436399685) (lf 5436399685)) (node (lf 8255266891) (lf 8117233999950018412552) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 107214597963820) (lf 7969930291925018607676) (lf 13624500363)) (node (lf 102816082649227) (lf 102258474123308) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 1004410480049553444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305946681) (lf 7969732107153134878732) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 8117513262709334491216) (lf 12013723795)) (node (lf 64325524332597) (lf 105558753935412) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 1044957721042681906) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018081) (lf 7674647256766074994708) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 783705508321542160) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 117656066375764) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1004423676470984774) (lf 1843423) (lf 1843423)) (node (lf 3522881) (lf 972867685371543588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 878294295977984016) (lf 7969876243231931924530) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 7084333443002902364200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159889) (lf 1004423672578670604) (lf 7047159889) (lf 7047159889)) (node (lf 2105577) (lf 7305676339897124077576) (lf 2105577) (lf 2105577))) (node (node (lf 10537279629) (lf 878301994572759086) (lf 9002902928456405270596) (lf 10537279629)) (node (lf 3154468903) (lf 105558753935404) (lf 3154468903) (lf 3154468903)) (node (lf 1712273) (lf 1004400584578973734) (lf 1712273) (lf 1712273)) (node (lf 1153058410315186392) (lf 882782497342423052) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85771907383428) (lf 123156241842260) (lf 9003056064037875679324) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 123153624596532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 134153237332024) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 8560172037099036901396) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 864770301614358544) (lf 270363) (lf 270363)) (node (lf 12685099164) (lf 107764958093380) (lf 12685099164) (lf 12685099164)) (node (lf 843877) (lf 972891874627551295) (lf 843877) (lf 843877)) (node (lf 3457359) (lf 8117450188125295378468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 936856480001851448) (lf 4765048839)) (node (lf 31338833174565) (lf 7084369471799921393704) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 882810540257738772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 107214597963828) (lf 8560280149878373056580) (lf 11745222791)) (node (lf 3020234769) (lf 1008923970718318636) (lf 3020234769) (lf 3020234769)) (node (lf 133605092909203) (lf 1044940128051331110) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025498824769596) (lf 8117450174931155845132) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14563942549) (lf 702640709660016656) (lf 14563942549) (lf 14563942549)) (node (lf 66524279119913) (lf 1008908577555513402) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 1004411581708681284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195173) (lf 7969939277134040809492) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 85765396987932) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 882810539452432392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 1098993765584724050) (lf 7852597349) (lf 7852597349)) (node (lf 3391835) (lf 9002983975657512042532) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 7305757423382114566186) (lf 286739)) (node (lf 15100813457) (lf 8043645193033766928412) (lf 15100813457) (lf 15100813457)) (node (lf 6912925767) (lf 1098953083654496264) (lf 6912925767) (lf 6912925767)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 927848736896958504) (lf 1044953867785797688) (lf 1138699)) (node (lf 92919873962120) (lf 9150593959243499175976) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523139655) (lf 1099000914557960212) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 6051198665889813790732) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 107214866645050) (lf 9003056051943247773766) (lf 936836693155233928)) (node (lf 33538930286643) (lf 8265006131814288850990) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610133) (lf 882803389875388466) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023615) (lf 7305649324896429572116) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 981863889644126224) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 8043744299713359953998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 1098986074036666436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178809) (lf 8560054952304818077732) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8117540263416377835562) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 819747494782402600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352519) (lf 882782499154460684) (lf 5973352519) (lf 5973352519)) (node (lf 7449960527) (lf 6272631650169745866760) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740152582155) (lf 113262784528428) (lf 9002956967253887303740) (lf 24740152582155)) (node (lf 837765199679471754) (lf 123151745187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223439) (lf 936853736860024868) (lf 6510223439) (lf 6510223439)) (node (lf 113643491687329514818043960) (lf 6936723446222775697420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161436819) (lf 113262784577614) (lf 9002983999846767853648) (lf 14161436819)) (node (lf 33538661720085) (lf 105561438289972) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 107764957872184) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 882786895388934164) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 79170474770448) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 1117015860944044116) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 1098987173548294214) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 7305757420083579682852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 7969939293626715226162) (lf 10000375941)) (node (lf 127005338443943) (lf 8264925063722461151272) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593296392) (lf 1098955282677751820) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1990771) (lf 936823494652919816) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 927848737299611694) (lf 9002920942854914785348) (lf 1140973575)) (node (lf 131403384971407) (lf 1116998268757737516) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834460741651) (lf 882810541465698342) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 981902379597906006) (lf 1237127) (lf 1237127)) (node (lf 1107989974220161190) (lf 8265006136212335362102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 909832140706365500) (lf 8120901717) (lf 8120901717)) (node (lf 3277077) (lf 7969885233938512265236) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 981863889644453904) (lf 778267) (lf 778267)) (node (lf 516151) (lf 630578720997998600) (lf 516151) (lf 516151)) (node (lf 942183) (lf 990906280049344592) (lf 942183) (lf 942183)) (node (lf 3195219) (lf 8117459195324550135844) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 1044942872669356088) (lf 13355786375)) (node (lf 7046766631) (lf 864783493069537320) (lf 7046766631) (lf 7046766631)) (node (lf 14832722117) (lf 891794096455729172) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867109) (lf 7674737322161552801800) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 13086916660) (lf 7748542346939895201862) (lf 1187857)) (node (lf 32439284441139) (lf 1117015860944044076) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 105014769418282) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007735) (lf 8117459182130410602508) (lf 1007735) (lf 1007735))) (node (node (lf 972865490509791368) (lf 756683905725431824) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11511308765289750364200) (lf 981890277923520576) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675210) (lf 936856487451033668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326245) (lf 9002983966861419020308) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 963856087935975452) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 891787499385962504) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1044953867785855064) (lf 7852564517) (lf 7852564517)) (node (lf 3244381) (lf 891803990382542886) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 9002857878166480322602) (lf 1204357)) (node (lf 352291) (lf 8265069172313467502620) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 860277698176778252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032745) (lf 7231754255613330292744) (lf 8121032745) (lf 8121032745))) (node (node (lf 9597722763) (lf 1008913530189774888) (lf 7969876248729490063420) (lf 9597722763)) (node (lf 127554691580040) (lf 864786790262095916) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 860285396368900132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 6567779557548658819084) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1116999922454822970) (lf 7969939306820854759498) (lf 5570207763)) (node (lf 33538661834789) (lf 837769590141796404) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 1004413779524010034) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105473) (lf 8117306064141126238228) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 783705503489703952) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 8265123242996786741326) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 936857586962661446) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 7305712384087305895972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 846774590507515954) (lf 2483101701)) (node (lf 92370051022980) (lf 92364614238248) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973270537) (lf 909832137485139980) (lf 5973270537) (lf 5973270537)) (node (lf 1958095) (lf 7305649318299359805448) (lf 1958095) (lf 1958095))) (node (node (lf 9887652997286160605194) (lf 119859854393388) (lf 9003002003250161090620) (lf 9887652997286160605194)) (node (lf 33538124898341) (lf 100061195714604) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513262256791076880) (lf 1004421475165995044) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303956283625) (lf 7231889365801174908940) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46732801187861) (lf 1008919579315667022) (lf 8560262143176444936274) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 117653516222516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 122608834625592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 1098959680723943444) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 9150404794865009737744) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 9150566962934502342742) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 1004418179181199434) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457353) (lf 7969840206738331500580) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 927848735286345744) (lf 882808885621522488) (lf 13221666949)) (node (lf 127005875364007) (lf 864783491727261736) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607051) (lf 860278798225293332) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577896691) (lf 1098953083654176776) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 981880387217866798) (lf 9002947964452679057476) (lf 5301723143)) (node (lf 1071961176664227982) (lf 1008919572671741996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 1004411579695415334) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 7748479264659274694668) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1008926174237950042) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 981884780365381686) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 1004418178241675324) (lf 16711885015) (lf 16711885015)) (node (lf 3391773) (lf 7748542319452104507412) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 8265105194513416765456) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 860277697908342792) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1098992666072973375) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 7969930278730879074340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 972886377069330488) (lf 13355901063)) (node (lf 7046766629) (lf 9150449844055423057960) (lf 7046766629) (lf 7046766629)) (node (lf 1663117) (lf 1004417076045676564) (lf 1663117) (lf 1663117)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957261) (lf 123158389325876) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 837765192095268910) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 1004410480452206634) (lf 64327403610195) (lf 64327403610195)) (node (lf 974943) (lf 8560226075896518934540) (lf 974943) (lf 974943))) (node (node (lf 118757994430600) (lf 756683907872915472) (lf 118757994430600) (lf 118757994430600)) (node (lf 94905178124558541550665770) (lf 8265105220901695832128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 747687701855387684) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 85770228826140) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 936853734980976648) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1098997064119607384) (lf 7047274535) (lf 7047274535)) (node (lf 3408225) (lf 7231970444888118886438) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8560172049193664806954) (lf 1204359)) (node (lf 1400995) (lf 85770229153820) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 860280996711710732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 8559919828922833928200) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 107214061027372) (lf 7674737350748855124028) (lf 11476787339)) (node (lf 32438747488267) (lf 1008901980485435436) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 860290893927120932) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 9002983996548232970314) (lf 10134659219)) (node (lf 64324987412517) (lf 864793387331960884) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 972882534818578482) (lf 1761367) (lf 1761367)) (node (lf 8658034785) (lf 7231889370199221420052) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 783705505637187600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 1008919574550937678) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 972886383981690950) (lf 794719) (lf 794719)) (node (lf 3375425) (lf 846766893926121508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 1098976173398360114) (lf 4630618117)) (node (lf 30239724216359) (lf 1116985074618040360) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383241) (lf 972882532268441612) (lf 5436383241) (lf 5436383241)) (node (lf 16040714415) (lf 6936723444023752441864) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 136352529055788) (lf 7748524331441874059332) (lf 9731940491)) (node (lf 3020201997) (lf 102260219002924) (lf 3020201997) (lf 3020201997)) (node (lf 15101206735) (lf 1098983323445657636) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812360920) (lf 8560054939110678544396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840616371454885892) (lf 119852807913507) (lf 9003056058540317540434) (lf 83418980840616371454885892)) (node (lf 65424767508531) (lf 1008923970718318644) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348821) (lf 118760074313784) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 7896071233846752313360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105565801365660) (lf 9150593986731289870426) (lf 105565801365660) (lf 105565801365660)) (node (lf 8302034753247350751392) (lf 1044946177043005514) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 1008895936393117712) (lf 990895278289027128) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 981877083783725096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 1004400583371014164) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 8560136001704948105224) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 1116988376039227438) (lf 9002956971651933814852) (lf 11745239183)) (node (lf 4362461225) (lf 119852807913516) (lf 4362461225) (lf 4362461225)) (node (lf 102158438020455122562727954) (lf 1004418176765280294) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227619420) (lf 7305793435686459179020) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10134659209) (lf 1117015865977405536) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023607) (lf 8265123229802647207990) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1044957721713770556) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 7969930269934786052116) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 756690502258327580) (lf 1269911) (lf 1269911)) (node (lf 4362543137) (lf 105012487716872) (lf 4362543137) (lf 4362543137)) (node (lf 1990851) (lf 990907373118521426) (lf 1990851) (lf 1990851)) (node (lf 3424599) (lf 7969939285930133831716) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751602697) (lf 107212853706780) (lf 972888576092618808) (lf 2751602697)) (node (lf 3825541129) (lf 8043708250025619996712) (lf 3825541129) (lf 3825541129)) (node (lf 1810641) (lf 972882532805312532) (lf 1810641) (lf 1810641)) (node (lf 16645005554) (lf 8560226073697495678984) (lf 16645005554) (lf 16645005554))) (node (node (lf 114908697059469) (lf 107214598209590) (lf 7969939304621831503942) (lf 114908697059469)) (node (lf 133603213631667) (lf 95665833541678) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1004423674591936554) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105583) (lf 8560262104693537964044) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 783705503087034384) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 9150593972437638709312) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 1004421477313478724) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162419) (lf 6567806592340562624548) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 85767544537116) (lf 1319069) (lf 1319069)) (node (lf 6778691653) (lf 972852292678778888) (lf 6778691653) (lf 6778691653)) (node (lf 16040927463) (lf 1044957723861254236) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 9002983976757023670310) (lf 90119)) (node (lf 1581217) (lf 7084387479601361141788) (lf 1581217) (lf 1581217)) (node (lf 5839118407) (lf 1044940126038065160) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 878301994170105896) (lf 972892974139195448) (lf 11342520453)) (node (lf 128104447402149) (lf 8265105207707556298792) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613965) (lf 1044957719029415956) (lf 1613965) (lf 1613965)) (node (lf 8121147479) (lf 8560280116893024223240) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 864793393975787578) (lf 9002983994349209714758) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 7600923345159537033262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672078421) (lf 846774592856358962) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056383) (lf 738671706507608084) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 927820693310373904) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 1008919572671791182) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 1044942878508122180) (lf 53332555767837) (lf 53332555767837)) (node (lf 3424565) (lf 7674611236765148987428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7969930282029413957674) (lf 1597579)) (node (lf 55528894341157) (lf 1008892086760243228) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270597) (lf 860290892316508172) (lf 5973270597) (lf 5973270597)) (node (lf 7181262891) (lf 8559955857719852957704) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 105564055535660) (lf 8117504244514963456060) (lf 7453250302387237781643)) (node (lf 102266259726498) (lf 105557411659820) (lf 102266259726498) (lf 102266259726498)) (node (lf 8781650092566125265038) (lf 891817740586237988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66527500640313) (lf 8117306059743079727116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 1116999922857476160) (lf 9002956978249003581520) (lf 14161207443)) (node (lf 31339638464533) (lf 963875879145439284) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 1098983324385181746) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018049) (lf 7969795161945964691476) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230805) (lf 819734300642934800) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 1008926169741606996) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827035) (lf 1044943978019749958) (lf 1827035) (lf 1827035)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 89619861700624) (lf 9002902918560800620594) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 7600842277067709333544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352457) (lf 1044940126306500620) (lf 5973352457) (lf 5973352457)) (node (lf 1908945) (lf 8560054936911655288840) (lf 1908945) (lf 1908945))) (node (node (lf 10537246853) (lf 837765199141748782) (lf 7674755369545411149892) (lf 10537246853)) (node (lf 61026049810471) (lf 963875879145439276) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206673) (lf 105014500982822) (lf 15101206673) (lf 15101206673)) (node (lf 1153058410180968664) (lf 936825693676175372) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1237015) (lf 123158389325908) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 136347764326452) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 134155384815672) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 9002893894868871446548) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 8043708236831480463376) (lf 270359) (lf 270359)) (node (lf 12886450332) (lf 118760074371160) (lf 12886450332) (lf 12886450332)) (node (lf 876645) (lf 972891881539829840) (lf 876645) (lf 876645)) (node (lf 3490127) (lf 8560172045895129923620) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 107212853116956) (lf 945863679390810168) (lf 9597689991)) (node (lf 57727112241189) (lf 9150404808059149271080) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027415749) (lf 882786897200971796) (lf 14027415749) (lf 14027415749)) (node (lf 9224480056519836713138) (lf 8117450172732132589576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 107214866432052) (lf 9003002007648207601732) (lf 13892706439)) (node (lf 4362444817) (lf 1117010363385823276) (lf 4362444817) (lf 4362444817)) (node (lf 1089990970954113218) (lf 1044957720237375526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056887) (lf 8560172032700990390284) (lf 1056887) (lf 1056887))) (node (node (lf 14563844233) (lf 7084252365015470014480) (lf 14563844233) (lf 14563844233)) (node (lf 66524816023593) (lf 8265105217603160948794) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357895706) (lf 909834889686761540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227941) (lf 8117513229723985657876) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 819740897712635932) (lf 1564823) (lf 1564823)) (node (lf 140750441922720) (lf 882780300131205128) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3440987) (lf 8560280132286187012132) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 8265006121918684200988) (lf 15101075617) (lf 15101075617)) (node (lf 5839052807) (lf 1099000913752653832) (lf 5839052807) (lf 5839052807)) (node (lf 9076870068535266164902) (lf 6272523563778688778248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 107213658685480) (lf 1044956066809086008) (lf 2885787659)) (node (lf 127554691580068) (lf 95661001654316) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028331806795) (lf 860278799299035172) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 963877535123947578) (lf 8117504252211544850506) (lf 936836693155217544)) (node (lf 31339638579237) (lf 9150449847353957941294) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 1004410480989077554) (lf 64327672045637) (lf 64327672045637)) (node (lf 1958111) (lf 7674584206371291693076) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 1008885487811002384) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 8265105228598277226574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788973043740) (lf 1098986069003329604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3211577) (lf 9002776810074652622884) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3441021) (lf 8560262121186212380714) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 837761893560320040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094343) (lf 1004410478438940684) (lf 7047094343) (lf 7047094343)) (node (lf 7449927759) (lf 738665109437841416) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 13086916652) (lf 8117540273311982485564) (lf 24740957921293)) (node (lf 3020251173) (lf 136347495333932) (lf 3020251173) (lf 3020251173)) (node (lf 5436465169) (lf 1004417077119418404) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445145505848) (lf 7969741114352389636108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 963883583041880142) (lf 9003002014245277368400) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 113255335444532) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 107758515421240) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 936830091722686484) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1116971880478572560) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 123153624596564) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537232) (lf 1098987168514957382) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293509) (lf 7453331372673524531236) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 878304191582781456) (lf 8117540267814424346674) (lf 11074117765)) (node (lf 100616656707719) (lf 9150368779262130241576) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535098593280008) (lf 1099000914021089292) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7852679251) (lf 945830694041878536) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 95668451049518) (lf 7969930296323065118788) (lf 3154255887)) (node (lf 855780147877691534) (lf 105561438289964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033483997203) (lf 882796792805621798) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332443) (lf 7305757406889440149516) (lf 8255332443) (lf 8255332443))) (node (node (lf 1499287) (lf 1008923977362178134) (lf 1499287) (lf 1499287)) (node (lf 1107989974220161174) (lf 9150449851752004452406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 1004413780195098684) (lf 8120967257) (lf 8120967257)) (node (lf 3293461) (lf 8117459186528457113620) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 1008885487811330064) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1004379691844468744) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1004423677142073424) (lf 942187) (lf 942187)) (node (lf 3227987) (lf 8560181053094384680996) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 1098986069003108408) (lf 11208351879)) (node (lf 57728185999399) (lf 7896071247040891846696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663173) (lf 1004411578487455764) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 7748524298456525225992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973581) (lf 117660831105076) (lf 8117477228414757322822) (lf 1140973581)) (node (lf 32439284424723) (lf 123153624596524) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 122606955462698) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007727) (lf 8560181039900245147660) (lf 1007727) (lf 1007727))) (node (node (lf 118757994446996) (lf 6715371526736136437776) (lf 118757994446996) (lf 118757994446996)) (node (lf 11511308769138242388008) (lf 1008911876090396736) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8191345281055680184474) (lf 1004417079266902084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162407) (lf 8560280123490093989908) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 981870486713892892) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 1004411577682149384) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1044957723592818776) (lf 6778560549) (lf 6778560549)) (node (lf 3277149) (lf 936839987327336486) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 7305793452179133595690) (lf 1335429)) (node (lf 417827) (lf 963856087936303132) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 1004392886252634124) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 7305541231908302716936) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403029131) (lf 1116999921246863400) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 127554691563656) (lf 927837185984806956) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929432590) (lf 1004400584444756004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 738667308461096972) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 107214866972730) (lf 8117513259410799607882) (lf 5570224147)) (node (lf 33538661834773) (lf 864791188308672564) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 1004417078058942514) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8658067577) (lf 8560027921910960783380) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 9150566958536455831630) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 1004417079401119814) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 7674647265562168016932) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 882803388063350834) (lf 4630585349)) (node (lf 92370051022980) (lf 963862685005742120) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047012361) (lf 936853735249412108) (lf 7047012361) (lf 7047012361)) (node (lf 1958063) (lf 7674584199774221926408) (lf 1958063) (lf 1958063))) (node (node (lf 9887652997285959254020) (lf 123156241842220) (lf 9003056046445689634876) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 1008906378532012076) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1004423674189283364) (lf 15101206735) (lf 15101206735)) (node (lf 141303956283609) (lf 7305676342096147333132) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182836931262867980292) (lf 1117005970372755534) (lf 9002984000946279481426) (lf 10182836931262867980292)) (node (lf 1499191) (lf 119852807913524) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 122609103093816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 7084387473004291375120) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 981902374833176662) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471083827036192) (lf 972888583004946506) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162443) (lf 8117414159328276348964) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 107212048072720) (lf 891816085010481208) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 927833887449972776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 1004393986301149204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 7231970428395444469768) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 981891932828155950) (lf 7969939303522319876164) (lf 5301985295)) (node (lf 3154485289) (lf 1117005965339246636) (lf 3154485289) (lf 3154485289)) (node (lf 102158438020456222141603906) (lf 1004413778718703654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846119099) (lf 7969840193544191967244) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813353) (lf 1008906378532257846) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950553) (lf 972882535489667132) (lf 16711950553) (lf 16711950553)) (node (lf 3473693) (lf 7969903248337021779988) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 1004392885984198664) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1099000918584492112) (lf 1990887) (lf 1990887)) (node (lf 3424597) (lf 8117504231320823922724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 981891931620196380) (lf 990900775847247928) (lf 13356032135)) (node (lf 31338833158153) (lf 864783495753891880) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771269) (lf 945860935041040404) (lf 14832771269) (lf 14832771269)) (node (lf 112434528969722038816768052) (lf 9002902895471056437256) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5435957257) (lf 13087244340) (lf 8117504250012521594950) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 864786790262145070) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 936853737262678058) (lf 48933972369429) (lf 48933972369429)) (node (lf 115457138689183988937637950) (lf 7969939272735994298380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 963875881695756352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 972885277557686335) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 7674593222366639472676) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 7084333436405832597532) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1099000919121363032) (lf 7449927751) (lf 7449927751)) (node (lf 3440993) (lf 7305757421183091310630) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 7674737340853250474026) (lf 1335431)) (node (lf 1466531) (lf 8043744272225569259548) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 860285394758287372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016041) (lf 7231790284410349322248) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624270987) (lf 10939170860) (lf 7969885255928744820796) (lf 13624270987)) (node (lf 90067113590792198824411146) (lf 1116988373152940076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405532684431) (lf 1004406082002976804) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 981890282822516800) (lf 8560280153176907939914) (lf 10403094675)) (node (lf 64324987412501) (lf 102260219002932) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 1004421476105519154) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 7895990169053459496976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 1117005965608026190) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 972886377539240006) (lf 778331) (lf 778331)) (node (lf 3408193) (lf 882795691481956388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 7674692309255023198258) (lf 2483200005)) (node (lf 30239724199943) (lf 92367298592808) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159877) (lf 1004421473555382284) (lf 7047159877) (lf 7047159877)) (node (lf 1958121) (lf 8560036922513145774088) (lf 1958121) (lf 1958121))) (node (node (lf 10537246859) (lf 13087244332) (lf 7969885260326791331908) (lf 10537246859)) (node (lf 4094009357) (lf 1116994970222805036) (lf 4094009357) (lf 4094009357)) (node (lf 14027448465) (lf 1098968476817285156) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315284712) (lf 9002776796880513089548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981059645553156100) (lf 119857706909780) (lf 8560280160873489334360) (lf 10182981059645553156100)) (node (lf 65424767508503) (lf 1008926169741606964) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 122610042732600) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7748515297854340235284) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 8043645186436697161744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12886450362) (lf 1008926171620704346) (lf 12886450362) (lf 12886450362)) (node (lf 9445746397716005191840) (lf 1044957722653294666) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359055) (lf 7674728330355460833316) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 1044938474622779448) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1008898681950601256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 122605479067668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 1116999921649516590) (lf 8117540277710028996676) (lf 13892722831)) (node (lf 3154452497) (lf 123151745450028) (lf 3154452497) (lf 3154452497)) (node (lf 102158438020456222074355730) (lf 972882534013272102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025499227619388) (lf 7453367388276404027404) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14563860629) (lf 123156242071648) (lf 14563860629) (lf 14563860629)) (node (lf 66524279136297) (lf 9150593966940080570422) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978131) (lf 1099000917242314812) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490079) (lf 8117504222524730900500) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 6420223628153316507676) (lf 1269903) (lf 1269903)) (node (lf 8657575993) (lf 122604673761288) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 1004423677276291154) (lf 1990819) (lf 1990819)) (node (lf 3473751) (lf 8117513238520078680100) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740061023700435124228) (lf 92369915838504) (lf 972891874627551288) (lf 9740061023700435124228)) (node (lf 7046897705) (lf 8265069178910537269288) (lf 7046897705) (lf 7046897705)) (node (lf 14832771213) (lf 1004421474092253204) (lf 14832771213) (lf 14832771213)) (node (lf 16645005554) (lf 8117513223126915891208) (lf 16645005554) (lf 16645005554))) (node (node (lf 114908697059465) (lf 963877534855512118) (lf 8117513257211776352326) (lf 114908697059465)) (node (lf 133602945163411) (lf 7084369475098456277038) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158341) (lf 1044940128319766570) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105567) (lf 9002983962463372509196) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 79168327221264) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 1008911877969543232) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 990899676335603775) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195187) (lf 765702100364902436) (lf 3195187) (lf 3195187))) (node (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 5704818693) (lf 1004421473286946824) (lf 5704818693) (lf 5704818693)) (node (lf 16577798375) (lf 1098999263142838335) (lf 16577798375) (lf 16577798375)) (node (lf 3539297) (lf 7969930279830390702118) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 846770192461004842) (lf 155655)) (node (lf 1843361) (lf 837755300919853084) (lf 1843361) (lf 1843361)) (node (lf 6912860231) (lf 1044909887320743944) (lf 6912860231) (lf 6912860231)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342585993) (lf 878304193193394216) (lf 1098993765584617528) (lf 11342585993)) (node (lf 128104447402121) (lf 9150548923247225389096) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810573) (lf 1098983322371915796) (lf 1810573) (lf 1810573)) (node (lf 8121147447) (lf 9003001974662858768392) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 878307492936286266) (lf 8560280150977884684358) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 864786791604420654) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610181) (lf 1004406082942500914) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023663) (lf 6936714443421567451156) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 79170474704912) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1117005965339295822) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1044942872669577284) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359031) (lf 7748398213060121411620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3375485) (lf 8560226092389193351210) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 783718697226567720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012421) (lf 846753702135431180) (lf 7047012421) (lf 7047012421)) (node (lf 13355992209000575352874) (lf 9002677715489687502856) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1155085) (lf 107215269134380) (lf 8560226102284798001212) (lf 1155085)) (node (lf 95668988559498) (lf 113254932578348) (lf 95668988559498) (lf 95668988559498)) (node (lf 8781650092016033906830) (lf 1004411579561197604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950943320) (lf 8560027917512914272268) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 105564056027200) (lf 8117540284307098763344) (lf 12013756563)) (node (lf 64325255864357) (lf 1008911876090232884) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1099000916571226162) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105569) (lf 9002812830075578630164) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 864770297587728400) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 1117012562409111636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 1044943972181205062) (lf 1827031) (lf 1827031)) (node (lf 3178821) (lf 1098968476816965668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 107212047745040) (lf 7969930286427460468786) (lf 11074084997)) (node (lf 100617059377319) (lf 783718699776720936) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094281) (lf 1044957718492545036) (lf 7047094281) (lf 7047094281)) (node (lf 2105553) (lf 882780298319167496) (lf 2105553) (lf 2105553))) (node (node (lf 702640716170477700) (lf 864786796906020910) (lf 7969903274725300846660) (lf 702640716170477700)) (node (lf 96218744414351) (lf 981890277923356716) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 122606687027238) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 972854491232010252) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 136352529055828) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 837769591886659638) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 882810542942093372) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 7674737328758622568468) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 8265069165716397735952) (lf 778273) (lf 778273)) (node (lf 532543) (lf 120959097626716) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1004421478118785104) (lf 942181) (lf 942181)) (node (lf 3211601) (lf 7674737337554715590692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 972885277557686328) (lf 10134560903)) (node (lf 3825541159) (lf 7084387486198430908456) (lf 3825541159) (lf 3825541159)) (node (lf 1712331) (lf 1004410478975811604) (lf 1712331) (lf 1712331)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 107215269134388) (lf 9003056050843736145988) (lf 13892968591)) (node (lf 4362412049) (lf 1008926169741606956) (lf 4362412049) (lf 4362412049)) (node (lf 981902380672499858) (lf 1098983323579875366) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056879) (lf 7674737324360576057356) (lf 1056879) (lf 1056879))) (node (node (lf 14563942537) (lf 756683905188560912) (lf 14563942537) (lf 14563942537)) (node (lf 11511056563710617616424) (lf 8265069192104676802624) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 121510733439179) (lf 909834883244310596) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260709) (lf 9002956945263654748180) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 864776894657429532) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 1004410478170505224) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 990910678095855704) (lf 7047258149) (lf 7047258149)) (node (lf 3490139) (lf 7969759143044550311974) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 8117414162626811232298) (lf 1106053)) (node (lf 303139) (lf 864776898684125212) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 860268902083624972) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 630578718380752904) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 963877533915988008) (lf 7305793462074738245692) (lf 5033271307)) (node (lf 1044928033423917192) (lf 819750793317302316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 1004393987374891044) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 981891933633462330) (lf 8560226109981379395658) (lf 1204243)) (node (lf 31339638579221) (lf 864786794288775214) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 891817741525762098) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958079) (lf 7748371182666264117268) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 1116971880478507024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 9150548944137946316878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1099000917779185732) (lf 15101305051) (lf 15101305051)) (node (lf 3277113) (lf 801730897383931940) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3506557) (lf 8560280135584721895466) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 864783491727196200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436399625) (lf 891817738975625228) (lf 5436399625) (lf 5436399625)) (node (lf 7449731119) (lf 6936714436824497684488) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 117658683621420) (lf 8560262131081817030716) (lf 9887580933094851559428)) (node (lf 4094009387) (lf 8321925164) (lf 4094009387) (lf 4094009387)) (node (lf 53331750412305) (lf 1004418176631062564) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955257345633878072) (lf 765688906225369100) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1220629) (lf 981897981551394894) (lf 9003056057440805912656) (lf 1220629)) (node (lf 64325524299797) (lf 963883575726948404) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571270) (lf 122608700391480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 945837291111645204) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 79173159125008) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 136347764326484) (lf 68723839311901) (lf 68723839311901)) (node (lf 106389051217826615441096736) (lf 1099000917913403462) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3342661) (lf 7674692301558441803812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 9002983983354093436978) (lf 13221601413)) (node (lf 127005875314855) (lf 783718702461075496) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 860277698713649172) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 972852292208754696) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 107214061338670) (lf 8117504248913009967172) (lf 5301739535)) (node (lf 1071961176664260774) (lf 113255335444524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63227623530515) (lf 1004410480183771174) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255135803) (lf 7453331359479384997900) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 1117010368419266646) (lf 1761431) (lf 1761431)) (node (lf 1107989974220062870) (lf 864791192335286326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 936853738470637628) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326229) (lf 8560181044298291658772) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 79173159387152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 666607518017028104) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 1044949475577888848) (lf 876579) (lf 876579)) (node (lf 3277139) (lf 9002902910864219226148) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 936857579513495608) (lf 13355835527)) (node (lf 3825541157) (lf 8043645199630836695080) (lf 3825541157) (lf 3825541157)) (node (lf 13624713357) (lf 1004413777510744084) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867061) (lf 7969885227341442498568) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 119859854393396) (lf 9002920943954426413126) (lf 1140957193)) (node (lf 92484965266054652776169490) (lf 136347764326444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133264076883) (lf 860290894329774122) (lf 51133264076883) (lf 51133264076883)) (node (lf 1007711) (lf 7969930265536739541004) (lf 1007711) (lf 1007711))) (node (node (lf 118757323341960) (lf 7084306408210998558736) (lf 118757323341960) (lf 118757323341960)) (node (lf 1531963) (lf 1116998268757901376) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 945863686705791044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 9003001981259928535060) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 1008892084880769052) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 909801897895477256) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1098997064119550015) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 972868784883171366) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 7674728333653995716650) (lf 1597573)) (node (lf 1351843) (lf 981870486714220572) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 860278797688422412) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 7969624018563054534664) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 107213659013160) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 1400875) (lf 95663149137964) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 105014366765092) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 6936714439023520940044) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 927848738507571264) (lf 9002956974950468698186) (lf 5570256915)) (node (lf 64325524299827) (lf 100061195714612) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 945860937054306354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8658067553) (lf 9002749779680795328532) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 7084333429808762830864) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 981897976786665550) (lf 35738222026781) (lf 35738222026781)) (node (lf 123160135155868) (lf 945864786217418822) (lf 123160135155868) (lf 123160135155868)) (node (lf 3506491) (lf 7969795170742057713700) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 936846584397103154) (lf 1409392645)) (node (lf 11074289796) (lf 981877083783659560) (lf 11074289796) (lf 11074289796)) (node (lf 5973352517) (lf 1004417075508805644) (lf 5973352517) (lf 5973352517)) (node (lf 16040911055) (lf 8560027915313891016712) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605188) (lf 123158389325868) (lf 7453376426261984362564) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 1116992771199516716) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712335) (lf 1044940127917113380) (lf 1712335) (lf 1712335)) (node (lf 136905641238745) (lf 7674611223571009454092) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 113262784905294) (lf 8560280157574954451026) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 123151745450036) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 122609505796152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 6936696433977169445004) (lf 7600923328666862616592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 9150593984532266614870) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890961617) (lf 1004421477716131914) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244363) (lf 8560136017098110894116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 963877532305375248) (lf 936852081955274808) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 92364614303784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 860280997248581652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 7305757404690416893960) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 1008901984982138926) (lf 8117513256112264724548) (lf 9731956875)) (node (lf 4362461229) (lf 113258019799084) (lf 4362461229) (lf 4362461229)) (node (lf 102157552558725185994768402) (lf 1004417077253636134) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138004951417018) (lf 8117414146134136815628) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 14429642887) (lf 1117012567442522202) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 1116992771199762486) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354476007638) (lf 1004421476776607804) (lf 136354476007638) (lf 136354476007638)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 981863891926204432) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 860278797419986952) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 972892981051457618) (lf 1892547) (lf 1892547)) (node (lf 3359063) (lf 8560226089090658467876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7305658333200028598407) (lf 1008913529384468508) (lf 1044943972181000248) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 927833887852838952) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712325) (lf 945837291984273428) (lf 1712325) (lf 1712325)) (node (lf 112434676543674628493180980) (lf 7969930263337716285448) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82209907356971112272592904) (lf 864791194952532022) (lf 8560226107782356140102) (lf 82209907356971112272592904)) (node (lf 92487031319406406267060242) (lf 95663149187118) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51132995625029) (lf 945860936517435434) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 9002956940865608237068) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 9150341744470226436112) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 8265123235300205346880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 972885284470063172) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195179) (lf 7969741127546529169444) (lf 3195179) (lf 3195179))) (node (node (lf 6509830161) (lf 837755296490618908) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 945830694914506760) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1044956072647655516) (lf 7986798663) (lf 7986798663)) (node (lf 3473761) (lf 7969840207837843128358) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 7969885246033140170794) (lf 1597575)) (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1004400582834143244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093864) (lf 7305577260705321746440) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11476885643) (lf 13086654508) (lf 8560181066288524214332) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 95665833492524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 882810541331480612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306077785) (lf 7674584201973245181964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 981891934036115520) (lf 9003002010946742485066) (lf 12013707411)) (node (lf 33538930286629) (lf 102262903357492) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 1004423675128807474) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8657838145) (lf 6936777493816350752788) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 8264925050528321617936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 981902372551442516) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1004421477447696454) (lf 778327) (lf 778327)) (node (lf 3440961) (lf 891802890870915108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 13086916643) (lf 8117414167024857743410) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 783718697629237288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973254153) (lf 990896930777956364) (lf 5973254153) (lf 5973254153)) (node (lf 1958097) (lf 6936741458422261956616) (lf 1958097) (lf 1958097))) (node (node (lf 86321394720901) (lf 95668450787374) (lf 8117459212916736180292) (lf 86321394720901)) (node (lf 33538124849165) (lf 102262903357484) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843409) (lf 1099000915631702052) (lf 1843409) (lf 1843409)) (node (lf 1153058410315284696) (lf 6936777489418304241676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537312403) (lf 119859854393428) (lf 9003002018643323879512) (lf 10537312403)) (node (lf 65424633258023) (lf 119855089664052) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 127556167467064) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7969876226739257507860) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 8265006115321614434320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565801365660) (lf 122607492390962) (lf 105565801365660) (lf 105565801365660)) (node (lf 9445746397716005126304) (lf 1099000918181838922) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408207) (lf 7748515306650433257508) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 1116999919636250640) (lf 1098981670956531768) (lf 4764852231)) (node (lf 1384489) (lf 1116985074618105896) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 860290892853379092) (lf 14698537163) (lf 14698537163)) (node (lf 16846315731) (lf 7674728314962298044424) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 95668451377198) (lf 8560262135479863541828) (lf 11745222795)) (node (lf 4362461201) (lf 136347495596076) (lf 4362461201) (lf 4362461201)) (node (lf 133605361377491) (lf 1004421475300212774) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658288700) (lf 7674728317161321299980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563860617) (lf 123158389555296) (lf 14563860617) (lf 14563860617)) (node (lf 35737953542185) (lf 864793388674187322) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626072694859) (lf 891820491177246788) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522847) (lf 8560226080294565445652) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 7084306414808068325404) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 860290892048072712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 1044957723190165586) (lf 1597603) (lf 1597603)) (node (lf 3490135) (lf 8117540260117842952228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731907719) (lf 107213658357800) (lf 990906273405468728) (lf 9731907719)) (node (lf 7046766601) (lf 963862685006069800) (lf 7046766601) (lf 7046766601)) (node (lf 1712269) (lf 990873288258060308) (lf 1712269) (lf 1712269)) (node (lf 2007282) (lf 9002956938666584981512) (lf 2007282) (lf 2007282))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 9002956972751445442630) (lf 88520417976457)) (node (lf 133603213598867) (lf 819750795330633774) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1098983323848310826) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105535) (lf 8560280119092047478796) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 819734300642869264) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393243) (lf 1116998269026631744) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 990899682979577924) (lf 51133398294557) (lf 51133398294557)) (node (lf 3277107) (lf 6936741473815424745508) (lf 3277107) (lf 3277107))) (node (node (lf 12953329821) (lf 1008892084880834588) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 990896930509520904) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1098999263142862940) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 8560226090190170095654) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155659) (lf 3211625) (lf 7231970447087142141994) (lf 155659)) (node (lf 12953329809) (lf 864776895999770652) (lf 12953329809) (lf 12953329809)) (node (lf 5302181895) (lf 1044957718224109576) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 756683911430455428) (lf 864783498371137576) (lf 990910671452045368) (lf 756683911430455428)) (node (lf 128104447385737) (lf 8265123222106065813544) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280788394124) (lf 1098959680724262932) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7986667575) (lf 9003056017858387312648) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 927848738104918074) (lf 9003002008747719229510) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 7896071250339426730030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 882810542271004722) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023647) (lf 7231862348601457147924) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 963849490866208784) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 113258019848270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 1044957722250641476) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424567) (lf 7969759141945038684196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3391869) (lf 7969939289228668715050) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 92362466754600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4765294601) (lf 882810539720867852) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 113260637044780) (lf 9002947960054632546364) (lf 15944059559947)) (node (lf 102266058326154) (lf 5637570604) (lf 102266058326154) (lf 102266058326154)) (node (lf 1712209) (lf 1004413778584485924) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 9002749775282748817420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 107215269625920) (lf 8560262142076933308496) (lf 14161240211)) (node (lf 64325255864341) (lf 1116998268757737524) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 122608163455032) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105537) (lf 846758097833099284) (lf 2105537) (lf 2105537))) (node (node (lf 88521223348365) (lf 927820693310439440) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 119855089664084) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 1044957722384859206) (lf 1827023) (lf 1827023)) (node (lf 3227973) (lf 7231970443788607258660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 783715955024183312) (lf 9002947954557074407474) (lf 13221568645)) (node (lf 96218610196615) (lf 7895990182247599030312) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159817) (lf 1098983321835044876) (lf 7047159817) (lf 7047159817)) (node (lf 140753462165712) (lf 891787497708126216) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1171471) (lf 878307492130979886) (lf 8117477227315245695044) (lf 1171471)) (node (lf 131403384971431) (lf 1008911876090232876) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 860290894061338662) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615707) (lf 1044912086343680012) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237139) (lf 13087244372) (lf 1237139) (lf 1237139)) (node (lf 855784546461073558) (lf 864791189650931766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 1004410481660166204) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 7748524305053594992660) (lf 3227925) (lf 3227925))) (node (node (lf 221207) (lf 927820696397660176) (lf 221207) (lf 221207)) (node (lf 516155) (lf 860264503768612872) (lf 516155) (lf 516155)) (node (lf 876647) (lf 990906273405468735) (lf 876647) (lf 876647)) (node (lf 3162451) (lf 7969885242734605287460) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 990899676335603768) (lf 11208302727)) (node (lf 2751782921) (lf 7600923341861002149928) (lf 2751782921) (lf 2751782921)) (node (lf 14027415693) (lf 891817739512496148) (lf 14027415693) (lf 14027415693)) (node (lf 68727597867123) (lf 9002893888271801679880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 113262784528436) (lf 7674755370644922777670) (lf 7600842263877932630150)) (node (lf 1466419) (lf 119855089664044) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 1099000915765919782) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056863) (lf 7969885229540465754124) (lf 1056863) (lf 1056863))) (node (node (lf 87970997764232) (lf 6420223621556246741008) (lf 87970997764232) (lf 87970997764232)) (node (lf 94300641436780481776877608) (lf 927847084676726848) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 138003407855819) (lf 1004413780731969604) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309861) (lf 8117540251321749930004) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 85767544471580) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 891817738707189768) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1004423677678944344) (lf 7852564549) (lf 7852564549)) (node (lf 3539291) (lf 882796790993584166) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 8560136020396645777450) (lf 1138821)) (node (lf 319523) (lf 8043708243428550230044) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 1004384090159480844) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032807) (lf 6936606350433440595976) (lf 8121032807) (lf 8121032807))) (node (node (lf 5033517067) (lf 981891932425502760) (lf 7674728343549600366652) (lf 5033517067)) (node (lf 1044928033423917192) (lf 837765192095219756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556239) (lf 860280998322323492) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130743) (lf 6272631652368769122316) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 9002947967751213940810) (lf 3422724115)) (node (lf 64325255864371) (lf 8265123225404600696878) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445859000902036996286) (lf 7969732111551181389844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 79173159059472) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 963883578277150798) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 1004413780866187334) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359035) (lf 6936777502612443775012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 9003001993354556440618) (lf 1409359877)) (node (lf 11275640994) (lf 927833887449907240) (lf 11275640994) (lf 11275640994)) (node (lf 7047159879) (lf 1004411577950584844) (lf 7047159879) (lf 7047159879)) (node (lf 1958119) (lf 7231862342004387381256) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 117660831105068) (lf 9002983988851651575868) (lf 9887652990688889487364)) (node (lf 3020251149) (lf 864791188308672556) (lf 3020251149) (lf 3020251149)) (node (lf 6510223377) (lf 972882533879054372) (lf 6510223377) (lf 6510223377)) (node (lf 136905775456473) (lf 6936741460621285212172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190509587) (lf 1008919577168183374) (lf 8117540285406610391122) (lf 46731190509587)) (node (lf 64324987297813) (lf 1008919572671742004) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 108864469516344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 972858889278521364) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 8265123247394833252438) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095537184) (lf 1004417079669555274) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162439) (lf 7748479277853414228004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 9003001997752602951730) (lf 11074183301)) (node (lf 100617059360903) (lf 819747494782468136) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1004392886789505044) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 1044909887320424456) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 963877534318641198) (lf 8560226106682844512324) (lf 5301723147)) (node (lf 1071961176664260750) (lf 963883575726948396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 891817740720455718) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 7674692288364302270476) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 117660831416406) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8265069186607118663734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1004417078730031164) (lf 15101272279) (lf 15101272279)) (node (lf 3375389) (lf 9002902902068126203924) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 1004384089891045384) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 1044957723055947856) (lf 942115) (lf 942115)) (node (lf 3342675) (lf 7969903257133114802212) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 107212853379100) (lf 945864778902454328) (lf 11208417415)) (node (lf 2751766537) (lf 8265006128515753967656) (lf 2751766537) (lf 2751766537)) (node (lf 1810635) (lf 936853735786283028) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 8117459179931387346952) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361882121) (lf 123156241842228) (lf 7748569368537659473990) (lf 44531361882121)) (node (lf 92487031319406406334308386) (lf 819750793317351470) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 882810541734133802) (lf 48933972369477) (lf 48933972369477)) (node (lf 974959) (lf 8117504218126684389388) (lf 974959) (lf 974959))) (node (node (lf 118757994446984) (lf 7600815242275805528080) (lf 118757994446984) (lf 118757994446984)) (node (lf 33539064487979) (lf 105561438453824) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 945863680263340100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 9003056024455457079316) (lf 3260711) (lf 3260711))) (node (node (lf 4362346525) (lf 1116978477548273692) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1098997069152944216) (lf 7047274567) (lf 7047274567)) (node (lf 3375457) (lf 1044926379994841126) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 7969876238833885413418) (lf 1138823)) (node (lf 1368227) (lf 1008892084881096732) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 1004393985764278284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257833) (lf 8117197971152999383048) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 95668450738220) (lf 9002893916859104002108) (lf 13624254603)) (node (lf 32438747504683) (lf 963865983540641836) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 122606552809508) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 107215269298240) (lf 8117540281008563880010) (lf 5570453523)) (node (lf 29140480991253) (lf 1008906378532012084) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1004418177570586674) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8658067521) (lf 7969741118750436147220) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 7600842263873569800208) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 9150593980134220103758) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1004418178912763974) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 972875381952938034) (lf 2483134469)) (node (lf 1368103) (lf 1008898681950535720) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 945860934504169484) (lf 7047094341) (lf 7047094341)) (node (lf 16040911023) (lf 747672308692598792) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 136350381572140) (lf 7674737355146901635140) (lf 86321394720907)) (node (lf 4094009381) (lf 864793387331960876) (lf 4094009381) (lf 4094009381)) (node (lf 14027448465) (lf 1044957720103157796) (lf 14027448465) (lf 14027448465)) (node (lf 141303956185305) (lf 7969759128750899150860) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981059645083369476) (lf 117660831105108) (lf 9003002015344788996178) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 8322187316) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 122609640030264) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 864770298930003984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 1008923972597448790) (lf 106115557187741) (lf 106115557187741)) (node (lf 9445746397716005191888) (lf 1004423676739420234) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260747) (lf 9002857874867945439268) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 981891930814890000) (lf 972880879511109688) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963862685005807656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 860285395295158292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 7674692286165279014920) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 8560235113882099269700) (lf 9731956871)) (node (lf 3154485265) (lf 117653516222508) (lf 3154485265) (lf 3154485265)) (node (lf 102158438002440724053245970) (lf 945860936248999974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329235005) (lf 8560136003903971360780) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 119859854671962) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558569) (lf 8265105215404137693238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1044940129527726140) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 7748569341049868779540) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 1008885489690476560) (lf 1826977) (lf 1826977)) (node (lf 4362575929) (lf 1004393985495842824) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 1004421478253002834) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 9002947946860493013028) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 1116999920441557020) (lf 1098987168514752568) (lf 1122313)) (node (lf 57727112224777) (lf 7896134297435675148328) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366541) (lf 1004418175557320724) (lf 14027366541) (lf 14027366541)) (node (lf 16645005554) (lf 8117504215927661133832) (lf 16645005554) (lf 16645005554))) (node (node (lf 79724190736521) (lf 878307492667850806) (lf 9002947965552190685254) (lf 79724190736521)) (node (lf 102816619585683) (lf 1116988373152989230) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 972882534281707562) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105591) (lf 8117540246923703418892) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 756683910557270032) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 981890280205271104) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 972885278027612228) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326251) (lf 8560036937906308562980) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 864776894657495068) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1004418174752014344) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1044956066809110620) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 8117414160427787976742) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 8117459198623085019178) (lf 1204363)) (node (lf 29140078370853) (lf 8265123215508996046876) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 105012756152332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 7748299118475156291592) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624369291) (lf 100066497314860) (lf 7969903270327254335548) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 100059182432300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 882795693293994020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306077753) (lf 7748371178268217606156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 1008911880586788928) (lf 7969939310119389642832) (lf 14161191059)) (node (lf 33538930286613) (lf 927847081589604404) (lf 33538930286613) (lf 33538930286613)) (node (lf 103366625961301253300994070) (lf 1044940128856637490) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105593) (lf 7305712375291212873748) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 9150368766067990708240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 1008923970718318676) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 990900782491205702) (lf 778319) (lf 778319)) (node (lf 3506497) (lf 936838887815708708) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 6862972514117985091624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7046995977) (lf 990868890211549196) (lf 7046995977) (lf 7046995977)) (node (lf 16040927441) (lf 7231889363602151653384) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731940485) (lf 819750800632234030) (lf 8560181070686570725444) (lf 9731940485)) (node (lf 1433647) (lf 927847081589604396) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 860285396503117862) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521933528) (lf 846753699786588172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537312389) (lf 123151745450019) (lf 9003056061838852423768) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 1117015860944044084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 127558314950712) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 8117450179329202356244) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 9150449830861283524624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 105015977697340) (lf 105565801365660) (lf 105565801365660)) (node (lf 9445746397715736690848) (lf 1004418179583852624) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3440975) (lf 7969876235535350530084) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764917767) (lf 107212048400400) (lf 891820483057057848) (lf 4764917767)) (node (lf 2751782949) (lf 92367298658344) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 846758100181942292) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 107214061666350) (lf 9002983993249698086980) (lf 13892706443)) (node (lf 4362444841) (lf 8322187308) (lf 4362444841) (lf 4362444841)) (node (lf 120410953375891) (lf 1004423674323501094) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227422780) (lf 7969876222341210996748) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10805747849) (lf 136352529088632) (lf 10805747849) (lf 10805747849)) (node (lf 66524816023605) (lf 864793391358541882) (lf 66524816023605) (lf 66524816023605)) (node (lf 50033349713947) (lf 891820484734795844) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 9002947938064399990804) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 783712100156801052) (lf 1826971) (lf 1826971)) (node (lf 106115624304800) (lf 846751503112175624) (lf 106115624304800) (lf 106115624304800)) (node (lf 133056343589026) (lf 1098993770618060882) (lf 133056343589026) (lf 133056343589026)) (node (lf 3359067) (lf 8560262117887677497380) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11342520455) (lf 783718705078321192) (lf 1044949469739221048) (lf 11342520455)) (node (lf 57728185999369) (lf 1008898681950863400) (lf 57728185999369) (lf 57728185999369)) (node (lf 1810629) (lf 1004423673115541524) (lf 1810629) (lf 1810629)) (node (lf 2031861) (lf 8117540244724680163336) (lf 2031861) (lf 2031861))) (node (node (lf 114908697043081) (lf 1116999922186387510) (lf 8117540278809540624454) (lf 114908697043081)) (node (lf 837769598262853778) (lf 9150404811357684154414) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158293) (lf 122607492333618) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 837748699420786704) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 963883575726997582) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 990899676537126980) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309875) (lf 7231889378995314442276) (lf 3309875) (lf 3309875))) (node (node (lf 15100813469) (lf 1116978477548339228) (lf 15100813469) (lf 15100813469)) (node (lf 13222035588) (lf 990866691188293640) (lf 13222035588) (lf 13222035588)) (node (lf 15638257831) (lf 1099000919389798492) (lf 15638257831) (lf 15638257831)) (node (lf 3260771) (lf 7969939287029645459494) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p28375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16948d951db87ea476a8d6c62323594676103919ca33319848cc516f87ce45ba8c3c3c7230d458e1e99162859b0f4c166422f842a08ba252c5a709490a9610c82a48547086415145698b4615a2230c3f308c1298e10d8a62893f169c24f449d8b4e1272251c5a709450d261e88348869b0f441a6434f87a20d3a271c3f509c50e361e7838c870f0f3c1c34385879e0e1212cc21704b1095610b825484b7085c12d42a784320a9a17fc21b05fd0c0e10d830289d70fd427544e587ea1392129c21704a510761f8841c8a6b169429a45338b4a14ca298c5a50a610d2e1e8834a860f086c183430184360c02182c21b06090aa610c82a8883f0fc420f441b87e2106a20bc3f1082d10661f8841889d30fd4274452d8b4a14b2297c5a50a5d0f7e1e683de8b7716842dd45718b4615c22b6c5a30ad915ae2d1856a8adf168c2b745b98b4216e22dbc5a10b6d16f62d085bca3c70fc490551d387ea474a8e0c219238117762ee91e2a2d316948b441bf843606fa8bac3d122e9486e1698af7243318cc3235217821201ac12b474b8fda1d2c09b47dd8ff21f723c3c81b0f0d204e4098672a42b080408448138f56204a909c20307c1484611a8812a41f01ac9048256a41b181c2ff86baa41701cc304841ea413038406e8028a40f175400e8256a40b0f44347814b0695480e2cc871d0b5d480690084f10a12141479d5201a40213fc27d8f3ca4033d8428890d289cf0fd427351ff87a603648b151fd808a08c28fdc4ff21a9435e28884ff21ad47e60c480d503d547de38c859d1f7a131c3ef87e1106620a43f787d72342070c29051f58e32151c2c18e2123e707c43fd91f183321d5e3d187569f7b05e436684c70ac13c36100816695073c347de8f0709f23f022d9c5990b6514f62a3853d15050ffe02383fea3df16942d08554a3db17fc30e51eb8c5e177a1a3c3d102960d1a8f4c7f31033206c40c4e218b3207c42c185ae9c0f38840ca81971c0d388671081911c2d479e7a190df09e643628f2cf6d21c613f489b44e78cc2139a854cc891bc613f46c650979e6642a427e909689cf04a427351e38baa007412c4389879e0e228f0c1cf03b2059a3bbc7970eed477e0eb81e502cd47767ed81f903b206e28edc11f09d147668ec84f509da3efa8eccfd90a023ef28ebccb3195a13b465851d580ce09628e9c5a30b4a138a8e8c6070c061c3a178c21305e13f6e0fc81669e230fd408f84e69e1b3f6c78684f51e213f6e28684fd1fb5473e1fa84e68e6f1fb439b51cd840205ba8e5c14b069947261f885fd0835471e86090c9091243428e2c2170bfe09521c5c3cf0715470e0bf81baa383028415351bf8e2619b436e42d187a60b428dec3cd03fa0f7a14dc21101160a6a8ddc2cd237318dc2ef47298e52437421990ba8e5310fc213910087c71ca41f151b781e203cc70651b58dfe1bd436051b3829a14c28d8c3cf0ca6195c1c651af879e194c32b8386a35b0844047829e8097085402547ab8fda1eaa8d5c1cf03b205ba8d4c11100760cbc27f916b234f459409b42358fda1d2a025c04b0469460e1f3819322de460c3d6874d8f2e1d328d2c05304613a1673d8e8509f6398a36ac5d30da945563049154a34704c40cc51a18a8e16ba8cfc72904160f828cec0d9020d466e38b83dc8ef30fc42d385a5083d08ce047829c821720843bc41058216074c0824171842a013c119416d82da07440b85199825213aa19fc3c9067d465e014915705f60d2a8cac04b0461464e3f8875190521d428c8c14d02dd08c610a823084af085c12b5155842e45528c7c3cd0e460f8a8c6c3cd07c512862d380e50941462e3cf87f78ff21fda8c4c049023200a28c3c6cd02f20dca8c2c5a3079e1b4c38741bf8cc204a418141bd837a073c0df5183863614440878138a3031794115517f81fe021a361c43f20c91afe36186f70d7d45f60fc816aa2f703140d081a703d545e61388228a2ef11ec76251758d32055c1a55173886e42223d9c7b310421e928b8c15f02b207aa8b7c5e7007a14441fe516d8c8218ec387516b8bd20cbc11651698d32055c2985167827245963b2874990161d228b1c63305a116fe2d085be82371abc35b870e8233046c08c81ea894318e425042cf87a60b3a8a8c21b22a1201e2d384a08f5f20843d9472d8e5a1eba3b9c8210ee51f360a681ea8e631cc43e6472f8e5e201a3bec7310ef91db63b688230ef54586411876c85970f4c16547758eda208c3ba476b90421daa8afc3ef07fd457610a8234a2b71fd43a1c80d0e8545660a881550051455e0a9814f0051051e0a4814700510f861e683e0a2ab01cc12c4b4b8f1e20cc4124a63823a0c0a530ca6106be0d441ae8a6294c329845a5835314e129861aa836114c12d761cc8b5ca2a7454c276850120c5454e83284f52105454608e86570605453e0fc814b02dd45260bf817d2291453610b801d0baa096a8a5c1d303b606ea81dc425087e10ec7364229841a08a2818c2170ba60be412d4f8d9f1a452c8185035a06a40ec184831d1f2540ee81d830b1f59452e8a58fb7061640fa7c6cf8d06420c2418e8f96a2970c3c1928f8ea0633e348185149823a00a42ec83049f1b452418a832b1f1945267d28311207140c67cc90310632417281ad0351f3e0c4482a514780d601bc0f55145809205028a1c1f707b9) (ReplayFast.packedGroup 6 0x4b5e0fa84af0b650d063438145068149e61da829724f14b562c2819a8f271e1c3c952d3a5a609f41378fa2a5a7393c1388e2aa313025410c9188a5a315fc2be8baaa32707c40bb8579232616ba967d2cf15ce15e44f852cf8aee16144f552cd82ae14d2965c6c7232d4b2634186a6824f05ec0da4123824e048c0f552c7879e05fc0f5438b82fe0e2a962c6d10bbd4a2e818928aa58718e407284a2a553051495452c1812a0a9295fc2a50132025408349b186a226c295ec6570cf54aee02080c4a55718e495552b98d8e1b7a95bc7c10fe9461e1749186a56b047417f52b382ae14ca958c14d0a654abe2d791830db9465e38a9196a55b4824168456b87ea0fcc2b552ab81ca0b42954c687067d470625091c114b94a1e22e9286a54f19c40988f6ca4bf497c3df52a3830a07aa943c6f50df215bc0ed8806a4ef48e40cd527580920312938c3c70f1e1cd41b9814305ce0d2a933c1db0add47de12282cd05961c1459f5149848a0b4459fc1e106992c9e30480730839297607291f693ff2cfc14449ab93fe499c10089aa93ff499c4d59149251e2c9c4ff84a714b907fe0ff9274a4d30f3c9435237808646040144af7a30616ba555c1db021127fe938926913fe07ec93b8b2714bb48dc52e8aab05aa2bdc06c8085021149de93489ff03f649da5a1c14b02d527fe4ff8b42967f042414980d70c2e096c2ef8693107527fe4ff926924e245249518aab076a428c2c28b3f254b1c9490e52a393fe49c4934914915560ed424281051d9e0ae47d692a1808a457294fc7d90fe54a760fc81baa5371f843f852998e4e484a94bc7d50fde16ca94ac1fb010200a40bd813d03694a4e0bd817d00514a460c181eaa51f081c1ef528d80fa00a2945c34306054a26348870ea50f1b441c492858cb61c3a8e1c1fd23854a0e027915ca5031cbc3b0527f8f3e1fdc2d9527d8e561d7c116527b8b0a1c542d8527982ea1b241ba5277a2920f7a93ac7250b794526938925124d24524060924aa4e70ae475a5271898249a23e6c5a50f9949be3928776a4db1c9c323526b8f621fd2934c9ab24cf493c59382e31555499609f813d0051498e122834d03c2458a930c29706e9497e3ec8522a44f0604913525d8ed21eb292dc0850402491492cc1e102cd495e10285baa4ab12f490d525381a6124a928c3c3249f1c9c8bf524d8da615c2925c0850209492629f924788061a1c0a28522a48b0214921c201020549060a5834aa47b1b4491e523f81ae042291ec18305fa0e3291dc20b078548e63ab882ea29345245938a5d246f0b7c55552318402041a8a4d2310e4e452291ac06704ad48ce31880db020e11c44035197a32e16c2918ca5d098226ac1708aaaa45f17fc12b521b840a16f23bbc1ff0eed45265558a5d229247b490d522d8c62036c32391cb094548ae0c0856ea45305dc2bf85638d8e158a913c45d0add489622e922383161b4c2b7522186ea0a541675193a326066a90fc0d923f1487610484bf0b79483e8c08086a41705dc36384c70ac147e631982cea3ef18e416751e78bfe47528e5c5fd0c391d4e36486de8e871d0c3a951bb8e621ea28d4c6c70ac146863f987d90a41466e0f0816ea32f1b7c8c1c8110fe1082e1e6820a8eef164c2de475b8f561d6a3aec7770eb94606031806503d545fe101918ca2f718c425145d1901617428b5c6330599452616982e115ee47fc4d551438f1e0dca7dec04922f520ee1e8919690731a0c8fb483787a2472a41ac3d3237520ce10b920e906348048f348298e324682413c21b2291208e2d191f89043166c7de481b878a466a40ac20d2351203601e91828467188c11947f9807645aa3f6c20d23011f96020917e85db084c1764225841a089214fc211053d0a76108829c88b70fac22d45b18b3216c21a0c3c90681090e1078242847f083c11f4241841e090211ec20f0479115e1f5845686e30f1c1b8422b841a08aa113c20d044d08b6106822c85eb084c17a42f384260bca177c21305dd1e8e1e2914287bb0f141ee43fd87ce0ff226bc3ed09ad10461f4841089a70fb426944db87da136a26ac3ed09a9158e2cd85628923167c24847598f461d623d0c7a30f4107363fc81cc8eab1fe43aa47c38ff21f0a3cbc7f90fc9002e3cb800a8ed31e5c3b447418f2e1d023c0c7970f011cce3f687328e7f1fb439f47c1901a1f023d8c80d0f611f4e40d87d28f07206c3c147d990361f62408c829104d1f8641487e08fa320a43e8479190521e423ffc8330ffd1cd641987348fbf20cc3ef47d590661f523ddc8330f751e3e419878e8f0b20cc3c2480b901620423f5c80b0fd51e36405878c8fd320543f447b5902a1ed239dc8150e751f1641187c48f17208c3c547fd90421ff2395c8210e551f1e41087c68de720ec3794809906a1bca401c8390de5200641b86f28fff20c43794625901218922e8c7ff0ba11ff63fe85d08ebb200c2e8475b900217420e6c75b03991d663ae81cc8e6b1d640e6400b8e6a002a399c73300151cae395800a86e70f1c1b94375878e0dd22b0c59b0ac114762ce851c8a431674290451f8b3a147a291c59d0a45124e2cf849288ab0fac22a445987d61162229c3eb08a513661f684d88b5f16642d745ab8b3216aa2d6c5990b59480e0fb920287ff0a048fe43e387de0ffa105c20b07c5475610b91d4a367)) (q (ReplayFast.packedGroup 6 0x30c26cccbf11b3201ec38686fd197e2ff46774d9997e201ec19b93111b324cd49858d831b46300c621847508d603b4157808b1b9a36e498f84890c461ce43d78456a61701ec38686fd17fa4cdc19b4d9997e201ec38686fd1a5332745fec4750c8d2fc603d833726222fc499a932a97e301ec19b931126522f9e03d8337262210fc2138da28e6f044409b407b87a20cdc1e991c5050a078c0ea816707a20cdc1e991c504ba0a1414193111a5236642f4930b00f62f845f38bd926960c9411587670f560ff4210850b17e211e45fe407b9a5236642f483d1066e0f4c8e2825d006201ec1158229064a4d0a03dcd9900624c2c69485e9066e0f441e985ff04b6015c8e2825d26221d9c39b87ab268e109c9a783fd0a16367c23d807aa68f1d9c39f8031066e4c446ae9347085a35a423e8c2701da358c057530b866e0f441e985ff04b636a6006915e9b330cdc1e883d30bfe096c00691c5050a0a0c9888ca3269a457c64e4d8983c607540b74d2987a20cdc1e985ff04b600348af8d99066e0f441e985ff04b6006400691c504ba0a141418c9d17c234a46c48031268e4544683830b044a1d9c39f8d2917c20f340a0818f1b52309c0d68d4507ae2a8a6d4c0ed1ac602c26ccc33707a20f4c8e28285262236649a48be69b330cdc9888427087a4d3c6cc8da90d6a19ec25e930aa69f109c21c8d90a69b109c5e8534b807e00cc5e853498842190c5f85347855632fc6774d6381160234677931d1ac54d16192822a80f701ec21380ed18594d0e1558cbf19d11d76311875d23594cde9888d5d266a4cda9a0c97b15160b74551533fa66a4c4499ec425087e2f9a992d3251a3d4cee65f8cfaa673357499bc43317c14cd614092f6a6674ccc2f285e319394cce6c185eb19694cc651282dd14594cbe35d932d8d3e26aa686d3251a1a3274683830b1a5134369888d0d265732d42128ca2a64319547884d0da6223434990830b1a7a10946975329980610945f35321a64a4c4499493209a1b4c9498883191a1a4ca62128d1ea64f4a043095317879e0f441e9825304aa006498b5325879e0f441e9830105fe174c00c825aa6470f3c1e88d8925f2341a990c3cf07a2343497c8da8a63f022c057531d879e0f4c05082a8a637188c22b53198e561d7c11553178ba60c1a98ac2b90451295e087831714ad4c4e3998766a6230f441e9930f8c1201cc12d530d80760c8c52b530b83c61c2432a86b50a6a155297fc08d25fd4c26292930580d21072981c08f0c461162980c7ab07f94bfe3b3873f01654bf61e783d10252198418352fb844a48463b180aea2cb12ec0844ce588fa191a663c9bf05ae2c2a661c3cf07a6330a029c05322bd32fe1e783d30545322e09b92110ce531462608106877306b41dc4337a2ca0cda60ac1e303aa059a19bc3cf079a0eec19b8c8b0096305462883cf03aa07741e68cc7036a064466483cf07a20cb41898ce5197e4be632b8300a2cb0cdc9418c8a97ab022c05947638e761d8a19bcbd5197e4bf419b4cd7835e4512664c9f713ea0e5c5004cc3812a0aa252bc13722ca1fb219bc337067233223bfc03b0efd0ce60f181d506710cde19b825d0bd600fc1158767046a330c6288a57026e144427e8ce519c2335a94bc6550cf5330e19b821d1986336e0b18288999f14947884cc399861bf43848cdb199e339435e86a11355333e19b81e303aa05bc03f92970cf6174c6675297866e078c0ea816f00fe1bf438486c10c32333e66d81e30e12108c667841d0a62338632a867c97ab0cdc12e83cf07a20c0417f81bf256a195c0868cd718a2339427f832f007617a43bfd1a704550cde3bf8c8b25f20f4419b83cd1626293c1e98bd48eff0cdc1e883d3079a33823a5c2f10e961dfa8d0c05122bd338697d8b13149e2f5616c8aee94b7174c30e4a57879e0f44086810f05fe32fa19bc1e303aa0cdc6648339a2be0f8c0288166866f0f3497f8cc326021bf43848ce10d7a4a5c2a985510a6e33949818c8b079e0f4428884fb0a16314495a8163197e2f5419b833904e6294452b91a114b54a5e52a8357164133866619303191609b466183d1079e4c1495a8cbf06720cdc97f81e30dfa07546708cdb02de4a5c52d85bb07c6295466484ef19ae1634983c65523b54a5e66d92ff0a8a2952670c3cd25fe294498085370d6a058c2a8855319c22f5452b8a5b03ee1c742198445252e148a982d2ff079a330c9818c8b2602078c0ea8c5102ce05ac29b86b50aa2154c670827514a2295c52a8a5b0d0e0514982930722be3322983c50d09fa46868d09202a60b0f3452883d3147a020416e8968a60705c40f181d5046201140b35301a5fe0f344d58cc306b20d6c52852ffa5f24bec64552f9a5f232fc97ec30b19854bee97c8cbf02e231441868cc2a5f30f3c1e8830105fe4ad432b801118a208c4672832f19154bde1e883d300ce094a97ac4b925c945ee25d917aa5e70f1c36487fea5e3497411452ed8ba6106c97652ef8432085c16652ed89c214d2942c65f25094bae7959081065e3e7a974c03b04494b9e10484c325cb1c942df52e383b215c23edc14d02d11f0606081fb03751b9606687db0faa1f043f784930dca4b5a970c18b0da615b2957c715255d4b7e06a80d7005105ee0be817b251b020494652dd82ea1b241b952db8e2a15dc2d852d98e3a) (ReplayFast.packedGroup 6 0x2eca6b4c4c10c8d358e28884fd1c0a34f46ee4d5d838616ca6a4c1e503ae05ba686cd0d1889350608f84ea9a5316942d18d289a7b19548e94d29823e139209cc7ad032a1d3409c4d2387ea466268ac1b10b29305e61791e3182d34362d285a7087e10945e58c2f1a0f01a420c46e18e2a1b82680c577142933f625e926e905316642c0866b105233ee8f486a699eb1c7c3604ced86da0a9a65ac0610481032606481cc992303c40574c5d8b96136261ec2bd1879313619582bd045930f6194819122ce08b261bd281045130c60c08570985b1a649664bf1822e0c44179876d04590bbe2e2822c8007306c001830b183d0a668dd83fc8477097c11440038006308c1778c3d0bd600fc03d8bf1186208ec61b86550532140461c8ccf183e30b419a82610bee0184115824317fb45843b0423b89ea045c11d4bf1987a1c0c0ee844d0ade4c1c61b84f518990bbe1e783cd05db06c41de4003992200fc2f5822d0ebe1dcc08582ed18621ebc3b5807b183e0cd41308bf105e2172c2e486490c9e090c61b800305dd2fc603d8007000a045c1218c370b8e1954177d1db0aae1162176c07b06de0bb419a8c1e85db0bbc17685cb000e0a7a5a2c7670f5600fc2f583fc95fb17a4326822b05e21db6085875e847f2bf43af822b0b8a1704178876d047d2bf63b5810b17e12bd667782c100f50bae6198bfc847701ec1e783d107a62c5458d823b15e90a661558afd00f60f3c1e98ab9152a0bac11dc2990bd600fc1f3820f047208ec98c4afd879e0f441e98b4515fa0a5c5584c55822e193c26c4bfd96222be462a8d451846317401f85eb1a020c5c5fe875f198633b43b9807b041e0aac160823308e2352262acb1115f207540ee8c55183606d41888c91079e0f345508aa3072a2782648c2b1197e306262acb1115f2315457c8d07062201ec1e783d319862bc46774bfd97fa01ea62bcbc7045931561e78c91196a315c1888b1b06de315265ac3cf079a0ca458d8b2107262a9a648cc9118ae144469184fd19c23452648cc9118aa13f42888cb499730e5c5514cb5998633f46708cf498ab330c62a4c91862201ec1e783d315e131ce3d0881e95e30dbc1608af096232be45888c94989b15645994c33879e0f341dd4c0d8bce00f460687ad07f930360878c038e9a04da588cc9100f60cd46088c0316211d2e087803d0e95300e1868c0318992c466618c8f079e0f34588836f07763262588c3cf07a22c42601c3cf079a0c241dc8c9897e308fc2e482f095f32fc460183cf07a20f3417f92b50602007c32b83bb079e0f4c1548c8f1972313403d8c99065a0b041e783d3079a2bc4579839715f1300e6308bf11866300c0258c0d183d319e3b58240981b0f3c1e683bb181a0c9c65f8c1900f60f4c1e68c2305820f5c5794c438e921ea48b74c339972012c6234bf185ce2fc42f585e926452fc66018c3317e233ec6198c0317e2303497e8c37007e32146214bf198e64bf45f884fd0a2231846ef4bf1807e321465a8c85007e2fc41e783d10646319a642c25f00f531ce97e8c7318c2321427d8cc318aa00fc03d825f0556327267dcc61188d32d6197822b0ece1eac8b74c9d978e08a2633d2f91a81310e1978c43045531861e783d125f130ce6018c2718663182621c4ff0222469a619c2e725fa35b46618cef055620549914c03879e0f4495a4bfd84be08aa5f8cbc704552f9e34f867297c313f41fe4bc7a6021d9a19bc08d0ab2116203dcbfd178e30cc03d8cbf066e0aac60c433785722f1a03dcbf1066e4c4403d807717ce4ce203dcc0300f630cc6018bc717e2179419b931107a20f4c3b387ab17c20ff499e8437084a019c6c8825b0ba60cdc988870303ba119423c856f1b3e13d42868d9523b6319a5f0c7670e7e0cdc5f893111aba309c5f08d63015e02cc0788d6908f235f40c98c6102c610bc6ba4c3397e20cdc9888c4318663572621cbf1066e4c4421b842508fa364203dcbc717e2179410e807b066e34341164c03866e2fc45e38037007e4c446018d5d184e30ce23e842b1ad1300e19b8bf1178e00dc988848308ea30b42158c3297e3310c6018bf0988701ec19b8d3d178e0c2c9924c03978e01ec01f80371b06120c6214bf198060cdc5f892f704ba01ec9888da3178e089464e8c43090611f46c184211b99327603d8cbf19f6022c5e38037180608743af87670f5e1cfc3d580af016603c46e6847508ca11e49998d831b7237d41fe86230afa1162601c07b178e0aac99d4bf180f60cdc9888c0317e2120c23e934f1b052fc603d8c03193a01ec6218cb518062fc46948cfb0c4636e42358be71b0534a665a8bc700620f3c1e982a9011209bc68fc0ed242208a265acbc700f60acc99d4c9d80f60cdc9888da3178e08749998475085a37325f8c07b18862f1c6018031066e0f441e98bf1045208b412e8255262e174c68f83190cfa38025f8c07b066e4c446d1875f0f5e2f9c6c1847508d637346dc8489011a115a5e3cbf100f60cdc9888bc7196a328c6948425193934a65f88bc700f61c3437e8c11007234a25e3c337266a36645fe8bc7006600b46134bc797c200e45e34bfd80f61c3437e8bfc9b33120c19b933500f63664019933f1805366619b933500f64c445f08d5d0866360a5f8c07b066e2fc46cc8c9d09064cdc6c14c9d89063272618cc19263a))) (q (q (ReplayFast.packedGroup 6 0x1aec31244d9805600b400486fb0b4a1c1c2d386b909b2359c6c68d790a061a7431285591ae210bc2ad8d610ba6105a312c5a317491366383802d0df61ae401580090c4a136434f869d1a751de62d285a719ba478c6ce46258c4a0022314c5a50b4e339c8f18dac89b31364312c43b1be5156e2d285a31a8113662d085a30a1613465d28ba90aee2eb2015c02d0055133e60080ad826a3682015c0ad005600e48af8d80815b37fc0568008881f1bec383880c815b02b48d08d80815b02b46948ddb0c96103c2f08db7011a0fac2d184fb07fa1e943fe84cf250632cc15c8ad8899f34a46ed83eb0b4a169c267844f16fd103e2d285a70be217bc067ccdf23c63682016c0091a7a2b3c8d0802d1bb6360406784ef1bce058c21f8c00819f002456791a1019e00b46c080390bc602341fe87a5015a34f46ed83eb081e045c2488d1c881f0024395840f084a3682267c4d10e56103c6d0851b00b6379c0b18c00881f015c2d285a7083102b61069283196500b606780ad099e103c27a84ed1af2156c0b18b5117ca00b427a855b011a1364059455ba5060ae465044d989ea1ce439f87af0ece0cdc2e1928319424c5413a8d2c881f34f420744cf9a7a1564207cd710a02375c0e6c43f0227058c5fb40ad819e023469e80ad0ab235c42f1803907fa1eb43a081130166063c2bf8db8815b033c0468d3d015a35c42f1803907fa1eb43a084cf0166044e94182b9195902b606780ad0b4616945ce89390b4e2e0404683eb2506328433e80370ba6195c6858a13022e1f3c0058057081e1de46b040ad8b4e168c5c085a117460294067808d0cca075c0ef85970bc600e41fe87a50f5a1ea43d787c70e821fac19b8a130b96188426c8113022a133c50a858b015a06ec38a80cd03ea0e3c36d867d105a195c5de81cc899f16842d18ba3031e16146dc40cf9a7a02946d88db71ace178c01c84f507fa1e943e38487019e315468884918cae19f2067c4a71b6e34f46d884f50072178c1fe87a507da16842d285a70ab6301c5cf8b83127e133c26880cf1886363c2f7840f0ffa1cac314808b09221f0c3124c438b4a169c20c8069087e2fba603cdb70aee4a0c6538b370cfa195c688830b1a652d462d085a30b062b92567cd3d014a075c0ef85a318fe31b40db8c770ab22d445678a1496a331b463f8d3d18ee15642d085a316a22e8c2c28ba696a334f463b8acf89ea319450dc3e323bd284e2ac8c54941f195c4e7c11d06091a96352881910011fe62ac8a0f0806286a3a3c5a30b4e12242ac8a0e8e7b13948e980190ba61de239dc4e5027700448af41358b4a169c6834009801231142d285a3026a377427291d30032174c3bc8da7090611f46c384211b9d04d60048c45090a37e40048c451b0636ec2ac813509ea120c6c34135801231142d085a30b4e2e8c5c0847d1af900266c18dbb03ca169438385a30b4e002409a8df90e76361c69e8ddd0ab204ec27a8c830e7a058c69f8c07084e369c8f18ce3069a45445a883351a411cf62d185a11746273c29f8dea8e7704d46fc8d831b7634f46ee813b2342320a09dc0a503ae077c2d1812d032606dc2ac84f9142904d639e8135190604ec33e86571a420c3469f413b826a320c01a8d831b7602342d085a30b2a358c23c818f1b9e04ec3a287470e921ebc39d87a9015a0ff42e184ab08ad04d64e7847f1b0e34a46ee84791b9e19f42e98acf02c610e460340099c0a00246fc813514261fe469f4a139a52377423f8d8709f64a0c65b85e9006e0ff401b85e90b42168c3d68769045a0af468a8d58901b1aec8f747f9864a284a09ace05190600d46218ddd026a1d243d487f8826b044440680350b42168c09a818f0b29310e40685a50b460fd48cc84e51a42043418d847f026e310c6c3480d8a221cf23fcd16f0e7b11fc6c340099c0a360c6dd808d1b9a20346ef8c830326143c059873d0e821cfc3a487ad0ece04d400487f89bbf37344068e052342361c2f3850b07fa1eb43b49283196e08b41928d3e9b9b00d401c8c832342361a406ce05101a4a0c6e6480d990620346c380531b9b0ae465b480d8a1e064c406916f1a421eb46c8874d1bba044409a47f9a2de1fe46c38053196d300e60187ac9b7316842d18a19174e15e45d54da38b46169c05084609b0711942358dcf1b0e10846c140d1802e0312067c0cf01a21caa6cfc1d703be4a0c02581b69b2b0ddc1dd4d918b4a168c6914d839b4e16942d185a70832005c2304b89807e3272567c5a50b4e37ac28d84171b4d284e9418cb6939f16842d285a314262b3c6fc89cf175e2e246948ddd0ab213d46dd846b1b0d2e2664191df0a1a0f8c6c349cf9bf216942d185a70aea160c5c48a1b1b0603044e784ad08fa373a6c1c5a51bf215d42d185831436075c0ef81b71a5204fc6ee84f522be361a567c479142611fc6c38d63190616842d285a30b4e373c23785951b76360c2548acf171e06c46ac83b11659360e69f81e50b42169438385a30b4e252c5c584891b4e478c671834d16ae0cd469091991bba13f427d8c8322a23812509cd830b4616945ce85a1173e075c0ef8df90af2284c6c88d951b7615646ee8d291b3311f40db4d9588ca36462d285a1173e169c6be8b7e9b0716942d38b7f0b422e7c23c8d7d8952373a6bac5a50b4615dc2c08b9c9adb16942d18ba10aea) (ReplayFast.packedGroup 6 0x4ec2758d3d0c1e189461d8dd70f6604b423f81b70c1a1ecc6f381930b4a168c2d3862908c61fe46da46299b8a1d1c2358db48c1f120c275c13b180e00aa13fca7d0a8229fa0e6c8190d4d04ee015860d09d604ec0e684d90866058c5f241cd827613ac3078ca10bca34f46b8827f039a04443148c2b0e7a2e941918d2c974b00ec8b3822a8e7b16842d1818f032616546c0462989d604ec015847d085635aa09dc60d0276468426c460f8c1a044c0968a1b09d618a401583ff0c1d09fe275862904fe2e941ff827d17c909fe275873d04ea09fc65083e317a5295e191822a927311f46df480d88fa32aa39ec62904fa09c45ed83ff192d0a0614080868c5300ac39e86288ef3156462e83368e7b11d4015842b19a918a62128ccc8c4b10bc015460f88662f920e6c02b084a073469e813b005635c427c8d81085624e20e6c1cd027613ac6c6832f1b1a1bec383860d0d764cb469644eb884a00aa0e6c13b09d607343078ca10a2232f2307c12d03ca169438385a30c4a33343078d708c4b04b40f285a50e0e168c28890a919ce183e1fa919923a6477c1a585d319a507362758d3d195a073466c44eb827613f46508ccd039b0ffc0e6413b825a286a015c02b0c1a04ec13b84e5839a044a207c5a50b461cf213bc5a50b4e103a09dc80d0276183c096827709fa286c312427780562f5c13b84eb261a315209dc13b1a7a18a209dc5a50b460fd48cc8779178e295c28884e50276189252bc02b17ae09dc0188a56978f183464846258b4a169c312480d80562f5c2d285a7101a478c5e3843f1ac12f1e30687b3182e1364024915e901b183426c87b3182e01240158bd722be10fc66644eb8222043c275860f0cc21de2015c135101a32942f28cc11b26183423e847908ea119460b8da11ac200ac01a893f0a1a2f1a406c1351019330637d84a70c1a1c2c32342358ece08d409944eb8b4a168c086811109d6183a65bc1ad24e932363088672901b0ffc668455b821604de67682f2805f17c42f781370ef200bc62a41378be217bc62a855b092218a2017c02f0c1a0c2c18681368ef316942d38c8c8ab700bc3068325064e04de089855a805f17c42f7860d026e13643d98c17009200bc3bc843b22be2032648cd2909b1323668791e3198104de0f281d7005e04b40b5402f826e0734017460f8b4a169c66c91e31b2d00be64685f10bde315409b8bd704fe00bc2e0860d022613642ad915100620ccc11587650f1a183c1b44c8d8be217bc62a86fb0e0e18349978628990713ec6cb41cd825a477a09bc02f1b2217bc09a8d9702c607346468c830222170409b87490f520f8c65b4c8d89fa0f8c4064c83990600ec2ad4c838be217bc09a8cd10c1a044c140803d234a2032017c5f10bde17b40f28707069632340e68c8319a2324401d802f0ab62fac669c28123a9320e2f68c82992332346484cb787fa2032648c1cd03ca1c1c1a585ef0be217b437d860d23be04d46688d0f23aa0974140855b14ae47bc35d8d3d07c6365c27e880c991b17c42f785ed0c1a04b43d98c1702c62f5c641843f088a32344064bd78b4a169c5f591e317ad323623b8d92990716942d3841698ab16942d38d3123c6331260bc5a50b4e305a2adc5a50b4e156a5f7c7b317de3102629cc5306160c746824c539a4e0c4467f4c45970216045ca4c439a1a30aa607c271001113663d98009181e13642418c64986b168c2d3809708c1301e21784251af12fbe686847f18552f3e0d683c2959f0c0c1c641138f66044c5674bbd88fa36ba567c04b1a1a30ac23a8c348227129c08947b3801200ac567846508d62ef4235846500121ae43d942b5856a065c0594bbd98e210dc63247578eae1bca5d6c04f22bd2e9612e91a496a3131c5c144d989b210946354acf806e002401585a30b4e0ae449f87670e7e119423584610d7202246488d6a942b063c059493f806e179415c9178927311e46b547b3a506328239dc1b10b42168c2ca46b9887e109421b8d93026a2fca2adc5f10bde103e64691e3194900ae015847902271c2c37d864680570024015811318ca103c63584d9826a10fc5e7440f884a31920e6c5a50b4e17c42f78c5323c631aa089c00908ea31c42158c6b026a11145e7402d8b4a168c39d402b805a00ac08981cd09b2103c69480090df61c1c35c855b1a521ecc2ac8447085e2fdc09a8d968f6716842d285a3177214fc5d8455b8b42168c2d38dd70ab22ee45c984a912711366015802d02260734694800909b2156c34e87b2927311d46e247b38012352409a8d9d08ea10ac6e2455b8b4216942d18df31bc615642a58543175d136634d91ee839b00240e6840f1b690736223842f17de04d46c74113805600b400484d91a52156c1f385e3007207340898db11b7a13d432583fd0f4a1ecc3fe820d2506329a3d9c5a50b4e17c42f78cd323c6363a089c0090bc61ecc21f81128f6700e427a83370f660ff2089cd2902250736015802d09b2156c0048d29039a00ac01684d90ab6002449c843f02c6302a49cc5cb005a00ac26c855b09ea00e400485e307fa1ea4405893902c628543398325127e002250ac69f127f10fc5ed493989b2058c016802b0ab6002421f928317a5156e0048d671b1a156c34f8d2c901b16942d385f10bde189666691e31ac1156e6c68d291ae213dc2ac86fb0e0e)) (q (ReplayFast.packedGroup 6 0xb541698a72949b2c3416f8a4c953b2a7451d82d91595449e89390cb084a43c29b9c57103b214d29b8ca9309522a629b7c0d324bf051492f41cd8d0a073291cc6dd24720662522cb0505be29129b6c671135549fe1d5927e94932924169936c94932c2416f8a4895ef2bdc3a94c578212035c62b46db9032204433686daa6db0b54537525f88061a1c92f4a4b94960b7c1698b0a9497292c16a8a70a6d70e9c8c5536994722b2416c8a9aa6cf2a6416c8ac6a6cb09c412f8e3aa6bb41fc836842520c1336666c90e5085643027fed35d1ff94d8e336866b154d4d8654582d9144d4d7e2548a2e9ffb3f5412f8ffca42f48d490b535d84e209a47b94f7784fa099c1378f76a6b716044db5359937a4d5e16a899ca6ab2afc16e8a92a6a72a7416e8acaa6632b1c16e8a98a3e70ddc1514967a3e6259c99882df05a62652998c98105b225e24b3d1f312ca259c16a896ca3e747cc17082e505b62a428f9d33105c60b5c52046e195ee1b827ebc1450a413e4e8f985b09e173e2c1578ea699a7334c7eb8f0b06363e4a36dc6db0dd21a9a756d3531d260aac756535385720abc7bd5351855e3a5a9a7c4211f854d3638a85810b5d16de2c685b6a4bf497c249534b856e0aec750534999c63f529a3c205268716fc23c85baa67f16141d6918aa14f19b4853533d8c52121490e501599c60aac80d842520294ce666c90d099c7338c7dd4f9183b20d3a78dc00d083539861d1927e99a333447c846759e360aac78a45d18ba219d20e5c1cb09251ca63948e60a66f10fc2198fb89c6738cc7dd843f1fa94cd62a59333895249fa996c03f07f94cae1bf81eaa65304940f55325874a462a991c15706994c7e7058eb308663ae298cc03f0455319e633875ea2b712bc38c81f50a9616cc8ad80f4996b17dc65a531783de0eb440d5277806e49dc98f40b1806e02c493bc763045142a60bb92772571067e098819d833a07040cf47578b321d5c85451f5826247d2988c32f26214c5641286daa623144453e530d935e0d544d2530b84f609947bb530180de09627e6cfcd1c9e09a471b4fcd84fa099c7f74e2784f209947134eff86363bfa6efcfd11bbe3f7a7c8cfcd1e120c6c7c841a58126069297cc4331d314bb60398256a5bb389c1348e34a54f037495352cd8df245fa355c6ab07b940ee71992cd1f751aae63986aa99f719b467d85b29d031a144144e619d0240ec7304e879ce63a1c2128e66a5ab062c0c083c0a5a701c4294841c99833d046608f6e81a300340684775a5662ad41a88ac8834b069406242418eea09027e2c4231f8949fe0fb927ea5a3153c95852cd884e3f12965cabf08062b0a964d2c9145d49ae93585b2a593100c51952b386aa0d7c55752a7812a0b2a951c4030a454a2e0f08102a317480c8c587a2a4ff1c7493f87a2a50f081c8c6527b954e2b7c3368adc816b1a1435540b1816a0004058475b8eb645ba937c0692391489e8f485b2a443036416552119f5a03fc716520b8cda0d7c82e51db95e60ec45864abda3b60e9c1c88abca3b72adc1ce8aca95db19c43378aeca33301a420d517b94e60ed44ee5179813a0a925f8c64f17e11d761f5875c9077176441d4be78bc22f9a001caf900050ad604582b497c300f45f04afd86322bf261ec037187920a63898828a2cf15dc96546e589561b92896c06f251542a60f892d4a08f161c9535043898248ca41cc541107129f62f58a7c94af00ec52b4d7580720ff26b6cd751ad93c862bc92d09e3f15f4905424b8e4e46320a9c153049539e61d092dc9cdb07c493d4bd78b22489a119c21104651e8e38e87a2896712cc5eb4e15825a044a702c0db22f5380615b82ab201d37e60e781db020d37d615b82ab201537ae21584371f71377e220842b1f8d377645384a91165221e44382d505b221ea443c88705a6228a6e7c21b043237361dd8dbb878605fc1c64db58bd6143453e4da7a5a609b413d8e349b1f06c40a04d87823205026c1c699256517e62fc85fb0e1d20a62a38828867f1a1419f4d7d812a024416749d3830215b24e1c9c3095e12ac5c849c393a612a44e14d3f8d9e34fa6b1c071083135666ac8439085a42ea6acce6d084239826a0c1d903a206da69fc18109ba16442b64151803205449764d218c02106a68ac70d0e0a16940aa85331a1b01b40f5424b84960d32682c27925a533b62558b6499cf12ac5a74ccd999a03cc0788e14999b39d40768eec9983142c2888f6a9957339c6558ccd08663302655cce7195639742158e6499cf33b46668ce7198133b66558e5a99cf333422290b6998333048674ccd88723332671c425086e3f1266cccd9084a10848964cd9a21210dc87b4cd399a60c5c197904699a73d7c18c8f2099a3334418c83171e9d334678f832f2085333621f842721e93306222842d217d32ae6558e79084a39a2655c437084239c2613c28723f9000e0018c2699234a141824c5d8b4e036c0f5460f8a82183a5dac5990b3a2ed262bc647051a3156317825a982f3d6c7e9832f22552f5e2c6845d178f4a1c2de81cf03a615bc380880694fb00fc62b47f9812a0a9a3a3c20110464a342d192a28e7b1c8c8bf46298412130c083450982e6076c91044f389e614242838d8d1a7a35c2312c1f5095a4b6a307c719259113ae32682f082770cbc18d8c92805700ac0eb81df0c1a) (ReplayFast.packedGroup 6 0x16ca44ecabf0952227254bd2b724a52a362579376916f006c20d48b3a6e24d7a44dcac314660b6454b481f81a612a492f41cd8296059c9418292833f18cc0e6889b1536207c9c78ac926d20b642618085242a078408280a525ce153c5718537254a15cc564863115a6081456e87010e0a26ac45a8ab50d0e05143eb875119fa27bc922819e91370734319889b0a6e4b9c92785491529226e45981cd0986207c44d8085242a078410281050c664a9437c8705009622d431d8c56916b49040b3811d19ad22ce31981cd103e2a543188627268219bc3ed88b5256622ca45ac81f1136073438286330c622a549a0866f0fb60d24920862f082e22d41af88a5157e2b0c4c091eb080612ac32b84bd21ed22d6382924102a620dc318862f0fb6105c3199341097a22d46d390310cae4efa45acabf1586260420184ab20d91f6e102862f0c621be4382854f25a216ec78d87da916722cc55f898109562272459c71b23ea1a14353881d0fba22cc9aa82dd028a2a5a459c983028a261a44eca91157e2b0c9b78aae9137073431786310c66259c30e92e70986153c20b882707c619fc9b1887d99b24ce2413c105090632aa40fc20b03990bee04293b6839b4b340e68ae915ba1514319862f27324e3c9b4881f13de2b2445c88b713560bec3ba8ad4903f1c144d58ac90e3a07dc2c18e21074a1fc48c587510eea468c92082f91575073696693910a9207323c1d37d02d90f7654682d914510cc610b82150511087610e85df110e225a10ec89905b221f20e6d2cd272218bc31886330e02189c38281cd153222cc45a8ad1272e2aa49988ac726ce34541e5859f0cde1c6c1af8085043a27b417d8ab30d0a1a9c40e8817103e1f743c287ff0f421a145548ac706be1c6c33f924515d60f7436381c3028a2b9419f8ae105ce095626e8662843b0d7c38d866f026207bc1d283dd0f3a1e0c40c83310d5208743068292839b4b349c8862f0c66073412a8aa32682226c545889d274a07dc16c8a2705f62a7c342835910522ab217dc08503f21c34385870502960d2c7ed815305f604fc41393ac84ab4b349c8862f0e0a09541af92b30692490445282e70bbe0be455b866f15962af42c086c9237e450c957425584aa4b349c8901515ab4dac56a51f5951a0b744be4ad584ba18c4319870115aa4ccc9a950158cde1c643188abf202a2abc34286a7103a1fdc8fa532583ea12b42d951f58e322b2c2c09179895216aa80ac8a30c5e22942ef870502960d2c32b82f9277d095696693910c5e18c431993cd202a09548bc93cd12ce2a445168aaf26e208e42608feaa02b4f343199391202a45e69b58a4ca02b18cc31786310e02228c4528a2d0bbe4dc49e68a4d0b024dec1c791791579073696693910c5e18cc38281cd202a2a8c9a093a5040202148fa8359276a2a7c149814b248218fc0b382fb228a04128fac9e1267e2ab280ac62f0e021c1480a835f256649041a48153114a279441b85df278240c48fa8175156d40569ba866f078619fc56589f1074a41720e6c633039a4d8455141cd8e3218cc33793cd202a4f442c18e21279e4c943f981cd155d4f464ef82d913c94f3e33787190c661c042c181311c424c943f988a3114a1e0c40c91eb0d524f041388330a02b27645168a250b060e9480a53cd86c20d7c5165375a6d64dd44f253918c662b6c9c88a950a9618c43808aa715822b341af8ac126674914999536b8b024daa992c35f26494f2e0f783ad103631cc9d453b18cd64ec26d3c62f0c66369c9e582dd112d4f2e31786331b4e47ac9e4c2dd11314f1e9c88a30952b2b0454a82dd13094d4e9a9898ea78b074429853c3a32a08c40228104a7830e3c1cd9179156d4efe1dd8abd20b945e617c838722f20e229c8d391158122860f08108913f228444f91eaa77b078408348b187ea0fcc2b488b0a7771304082538fa71e2b229dcd33f131d48e62c39238a6eb1c4c9ba53b785264ed6025928324b54ece12d8288a6fb05342aa537583e24dd28d1c1750736468a9b1d36326fa2ab21a4c21704360d228f4d1e90d514dd61d985850cda4dd42d753b1a5e61b241d088250db94ebe2ce8f1f0d8e1f8440453ada5be07aa9d5c751033118d631a85dea7531c4c33586a6a74f0ecc4f24145828a4a8a9d2c89d1136177a123c24700e90a36025828ca747228c45285de82ab14c4296815508354e861fa83f10a594e7e10d939d87ea19842ef539ba2ba0a229ccc8b71172177a453c8a71152177a9cbc8b3116a177a05ac35901694e562c68568a7270be41c44f9586363e52910d22115d214fc57152218a96150c57046e39f96109c7e146ad8432085c91046a98d5a1b8c3544da7908a210c2ef4d059a0a369a522ca4505a60b54534539185b22a5268ad367146d1f6e8cc841708361f6c00c8d15034605029c7c98d05ba2a6a998d33113154e369ac82d716114e2e2a98cf4a713150c92f538788024b240a685510a654e162548b02a707130490b53718b524dc425482d9157d4e062548a66a48b0e3c1d38abd074a28ec4f8838b25820a9404c9244a6ff039c0f5537b8cda1c649bd527f8a9649fa8a1c8250382450a9bec66f24f54dee9ba85aaa6f3129c2d553778952260a9bac7f30fe2206440886a70dd246fa812c0990549405616c918b146d2a7680a934905564092526ca9d149a)))) (q (q (q (ReplayFast.packedGroup 6 0x39d656384a9157d397e5168a3906b228a270cd07b1c9a11148444e0d9c1a10fc7604e139c26109470c4e51887e109c884408f811e4c6a712cf8b1efe13ec7c24e1f9e523cc427d8f2c9beb0d8c1ad8aae8c073ddc9b292dc84af180c12b4da79b4e144427e90849b4f41ac27f90629abb357470d8e1f09f638926aecd5d0a2213f473e4d5d9cce13fc72f4a4385aa290a6accd59128a14ec4a64d598a86152449b4c5d914222bc0848c5d097d34562aa8cfb829a14d2676d0611c9210fc83f4cd999b2396472984371cad336666c8445087e423a66cd09508724292639c2c70549315e0a3816e956f198455b4b7b81160acc97d47838f06059a5a5d35d086e10ac82f4b099ec613ec79f4b07884e3baa582d0071c7a10e48054b01856649da57fc71919f50dce38c8541244e183a19fc33f038e0dca57bc66b0a8e160495746a998e61aa2577d1b71d8603b47244ae980c2090a1cdc39b073a283242cc859123e0b7446a4a3f8e3628fa571cb2906aa2d3256ac57714112b4e0fb85b29577204436c474385260a2c03f825a81eb1d0c07a4ab7825213a2559ce51084e41aa54bc35f06b22bba4d8c35115fd268e4d1930d137d268e4d8835f06b2268a4d8c9b113552a4e10285be8d5707bc35549c78952271a4decced13791aae1d286aa948f1c043829372947f1c4c5bd4a05a0e2422421290649377161457b4449a4d611224dcc601083d26de32b8302935f036c24f46ab8e361aaa4d0c0d700e9267686d8e7f084e43fa4cdd029058240024cccd591cea432c21390f0841308242df49978c02105a4cac1d12515054e0a9883a93270e441d283a7140922860e888a092c7258c4c9895892c7152c4b149938a7e25324b1c543129522d65b58b7b164a411c50548b3a1c645042129106913f441421390e08f7f100c24987bf0f761f643f78d5d2545209e0208086902f024c04881ea828b18cc0a241cd801a003c0734145828a1be40e6917f12cd1f6e4b984a912dd18be23f85bc897f01b420d41cd8c6607320e5c6830806072c29141cd828a12fc040823100fa067c0e682d505be0f5410086f9149618c4317871b1486348430e863d257e1f6c07b8483153a12a499e8a488fb74afc3188a430b3e21fc44091eb033e1be43138df9020e035496f889f247a291c51f868308061f6c2548a4919fa48745268a4513b615cc9d847dba0360abc77244bf84020514260810901ae18bc318861d1a42209a0e6c633028a12fc03e81cd033e18c431784c31a4218741f1820b14962914526866b0cfe21f225fc1cd097e1f5624292a4897f12fc08241cd828a18bc30e822f0df24a1c0e6428d813a07aa0e6c19f0c6218cc0e6862f04020a342608109104e035c20d428d8c5e18cc3188201033e46641f1863d257e2a720e6ca4927020b4c54d41458df245fc0cf87050c6218cc31781cd051a0f743ed8417028a052c1a4834b0faa0b8c16a8a93132e266c2ef840305f226441d1835f0776414a3eac62f0e0a052c1a582e7069218cc0cf86310c4e1f54549899516062c1c2ef84ab019a1a0c2a1840305f2124c5798b010f7e1ef41cc87d90f224a8c0e383730d922c323eac70502960d2c1a4899c828b1f6c31986f922fe18c445a82e305aa22cc4c9899713361a142a181450faa205c4d093a9133122d631986310c4e22d44ca8afb16062c1c25580cd271122d610286310df2189c1e582d7136a26bc4dc80d30d0a150c92f84a70b7a270467e858d0e2626dc4b193af13750a360e682050e0a021426192a5021204140f088b5039a1c04386870b0e0a130c04281050c6618bc102810901ae096c8b6828c936712a473041cd8c661be48bf819f152e0f7431e862f0c6618c437c917f033e1c140e692410692267454985df0cae0be41dd89b305c626844c883ab241526ce58691db15e62a6c853499d8c5e18cc0cf82d705aa270442789a50bbe0ec4336865705f20a8c1dd89b3052e40420e6c6330df245fc0cf899d039a22cc555caf306aa2bea4cec6330c621be48bf819f05ae0b549ac89c1136a26944d783b106aa2aaa0e6c633039a2672555c54b09524d6c9bd4a978e1a1c043858705152d2a6e9c28b08952f45b417d499f895224520e6c1cd05c607dc4cf41cd932a2c3457d81cd16092a4e46382e31091267e4d089931d0226624cec99d05c64e32459c2e306b2264a457c1cf155522b60138025247a47aa453cdf51f5a0ab47c1489f8c621c34385870523d645640a893ac913b07449de489996961d4a1eec3dd133e0b8c58543dd85ae0b544df421d87ea4b844ab41cd83ea3a020cfc7050c66067c10e861b27161cf40e682fb266107360cf821d0c361c1437c86c10aa214dc35d873d0c6218cc31381cd0cae0bec9029353152a4d0444e936b06a247d20e6c19f043a186c38286f90d82154429b873d0c5e18c43198627114e22641ee88ad103e080404281cd113d0f763178da7274508760cf86330e7a4f1c319819f0e7a18c44b3862f043a226c68a88b30402189c3828545115e2a4c1ee814d0aa24ac48cc816e9527189c3828a2d144a28bc9c381f70e3a2a5a457c2010c5e1be4382814b240a0d3432b92170c7e1aea44dc55325cd0f7644d889d07ba0b640fb871d0d0e2a4c2d9929f028922b645788ad23d5226644c889723d5087610e93a2953312a42018a97952e) (ReplayFast.packedGroup 6 0x2dfc24e83f112822e3a5bfc7010e0a13ac2b387e90dda1b9c2cc8941128618d426e8569186215c43318573142e062c1738b611cf20e843c788250dbd295e26e86348fd3159c2ce8599173d159e52b854f0962159c2c6859b0b3a2ec45ce866b1765159e2a787e909d6129c5e3854f0962167c2ce8b7f0b3e16742b38b8c89a7167c2cd84d2971f127440385250826076c3678570948f291c24e46cf8d9e177a5c2c631100d13ae2cf859d09d62e4c22e8b85171a12c45c7866b16fd2e162ce85990b3e2e2c52bc4a72051159e3358b8e89d72e4c22e84b10b3e2f34275854d170a47d45cd44eb97da2f345c9845d08de12c42cf85970b3224bc5cb86b71706159c5e284eb1bb213ec27f8d7f234231f2275c3f309d5159e2cf8599172611745e68b9717062fb435b892f07e612c42cb850b09ee143c52b8bc11ade13ae2b384dd09d52fb65e68b9308ba11bc13184b117da167c2a6880f17092fb62cf8599101e2e0a5e6cb930b32167c22e854f09622f345cc4be78cde2cba5e6c59908ba167c3368b2e972711bc3f4854f17252f266d284211b092e4e5c984b10b32166c5dc8ba997762e563368b3a972711bc2a887e894af0f8c8d08bcd18ea10b42928c68901f37dc285850f1b0a468464047e98b3616742cc84a7175e1c9490d47c988723012275c5f90bbd139e2fd84d58d22177a269cb930cd62e52131c4e709621f242698485086e35fc21584451abe2f8c26a8263088a2f8c2158d5f17521fa226ac4f704c7098c6b744d38f92139c25884d3086e30a46b284d50f721da42228be30856357c2758a568fd710ac6af426384c61fa62758c9e89a710dc25884e70f921fac614842b1abe134c2c4c44517c5134e2378d7f0b3616644078d6f09a61f3c3e587690fd216240c98c632506295e49f8c9e901f166c2ce85251a0e11745ce47eb88de10dc6bf850f09ee318c6b7842b088a357c5f18ccf0ba64c223e4c4e7088210dc6bb44e7890611fc23587c907c612c43f5850f088a139a3f5c44517fd1f261f187c9088a2f223e4c3e30f9213542228bec8f930f8c3db87eb088a2ffc1f1859b0b3216240c984e7a3422f32131d3090a4a174c30484e71e22473c6658d0918c60434131803b15fa0cd469544eb8bc2129c695869f04f6203c52b8613100a042c3e48d6f261214942e9860909ce3c448e78ccb1a12318c086831b09d51f2627f87c894af01a42f6841d2612295a407cd2b0c1a31246b7864b09a61f1c4078be72506318a624c59d0b324c2429286011ef22e7a5f3c32717cd2ea626987c7101e1f3c3b4864b0bc22ea43e44bf5882e46645fc852517e92ea601d8ba8981309d49a244d58b3e166c26a44eb866a13aa269c59b0b3a192c2694a5794ae35ba5d4c32f191a1fb252bc59902c615442a78c631a5613fc34f8ba88f93058c63147c58122025c40347a984ea295a26ac08d08a912c69598c870962362c01e8439086e10d42108c091c0637c46d585fd260a14946f084fd09aa1cc43d483fd0bd632ec14385510c3912c69598c8707c63024222842d0886380c6d58df10bfa457c006804d083a312429280ef1bc212c426a84f908fe37f2258c59f0b321f243e284b089ab166c2ce811109a94ace95b92b2a5a3047c01452cd8d1a46ca95bd2b7181210d40b18df0a56f10e4959d1a11b150bc632782f085370aec1b782c105354a7e27a8a7c847717ac11d5295984e4a2e941816c8f4f15443d34281808a019c140527787a21a3c387526b8c66405292fc14d0e8e48528a3c07324bd16e610285b8a03318542ef4f0b9e160ae41558ebaa027451c12d4e3fa02640642198e3e9c633b7c77384251df11b8e71893370dc5497e304841a9c6338d471784251c61494e34a8532a48b0dec15352278c6648768b191bfa37e0b32905d20b128e257c33788f2a41747d44a2866d11d147d6335936c8cb3197432c870ea3b71a44387865d0a6946fe06e82a6897f47242fe84bf00e6458a8dbc5ff04b1456625e8646a287194c328870ea28307b41da80ab033544e6363857b0db134e669d8d3903d544b634586890bbd442625c86311ef31c943234e919d120c6c7484eff9dfe3de287ac1b7014a0baa3d3c68d0a65162e3d3858a932f105c4cb90d78c0a1c3a7f7d15f090d2ace55990769ebb2c9c1688639132d05f609f813d07a648240f5817d24c939fe97780292412019c1684cc19cfe435c6604bd584be09b47f7401b8026006c043424780fe091a3b1c76317a93ce60a5816696bb3ce47ae4235807608d41154b1b8caa138a55ccb5d16362a9c1c88ab896370e8c1c98b1a96bb2b045ae8b209cff39fc87248b78bae22da853c6830a864a8a842c5d3097d32e6043806300d2128a52cca590af619ac8f2406d883a01b44034aa1957a2a8465c8aaca0eb01a4043506b83da0ed405590a8a08f00ac0045029840a154c80dc7210b7d405630d8f458e3e191a3bfc5eb09fa04443bf4225a626089279ccf39084a3d12504c5830aea28225a5d35d169641a42109074a023048489648398aea20e251fc719147d054634881509f171a649914f858c124bb27bbc07d25293dbe7b190b7085e433a7b1c43b084643d2796c0691a413c6e211843b086a43d2283c8312402141c2778f649d87108421b909c84af019c12b47a78fd21e9a73fd13909fa3dba73ec2b314f9)) (q (ReplayFast.packedGroup 6 0x166c2cc8b91038a19f200dc01b0cfa08e2104c71f0ced006e00d82090e4214ca104c2090472195400d86f70b3616742cc8baf2366006c11c86b30cfd082611c865500361be437a84a708ba127424b8806803708e4253801b0412125423486530caa13ac24f84d5092e2e12275c2090036166c2cc845d174511a624a82090036166425384eb0a6a11a44a0863508ba2e3a234c4a7092a13ac29a8209003616644a084688a6b0fd41f983f1148d11a623485de89d7082400d84d58b3616645d14499a5d200ec08791a6892b08242ce859900362e7a104c2090036166c2ce84b3173908262a784b30412129c2df81d101d208e42cb8631092a162433b42098036166c253854f041212cc4e441c986b24f2a0e2c6530caa274a00dc01b0d3614ca00dc01b0472199437681c9038a1b9c2ce859909aa13ac50e8b39026212641c79239176d126626a859d003616642758a1d167204c45da859b175e08e42cb8535177e317c990854d240a126408e820102be45144e88bdf01de30922a6c59b0b3216745d78b5722a2340c1748b6303161b4c1c444998d1e48140a58657139e062c5c99185093207aa29ac3a524262dc2275c2390cfa194c2cc859d09aa006c2cd8bd7175d1356259801b0b3616742538566803708e42cb84a709aa074c0f081e701b6006c29a84eb0b7e153431891430ced13ae11c859b0b2e1664253895312a22ee431891430b121ad42ef841309d611ac24e45898d1a14c4274801122be18c4253826309a6186c65c453589aa079c2cb82390c62450c34d8676893716243e48d84803713540f385970472126c8a180db094e117424e83f1082614cc2a8868d0a56098c00d84d28a6719fc11c449b89aa0784382849b0a66154438284d503c2126c29a92970471135611c867f0aa213522c4c4370b1113ae5e484370fd5135611c84d509d61c142db8655236516de38293a10b6e18d2275c4d50472165c25388070946125420985b709d5098e1318d77088236122dbc59b0b32129c54989508a57457c00985de89d70fcc2ef44d5894e18c426a4495a286195432881e30a61098e21b84351bd108e625384eb0472098c2db872504c511a62e985d7082614aa0c2c1850051098e11c84eb0b3e16742cc8495171624bc49882630d2a11a42ef44b1896210a42218be88963366c2168bf884c713ac2cc859f092a098c2ce92b1171511a626e846884c716642cf84950b3a2e2c27582630962203c234c69102a9098e27582630bfa37a423484430fd1203e2cc859f092a24c449785de8963106c006919909d613148af84b117ea10e46bb452b8c6a128c0f092530bbd125624a8239101e13741fa84eb094e14ac42c915f08ba004c31a849c90b321646bb84211b35216621484351abd14ae11c845d101e104c24a823909ba0fd4253852b22be004c31a86cf100e076c23f856e8a57129c250880f082a104c24a852b0472137c1fa846911de10d42588631100e036c06f8bc10b2e166400d861d249e020c42c802891df11a425384a1101e104c24a852b04720fd427585970b322f0c318880703a6036c12588590d9e45b200dc71f0c361c3c00d86ce901f08e4275845d1276203c23485fd260a134a407c23908ba24ec2758263101e37a42fe88ee9277129c5cd480f8852110c40783e317d1203e131880f11df36a420e480f8bfa1fa61f18c0489a712c46bb843917f112c6221843517c512562ce8599092a12c45e28b9f0ce22ce224ac23909d6129c26987e90e0a1c0424a92e30a611fa625382390fd2078426a47e9894e13ac26982390a621bfc24b84d588ba201a24bc1db092e15c2269c52f0a5a078438284a2847312c4269859b0b322eec5bf859909a6166c2ce8baf047213ac96644d38b36167425384d309aa159e8148bb089ab16742cd84d3176612c43358b9c89a708e427584b1094e13542b384d3040a4bd22b3d01b0d1a4f1226ac4d509d6129c11c853103a24b9226ac4eb0472129c37b85bf03a214bc1f886950d22166c49d85de88d313ac1318de9086a361211cc23909d6129c549872504730fd4258859f0b3616742cc8baf1722254426a84130ace08e40f385df0b36165c2cc87e90cb21c7c5dc42398b3e166c2cc8b91094e159c403859d175e1354295841312a20fd427582630962165c2ef865d174611a43f48bb90e3e186c3879277150e0f4c03d8b5904722c3a3f4c59b0b322ea2234c80f1bd211a42828d848acf166c2cc859f0c622e4226ac5990b36167c5c8859d175e0fd427584a709aa128c38292b089ab16642cd89510b3a2ebc27581e124a6135429944eb8b3616642b384eb0b3a2ebc3f484b1167619bc2a88bb8893f127424f870503c214d2275cb8d0ace13ac2ce859911de2f1c1fa8bcd176e256c52b4bcd8b3a1664253849d0a4a2eda5e3c8ef171a159c2758599094e2f1452383f1178e256c5c74bc58b3a16645db48ef8fd2159c258859d0b3219c459c84eb178a129c25885670fd22e343388599148e0fc45e388ef171d2f1e3188b8c978b129c25884eb0ace1fa45c68671178a14945cd4bc58b3a166459c4b9b8c6212725cac49d093e1c049334b93831649325c6c5670fd212c42cc859f0b3a2e2c2a88be7172d1fa63f485670b322eaa3f4c5670b3616643f48ba296ff2e545dc47e98ace167c2cc8b83094e13ac2b387e90b32) (ReplayFast.packedGroup 6 0xf0a391c1f902fa05aa378c5470a722a12295c52b1de613ec77d46eda50224fa0c4c71f03111b9e0e982d08daf19547b882691f4519561388bd48ca70d644b545658dee1c1432344e9890a06e2258c4851dbd105675281931e250ee606d86310976201a1cdc14d0d1a1544298435b86b62c4a17fc14b26010bb61ce82e9230e1e4c95442bd84b2471403582ce856b0a148f392050c390ac618c832b065e3c7214fc29f062e0ca481f429f9e660c44792429b848a0b420cac57f2151047e31884150945043e3919212811302246198d528113043c63c838f0112118c1e781d503ba0f340ca8481187206d40c8811e832b043c63c838f079e07540ee83cd1bca06e40ca811f9992264c1cd8a02821f0224231810f175a32ba087c08908c6043c0448463023e0f3c1e892b51a320c441c7870303aa07742b9867d0caa37542b6848308d630e40dd8db3032e15644fd411f879e0f4495a8d1906220f346f7811f1bca1b5c11dcb1d16520e4c556411f811211fc231410f88fe3792044c08918f2043c05283f703aa07746198d53036a047c0c88d1918c24bf46f79201065a27e208fcc331aa632fc67b836f011231e408780a5079e07540ee8d53036a12c2044d2830111043e044804b187102261fb8089021e30e414d82ea821f022465f8cf7195e00fc03d83cf079a0acc1de818f0ec608ea044c10f195e0bfc68c803f0bd60f3c1e98d5306220ac415e811f045a1d9c39f829f19ee0aa404480af01e211e46e1429f86220af4116875f02161dcc045836f053e2fc48d685cb1baa36cc17986550aca043427442b1995e0bfc68c8d53021e00fc2f583d318724b0467b836f05622fc46708dd4823f379465782ff1a320c44087803f0bd61c0c0ee82bd045a4a7c6da87671baa31e439f9307056a15bc98e8cf6821f37bc65782ff1a320c6403d83cf07a6043c08f8c39258233dc14d8af11aa50a6e1e783cd0771047e1e783cd0dce142c6f2811f05da354a08fc6e709f6375408f82ff1a3200fc1e783d3057a194c3af87670ee61cfc14d8cf70552003c0448a1502810a6e14d807a8dcf0bfc68c8319197e39f467b410f995e0bfc68c83190bd60fdc03d83cf079a31e41758511021e30f46a983bd031e097c5d242ffa5fa37546308def07ee2be41e783d107a64ad417f8c79003e0aa467b82b310291b862d292888db70364359c1fb01823142314c0d90faa18a233dc64b0222322a329c5e91899194602192d08c6f01ec1338bd08c3316bc28b87d10fe1170639392868b6f313c09d8cbc8b2f174c33e4589873a0cfa146c2a901320a322b3cda71c3d0bc608b82f08a9b4254847842b211914d630c85de8007000c608453388c2121a295c4ef0a0a3bd21b8c39711320dc2275d0cb225213ec88f429d853a42ea26ac61b19e9053e1e8814f2652134e347834a899f1a3c41b44b1862606444fa4463879e0f4c1e68463197e33bc57a82ad07232a44547823f87222a2a11ec23f0ebe00143b5823c88c730cc6a240ef8086361c0d19170815b18b49b74059815a016465980ef0012016c6d0842d184e3002077c0ad0856111426740ad9b9611d46c080ef001213ac0568c0081df11d4077405b8b4a169c0c2405980b63604241805880b7016c2758c0080b7016c00480ad884a02b202dc64309a9016602c805b181e03be32184d51b0101662d380591802134c02d8c0f24de368423580ef188236dc0f481d7094e122407881070b4e260a02dc0591802016c1f18d8081df11d46e5405b80b23004620803709a617ac11487670f560ff42d087070b4e016c6ff8d3d1bb613f427787b31bce49bc067c6b51a29016e28884fb18fe34a46ed4059988201646ff85e900b636dc13780cf1b4633e42318b0101de372a02dc0591bfe17a4620826f011a00dc2698d1e80b3310401b84d3041a09bc076805b1b420fa42958db7011a13ac6c080af00b21ce439584b1234231fa295cda319f22c042f5846b1b01016e1378059006e134c2d285a723c6337c02d8db71b4633e4160824080b7016c067c4eb1b01016e04683eb07e203b402c803709a6083469e8ddb015e1ce439584b1022e1ecc68e85fd0cae14aa02cc5a50b4e016402d80ce89d716942d3843f084e00240c28da089ab169c6e586b9084210e40048da124de3002269c4d3055633e2269c70b03d216942d382b918824b04168848308fa478c6c08dcb08423682258c111021e34746c88dda89371c5c1af881b0f3a1b6c3cd44978e2a1b8214ed10309f643e2120c08b092e170c2e082410539125e11484950ebe171c3b9829c892b319c114433f86aa0ba436487130cda4c543c2878f067d11a67c280e5228d098e2bd882084731f843eb41c587a618dc3874189a3d6191a00dc4a7003608e4814867e830b17f420b404d8312061200dc4690b3a16642cf801b1716013413185270a6e451c0e28a1104721bc45c184950d6a2e5c41b924f169e2d940e48b98892b006c234804d093646642e982390cee006c02685990b3e098c2ce855117150136253915f07c60134082801b22be01342cf85991706071450889c508fe2e645688587015630fa234c46904c60f8c25844698b32006c2cf859d171608e423485510cf511a62cc859f0b3a2e2c32a865119f5098e00d84d304c649bc42c41c58036167c2cd85991722164411c801b0b3e))) (q (q (ReplayFast.packedGroup 6 0x21c0b180c10379274e1f783f512e526761f783f1116626740b186be933b0fbc1fa899d21aa13fc79f49b98bb219f24cec3f107ea267421290fb09fa3d2a4ced13509fa3daa4adc3f50736256a4bac3f107ea13ec87d842702c639ea4adc79d12b525ce89790db09f644f24adc5d90cee0fc41fa83ef029a14bc4ad920b23c9256e2ec867707de0fc41fa81631d0a482c436d107084e438a417c3f50a8a152429d89590736252a3cec6610f3a254c2bd895c8f3b19842c0857512ad16b636a811910ea20bc36a887502321e7441f84af03ea15141f883f307ea16b43f78973224a371c885912121e6256c5cd886c92e7046436a88750a8a0fbc1f883f512e612d44368975225e43fc4ce84fd08063d9c43881590a5d25d608c89730daa21d43ce883f03ea151425785ad0fde009c00a83f107ea25d487d84fd02823d2a4bac4b510da0fc41f983f5084a100c4388c2d10ca190c1e4913512b6446a4b9c6d510ea04643ce883f03ea151425785ad0fde0fbc1f883f307ea436c86a90bd218e35ec4ad84b510d9256e43a859907e20fcc1fa8403091a21c4616855110ca21dc68a87190d0a1bfc3ff85690aba21ca3cec8750a8a0fc4702886d095220bc260879c91331bfc68a479d87de0fc489290f3219a109c3ce81631ced20be2c088788f3b0fd42608f5b09fa448236ac72524a919860c0856a8a130fbc1f890e11cc611a621990bc82af055c42282d51091055e17193c8823321bc0ab85090232060449e817f1212198442981f5128e11a41ce88e88ca7194c4294661915604640bf8023054e198494789168cc30b5490f88cc8a1346f448b85090ca70b8c4554651896a1272284c0c110a5046608c88e888d30fbc1f98487094e459a125c8f9185a24da08cd29d128e04641d888aa823304640abccfd128504662ec867d128e15ac49e85772162482c38a85770d8e012c36f8fb3105e0c943d087a3021e245a063c13502320f4c49d88b70496031c38f870f02ae4aac93789b8818f0464125893b113222dc977806907e2031c06c91ff0daa4552063c119049624ec45b83f1029a031c0e9816522c614c4304915522ea198497785de883f4d2c7d8424b8c0a137c8cc91552555031e4ad8119018e259409a893b00d2021c1258043008222dc51d841f13ea28da20fca2d147222642a592d90a12076c23480e5145e274c20f8e5e8a131fbc3c7814d07a6458c3e691550a1219445154509872e1422063c119127622640348087001e031c95580e50ca60a9a284c6c90a11194e1e988b722aa053449d8899026a19461a1834a818f256c08c8069010e092c3ce8043008222dc03b91470ca2031c0ed89f50ca625d4171896f12e625dc254927e92eb29bc4b68a7303ea456c25782bb0156459c4ee8a6d0b2206da329c95b0f3a01a408c841f14c22944171865290b321644b9479d8f3a25d24fac7250a9e4d0a4e9c54b266a4cfc1c781b513b1274651689cf94720d7c51349c583f24b1a0abd15509be24ec44c88b725de055a44cd16b08d20b3a0abc46922aa055c44c82a707020d2a4dcc55119e9256e8fe895b0bfa182432a499393ca0b944b0495b8232466452e92ab22aa137c45b80e512764bbc44c82a707e245d417c85de927f12d48a348ef872e2bda45bcb272556341a44cc06907e2003c36a90748fd71fac195829e8fd71fac78a83151e011fae189832d1f2d1b561e9820101021f3404e87eb248119469558d2105a10df61a184d2839b19440b541198232073439e8966839b01a408c8087028a259c39387e904061c9c90983cd026a01a425a8d070836073430287cd0e1e4b541be86d48fd3472c3234753869a137e3028699260908268b881b68233130410092331276256c323872524da046410088ef1f0a082426f875315360b4c73a4753a3fa3ff226fca6f148229c4533854b09523fec16092bf20450826034841b0ba6341c49d86470e4a49b40b1852507c6082426f8a6f14e229cc5348a670cd612a48688f5f09fa448a26fd1fd0ca904664ad81191276125e2618f78823304644ad893b1ad1048e1cb8752823308044ad88ef1f0a046409188b701b612ec08341239f0a23bc4ad81190dee0f54040820107e21914083889d01b6035496f8d0702a2125c8fe8a4d09be46cc0b186550cee0f8c3f4893f0ace16041eb812289bf137c23085951fdd125e1008f8511de256c08c8645020e0fc403480d5113a37e49328f77036e0e3c2b983d523fa2934091c3d50caa05ac3f4893f0a6e07dc24b866b113104660609195090603dc07f86fd07aa0204100813500d20fc423883b9116e341c20d814d0f9a497c2e98817005204640918183024a195433b8595077a3e344d58a5f14b229524adc8ef2395250612f8a308daf16140f891968cab195498586d691df1304477493f948a28c2477c71f1276191c93780db07720804477493b8c623cb2497c201208523be23881069133292c51c485985c629ba40dc81726fd203e528896905ba28f23f5c12500511fa65248a368dcf1b9c1f043718d920dc220fd2ab1f1626e420f82d10c0a2cfa3f0caa312f60b9451347d79ed23c3c18c8f228fab165429947d1858a4a4415347c98dee46323cec2e105c629c23cdc9bf12ea0b7c4c6434386864caa3c9cfb105723b4a3c2cfbf1fb213f478746c18e0a1be436047638b26) (ReplayFast.packedGroup 6 0xbce00e80150f3a0fd41f790d307e242ec043825d04521d7c3b587c707f23fe41428a030bde0d14820864f022e0bcc20584da868b4af48a8834509a90bce085820d07ea0fbc86983f3218a0f94185864f022e1ff4179872b0c460db4046856a87f301842fb824306660cd48a89040866f005400e879d0162021c12e849507de0fc41fa833723b213d4285850d07f20fec87c91331ec2231c11484250ebe44c43b582851ffe01842fb824306660cd48a89048866f005400e879d0162021c12e83370b7717ac5c4433787e23f1c21084251fa2190c7ef40b1892a1e741f783f107e60fd407480b11f7e3f3c7ec8fc723b210847e880ff1d4200e404680af0e721d043d787ad066e35d22b5d0170ff23b7a13ac3f307ea24f42b586610ad2251c0e786f50b76256a058c4950f3a01dc2ea83f1010a245c058860d0c3a1c7c9738e05250e1a34065889504ea13d448c88911112200425481f70e3a112248cc35d14f909d61f883f504ea43e244ac3f11c0a0fbc85d827584da2002058c79d010a245c07483ef07e2246448e8a030856179413a912701fe38c40588587112924763ce8085122e0fbc48e90dd04ea222a48ec5eb007e0ff413692f092330fbc1f883f5217643e488085eb007e13d413a8c9c922f0fbc1f8906520e22814210864320f512563ce83ef07e20fcc7ee90db21fe445c2f5803f08421094892913b092a03a407f8ef7011a02bc39f8767045209b4843449587de436c01f85eb07e243fc3ce801d00460054043825d050a08a484390010ebe01842fb84950ed60afc4cd824305520cd48258377111e42aa48ac5d90cfa14e2482c73d019523961f79064918f0fd4841488f87ae4a6406543378b86023422b8337111d1e1601383ef002a0fd48ec8785028206c47ee48a5804e00546c7488f89123f74435c4791fa1213e1f983f5222213f47a94241806e0902424c3f307ea3f3c2ac8fd8905f00548ae410f871e0f5c08780ca9003223420188888f3b0fc41f787290c8626623c8c68f09a91c8639092568eb317ac11446518dfe1bd435e45718bee2ba229cc3ef07ea480486f85079ed213f489944b386b20d444d541c1920230b44a740cb8196249a0bac5370a0d046625a86268197245c0ba8921019621ac2598661123a15dc3ac85710e2a166432882b1118e0f2c08c88030ffe1fdc3cb88250b6216ac36c81c109e2158208cc1751242032c43584b30cc224742bb87590e2a194434085390b561fc440886df071e0462259c17512421c543288573122e12cc48b85730eb215c40ba89210e2a166432882b1118e0f2c41688250fee1ffc2d586810a7314dc29c93a112311d660ba8921094e267c313c3f107e62e6a259c6d90ce223920bac0cb19fa21aa065c6510562231c1e5817512461e7438985710c4e248406584b310121e4493c88a48967166c2cf891d09662452065c6271242032c48c86f3829a223a065c0cb038620bc0ba89230e2615c415888c7079619443ce83f507e624145c9891d0b3620043ec90a6819719441fa83f3120a2e4c48e817702ea248c389879d0562231c1e585710b361bcc313892101961d644248919275e245a424c143111d20be313892107662452328c3f307ea1b2441746278ae205d449187130f3a0ac446383cb07e60fd42cc81f10b0a26742d787ef0fee200c979882e8ae30ac446383f107e6189c31686511229032e15888c707e20fcc06580d3109e245425bc4b7135d05d625c892103e21c541f983f5122e15c45c9890502ea0e84364884911c915c648b84b912420fd448e89750b0a07c438a85391e3e4a6c2d744b9897a40a21d9c3f107e618c425c849c8563493c47282b1249e21ac1fa83f313ea2e4c48e8177124e1b1c2b889210e2a0ecc0f88849122d15c6314857093eb15c401182a7243d219643388790b1221922bcc9f50af221e2158c6db0ae10a7e158829e8f93080c0a587c9069528761f883f50b3216742cf89311256153c47b488f87e20fd42a7852e910b22145c9888e942b23f4616894a94231a043ff4a0387de0fd489d913109ea437241fc5830aea20fc33088568ae3493c2b845798af225724fcc865185a21c22bcc57912ad27d64fa857f0b0a254a4fac8750aee21ca4adc95b0b0e16144a1495b90de160443a48f7829a14ba346c68d27411e761f883f50d0a1a0c47b8c2d123115c642785ad122a256c49084ad13f207d445289270e2a1e743f888110ae221ac330891d0aee27d22b8c5850ae11e7673692db0f3927e62d68915109e256c49084ad03ea15cc45289270e2a16c43f888110ae221ac2c8891d13eb4ae41d888e48ae307d438a85b10fe21d441f983f5076a450483586d702e624743628570933b0fd42a5853f124625d61cd891892b7213c43689270b1a247467e886b0ae612f4452906b0e2640a4491486d99fa12f401183ef002a0fcc0628486909304c433892388b1f163c33046398b2219822d6c6390b5920be48286c7172624723cec91d0cc221aa36ac403249214fc37245ad87e20fcc07284a48a13142417282d91091142642082dd1101046636a81190b5a20bc3ce85d912b6142433b855513a514261f783f107ea26e44e9899d1d0a21b44ba850909f6109c87d497587de0fd4742886d23ba0fbc1f88975217a10b432190cc90db0fbc1f8886c933b007400a899d0c36)) (q (ReplayFast.packedGroup 6 0x3f744248a130f9e1f2c3c087b526063e1c15282a705620db41a882f480bf20bc02f810b04da09947ba410b80be097408a8000819317ac98c405f905e000401183f500be03241588367054a1e2408582f11fb20aac81340c980be067417380010f3a0b5406481d1044e04dc14281b2844f017c41783f51fb20bc43bd878b06d1032641783f107ea089c7ec80c91f8d089e2f5803f047a4c620e8c82f07ea3dd47ff85eb05e21db498c405f800200742ea8333066a074415882e300be210412c91fe83a320bc0008023229a0a947ba82ab1fc9017e19a819d105e00043ce83f507aa0f5c02f82851eea3ffc7fa82b90efe3aac5e78f1680bf20bc1f8805f026f000401183f50bd60aac98c875f0ec2042c39781d1226240ac08b864f026d074601183f107ea109430990f9203a172408b8136833b20bc000879d00460fbc1f883f52176434c7df81170c9e06740e88333066a3fe42ee828521ba0aac2f785e5202e184c2ad880483a30fbc0ce882f1f7e0fd486983f121760b9c3ce82f10ef6458439785711ff206cc14290dd0bde179430941b391264814441419d87de20bc1368fbe822b481c16f82b08193032417840eb85622332064c77b22c215c2000c82f000102be1ab88c0801705fc1c24007a136109485640018002002c00380af019245dc83d40c987e2108483840af800e3e8400383f320f2002c2f580c9084200e400380010f3a007400a8089011a03ac12e808701d2080405787410f5a35d448a8d3b20f603ec07740eb811a002c06480390eb21d7c3b3876b0e7e02bc00a801d0f3a03a4043800707de0fc450282851fda067465a40c9800e0fc483840b3a24e108421b910081631e7400e80150982021a02fcfc7084a3f7a003c3450192001c02f85c50192002c01f826d04521d7c3b3873f0f56171400583fd0f5e173c2e5800b000215cc1f283f107ea02c487c8421223e11ec779808d08ae116405980af080e05dc365856103da1cac3f3812f23e102c632580b08193002c00083f31f9e427c2f5803f04da08a43b387ab07fa22944274007800e089c1a2800b00021e7400e83e507e2017c10685eb007e09b4114875f0ece1ebc3fe873f0f560324075909b1da6108421285f7214242b47fa82850fc903ae2ec83ef07e20fd41fe80eb084219f414e40eb81d6109420285f3081217d41fa83fd08a6155c2cd8115036611ec2ca911f1b8240a437984fb0aba1a944a641158bb20fd433e852a81d70fc4773847b21e1032600580010ae60fc41fa808d016602bc22c845703da12ac0758177080a18ac24990f90f7a2f849d5405f801600041f8805e800f002c00083f1000e017e7e3842110d5001e000800b068a017c2e1803f04da08a43b387ab000e0c94005800107fa02c62ec89150cfa2294857405f87e20fd487c842108f2447a003c0b1022a045c003800b04da1dfc01f85c304521d943c6805f0ebe1ebc3118227068a00042b983f307ea29f426484cb08aa167c07a83d9019208b434093a112922e4c4858371129d03261f883f503a2080410281f90a5e21544a58871095e3e4a058c00b04da1dfc000879d07e202c40af8f49084211e47ac40b1801600fc2e1826d04521d7c3e38a7d09f600043b2878d016203d41ec805f044e0d143ce822d0d024e8406483690d0623aa064c7c7016217341f286870676136c4a7888d0abe114489c80850e5620b40648854845b187c31085731012200c40887f70dbe480c116934312b908b6392895c844f1c441ed917f0195067616e80f5a49e032a058c59d0b36136a02fc3c9078a0d9202ec19d03da03d2005c0010ae60f941f783f107e60fd46bb8d73217643148698fbf016209d4179812d0016157c26582ef1dbe00dc0468337044e08b4832805f00ba1d9c39f80b3015e07b439a874f03320d161c7888e866f17641f785e90cfa437a177c4850001002e00083ef1f7e02c413a83f521a60fcc86283f121760cdc2428edf006e002c2e185c70b9608b43af872d0f8e136c00282ef0821002e1f78fbf000202c42428edf006e0d1413a820d07ea434c1f990c507e242ec1f2800b022e1334820849121be17a4116875f0f5e1ff4202845a866f0004179834507de3efc058827507ea434c1f990c507e242ec01383e50816132419b800b006e335c76f433787de0fcc86283e50b86089c25842ef891211e4865400b841a0cdc203840300161cac3e7875f05dd0cde106845b066e1ee43db840b0ed21cc4177c2ef09b50d161f783f3218a0234258433780161ee422d42f3922a02c213ac91507de2294848831d20c902c61f78fbf016223a41859064844f083411340b187de3efc4dc90df01620c9447240b187de0fc485d83f3218a0fd48698fbf208226e486f864b0bd208342ec802706060c14616836d11d610243ae80b1202d089e01b808d24f902c61f785d92082009c18283772122223c472400187de0fcc1fa849501620cdc86290d31f7e156413a83f507de434c1f890bb002a00743ce808704ba13dc27c90df1e7a454c1a29041061600042f290dd050a3fe41fc83350ede1df4178400187ea0fbc869801d002a1e7404384f721be13e479e83452082045c8a983f3218a156412e82f30002089a1a2d2bd22a20d14267422787ea0fbc86983f3218a15641f890bb0616193c113875f0f5e1f1c26d840308a9) (ReplayFast.packedGroup 6 0x40e8833f11f6162447541d185e606a40e087130d920f1c09b824b128624f449b88f9023205e449481d10f3e200c31688cd05620e5c20440018352070438986c9078e04dc1f883f5185a0bcc000824b128624f449b8179023224a40e887950f3e200c31688cd05620e5c3d1836306ea222c14a91f683a31fdc3ee87970b5e16ac2b181c30912148a000c3f107ea30b417981a903821c4c36485d90cee0f1c1f9866b0002252c17a895304c6131c3cb911521fa200c24681d0800307040d4866b07e20fd461683330e261b2419f894902f200041cf8af70dba07dc41282b10f1e49841734001826e1554000433f85e607040d48839067e0e74476433f90721a0c33587130d922bdc36e81f503ee209442b82b125e60bc4469862d125907060f881a907e20fd44a38879038230b44a78cfd12ba20e431c8956838307c443c8441082207c443c833f035207044a383c70b321c6422889570aea0d143f787ff072624d42d683a0872718b446f82b1072622ea208c1f110f218e4208445183e218e443c441183e221e4208844199fa2572208c9570b3624040f88879067e06a40e08947078e1c642ba83450fde1fec3ff83a10f420ac4204c3590f450e8620888de868b1c6409b83450b550cfe1f983f50d8a1b34618895683e30cfc0d4840912ba07c409b8719128e0e842d787f10ea2468c47944118c5a102a204c1a9067e1044204871b01e910461f983f50d8a1b349ca895688130cfc204840b823224d2204c1a9067e251c1d081c1081216344ab840b11be0ac4314885f05c622ea205c59f078e18b4401879710421016379894e874315cc2c1840912b90cfe0c7833f0ae610244ad433f874206a438986c906da04dc2ec8027080a092c905830511d21b7419f882b11f22064353835f0f92032a202c5d90cee06a41d0866b031e0db41f783f5080a0f0484b4405831e1012125c1a907e20fd412543b3898e3f5a125c6830d0a092a0d4c3b312b204dc1f983f503522e4c488895f0e2a102c2c8887703e20e844dd440b876625640d4895f128a16042ec867707ea0fcc09b83f10ad222644e941a9823224cc1d98959128a04dc01183ef12aa15d40d4895f0e2a1b1c2088533081620b43fb8e21264a21dc060885c88170ecc4ac871508162512208c1191266104415888db0c5a0f2c4aa895f0d8e0ecc4ac8715035225142ba81370bb219dc4e9859907e20fd425385ab1a2a28443f7441192be0ecc4ac894512aa15d409b83c9117110160138015028106a61d98959128a25542ba8119126604dc2ec867712be1654363840510ba06a4312894d0fe61fbc26387d90fbe15840e384030a3d10164af85d90cee0ecc4ac89450aea04dc0118015018222e41e482b1054a482c8ae8f0a87931c541d5920323064ae20d4c3f107ea30b447f86c7076625644a28575023224cc09b885d03ea12b431287f30fde1f4c3ef81a90ac205cc1e48405255e448c1c7847b03f206d2202d1f512890f264a28137025a47d428a41a9823224cc1d989590c4a1fcc3e987ef07921b1c38a89450aea06a4202440ba3ea1b620d4c1a903620ecc4ac81f5128a04dc20584fb255e0f7c06583a71355102e0968945026e47d428b4405823224cc1d989590b32251409b83ef07e20fcc1fa8539080a13fc27e90c9218212343ff86811a2910164a281370a72046449983b312b216641f783f107e60fd42028d150d021ffc2468f3709f63d521d9c4090b1a255437983b312991026952886c880b0fbc1f88f4f09f63cd21d9ccfd10ee25144af85870bb219dc25e83b312660fbc1f883f5098e3c7c3f187d3080a102420190fd0a2242e2204c3f107e60fd47a88f5709123d1a202c4bd076624cc3928945026e0fc41fa812d0a2608142df8163080643bc21c8e6a87f7398c73784251d050fe60fb835f06e507061f883f50d0607021b8c3b700150da61ea80f486cf0e9c1af87a2844f0fcc1fa87ff25e61b1c113436587e60fd436486c711c62e4c476410b87e20fd4341868502150d1625384a90c4e24d219dc62d15310cde1b1933e85eb0fc41fa86830d0a2852179c59d0b362522178c3f107e612da177c719026e0fc41fa86a70c1e070634281c085cf0fc41fa88c1185a233a110c3f107ea1a0c34289f883672aec3f841378a6e04dc17385370366356439089430a760882173c53f044109d612c82d0847b07e40da822383b205aa0d9c1b30a7e088c0d983ef07e208f423c86271262100c13a84350533110485f427587de0fc47b190b6847b14644b1861b112217642ea873d272e0b7c065422d878a0f2c15888d6844f254c5c9890e844706cc29d8543097225120d9c1b3044308844a589370a9212e44a642218a8a24da0e8c119126106ce29b8136833b242c5c98948833307bc0bb8198826f0fc41fa88f6822f0aac15c8eb6822b077c387410b91c230b447540b1807e17ac08a405f905e0fbc02f80b11f4241942f5803f022d02c602f80b10216229482b410b905e3e8415b800081630fd41f7805f1e5e420c4178fa120ca0fc4838810b0efe108412e80b120f5042e02f810b06220c5c82b8137114a3cba09bc10b0002088c110805f022f0fbc1f983f520ca420c83c908722a6045614c8a128217017c4178fa080bf20bc01183f307ea017c184830d06163ec47878fcf1fb21e1408b864f114a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc0e586f30339042e0d485d90cee006c019866b033215ec08584bd2255042e0d4805d0b3e1c4c36381370bb219dc00d80330cd606642bd81d1227220940e581c1091a1ffc3428683021611e4894819b0de623ea0ccc033035219ac389817700ba167c00d85d90cee00041f883f307ea243c11682f51726254c2bd913903322094113848d03e211e4887421d87e60fd45c9858f10cd070e1f983f510ae2e4c425410b8bb219dc00d8033035219ac0e181cb0de60674363810a833b0174000840307e60fd40ce410b838604dc2ec8677003600cc0d4866b03a2070402e81cb091a1c4c2cf86dd104a042c3ff41d19bda37ec2da8dd0821700cc00d85d90cee06a409b802707de00541fa8cfd02160504110853923ca04c42da8f5e839704dc1f783f107ea0a7488385b521ed070e01981a90cd61c4c0bb805d0b3e000409b83f307ea243c11682f51726254c36386dd1056209440c8227275218b446b82b106be23c20cdc19b071e070c8cf80ca83870e9c1d68cfd10c5066e1f883f5185a15520ccd10708f243da0bbc199026e06a400d803302ee16040e887f11022482c38c83650db1066609b81a9003600cc0bb858103a21fec3d0836701e905de90585a90066006c2ec8677000206a409b83f107e60fd44898b9312ae15d40e887f310320bbc479835506be24040658c2d2532253c1db84c70b2a44da02ec03303520174335840a80bb046402e8033003600040d4813707e60fd449a890712621c4c5c9858103a224b43f88811227103ae2638521038e46a202ec119097a00cc00d85d90cee00040d483f307ea24d4483866b1726448c49684c70de624aa019c033023224a2019c01b07e6066425e85d90cee00cc905910e8067066c00d81a9128e1c4c1fa83f3000224245c9893d0d8e066425e80eb0b36092c41e85d90cee0f941f8844f038619a4333823921de1564879859310de072c315862d091e1ff40bb88cd0c521e94158885307fa35d41d6803300b9072e07583f507e600044848b93127a1b1c2cd81a90e26092c09b88030fba1f0c0e5821c8473100c10ec6f3126d070e09b83f121ee123421286a483370fcc0cc84bd0bb219dc1f783f12416471a0ccc0eb128e0fd41f9800112122e4c49e86c70b3606a4389824b003604dc4a1857703a21fbc3fd87a10ffe18b446682b106ce23a20bbc6690cce1d6a075c3c5079603aa00dc001035204dc1f783f307ea129c10e8909128e2e4c389893d0036250c08c892902ee21bc2ca8487014a464c1da88aa82ef0fd41f98b93127a15dc09b84ad10a622ac1e480cb076e4a3a00dc6f3043a251c2538cfd10de006c31389288037006c49b83f507e600044848b93127a1b1c0d48713049604dc20184ab10a618a446683cb0c5a200c3ff87550fba1e6429181c301ea0fd41f9800112122e4c49e81770afe06a41d693170332066c1b1812d014a496c445421d8bb219dc10e829504c6108427e813707de0fc41fa82390539098e10e83f1052a176433b8262852b08742ec8677026e0fbc1f883f509f614442108439053a3d1c0b18e6a84c70fd421090fc847310e47a781631ce5087690585d90cee0fbc10e823907e6129c1f891c7218217542c98119126221f421684af0c3a399c04288508473087411c84a70bb219dc1f783f107e60fd4330920b21c6471c86c855905e5087611c84a70bb219dc0d483ef07e20fcc1fa8263052a0b9c182866b10f208742be90d5217a131c244894f093e24d2182c3ef07ea438c86c855910e6161c10e42e78bb219dc00081a907de244c486866b0af6438a14ac5d90cee00040d483ef07e20fcc1fa8b93172a244c483866b238d098e11c85d90cee06a41f783f107ea098c86c90b90cd612242054263894e176433b800107de0fc41f983f504c6471c14a859517260464483429587de176433b826307e6129c1f891c70b1a1bcc14a84c705e50a561f783f3094e0fc48e381191255098e00081a907e60fd433589131726255c2ca84c7080908e62ec867707de0fcc11c920b219108e61f883f307ea08e427d842121d108e62ec867707e20fcc21090ec83e30fbc1f983f5218e444c27d911c83a31c642d541c1826e0fcc887911d0b6a44620bcc1232306480a000c17919fa00020bcc1c1035207c4437866b0bb219dc1b6802707de00541fa8141060a218c1ce8865212e1f241de4001838207c41b681a90bb2009c000887510de0a54065830510c61f244324001838205e433080011286254c2bd8238800305e433081c10352074449e8577000223e42c488e883a319840d481c10e261b242ec867706da04dc013802307de0fcc1fa866b0b020a548f2800105620c1c154904f205e0dbc85886dd035a20b424387f726f105e62b981a903821c4c36483c7026e164400081790496250c47c859904c604641588929119a18b440187f722f105e62b9859103a206a40e083f107ea08e40bc868119f505e614a82b10b2215cc173817911a618b4179c11912590b9e2cc866b0e261b241e387ff104a1b620bcc179052a032c0fe85730d920464173838f07bd0b9e393866b0e2604dc57b86dd03ea20b43fb87970b56158c245928710a10a5636481f711dd098e1cb8359231508e60e081a9000223f42c488f083a300040e081a9026e074414a894b05ea254c47e83b30472098a14ac1c10352) (ReplayFast.packedGroup 6 0x1c5c0914295871e1faa13fc5e51811091e070824682a7176c0a941c78a7e071a131cdcf001500862ed80208337060c0cd424b8e3a2b4a11ccc850c6d047e071811e845b18cc14d42278bca1ea210ed1a11435085604a924483e3000415f80252411074625487be839b00dc5bd419586be1aaa0a9c69302a502d629f833a804f37ac67140218d2620ea009c71b0169002e0108013042a002c0ca81d1004e15cc9528195004e089c94c81cd10d2161448f41cd842a0b540124195801608540f88215253205ce01282d505ae2132013c027042a4a64012817305aa240a0b9c00b042a009410c8297201a12140e64027842a009416a8195043608641c2817f014a4a644348227004e246c2bf821d11ea073c0b983870dea1b1400580250796085c242847d0b7a40f48068ff7123e0cf416187150ead065600581cd0429002e11382152532086c10c83ab076a06540058868844f0854012929905aa249210ac227042e0854144822d004a021416e8842845b4a644514227a53208864438024843b086c10b8219070e0e1437f8f9083e303040e641d1818a07320e0c14d0f4d06762a3934c832b228c492839f120500960128131842e08648b540258262225c01288c505c60b7c423887f0982492a098c0a50262070401288c511ba1c5c0ce8861077e07bc013819511a104c60e088970262073610a82190386072e74a82af1ef9070e15582b91d5d04c609881c1912e009446283a3117904c60988861033b225c01288c501820b8c4234131912e085401082190026063c0628485254a237446a85851f660aac80640258436085c0128347117d009639e8131004a230c2ed821b11b222f417483550cf240e2098c8dd0e7a236433688bc804b225c46e88bd043608641b888610bb6009410a8013119619f40a081310ce219d2013c18b004d066e17b838c833317fc14291d482eb149459340db81b645920abc3a30732299209bc63d0c8a450a08cc53d04fd03d6900883102ea141a023c047010d03a64cc80f501d210d42118e68821f0004368901881eb03a472d84291cb903a62188443087a42da066c50509e24352065c5030a0213b486c40af8afa161c2c18bba804f086c10c86d30719008e00081e101be038c0e6816e803b38e47f984271fe1005600a8e530866425200ac427084a3962000c001120a007400a8023015e000409b83ef07e20fd41cd85530c3604640658b4b0336129c013871d03ee16cc06687f311c206744754027815e0fc41f78001002a186c5a583f51296100c82f906f09ea009a066c0af026e39849b588ba819700540578001026e0fbc1f8861b1696129c08c88a911ce3984498405f89824052013c47920e5007601185d9004e0c0c000869b026e017c0579036802b005401180cd003a070407a401d800200742ea8259026e0fc41fa8e0523fe0da406582d91182232407488d703ee1c7425485b30fe61f641cd9249119d03a644d8000802b066400a801d01d2021c08780af07de0fc47228e47084a190c727410f815e0fbc1f88e45021e391a066c01d0046175412c88830386210400083f50736033439e888d1122032c36a81571111070e8ff888107e23814444862d000204dc1fa839b1136223440f88908333007401185d504b2000409b83f107ea01dc3ce839b0aa60664441888d1122070c70291ff111222040e3c62d103d070e42086d5023222220ccc023003a175412c8267015e0fbc1f88fe9084e3f9a0abc3f30b5a0ee4284410f88423922011c001015e04dc00e8023002a4814267814b021e1e743c88087240e080490f80d9054e0dfc69c410f8002133c0ab92070aa603d408785ad015e0fbc1fa89b90ace066a087c00102c6043c2678157240e16b42a980f507e20fd461680af07de005411889b91566066c27d8198833702bc09b8943125222ac4d988e8833302bc1f783f120be39147cd826f1001055e000868f137205da087c0af07de0fc41fa906f20c6109c72540cd800204dc00e801511360662057c001120a070c09b8015015e00740cd80870f3a055c2d68a1d07b60f64000810f07e60fd417288890736154c25580cd10022234448888b0dca1b542d988830fde1a3c3dd84930dde1bac291851d038e131c9388884838702bc0cd884103830b7c422419b82ae00040cd84bd24d506763ec92488337055c05780010bb2175493584a708f2066c42d82e3272d066e05783db07b200040878653026e0674171885f107e066a0cec1370b661fc440888bb0b02459c36f86c51161055e0578156833705e48b381c2815f0f6c1ec8001026e0fd40cd82f1033a0e6c44d80af111a2224448833b110102be0cd819d240e000426782d9015d0676314819c8353411c35d419d8002066c2ea91ff0bba0bfc90f820101b20f4c1f983f5033a129c08386b3090a1fe45c9837d0af201620cec001033617548ff85dd240a0bfc90f820101b20f4c08784c1020e1fe41be83771a9d066e0008015010a457430d82928333021c2a9879c82ef1c7c30d86ba821715c45fe80c880bb1e2c3b04033887e408200dc7150b5d00060bb810b12ba12f408583f507e600044898b9312ae00cc0cc894f098e017400d83f1080643ba0ccc10b02ee1bcc4ae410b806600040cc819b0b0e08740858199033600cc2c38cfd10e5066e0858199006606a4335801b0bb2)) (q (ReplayFast.packedGroup 6 0x77c0eb81a9036e06ec025815301820e3c2d0847d08e219f46d78ca70cae116422a8b3485db1ebc981415385da054c1b9857303be075c0d481b70182030c2d3840b081a2cac4d4915d0885102e176815306e611342b981df03ae06a40db80c10b46169c205845317022724221c4ad1019102e2b98d9e85db054c1b9813b0ae6077c0eb81a9036e16842d18b3517461564176840d1b3e102a206c04b08a10dce09d857303be075c0d481b709f200b469e804b19590bb60a9844d0ae6077c0eb81a9036e34f4025845282a704ec2d085a302a60bb42c0857b16760c8c1b942ed8276054c27c85a1081a2d0419182ec881b054c2ba813b09f2143c2d1844f16790dce09d84f905db110c016415382a610340a9813b0ae6077c0eb81a9036e030422b85a10b4a15645d582ed091a2cdc4e68ba108b20cbc19181f506e6463c245448d96420cbc227c3231a86110e69e8d36881f0b8c4d442ed85c627320a9c13b0ae6077c0eb81a9036e030406180bb08ae06ec2d085a3081e272c59a8ba30646087c2ac8a7f02a60b8c5b541538b4a16845cf85a317460edc5b082ed16a6054c8e98d36881f04ec2b981df03ae06a40db80c108ae168c2bb84591ada2ccc4e4832f064607d41b9848b05c6463c5b4440d8b462e9a09dc1a9027631dc221857303be075c0db80c10b42168c2d3821318da15645d18b81139212b423e8c70842706a42b981df03ae11c40db413b888615cc0ef81d7035206dc06185a10b4a168c2d38d911636138c2078c59191219246358213186a45741f48c6d0276313c5988b3516662cac2f48577081a113c2e844438ae6077c0eb81a9036e030c2d285a3091a31dc58d8442891b13d48af8c64891716842d184d088ef179c409932c805b06a4221850f09f214346f1802d1b19110e64484f70a1631dc0168c64835b1924325864d23a6345a0d4c1bb035a06a48d08573088506a622b81bb035a4a0c0d484770c86368c0f481d7020e11641584477837606b42b986432342121a233c1630d79116e61d82b9196106a62d081a908b62dac37d81d72319116e2d081a908ae07a417186b313950e4e35a91ee835334a42d081a908b62d0469b83931bc6142c8d08d70872734a4941867d195a195c1858d16835334a40dd81ad025a16842d1857b167619c40d483b708ce34a41c984771bc613d48d08d8c88ef34a42b992830cfe283c35a91d70616345c2768d1a872704b470a87b31826312c1858a0f183906a62d185a10af62cec4a881bb035a079437d870707762dd423b835106be0d745ac8bb9150e0d2c1a682f9046e0e4c0d444778b4616842bd848b1675119e23b81e903ca075c0ef8d371842350c27687b30d6a34e222bc457091a15ec23385a115d5123623385a10b462b92245c6711a5211dc24584ed1a6d122e09681e903ca075c0ef8c211a72350c35a87b288ef19fc6a1446788ae15d42c085a315cd115e2d18ad915be16842bb8ada8377168c22b81bb08ce2b7c2bb8ad888cf16042ba8ae68377077c2b981d70376122c22b846708ee16042ba86fb03ae168c59e83a307c22dda23bc1df0ae6075c0dd848b08ae119c37d84770aee2cdc1d183e116dd11de2d18ba707622cca233c47d1a9d115e24581df0ae6075c0dd85a10b461234249848f1a9e11dc2338d4708ae352a249c5a10b4a168c5708ae5098e2b6a247c48d08b616841d8848f0af62cd2247c5a10b462cea246c48b0ae6075c0ef81b91a5224e40dd448b8ae6075c0ef81b91a521f042d0845909163544249848f15b612345d544938b42168c5728bbb07622cea247c5a10b4e15ec5cc84ab13ad122e0ef85730f8211642d085a50b46169c2458b9116a22e2a245c1df0ae61f0422c85a1091612ac4e5448d87622cd2245c45908b616842d185a70af6270a22dc5a10b4a168c5db8bbb098e2eaa22cc5a708b215d42bb8b87095a273222cc5a30b4e11642568c4488b327242c089d488af156427a8ba288ab352c68881ad062e31b2229cca70ab232b2228c5a50b4634a46c88b1b0b6d110e0eb81df036e310c09687b28883005c04344118ab2162a205cde3065e32b209dc13b1912313c18c8c58827704ec692831719791026325864d1ae2364468540eb905a1e5c41587d901d50e5e1cb918a880b4af4267915087eb044427e84d687e727f42bf8b3a82e70094927817307e60b7445143f382e6210a1f8c4231dd50fbe0ee81d521e901c60388d0c87cb028415243dba3da458a1ecc1f923c206d21e5cfb706363e3a071c0e300510f1e0fa8af6878b12848a340ad95e62c7c58980ad16450ef638286f90d7508961068224876710fc0298ee0874317fc10b86b122860b0a0c4c60121ad00060008188873b0004391439b80024ab21c9c0010a690dfe00086ce86fb0004273404d800201321bac0011cfd0dc6000929286df0004896417d800205f21b6c00120310da60008c5686cb000431a434580021d1a19fc001251905ee000817a867b000496f433b80024992199c00123110c1e00091b8860b000496242f5800248da179c00113fd0bc6000883285df00048f542e9800220d2173c00122ad051e00081468053000401442c38002177a158c2b1055649ca158cf83055e3a7214ece8b065e3aea14dce911d4d0a5e3808646822b077408a41798e2e05e2066c503019902c627a80b08247) (ReplayFast.packedGroup 6 0x29f40574051809e0fdc2d385a50062341c0468d9d180e00240f481e503ae077c0858c7b1a720144143828519623374202830f019d014604681df03d207940eb810b18f634e40b88cb104da1bec0eb802d00b202340858c7b0e76169c2d280311a0e36741f081df03d2079469c8d551a7a375c028840307ae29aa085c12d0885033e027802b04c2042a057cc27196102360278423011a002421d804e811b00c401680590b4e49bc23c8d928117019c142922e809f00b402c847f009d016e0b18030809f00c402d81351ac20c340278d8d00ee00ac37d81d70b4e34b4046860d0116100c057844b0f621fd4125918d163d02be01881351ac2022c201804f1b1a34b40468c2719420c3401585a7095e269c042826d14a5022e0278d8d1a5a0234018805b026a3584045830c811b00ac37d8707265e0022045c5a70b4a00ac59684a9006201dc37d81d70c1a112c3d887f504964634591405b809e00c401586fb0b4a1c1c2d385371a0e3584186854b0d7a26aa027c21d009e0c2c61540518b4a168c2d38a7914ea131c53b404f809e01443d9821d1af234f46b885a7006249bc6b0851b005616842d28b390a8a2cc2028c02b043a013c6bc84f30b4a34f46b885a7006201449378d610a362cc2028c21d022635e2027c21d00a20e4c3d98035009d0146046808b0375013e69e821d1ae2044401881351ac20e4c82380611a5a0024135820f07da1ccc3b88571066a12446854031806216842d2804f1a92155410e91df0d6a2f9409680090f661ae41088bca809f07940eb816f009e46848ef404f8062302c027802b0b4216945f291df1a522fdc18985550c961a6c23b40319a92014418a804f04e600c4015802d00b21bec2d085a50e0e155434d86bb23be016c69491a1028217a41158765101602bc33980cf1ac211e41b940cf884e320a057c4090c96109c6cb40518622014418591df234204b469e85a10e0e033c05787b31855033e02d80ce809f07940eb8455009e2f4c62782130012016c8d0840b1949084e0278bd30c1a00b402c812d0f66304c2408456842300b423d805882a713ec2888dd71a5231ea028cbfb005a0164028800902a610fc6e284731af10146028805b0422084c6ce431583ca075c22a8bdb18b60c5402d91a11a62109c6964315805a016400487b31842120422c430f866a346a027c30f03ca075c38391df009e08c40b7817723dd0c4e6058bf709f62f92187c30f00120e4c6a4431183ca075c29b816e861f1834272405180b610340288d9c861b00ac2d085a50b4e2cbc2018b38861300b423c8058842300b4239805880a30144004805b17d610f46b041138012014621d83fc805f178c5f0402b80a20c246a1802b1a4e0cac1968c972506316a015c051005a01641848d430056325c197873b18b500ae0178051005633fc38581e902260ddc117915d0506003c16882a882270144017804b19d601446108c2717b61c2c0f481d7045e0a0c66282d102060b0415780ed12f100be02885a30b4a00ac67f8d231a6e0c246a1864b07da00b402c8009005e17841868c970226012c27f8c21061e33ac108846f1a66014c3118d2d0ffa1e946ba430f8df6075c1bb918d07750c3602883091a860cbc3d9830b18410c26028802b092233fa015c05103ca075c01583130622325c0898c2702de00ac189831100a20c546a18c970726044a015c309062e0c6c02881e903ca075c0ef8d43192e00ac00483931a7201446138bdb00b610c4698402b80a20c6c6a18317192e00ac95082370c1a01445ed843f1a5a0a448d2430980a20c241878c5a861700b424280588613014469342778de22a220a0cc0b1b1a109c6d6405183ca01440a08c2703ae4a0c0b3414180a2385495091de80a300b402c830b06121234186811d08da32f41908c9b0362113c0b1814100a209da227c309091a00b402c846d197a0c8464d81b1061a0474227446d86121234192831d061e356a227c1e503ae11b2187c02d0e760162186c30f089e3492184c30b208e0e4c38381e5061212441a5430983ca075c184816a8617122c246830d06460c2c2488c58861b122c2468c4f061a1244649448d891a32f41938c4e891b0c8c1928c8889171c1c0f28237069a00b402c830909160c9418e873b1ab5122e184802d00b232f4190873b193511b60a0804302dd0c26016805922a21cec6298c930612326a22cc43f1a59115e21f8ca088ab04b40b344538f5e1f1c3bc43f387e616142bb89fa88a3309c0b3444f864a324a187c30f061632f2064c5eb06460322221c1e503ae05aa206c40d17f6109c6bc421384262fec2168dc4881b10c42118be4842710c4109427784ee2f4c205c42719410dce1b98d6b084e2fca0a9c4450856054c5fd43fd980e16942d38d791ac2111c6838be486e710842168be4842710a45f941bb9ace368c67840c9a65a497406441a98bc600f41fe4153826a367209dcb45019102be21f8008805b00b409d85a10b4602bc0a985750af6288a0a9c5a30b4202bc5108581143d04ee6dc802d0b42168c09d8d01142d04ee2d085a30b0a15fc5d1402d8ae616840eb81df0b4e06a40db80c102a606ec016821302762cd459589a9095a2ef209dc1530376084c6de813b0ae60cbc6cf8ca68377054c09d857303be075c0d481b71a7a06ec27c850d1b6211b46b841bb8ae6))) (q (q (ReplayFast.packedGroup 6 0x70c241900700ea03fc453842101f240220abc0010556070c241900700ea055c1dcce3d05a7190c21c88a682af01d400082ab0386120c803863b0c86229c16a8421201101d600082ab201e0aac0e18483200e10dc23e900a80bf000402f8f7d055e3a5403a86431f5a120c7d38439084238b40638fa880eb00041578e9501a63ed42418fa7086e10fc908405f80020aac0e1805f0c86229c24190070872108471e80c72011017e00082ab0386034c8078483200e10dc21f900b01fe38f2000c00105a60ab415b805f05763a3c03a86431f06120c7bf8085077103e6187926e80eb000407c82d280030aec15682b700be3a3c00086431f06120c7bf8439084238a40638f80800301d4169928f05760ab415b805f1d1e02dc1eb8f8904f6000407f8e29090610fc7bf40018e3e002c0008647077a46bc0ab8a5080eb0aec15682b700be3a3c2468f890c863e0c03a80c709063e042108f7e80eb0adc156805f05a64a3c05b83d71c5209e403a448d85a64a3c05b83d704f601d603a917a85a70ab415b805f191e0aec74780d305a6186c7c482930516019c24084831efe10942a88b271f01120630d871f236a1e4402c825a85a70aec15682b700be3a3c0a282d30c863e0c2418f7f08423e0416a83b9887238a216ac00b008211c493780690f8a201c062833b03b6074c27442d3816e0f5c0699299198e0ab415b805f191e0aec747800b1f120a4c14586a30082019c7c3816502c605740f480c503af0dc4274405f816e0f5c15280170132027415181d7251e0ee4169861b05160b5402f43b987ca075c1dc928f05460a9404e8099056e0aec96080b7028a1204094828b1d4a451c74c842b09823a72240c3d705a729341da86b313e60b4c24041d7854a027404c8cbf01a6075c23bc00b0c360a4c0bd82ef86de33d216ac00b0e020bbc9c98c5483af034c94c82a3054a027404c8cbf25820aec05b83d7056e0514663812905263a940e8c6a3083e05ee0b2815d006104a600586170c8202bc16140f9810a0a4a069d29912cd02de23b82b7055a0aec7bd92c11d2501d60fd928f001601c41e880d31f1620dc37b86ff025212ec0eb8075016e076c06a80d7067606d205ed34b0f2502de1e8814b03f6040c005817b006101d61e881fb017a02dc07f80f905ce01d40c0c371006104a641b86970dee051430e864681a707ec9478a4b01a6485c2e980c10d6629348128a450cee19ac78540d3a51e292c0698a4106be28f2069d28f098629247c28e0500e2292c00582d514ce18b40698181025229aa0c0c7190a961a0c0e8412982960f440fd9175185a2adc094818110460634018833f09170cec186448193ba0b544ed447b89820db400044779f320aac15c900525823afa239c37f08c1116e0b9845b018911b60f4802888b7051c8be445986aa2d22205c775153e2a8c1ac89aa8813102c2044457a5624882051c1dd03ce32fc051445583aa079c083444f8c2e0b0a1fec3fd095e268a225c37f0ad1110e191826d25d11036176875e861326b41848b2885b70b6c1728af288172a342558ad088134ddc4c544058e0615ba201cf9d04be3fa21fec9bd134612cc67343ed8d260b0a1f0c2df05a62c0a18ccfd122520c6482243cb9f3e097c7f543a1a49e259a1cec26504da3dca1c9caa909522a921c1c837099e17ec30e4373895e271a154c38305510d161e7810f009d0cde55689e115462aa419b8a2686871f5c197831720990cce0c3831b830600a218accd10852334a189c7db095612bc53d43119ede449a187c47107710c360e9925886170f440a5803086130b8c55642f59b760e1a146c20101b200c2109c29f07963c120c6c06f00d600c20a7c14f031a3d942858f3a831b13d427b8f42829f2c247b641018bfe0664320830505861a4c02740fb820203ec0a5920500620d140a7821302f602740c6427786f20274153407194c2293c4d5835914a10026004807084e700241d041898012062209bc009026d09ae00487d084c3002440d420980120822125c00913890876004839c842700241a1411b8012046a108c0090519071600481c481df0024077414f8012053a107c00923b507ae0048c9082fb00240be41e98012205a0f2c0090cb1077e004914283af00244cb41bb8012404a0d6c009241d05be004927682a700248b84141801217e209ac0092509044e00492c68217002419940cf80120bd2057c00924d10236004918080b700247de405980124742028c00922d9013e004870e806300240f5402d84ee2a02015c00900e2106a004c5a70062002401587b324de013c028802d084231aa016c05b0b4e00c4004802b0f6649bc028804f084210d46ce402b86160024028804f006200b42d38bef24de10846174009809e00f40288031005616942d185a7084210dc21a8d071b3a00241c98dad0a2245bc60687ad1a1e1d3469187371b2d0146046805900a2169c2d280311a0e013c01586fb0e0e1364004803d084a47bc35d8d3d1b2e13f40888c03005d0236184804f00b231c402880310726374c28885e7007a34d401581e50e0e47bc34d867b1b7e3644689834b035a1d2c0cc833519a9016602d80518b4e16940188d07011a013c1fb8dc51b3a0844603800900a237cc057815300b102be0188c2708b5016602783f70b4e16940188d07011a367460380090056) (ReplayFast.packedGroup 6 0x442094ce0d1d8d034e82e905b0d3a415a037c06f1d9d02de71e82af1c1d01be07880ed1cad00be11b807b026a0b0a00ec01906e90006017800100de47fc05b847d003902de95380d30372018c165401d800201bc955802f0906007405b86330c8245ac8ff9163097e1b9c3fc81db03a604a481d84850b7a03f618982df05c226f425489b4816f00bc241801d031501be017847d005e000405b80670c6635f4069921f01fa01ba069c041001603140fc833b03ad02de0178483003a000409c85ff0c8202dc0698e2d03a23e9a069c641000218cc1e985ff00160b0c0ef81e5005e1214241801d055a069c8de80d303b60b140578e251571069e01780010c6635f400e927515064a64058418b9c66062c71784451f85062e21b84391c6904e60178483000211c42508111a28e32aa069c633001647e416187f902fe02ba05bc00b016e0b0a058c0b107560ea450c40b78c66487c45780af0ff102c65b783b5140d017e04a805f24e901be3198d7d00820dd41e9800b0ff209ac0c182e7024206641c486f50c8d00be037864300de00bc15d801d00023a7405b8e9707c6382421680b11d3102de00e802f05763a7405b84391c1102de00e802f05763a74037800107a6002c319822d255649bc2108e9880df00bc15d801d1d4a01bc069806f003a00bc15d8ea5000211d474b843b084a107c74c8465116e3a6c0b185251d123a7c27e811108f202dc0d48ea3075e0ec420840b7807a11e40d481391d4501be00e802f05763a9474e8437088a3a5c1f18e08805f01bc321801d00de000401792ab1f5a02dc0c58e2c816f49bc1f18fa908423e9a037c01d00de02dc037801d1f6a11d47d384251f5201a4000802f2556106400e806f08ca3eac7da8e950bc610ec20f81630a4a3c147d7811109fa2f843d2845308f23eca037c01d00de3ed2017c01d039600041e9800b058e00bc1168e2d0c86062e00e80011f5a10e42168fa71f5202c623584a1097d00be00e8fb5016200bc7d4842505a900be00e8fb5016218245938519005e02de18782d4805f007416a801d00160b0c324843b083e058c9848f051f5e00bc8dd83f481630074037cfad016e10dc1f18fa680bf025402d81a700de042a00ec2b70002002c0e1863300be1fe404a80b10c82190c0c591ff22c64aac24181db03a60384057812905860ee42fe84850b7a007412f831308ed062e3218641012a1fe431983d300160b142ff8101060a0b0c02881df026a02bc349836f039e0764457817f03160f7c02d8471053e121425083090b7a0fcc85183fd20b102c602f847d0161092e84e843f1ca902c600086330c8e1bd40e1805f0ff202c48b181db0712074c04a91ff09060adc2428cd90016010495d83bd0735055e0fc87cc817b41741978f268163000431986470dea070c02f82b70906336416280950ff20f4c005804100ce00a40c18389024209ac07e824b0189017e000863303860ae415b800b00be47fc913916325563aa415081db03a6097c1ef80b10c82190c09480af058617ec2fe918508c2055c4b782e314cd02c60e1800100be489c8b181db0c660ad432280af056e0ae476b83d3001611d423c846505863b2476a8ecd087e109421d8e0f1d9602f445b81890a4a0e0476880b11d790ad615b82b91dae3b3c15b82b9086e3b2422283e31c1d017e000805f056e0ae43218ecf0c660f4c005822d1c1e10e42168ec91d9611ac1e2422d8c8217fc16181350569017e02f84c10002017c0e182c52461017e15b82b91dae017c15b82b908ea3b24212893f1d95017e15b82b91dae0004319864724da1c7c3928001056e0ae4138805f03860b141168ebf1d9e122423584a107f9017e767805f1d9e031c9618312891310dc7644477a132395c213908e837302543fc92bb02fe12148b1804103a607c409e81b887c3051c12543bd823a06e20e1c2b70556070c24190070002297423e88a7086e380421c84211c7a49bc80443b980164aec19d84e883a310e47d641cb83960ab415d8e8e81f30f8407c40d39c1210fc23a8e96816f3eb42228e2c80bf1114707400180be4b040e880d3016e000408284751f4e190c069800103a20c3e716843f1f69074602f92c100be02dc152809903a2034c00080b71f6a021402f80d3054a026405b8001018e3ea41008425020e0b5623a8fa681a7017c96080d3016e041432180010572034c05b810508ea3b24707843f1dad034e02f92c101a50b4e31d812881a702dc02f82a50132034c0e8c6432461034e02f800105720a9404c80b71dae02140638ecb0402109408384751d9102de02f80d3016e0a4c14485ff00160a9400b809d05460b0c81886d1071102de02f92c1253200041698c9901a6017c05b82a5013202741518477028a0f7409481d11f690b4e02f92c10002017c15c929901a602dc61182a5013202741518477028a0f740948ed70d4605ec05e41579d9a3b2c2448ece81f3290c5334075864e3eda02fc00100be01d47be82af1d2a03e40ab8293051238b43218fad05a610b47d442d3861e451a0abc0f9010a017a07cc07500023df41578e9509063e9c02f80f905260b4c71640f980ea00047be82af1d2a03e42418fa70c76190c7d682d508423ea207cc07500023df41578e9509063e9c7da843708fa3eb203ac0010556070c03a8483200e0ee40ab80010556)) (q (ReplayFast.packedGroup 6 0x31c702819b01f21cf40a2926c83371c9444d81450c8d03e6046803323fa04a4241806b2582031c07c8a4909522a72094c08d00d60e840cd8201011a00cc8fe80c700d60004094829b08ea2274088419b8402023401991fd018e01ac000815d053604461528277197e0354018408d853a00cc0888041000201ac046814505ea11f40e4926d0c8e1bf403f819b0515023602081a502e61c7c23e8647249e1c3402083bb078606ac046826083130f742a580be8223493c0d48145031204420d4c2f5022214dc019806b0516019c1b94189853a01ac1ee854b056a02fa088c11101120a740b9806b00020bd405b83e501ae0a9404c82ef028a06240d4880706f1062603580330c8a11d4027812909be06243a14111806601ac00082f507360ecc32386fd06ee00cc1588111086e0f8c10443b3806601ac000870d12760ddc14d439b80660bd4000806b08ea0d0c1bb829b096a0de68a3828a86ef09dc812817a868732fc1a14373851633d4384848086870ae415582af16210ae664782b918310a6e08882d3053610ac23a82b085eb4a8401942e1a41a1aec347825a85370444104842505a50116785804505360abc77f42d386860aac15c8eb2804f009c9a4934f1f950a760428032852f04dc33e4281881e2c82130d2c1017622b4014419b82e60f0c1b883bb258211c40d5819b05ea4c3c808849d04c1066e96080bb033502e60ef8678806701ac05c80330741087e8ba8b268067493c019420986f20aac15c8eb081af0dec151403381ae01ac000829322ba003c1528053017200cc1dd817305221824987830505a5044608882ab05723ae2103c373095e270c2548577079226d20e8c38d077d042622f880681af012c14940bfa71a0b8c9ab40b9a77603049dd81d100d64b0400083c1040e130405c80bf115e07249368109071a22b406b821b005107461e18000820707540f3810283931bd414b411980121072016c1190059066e0cd8028822f1a140e4406ba49e00040358117043e45ac90f82810c66007404380410086011c8fc81d303b6031c104829d0785045e10f8a5d22d6451c0358117234a4654019c033055e0afa08bc21f22d629748a381170906074415c82af02220d0c2198e2885bf38241578e2885a70b0c1dd82f905e9007600b801c857f0e6c709843f160d087e927800107760dec1e1806b045e1b6c1dc82bf05be0b844df89a513820d84336821f0cfe3e9215fc00107760dec035827707860ee436d8633056a0ddc15f802507a60ecc42c83bd009e092c16943bd83f21bdc169830b02960b141a742d380020e3c03882d305c607dc4b8879b1d0225aa169c96d05a629c21dcc633057e00941e9871f06de013a1d9ca7305c625da1cdced91dc610cc70842d385a629a21bcd3511efd0d0e74c82af1f0101ae927806b07760002197c50d029d0c4e0a7851123c9074698f82ab02224be470440dd81e203cc70482ab1c1501ae0e8916b049247e406e8633057e00940358083055a0dd2035c1d122d647e403580dd057e0094000848b0785074692781d0803b003400e42bb8dc21a5416141d185764a840e8430f88b22de2184c68506aa2bfa0e8c2bb00020f0c1dd808303a20a2a16ac7d706863e547f0412982520b5415c82e785ce3b642178ee285cf10ec1f842d585aa3ee42178fc285ab10ec2118fca8577493c15d42d383ea0f1c37488288577000414982bb0c664a0c15a83c3058f07e43c1415182a2155215dc633057e00941e9871f06de013c15bc37b07750ad63929158855b48f4161425586fe095214fc1e502550a7623c81b684d709ac7a08e23084e3d32135c26b087e109470e426b9c3610cc79a424b8d2e0fb2116c2bf004a0f4c1508379028e00c2026c37f009a15ba104c2b104120aac15c8eb9086e3ac2104c0270221075e0fc820883a30afc01282c505420f820d4cddf05723be4773842b1dd904e67728edd084a3bc2094ce3105723f7c7df84251f8d045e52e91470dc60aac01941119f120abc75240b7822e3a841578f86808b0aac15c829c802b11dc00a8e550842394a00ac42d08724232000c001045e0054125800100a645740078045054a02dc08886430459044612580150002457400782a5016e011402982ad0576382c75884390c863ad205bc0150002457400782a5008a092c029811103ae02dc21f81d082230054000915d001e0a94022824b00a60ab415d8e0b1d6210fc75c401580024574007812900024574022800d0222014c1488249002a336425a841a822300048ae800f022204a6141916b22c60a9c0ed82d2822300048ae804505760ab41258053052204a41eb811114ba451c98f4111a2ba011431982910492003c941800b054e0b0c088864523c202ba088d15d001e0a9c0228291058a014c319929904920034941926b022232ac323846f08363d7439283d902da4894292867f016222d409c8e070352385a09cc1391981092e0258000845b02dc0eb8b0508720abc76741d98132039a069c0d303b242cc35090ac83b31a7c35190ae83af3b24157900683a33b5c157900e8397072c84a842f2119072e211843b2139070e2318bdd087e355a0dcc54d1d8642942129098806738fc0dc80331c8106e621284271c8506a65058ad51419069e1b786ba8317056c0b08030802b0054125908c827328241d94111900e) (ReplayFast.packedGroup 6 0x77c09a811105033e341c94111873a0f2a083c71f04ee18541008455113a37e408380d50442002c23d811106de077c23342218e7a1c7c11083bb04c6046a13bc71f1ad1088612e83bb0442043a130cddd0585096e0008257833e191a10ec25d0439087e12e91ed211209f41388e4d07fe3e8210ed3c30ca908561ae8363135508261d689e0840f0e9c1d289f0840b0cdc4d542038a6e115a0ffcdf515920d5c55a41c7879e071a0f1ca2d146e28ec99f89d883a3094c17b8028838f0ccc0bd41c583ba10120d5c09713ee0eac500400380060baa0d4cb67169a2dcc0e38b0c834b1a648ba834905860be41dd40b38622069405990bb085643720d2cf1b08520a620c4c20f24a60b0a01ec03d1d11060e21a917282cf1a5430541558c66095a08dc36f068904461b782c3067e013c32f865d025503f61e7803080e3298403840f999da037606e8445087241a2074c1711e19037672284371c9d035e1469216811b023421484351f7103067e28fba817f1abc38f8219068a1fe2038c07113560d8c1ad40b7813a0a9c15281830c660dd204bc3a3075e0ec4506406b826a0db2026c15503c2201a019c24b0695000600080330c8245fa022c24b2481000600080b72506011402680330c82190c04b80bf14ba47e415884bf03a603f4317806a812f02dc9418045009a00cc32180c10c36025c8b582b1050a091475680dd1345025e0008277016e4a0c02283d3012e058c0c582c50511025e02280c102e6000405b809700fe056410e83c2812f00cc32180c102e6011430b82c3012e02dc8d080e8816f0114019863b0c8203040b98001016e02fc8fc916b03c203842ff91ed236e00bc26940b78066190432180b708fe486c02280c10066190431d83d302e6185c16180b707c605b404b81e50c3603e205bc033018205cc02286170586025c32083d30c76079400080d70c36190c05b81a901f315541be8d14816f00cc320804507a618ec0f281df026a190c06080b681af309c14e40bf856e0f4c32083b90282187205bc0f502cd025e1e9863b0c82190c25f80e5238203e47ae4045809a03044b38045250646841a18001250600cc30b804d0c76190432180c102e6025c158820900d610d405b816305124c3c017821e812f09dc81280d707ca0b0c0c58153100e1b8420b80e8808b01340198045197e025c15c82ab055e304204bcc271829011601986410c86011423f921b009a0444019864300020304320863b12ce185c0c48045012e069415881e508fe14dc0b980bf08d6112c103849d100e076c0e98119036e046a0d2c17306ee0a94151801701fe1a4c9d9411180a601160c480330182259c30b861b04ba013431d86410c8605cc00081a5012e04d40ef81e502220ac40358209008a4b4c21c81ab018200cc4b382850ea6080c75641ab8412357409d82de822319043218111035308143b185bc8223190431d8135184e478430d863b0c820b1c08841a5831200cc06089670c2e18ec320817300020ddc15282a30586003c00b80ff0d26096c9cd4189806603044b3861b009a19043219295034a06a405b8a93031106a6152800f22bd06960199295009a190c0d280b7056210d410441a5806603044b386170c761904321817300020a948f980d70586005c37081df03ca107407a80e9184e059e140831505a9044608881d08237044437040978182259c0d48032809b00cc3208001034a025c927804c812f17ec2ff8096809b00040608033034a013408d861c812f025c0e2404d80020304019863b034a35f465b804d0c8205cc30d86170356078c0e981e101ca059c02082b506e9078e1e991f90586085437085548357121432181ff078506a60b9844e834b493c02680a5018200cc4b38483034a01ec11b81a90096336a0d4c1e303aa114417541a58182259c960804d006600040d281a9196e056c0f441a9800200cc06092c112ce069430b804d02e606a4020807f02ba07a401482ad077506a6060803300024b044b381a504c2012c14441a58c2e18ec3208173039e06ac08882c3077e04d41c64097842a45aa026d24f006618ec0608001009a259c6be8cb70236025a0b4c135053d025e0b483da809b00cc31d80c100020b5c01986170c36190c0608001090a16e431d8173258202fc0c48097196e0124025804c812f00cc30d8643018212142dc8189017e4b0430b863b02e60b3494a800f009b005c04b87c503520134103411b8c660f4c6be8cb705c60694169811b23f10b8e31982d79afa32dc16640fd818203f20b4c1d303c20384413816885a70384413830c859b116c020816c834b0f4c0d282cc84c3478479c8260856b0544161429d85064a0c1869162840703041ee89a305c60b5c5554189818206220fdc725268d044630b86ff01fe0efa080c261051103060608033000204441e980d90d5a47fc3198643233a0414083810103f60efa088c0c10066190c0828203018e0f8c9e1889d00020804088806a81831704060429b867e0cf490a4203a49e080a130c5ff0375080e04293bb0183000406083c28353408c1558fd08237085404a8c730235069610a811a83371c1437c86bc825317f492940ff879e0c1402740f9860a1b82046cfbf08423f1a035c2d3041210841584033800201ac019808d0252010407c8967034a0f3410181ac81f300cc09480ff011a)))) (q (q (q (ReplayFast.packedGroup 6 0x85a12bccfd0aa901be03780f101e6383a129c04b016d085e1258836816f0a2492780b7001600b429b8025800228b451c8965144e28ec0f98024836747841868216828f493c20540bb818602ec0a34155829e1aea094c129144e0554516401b8e2a06cc00d41eb8e3e002c0b9820703d5093e5778964825304a453983a314bd04a61d883ab14a1040e09482c306fa040a0c2d1ed070501b6036818483ff12b459a40d983fe397a016c02d097a052c016405d86d60174115405ba28e094a016c05b249e00b48da826305dd00b6005800101b225940169251049d00b606c80011472493c5168a371b1208548d5914f02ae01c40168a331462289c726866f01e60fe2127c00101b228e49278a2d146e276451383a506be152c82b4219888e396a10bc1190945016e02d8d89001605cc31d825680b7016c9278215001647e44b3405b82da085406c800b00b6187432185fb0bfa4ac4000821680b7086402480951986051c02d4217946e28e451989650a82333210ac1d3233503660b6824f02da05c405b80d9042a067c38f821704e60dbc35e42578e3e0dbc12386bc823317f408c421582da08540b88d04842b05b40b891ed016d035e10a8277154502de06b80b71c4d094e7c584171ac618141a642518bfe0af2127d2831a09053e345814e848f1ac4109c1df0cf9053e3448202817b02f47cc4125870e0e24150831a82430a5410940b181622b7c56083ad13cd03de014812101ed04168b18966806700cc0a7850f020903f64db8657024a048407e8300848310847a64239858205f201ec3b507522ca201dc03f007500e601c803c807700dc01d8e8c846313d4899421fa276436c21290fe843b0c1c1684209a0460734776405f997e017a103c71f068903ae2bd80ea8047074c011417d8566090204bc1f902f9020604b8080840b07a422740e982620ba206cc0d901d1080e0f482c28403052412341e9801605ca0cfc001033d07465608a3105ca26120e3c32906563cc20c4cee101e243320c3d0611e561444840414b8e4a2a4a093c13b219504760078440818303047e8410b947e1c545be410589f20cbc86c406b8e3e086c31d806a8207079429840fba0e6109484540f7824a00c2074c07b04ce2f6206dd05120aa108482940d984ca01ea06ac01f030e2b3a05ac71f0d7502160a692b10e12062202cc1e5089500ce8f2831323f6053a005c0590982080400580851e72052c1989215020a0354024829b023a00ca02cc4c10016021406d82010b820004205871f0c36071c148400b81b617040058001145a02d400580010b8228b406d871d00b102d651b889b139d016607489cf02960f4400085c1001628b40fb887b04021c7c267920500b212ec5179147038228cc05a8a25243e0364127828d01f6490c08591e080b3040c02c863304a200ba074c00b0002170451680db14520d4451340db8982036c04283310402485408280d501b20c34024804b05e5036e005800101ee28dc261800b000228ec06d8a3901ee28dc9738a310cd6153c39280e9245a4b240c28d2f20ee067c05c40f78002002c51d80db1472170451680e90c1a03dc51340e985f61304005800101b628e42e08a2d1476096c39280e881b71304000800b01b6186c44d8a37040224bc517812709520704964906c838f4864323810318a9036e26080da82ab0e9c51d4127a39249bc91f411185164a8414841078576013a074ca2701d228da081c23700f6019c457818c80b308dc03d9217245e072402c40f78cda152c354836681d307dc2a5802481b7000438f8256817f2ab41048aa28103081c9d38aca804b0e9c24d400b84ba002c06d80250bfe0bfc05f40258016097406d80810b82009400080d7070607fa06bc0b71c56099c7b840bf898208dc03d8201115e035a012c20104ba009406d8615017e18cc31f9216817f002c12e802501b6185417f91cd01d2487c06c80bf248503a606d8615004a0974100938281b7002c12e80811a090096005825d004a08e48ca8102804b00040cf84c1004902068ca8080816f097c137826d1c6d0096000873d004a041c30a889b0e3e080400580db04ba041445093c3022231740f48f0d239a2684130833b0d6a04d41e1828081032654074407da442080c37f82ba8017020403e820104ba002c07b808b236e487c06c80b7061503de12e800b25ee085c040807d043e052c12980f7243e0364146809d038e0a9a07bc4c1043e002c10b825d008a094c0b185370296055424b820100fa020497b8285043a170400080f7061648c4092846c81ef097491a82310ba6085c06a80f7067a07441dd8679024e081455e825904ef0d8410a8ac884b34bac82d842b20a5094e12e800b040201f404092f7043e052c0b58217008a047419e8029061607a42608df8843f09740058155092e080403e8285043a1704000825903fe094c303815d0406087a10ec25d0016055497b808104ee185404582ff04390a16821914684a7097497b808100fa094c10ed21f016e0a32005c10700fa002c10e91c90b82309c000829903fe100c14284c102210a6612e8383020d0a161f1842104433e6c12f8fe6843b09740638e04820f130410e400b8002067c260800a804b009416c88a2801709dc6138107014a120c005807b04be2c42005c00111361c7c100904304ee309c110800b08f6) (ReplayFast.packedGroup 6 0x186c38f817f079e06340e182e1236219f2044c479011102362cb920c811305fc0fc8d98810b086c98e80a101ed017e553866b15590046321814b0021012623f822880230044024804d80a608a2024c08d0022022432186410c76002c0b9820503ca0124094804d0a59012631d86410112004410281df03ca023404286170c8601b45cd804908fe002c0fd8001081213ac04e4049811a190c00886170c7601b45cd8641011208140ef813503ca021430d825d0016012410e805f0196000404ec98515622b6c56b86d51599017e24183e300023334204831904110126008808d001605cc30b864300920c1415387f9001e3fba024c08d0c86012400780951fdd012604686430022185c31d806d17361904044820503be04d40f2825d001605cc152809d0906032c0fd80f500be32dc02480e081eb0b540ff8126813b190c24383e3234205b2046c011011218ec320800b02e6185c16181e503be11ac042861b04ba190c23780cb011a0554128408d800226145588add15b60a141aa84af024d021600886170c8218ec0058173008901ae0e981e102d50046005802d011205040b98011021e01ac0cc873d244e02f2008c643001600b4008822f0112050437f82890c8218ec0b991ed14b61fa405c8085239e09440468001013a03d44a08252813b002c08e801102e6010c0af80cf249e0dd404e828284a3052c10e41418c82002c0b9805102820dbc30e41b3a36e06cc128428987c600b2143c001081102261e983cd017a190c32081d50b7e02241e983cd0016186c081c0010256152c998404d8bfa01b4026810284df019c043c041010d0666902819884c3064c075409f813e05ea05ec00b12cd00de01b92ff01cd013e92280bd009d0966021816a82ef056404b40d3807a034a0a7d283048e0a3a075c9e7029e27b407584b913dd03ae4f3814f13da1c942a484bd0296486c4f8854f0ae6163433589e913d61a0c36380eb04b1053e2d482870a8a002c4b0814f13be493c16e89e4829f0a5c4f189f1001625840fa814f13ca1cf414689ee829f002c4b081f513e209843fd87a10fe220441e989f1029e0a544f7414f80160f5413789f10e2a16a40a7871f13e2067c02781770d8a199414486d8852f002c4b0819f249e279414b89ef0d1e09bc16e914913bd0a5e92789e5001625840fa89f104c21fec3d0829586ce2782146c30913c10a2613189e6850f27b4257800b12c100e601d8038841308247e84285a0ca16ec7d040878016021a141c19f01c6259a140c66b23d24d320fdc61b043a14dc0fd42778c3619fa114c283050e004a073c0370451017e162805e8023004400c808680c7018c0734273887a09ca137c00104dd09ce2118e7084df264c4ec426d8cfa1afa04ec09d05520452080c1010525099e8fa8aed1559098e13185830b0227c2131caeb0b0e27b205fcf21259e2b92040c35d06a62aba01ec081007a02fa0f1d2cf03c50876000922081e7087407942618e2a16ca0d5cac5159648a44f2412b80024e3a01ec03d035504960b9802902560312070c2d101c204920bcc98f1302262c0bc897e84bf00049a0425b80022a520ffcb2b03fe26a2092c1252439085e1f383e921690116022821684b31c4c36c421d85b6203a079c969134a0b644c840ed81e603b2022c02f0089070e16281d881af035c0e18b410af62cea095c371025504c6098821c84af09642b98256838f071c55e411b876e470a060c71f023500be10d802e811b0234060425987ee0c4a12bc3f7065d035e06b8b3483c72bac572857f13d9049e0f18126838f0e8c1cc83b116bd03ce07980f11c2d02f6164902480eb02f412b81c700ea3c120e3c321063e3c5205ec0bd038e3e941968f0284af0c8c18e83251e6507160f3870d100d01662e981c500b1094e78b9003102a3ffa0e5c6912365001e0e580072121090621b82408277424c09d8fb2824f049c7e841098052037c08440ef81de06d2074c0e9261d08c6863911b084a43aa109cf5d01c2039420c40ed9dde03b473b40e994ba451c07490850595038e0f882ce81bf037c071416786ca104c0b341e3a24a44a428590ca819b4ad4531865f0715032e06580cc81af2cdc2bb8b328197032c0f1850b01ad078e065823121bd070e2ba8581167905560a6853102531bdc09440cd92e6033487184ef226d04a637f8705020d035e27b90d2804b035c4e84013833e004c012871f03c6055433e821303be180c14783cd02520eec0e1421384264a0c60a41e3802600941e7871f001605cc0d3829704b506567438e51218210cc8724025a49e18ec00986150c361c7c0058173005a1abc07f922712cd004e00981952506180c147802d0a6e002c9278024828f078c0a3835f06a22d520cac16d032a30540fc91e1061a1f3412b420f95c62df20f1c147168e0d545b641b3802e0a9a0cac195097a004c148924f001605cc0d9821700e106ce148802d0a6e3f3400081e2832b004c148924f0aca03e441b807082af34fc16140b7816e26ac5928359162d051e4d58b2106b22c520a1c14d041d004e321801280570024018802b01be00a205bc30f06a20d7c5ad401384a602dc927800b252a4a0c29b8001028a09640a38aef130226344bd897d182a0c348f0860d0d0a004c0ca881d12c21f740fc8fdb02ae050c0d989872546260a12cc00b02e6)) (q (ReplayFast.packedGroup 6 0x4a84007c07b046e004a002c00500be4cea002c07b079e0f4c1e6800105820e440078c330009003e0368c3300f60f3c0ea81dd07a60f341758001014a06d407582c1017a2a3c5488395001e355a036cc33000201ec1e783d3079a0b045478a91047e02646ab4005800a355a02fc3d3079a003405e405980fe020c014400587a60f3411480bc80070bac04e8003162200141928c46807f01ec2f884630bc60f441e686130d3601c2002c07b0be2118c57c800316220bac01f87ed013a1d7c6238c1b0ed60cd4002400380060274175400595fa0014121405780220bba027c1e7009d0156005810480730fdc01c405187d6085a026c7e90093003432340458a4e084a019c5310a5e181420d402f80020742015c02b1faa178c7dd402b8bca17ac8674019a556182496140178dfa1c343234015882a3f8a006c015090a003200ac00d00920044007808b0c76190406782050c7619040068011001e11fc30b864308de006400b806d22fe058c00a8085015e068c01e40178c7619040f2861b001a004400780b90c2e002c0b98691002e153c2ca8d15029a04f409f8161034600aa00cc00b02e60044320863b0c2e186c006800f017206c400c8555002e165200cc00d001e06c491d40178d220952007c00d009211fc02a8205001a11bc31d86430c82002c0b9800f100e07140ed81e102d2037a007c00d0092004423f85370c36190c005800f19fa005c000863b040a190467e800d009211fc30d923b026a077c0f2919f024226ac01e805f212e2a9a00bc3cd07a60f441e782eb00020efc075801704b604ac078898f12fa045c4c0401798de06446a6400f840a0034024801108fe186c31d86430c820974005800f00ae005c03d8cbf05d600042048ca9047233ca00bc00b00221904321863b0c3600340248205001e11bc0ef8135005e185c005817322fe01fc00b869101fe02141dd800100de25ea00bc06d0402097a007c173001e0544014400fa39211bc2aa80a302850036008800d002e002c0b98643003e003c31d810923920814028861b0c8200640f2889900a2003400c861b0c761904008800b02e6041c2aa4019801605cc321801f002e003c31d81090016190c1e783cd010a0eec1438d4c801b0064028861b0c2e18ec32186410022002c0b982050aaa05341be8045001a034408f915f090e1f5423980be805f0a1c6694019840a014430d86170c76190c3208011001605cc2aa804d03f205340ab837d008a03fc006801900fe047c153915f01c614cc01981a1013a00bc0804033a2fe0fbc05c81e50066096a022c00b02e6185c16180510c76190412e8045014a120c114808d24ea11c4175805903ca077c09a803322fe02c41e1812101ae04ea046c483001605cc161833b07de079409a808c808b002c0b9804501860cec0de40c3801605cc30b80510c3618ec32080110aaa45fc1be80ff077501560418054808b002c0b986170586014430d863b0c820044022837f0aaa0df405fc4dd022a15b2022c00b02e6185c16180510022186c31d86410aaa0df407f82a70c82014430d801122fe155429b8643001605cc00080eb017e01140bc840901da2974041816307c600a413b818909c2095c12d40518c86190490d402fa2ea00bc7c540458c76190400581730196014430a804480a301440c280ca80a3032c6e4863b0c82002c0618051019a0d1c067c13504090336122825e819719048bf80ca80a3372406680510d8a00043209213041646341c781fd018603ac55486d71559032e066907d000218ec008800b02e6102c35a861b040e032c0d9921d01e5033683e80010c820044357917f0816002c0b9824a8187372431d86410022033489580cb019e468411480c2819f44ac7ad832720f9033635a80b8819744ac065822f182d032e0b880c39fa60c9483e40bb8e3e1af204ec70d0dfa339404cc01100f608dc0b18095a342004a045c07b046e336a044c725243102160e3823b15420e7c1d58b1880cb0224042819b00ca002c0b980c0810b01941e7819f048d01960fc8089010a2d0c35f91b502d6078404a816d00ca1b040bf83cf0016022c11e92a10b2e0264116874303590266007808304ea0a9204ac17f0139013e04c804e8117002c0b980ba810b04fc09e808902fe0f3c0fc800b02e6030c00b80cd02ee0214267920505f2022c1364085879e05fc0668153010a07e4044813d027e030c048914b0236002c0b980950196043c1e780d51b9a195c32d819b03d5033604a81f9079e05fc044813d027e030c8a7802d0c36032e35f91b52362035204ac1f9079e05fc044813d027e030c042809501320a8418581d7005a03d436086bf029e165c0dd40c3801605cc0678368810b04fc09e808902fe0f3c0fc800b02e606c406180cb019a0e240df91510606072c35f819b01de038406f81130232052404284a481df06bc0d8813f027a05fc1e781f9001605cc0f882a101de0da2070c1b1019606bc0bf83cf03f2038407780f5a52a040401640e18016085404c8062819b1944368867c819705fc0668384818704fc09e808902fe0f3c0fc800b02e6133c8a7830b031a07c406f81d9011646d41c5409d81fa0e32046c0c302490226044800b02e6067c0608f44811312d40bf83cf03f2002c38f808902c604f409f818b03e2027423a8013011a0bc204ec61b0522) (ReplayFast.packedGroup 6 0x449458292805700ac49f80288057031c016402980220442011c00b02e601cc8a38631096a00fc01180b10785006e00d8002804f003c0068111001d005e00b80928033174c1268038801307e403d8009170a00c423784711a81000e0598cab1696003c0058003258618c40b18b9b089a00a400c853722123d14323800100c204ac388845d08de024c04f81e30b5e1fbc3ef81ab06be097a001c00f0052000c040926b0dee00045a59263081500960b9815d02ca020c03f8085066607640454003801e097400580b3195600040cf8025019a063c204815d017200ec03180330006009c01580370081009665580b30016058c01280010052013c204803b01d606441e181b8809f003c0cf80cc808344348738425218500ee00c81388053003c39e8727015d00960128b5c803332ac059800b02c6024402080c5031e05cc025804f0076003c5a5828b00ce00a40868018804b0904012404f8166002c65580910082031467e800108e22e6c204403b84ba09bc7fe4033a54232aa012cb5d1e6a10ac7a04019804e00ac5ae83230185005e007924f002e00640069283017d005e012867f001a07e400082930522014c019815b002e013c0ca4017827a04fc005817300e6451c06f80168067464401d40258cfe003409e813f19fa002c0b9816300fe056405d809701be00cc02d8d83043a0094000825f0256013c1af92cb220500ce0ac812d00de00cc26280550206009202ac9a3028e02dc02a854500da0b7496b87f30fa6083c8fa85810a2901be33f821d1a0e009406789a3028e02dc02a82dd00da07d405681a90ce21604881913f084a1862036c71d021500e62eb8166806b00e401a40658002110a030c0012661017e1738e3080ab015454b89b11355015657d8af306aa2c2a01dcb27016900d601d8e97006a3c1a027c26724f501260068292804b009423a9065009200940089089084a24fc8384049801e0124026c0110515012602692a11c990096012804f20c90096012907b01e2120c7624025809e419400580110002003c0cf926d00920724392898b08d600944c780eb08fe421c91585771311013e83d801103050136026801121110136026860d00ee3862026c4750d85011e01a80470266029c0558224808f083401a87450e921cac3b280a925d100be03a80d3135500969dc8980803b09c42f2805e80370034007d24f0016003a00cc1e900ad003e01780190002003c02a8545001e006400e8001003628ec2c0871d03ee129c2d987f110221c7400081231456019407583ad257228d423284792445006e007871d03ee006425385b30ff61e8400e8001009e0b942c0801b00da25f200dc357262e0e5c075806512fd003e00e8019094e00045658a2d130201bc563871503ea16042d887f30fb21e1c2a2807900362abc012860d04f609a4007834122aa07045614025894e00042248401038212d45619247157d006e00089810a8a07d40cf871f02de1b142c08001003619c43f0401d8032000402380610002011c5648acb005e26040fa8a2d004a184400e40478002013451d802f003201540008a3912ca07cc023819c80df12f400c404d8032000402a804d06c6013c01780010a8e4dac3f04061897a2b1a02ac4bd0135013e000806115950136000879b05ca2b2200ec547050100664b3804f0032007400084090e4a0132027c04f003a259c000861d0112102406884a108d6009406e404d833e191c027801d12ce000452d91ed0c3a013404e806f00aa4aac8b585fb06f6074c0f08409069a16f43bb80d908fe00f406d404f92ce07a40cf80951e89011e3fd87a106ce1f8200ec04f12ce0004012819f014a031c00e80471695029683f80011c9203e413e8483049d013e0f4819f0016259c02780958182487403681b2809f002c4b38641033e000430e809d23da17ec02a916b243a07840278381069e03640088001012a47f41f18163019640d47cf81870149025604a830c81ab073c11140d1894e0004063896725861022046c08d0aa9033e4d184af016d033639280488197003435a8a5b0cf1029653e82212066029479440c3804e08d45ae40bf82c60a4a049c1f9036e35040ed80b923c102063198048802f04fc00b4025804a024c0368081145a0d44514409b93160b9451b40939546289c012835700da2a7a048c0910126022a001c09b000502f634f932704fd02ee0058173027e056400b40b9801605cc041807f002d02d639480b5087609ca05ac0b5086210bc73240b5843242fa004c009083102c60a681f9002e09648c840af828a0122052c3170931028e1598232813f03ac0f781ed1301000e001809e813b000c0a04099800602e2046c003028501f6001807c8117000c0bd400980060022043c003026d0216001821080f7000c3e64031800600c2038c069010d01be8df813080db01b4248920480db1a3c05a806d0016481435b817306da000c0cf813480db1a3c05d406185ca002c4c7405f986e184a01fc7270091005e00181f90301003e32a825d23fa003c13d8fcc801f003c71d82651f99003e13c8fcc800b179415980e680070ce400180050c1a11f400b4003997e000c02f800500f609a430682370516003c6748c1f192a031c16080608007017c002807b04d21834231823700060a2c00780c7084a00fc3768ca280c305f40308d2e80bf))) (q (q (ReplayFast.packedGroup 4 0x97411880fb002e03ac00f84251dfa3dac7f1902d019217ac191822b039a04bc3af80470f5e101c047401f8012190c07d86450c7a44147e48ee91e96407c2f18323044e07343af93110ee6441c04c80a30d360b7402e401ba542004a00cc025001d004e004800f001a004c149804b08ea0afc0008479002e03ac00c8193250609aa00cc3fb113e10fc23440138012003c0068cab00a60122008c01b0013003c0068009228e0442004c009001605cc3188011001e00340138609096a3d140e48203164e149c0ba80690106042433f801f0cc6008417e91c1261d0046008800d0522004c94184b50026014c00880192532002430492d3001a33647ed803c803300440048b270a4e05d4304800d0c6212d410181c924da06940748d951e8a19fc3314013809200460088f850026468423584b5061a2e12008c009008a084c9558529082645541a584b523820be410140098012002c00c802d00e241d4021823d253247f4005817300ae004433f802e8033006459380288033008c02d8011001605cc00c9169273a45d2011c009005218245939147261e03a407284b5170a470405084b5002215940e491b3001605cc101939f09c20e2402c91aa8013003c015801100122c9c011856523650026026802b006224ec01f928300d6035400483c28063) (ReplayFast.packedGroup 3 0x1a002c0130036005423a847d0016058c01a8643001e0a2c23c846504ba191431e8009097a007c2f68249003200040028fc121c2419c2f2801d017a1a6c04c88b2800b00040028f3700423b6a002c001000a3a5c7608e8d1d62005c03281e30ebe155c1764005800200147838021802e0982002c25d0042063c0c981e31e323d042ab840d0009008600b80ea802b190c007828b003e09240008014803f191431e86430012002c0b984bd0406021c0d3808c802b002c23c8465001e11f40b184750032007c12e8643001212f400b80eb04c600542dd84251d32064c784401581d6098c2dd8014803f00d4321800900a2)) (q (ReplayFast.packedGroup 1 0x24000800f001a0f8c0014001800a11e423a80090c86003c00086450c7a002c0b98465097a11f4927805700fa017c00b821f01d6078c0cb9223077e) (ReplayFast.packedGroup 0 0x212d40048001173611ac00840018026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28375 : (runProg 6 (evenMask 217) (s28375,get4 s28375 0) p28375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h106 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u114 := (R u120 (R u118 (R u102 Z2791 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7388,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5114 u90 90) u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4196,(R Z7672 u92 92),(R u76 Z178 76)⟩,⟨Z999,(R Z5296 u106 106),Z999,Z999⟩,⟨(R u102 Z1968 102),Z6159,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,Z6875,Z3018,Z3018⟩⟩,⟨⟨Z397,(R Z4468 u126 126),Z7788,Z397⟩,⟨(R Z1283 u90 90),Z5443,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2147,Z6406,Z2147,Z2147⟩,⟨(R u127 Z3254 127),Z7040,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4788 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R Z5818 u106 106),Z1491,Z1491⟩,⟨Z2360,Z6556,Z2360,Z2360⟩,⟨Z3561,Z7193,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7458,(R u65 Z29 65)⟩,⟨Z881,(R Z5186 u126 126),Z881,Z881⟩,⟨(R u36 Z1819 36),(R Z6056 u92 92),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2717 49),Z6744,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4264 u86 86),Z7713,(R u65 Z239 65)⟩,⟨Z1063,(R (R Z5328 u86 86) u90 90),Z1063,Z1063⟩,⟨Z2027,Z6196,Z2027,Z2027⟩,⟨Z3087,Z6912,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),Z4540,Z7819,(R u65 Z446 65)⟩,⟨Z1301,(R (R Z5535 u90 90) u106 106),Z1301,Z1301⟩,⟨Z2212,Z6440,Z2212,Z2212⟩,⟨(R u127 Z3296 127),Z7100,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,(R Z4812 u126 126),Z702,Z702⟩,⟨Z1510,(R (R Z5842 u106 106) u126 126),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6588,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3619,(R Z7233 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,Z7592,(R u65 Z62 65)⟩,⟨Z940,Z5211,Z940,Z940⟩,⟨(R u36 Z1835 36),Z6088,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6784,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u102 Z288 102),Z4320,Z7740,(R u102 Z288 102)⟩,⟨(R u24 Z1130 24),(R (R Z5366 u86 86) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6244,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R Z3122 u92 92),(R Z6972 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4658 u106 106),Z7850,(R (R Z510 u90 90) u106 106)⟩,⟨Z1366,(R (R Z5583 u90 90) u126 126),Z1366,Z1366⟩,⟨Z2248,(R Z6490 u92 92),Z2248,Z2248⟩,⟨Z3380,Z7134,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),(R Z4858 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),Z5915,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2509 49),Z6633,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3684,Z7253,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R Z7645 u92 92),(R u1 Z104 1)⟩,⟨Z972,Z5236,Z972,Z972⟩,⟨(R Z1923 u117 117),Z6130,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2958 113),Z6843,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4372 u90 90),Z7763,(R u79 Z343 79)⟩,⟨(R u24 Z1194 24),(R Z5404 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2125,Z6282,Z2125,Z2125⟩,⟨(R Z3203 u54 54),Z6997,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4752 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1409,(R Z5689 u106 106),Z1409,Z1409⟩,⟨Z2318,Z6536,Z2318,Z2318⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5074 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),Z5990,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z6671,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3735,Z7286,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,Z7435,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),Z5143,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1773 36),Z6027,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2636 113),Z6714,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z4224,(R Z7679 u92 92),Z194⟩,⟨(R (R Z1017 u88 88) u92 92),Z5308,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u127 Z3045 127),Z6884,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4488 u106 106),Z7795,(R Z404 u88 88)⟩,⟨Z1289,Z5460,Z1289,Z1289⟩,⟨Z2152,Z6411,Z2152,Z2152⟩,⟨(R u127 Z3259 127),Z7044,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4794 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R Z2370 u38 38),Z6566,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3581,Z7199,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7479,(R u65 Z34 65)⟩,⟨Z887,(R Z5195 u86 86),Z887,Z887⟩,⟨(R u36 Z1823 36),Z6063,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2820 63),Z6749,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z250,(R Z4284 u86 86),Z7722,Z250⟩,⟨(R Z1075 u117 117),(R (R Z5336 u86 86) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2035 36),Z6206,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3095,Z6921,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z452 65),(R Z4624 u106 106),Z7826,(R u65 Z452 65)⟩,⟨Z1305,(R (R Z5541 u90 90) u126 126),Z1305,Z1305⟩,⟨Z2224,(R Z6454 u92 92),Z2224,Z2224⟩,⟨(R u127 Z3300 127),(R Z7108 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z710,(R (R Z4819 u90 90) u106 106),Z710,Z710⟩,⟨Z1514,(R Z5848 u106 106),Z1514,Z1514⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,⟨Z3637,Z7239,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,Z7618,(R u65 Z66 65)⟩,⟨Z950,Z5218,Z950,Z950⟩,⟨(R u36 Z1843 36),Z6099,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2912,(R Z6822 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z4340,Z7747,(R u15 Z305 15)⟩,⟨Z1171,(R Z5371 u86 86),Z1171,Z1171⟩,⟨Z2087,Z6254,Z2087,Z2087⟩,⟨(R u63 Z3128 63),Z6982,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4676,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1389 u92 92),Z5604,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2256 36),Z6502,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3417,Z7140,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z4884 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5955,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6638,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3699,Z7261,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R Z7649 u92 92),(R u65 Z118 65)⟩,⟨(R u24 Z977 24),(R Z5261 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1955 102),Z6135,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2976,Z6849,Z2976,Z2976⟩⟩,⟨⟨Z353,(R (R Z4396 u90 90) u106 106),Z7770,Z353⟩,⟨Z1236,(R Z5413 u86 86),Z1236,Z1236⟩,⟨(R Z2134 u106 106),(R Z6302 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3237 63),Z7005,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4770 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1418 u12 12),(R Z5733 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2342,Z6542,Z2342,Z2342⟩,⟨Z3496,Z7166,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R Z5082 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5995,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6679,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3745,(R Z7334 u92 92),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,Z7443,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z6034,Z1791,Z1791⟩,⟨(R u36 Z2667 36),Z6721,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z221 65),Z4240,Z7692,(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5316 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2001,Z6182,Z2001,Z2001⟩,⟨(R u127 Z3056 127),Z6904,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4508,Z7803,(R u1 Z415 1)⟩,⟨Z1293,(R Z5509 u90 90),Z1293,Z1293⟩,⟨Z2156,Z6420,Z2156,Z2156⟩,⟨Z3264,Z7049,Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4799 u90 90),Z688,Z688⟩,⟨Z1501,Z5828,Z1501,Z1501⟩,⟨(R u102 Z2383 102),Z6574,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3591,Z7218,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7567 u92 92),(R u1 Z38 1)⟩,⟨(R (R Z913 u86 86) u114 114),(R (R Z5201 u86 86) u106 106),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u36 Z1827 36),Z6070,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6755,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4296 u86 86),Z7729,(R Z271 u38 38)⟩,⟨Z1081,(R (R Z5345 u86 86) u106 106),Z1081,Z1081⟩,⟨(R (R Z2054 u38 38) u56 56),Z6216,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3108,Z6936,Z3108,Z3108⟩⟩,⟨⟨Z478,Z4636,Z7834,Z478⟩,⟨Z1314,(R (R Z5566 u90 90) u106 106),Z1314,Z1314⟩,⟨Z2238,(R Z6460 u92 92),Z2238,Z2238⟩,⟨Z3324,(R Z7117 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z716,Z4836,Z716,Z716⟩,⟨Z1518,Z5855,Z1518,Z1518⟩,⟨Z2478,Z6608,Z2478,Z2478⟩,⟨Z3656,Z7243,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R Z7633 u92 92),(R u65 Z70 65)⟩,⟨Z961,(R Z5224 u90 90),Z961,Z961⟩,⟨Z1891,Z6106,Z1891,Z1891⟩,⟨(R u113 Z2940 113),(R Z6828 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4350,Z7753,(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),(R Z5393 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,Z6260,Z2096,Z2096⟩,⟨(R u127 Z3163 127),Z6986,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4694,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1395,(R Z5633 u106 106),Z1395,Z1395⟩,⟨(R u76 Z2278 76),Z6512,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),Z4890,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5962,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6649,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z7273,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R Z7655 u92 92),(R u65 Z129 65)⟩,⟨(R u24 Z983 24),Z5266,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6144,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2984,Z6853,Z2984,Z2984⟩⟩,⟨⟨(R u24 Z369 24),(R Z4408 u90 90),Z7777,(R u24 Z369 24)⟩,⟨Z1259,(R Z5419 u90 90),Z1259,Z1259⟩,⟨Z2139,Z6312,Z2139,Z2139⟩,⟨(R u63 Z3242 63),Z7019,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4777 u106 106),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1469,Z5739,Z1469,Z1469⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨Z3505,(R Z7176 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5087 u86 86) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6002,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6687,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3759,Z7343,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7450,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5177 u106 106) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z6042,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6728,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z232 65),(R Z4256 u86 86),Z7698,(R u65 Z232 65)⟩,⟨Z1037,(R Z5323 u86 86),Z1037,Z1037⟩,⟨Z2019,Z6190,Z2019,Z2019⟩,⟨(R u127 Z3063 127),Z6908,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4532,Z7811,(R u65 Z434 65)⟩,⟨Z1297,(R Z5521 u90 90),Z1297,Z1297⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u63 Z3270 63),Z7072,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4806 u106 106),Z694,Z694⟩,⟨Z1505,(R Z5834 u126 126),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6582,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3614,(R Z7227 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7577 u92 92),(R u1 Z42 1)⟩,⟨Z922,(R Z5206 u86 86),Z922,Z922⟩,⟨(R u36 Z1831 36),Z6082,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2852 127),Z6768,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4308 u86 86),Z7735,(R u102 Z277 102)⟩,⟨(R u24 Z1088 24),(R (R Z5356 u86 86) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u120 Z2064 120),Z6230,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3118,Z6943,Z3118,Z3118⟩⟩,⟨⟨Z484,(R Z4653 u106 106),Z7841,Z484⟩,⟨Z1345,(R Z5573 u90 90),Z1345,Z1345⟩,⟨Z2243,(R Z6474 u92 92),Z2243,Z2243⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩,⟨⟨Z720,Z4853,Z720,Z720⟩,⟨(R (R Z1547 u86 86) u90 90),Z5864,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2502,Z6618,Z2502,Z2502⟩,⟨Z3670,Z7248,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R Z7639 u92 92),(R u1 Z91 1)⟩,⟨Z967,(R Z5230 u90 90),Z967,Z967⟩,⟨(R Z1896 u38 38),Z6120,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6836,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4362,Z7758,(R u79 Z334 79)⟩,⟨(R u24 Z1187 24),(R (R Z5398 u86 86) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2108,Z6272,Z2108,Z2108⟩,⟨(R Z3198 u54 54),Z6992,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u76 Z593 76),Z4716,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1401,Z5643,Z1401,Z1401⟩,⟨Z2300,Z6524,Z2300,Z2300⟩,⟨Z3460,Z7153,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R Z5057 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u24 Z1623 24),(R Z5982 u92 92),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2537 113),Z6659,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3719,Z7278,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4188 u126 126),(R Z7662 u92 92),(R u36 Z160 36)⟩,⟨(R u24 Z987 24),Z5287,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6150,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6866,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨Z383,(R Z4444 u106 106),Z7782,Z383⟩,⟨Z1274,(R (R Z5430 u90 90) u126 126),Z1274,Z1274⟩,⟨Z2143,Z6336,Z2143,Z2143⟩,⟨(R u127 Z3250 127),Z7028,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4784 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5748,Z1481,Z1481⟩,⟨Z2352,Z6552,Z2352,Z2352⟩,⟨Z3553,Z7189,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5108 u90 90) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1726 36),Z6011,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2621 113),Z6692,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3763,Z7357,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7391,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5127,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1770 36),Z6018,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4204,(R Z7673 u92 92),(R u76 Z181 76)⟩,⟨Z1000,Z5299,Z1000,Z1000⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6160,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u63 Z3024 63),Z6878,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4470,Z7790,(R Z400 u88 88)⟩,⟨(R Z1285 u90 90),Z5456,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2148,Z6407,Z2148,Z2148⟩,⟨(R u127 Z3256 127),(R Z7041 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4791 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R Z5819 u106 106),Z1493,Z1493⟩,⟨Z2361,Z6558,Z2361,Z2361⟩,⟨Z3566,Z7195,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7469,(R u65 Z30 65)⟩,⟨Z882,(R Z5189 u126 126),Z882,Z882⟩,⟨(R u36 Z1820 36),Z6058,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2719 49),Z6745,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,(R Z4270 u86 86),Z7714,Z244⟩,⟨(R (R Z1071 u86 86) u117 117),(R (R Z5329 u86 86) u90 90),(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨Z2028,Z6198,Z2028,Z2028⟩,⟨Z3091,Z6913,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),Z4548,Z7822,(R u65 Z447 65)⟩,⟨Z1302,(R Z5536 u90 90),Z1302,Z1302⟩,⟨Z2214,Z6446,Z2214,Z2214⟩,⟨(R u127 Z3297 127),Z7102,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z704,(R Z4813 u90 90),Z704,Z704⟩,⟨Z1511,(R Z5843 u106 106),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6590,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3620,(R Z7235 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u86 86),Z7604,(R u65 Z63 65)⟩,⟨Z941,Z5214,Z941,Z941⟩,⟨(R u36 Z1836 36),Z6090,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6790,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4322,Z7741,(R u102 Z291 102)⟩,⟨Z1142,(R Z5367 u86 86),Z1142,Z1142⟩,⟨(R u120 Z2076 120),(R Z6246 u92 92),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3123 u92 92),(R Z6975 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z512,(R Z4660 u106 106),Z512,Z512⟩,⟨Z1381,(R (R Z5586 u90 90) u126 126),Z1381,Z1381⟩,⟨(R u36 Z2250 36),(R Z6492 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3395,Z7136,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4878,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z5935,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2510 49),Z6634,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3686,Z7254,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4136 u90 90),(R Z7646 u92 92),(R u65 Z115 65)⟩,⟨Z974,Z5245,Z974,Z974⟩,⟨(R u102 Z1951 102),Z6131,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2961,Z6844,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),(R Z4376 u90 90),Z7765,(R u79 Z344 79)⟩,⟨(R u24 Z1196 24),(R Z5406 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2130 u106 106),Z6284,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3233 63),Z6998,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4757,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1412,Z5694,Z1412,Z1412⟩,⟨Z2319,Z6538,Z2319,Z2319⟩,⟨Z3491,Z7159,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R Z5075 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5991,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3737,Z7287,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7437,(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z5144,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1774 36),Z6028,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),(R Z4228 u106 106),(R Z7682 u92 92),(R u1 Z200 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5313 u86 86) u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1980,Z6170,Z1980,Z1980⟩,⟨(R u127 Z3049 127),Z6886,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4492,Z7799,(R Z405 u88 88)⟩,⟨Z1290,Z5462,Z1290,Z1290⟩,⟨Z2153,Z6412,Z2153,Z2153⟩,⟨(R u127 Z3260 127),Z7046,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4795 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z5824,Z1497,Z1497⟩,⟨(R Z2373 u38 38),Z6567,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3582,Z7201,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7480,Z35⟩,⟨Z888,(R Z5196 u86 86),Z888,Z888⟩,⟨(R u36 Z1824 36),Z6064,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2823 63),(R Z6752 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z261,(R (R Z4288 u86 86) u106 106),Z7723,Z261⟩,⟨(R u24 Z1077 24),(R (R Z5338 u86 86) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2037 36),Z6208,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3096,Z6927,Z3096,Z3096⟩⟩,⟨⟨Z455,Z4628,Z7829,Z455⟩,⟨Z1306,(R (R Z5559 u90 90) u106 106),Z1306,Z1306⟩,⟨Z2229,(R Z6455 u92 92),Z2229,Z2229⟩,⟨Z3317,(R Z7111 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z4824 u90 90),Z711,Z711⟩,⟨Z1515,(R (R Z5849 u106 106) u126 126),Z1515,Z1515⟩,⟨Z2475,Z6599,Z2475,Z2475⟩,⟨Z3639,Z7240,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,Z7623,(R u65 Z67 65)⟩,⟨Z951,Z5220,Z951,Z951⟩,⟨(R u36 Z1844 36),Z6100,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2920 49),(R Z6823 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4342 u106 106),Z7749,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z5372 u86 86) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2090,Z6255,Z2090,Z2090⟩,⟨(R u63 Z3136 63),Z6983,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4680,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1390 u92 92),Z5606,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2259 36),Z6504,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3418,Z7141,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R Z4885 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5956,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6640,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3701,Z7262,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R Z7651 u92 92),(R u65 Z126 65)⟩,⟨Z979,Z5262,Z979,Z979⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6136,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2977,Z6850,Z2977,Z2977⟩⟩,⟨⟨(R u24 Z356 24),(R Z4400 u90 90),Z7772,(R u24 Z356 24)⟩,⟨Z1247,(R (R Z5414 u86 86) u126 126),Z1247,Z1247⟩,⟨Z2135,(R Z6304 u92 92),Z2135,Z2135⟩,⟨(R u63 Z3238 63),Z7006,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4771,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1420 u12 12),(R Z5734 u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2343,Z6544,Z2343,Z2343⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R Z5083 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6680,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3746,(R Z7336 u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,Z7444,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z6036,Z1808,Z1808⟩,⟨(R Z2669 u56 56),Z6722,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4248,Z7693,(R u65 Z225 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5319 u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2002,Z6184,Z2002,Z2002⟩,⟨(R u127 Z3057 127),(R Z6905 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4512 u126 126),Z7804,(R u1 Z421 1)⟩,⟨Z1294,(R Z5510 u90 90),Z1294,Z1294⟩,⟨Z2158,Z6424,Z2158,Z2158⟩,⟨(R u63 Z3265 63),Z7050,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨Z1502,Z5830,Z1502,Z1502⟩,⟨(R u102 Z2389 102),Z6576,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3593,Z7220,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7568 u92 92),(R u1 Z39 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5202 u86 86),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u36 Z1828 36),Z6074,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6757,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4298 u86 86),Z7731,(R Z272 u38 38)⟩,⟨Z1082,(R Z5348 u86 86),Z1082,Z1082⟩,⟨(R u102 Z2058 102),Z6220,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3109,Z6937,Z3109,Z3109⟩⟩,⟨⟨(R Z480 u12 12),Z4644,Z7836,(R Z480 u12 12)⟩,⟨Z1341,(R (R Z5567 u90 90) u106 106),Z1341,Z1341⟩,⟨Z2240,(R Z6464 u92 92),Z2240,Z2240⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩,⟨⟨Z717,Z4838,Z717,Z717⟩,⟨Z1519,(R Z5856 u126 126),Z1519,Z1519⟩,⟨Z2479,Z6610,Z2479,Z2479⟩,⟨Z3661,Z7244,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4024 u106 106),(R Z7634 u92 92),(R u65 Z71 65)⟩,⟨Z964,(R Z5227 u90 90),Z964,Z964⟩,⟨(R Z1892 u38 38),Z6108,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),Z6829,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4352,Z7754,(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),(R Z5395 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2104,Z6264,Z2104,Z2104⟩,⟨(R u127 Z3166 127),Z6987,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1396,(R Z5634 u106 106),Z1396,Z1396⟩,⟨(R u76 Z2287 76),Z6514,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3455,Z7147,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5964,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6652,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3710,Z7274,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,(R Z7656 u92 92),(R u65 Z130 65)⟩,⟨Z984,(R Z5267 u126 126),Z984,Z984⟩,⟨(R u102 Z1961 102),Z6146,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2989,Z6855,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4420 u90 90) u126 126),Z7778,(R u24 Z372 24)⟩,⟨Z1260,(R Z5420 u90 90),Z1260,Z1260⟩,⟨Z2140,Z6322,Z2140,Z2140⟩,⟨(R u63 Z3247 63),Z7022,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨Z1470,(R Z5742 u126 126),Z1470,Z1470⟩,⟨Z2348,Z6549,Z2348,Z2348⟩,⟨Z3517,Z7181,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),Z5091,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6004,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2606 49),Z6688,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3760,Z7344,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7454,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5178,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2691 120),Z6738,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4258 u86 86) u90 90),Z7700,(R u65 Z233 65)⟩,⟨Z1044,(R Z5325 u86 86),Z1044,Z1044⟩,⟨Z2022,Z6192,Z2022,Z2022⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4534,Z7812,(R u65 Z437 65)⟩,⟨Z1298,(R (R Z5525 u90 90) u106 106),Z1298,Z1298⟩,⟨Z2191,Z6432,Z2191,Z2191⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,Z4807,Z695,Z695⟩,⟨Z1506,(R Z5837 u126 126),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6583,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3615,(R Z7228 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,Z7581,(R u1 Z43 1)⟩,⟨Z934,(R (R Z5207 u86 86) u126 126),Z934,Z934⟩,⟨(R u36 Z1832 36),Z6084,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6776,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4312 u86 86) u126 126),Z7736,(R u102 Z282 102)⟩,⟨(R u24 Z1090 24),(R Z5361 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u120 Z2066 120),Z6231,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3119 u92 92),Z6945,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4654 u106 106),Z7843,(R Z485 u12 12)⟩,⟨Z1351,(R Z5577 u90 90),Z1351,Z1351⟩,⟨(R u36 Z2244 36),(R Z6476 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩,⟨⟨Z721,Z4854,Z721,Z721⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5865 u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨Z2503,Z6620,Z2503,Z2503⟩,⟨Z3680,Z7250,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R Z7640 u92 92),(R u1 Z92 1)⟩,⟨Z969,(R Z5231 u90 90),Z969,Z969⟩,⟨Z1897,(R Z6124 u92 92),Z1897,Z1897⟩,⟨(R u113 Z2953 113),Z6839,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4364,Z7759,(R u79 Z335 79)⟩,⟨(R u24 Z1188 24),(R (R Z5399 u86 86) u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2109,Z6274,Z2109,Z2109⟩,⟨(R Z3199 u54 54),Z6993,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4718 u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1403,Z5648,Z1403,Z1403⟩,⟨Z2301,Z6532,Z2301,Z2301⟩,⟨Z3465,Z7154,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z5058,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u24 Z1624 24),(R Z5984 u92 92),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2538 113),Z6660,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3721,Z7279,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4190 u86 86),(R Z7668 u92 92),(R Z162 u12 12)⟩,⟨(R u24 Z988 24),Z5288,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1965 102),Z6152,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z6870,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z386,Z4448,Z7783,Z386⟩,⟨Z1277,Z5432,Z1277,Z1277⟩,⟨Z2144,Z6338,Z2144,Z2144⟩,⟨(R u127 Z3251 127),Z7030,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4785 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,(R Z5749 u126 126),Z1482,Z1482⟩,⟨Z2354,Z6553,Z2354,Z2354⟩,⟨Z3555,(R Z7190 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z786 79),(R Z5110 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1727 36),Z6012,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2622 113),Z6697,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3764,Z7378,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7423 u92 92),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z5137 u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1771 36),Z6019,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4208,(R Z7677 u92 92),(R u76 Z184 76)⟩,⟨Z1006,Z5301,Z1006,Z1006⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6166,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u63 Z3025 63),Z6880,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4472,Z7791,(R Z402 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5457 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2150,Z6408,Z2150,Z2150⟩,⟨(R u127 Z3257 127),Z7042,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4792 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R Z5821 u106 106),Z1494,Z1494⟩,⟨Z2364,Z6559,Z2364,Z2364⟩,⟨Z3572,Z7196,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7471,(R u65 Z31 65)⟩,⟨Z885,(R Z5193 u86 86),Z885,Z885⟩,⟨(R u36 Z1821 36),Z6059,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2724 u54 54),Z6747,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z247,(R Z4272 u86 86),Z7715,Z247⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5332 u86 86) u90 90),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨Z3092,Z6914,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R Z4550 u126 126),Z7823,(R u65 Z449 65)⟩,⟨Z1303,(R Z5538 u90 90),Z1303,Z1303⟩,⟨Z2217,Z6448,Z2217,Z2217⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7106,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z705,(R Z4815 u90 90),Z705,Z705⟩,⟨Z1512,(R Z5845 u106 106),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6591,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3632,(R Z7237 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3988 u86 86),Z7613,(R u65 Z64 65)⟩,⟨Z948,(R Z5215 u106 106),Z948,Z948⟩,⟨(R u36 Z1837 36),Z6092,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u120 (R u118 Z2899 118) 120),(R Z6819 u92 92),(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R Z294 u86 86),Z4326,Z7743,(R Z294 u86 86)⟩,⟨Z1167,(R Z5368 u86 86),Z1167,Z1167⟩,⟨Z2083,(R Z6248 u92 92),Z2083,Z2083⟩,⟨Z3124,(R Z6977 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4668 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,(R Z5591 u106 106),Z1382,Z1382⟩,⟨(R u36 Z2253 36),Z6494,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3412,Z7138,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),Z4879,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5939,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6636,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3690,Z7258,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R Z7647 u92 92),(R u65 Z116 65)⟩,⟨(R u24 Z975 24),Z5247,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6132,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2965,Z6845,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R Z4380 u90 90),Z7767,(R u79 Z346 79)⟩,⟨(R u24 Z1199 24),(R Z5408 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2131 u106 106),Z6290,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3234 63),Z7002,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4768 u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1415 u12 12),Z5728,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2326,Z6539,Z2326,Z2326⟩,⟨Z3493,Z7162,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R Z5077 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,Z5992,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6674,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3739,Z7302,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7440,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5147 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2647,(R Z6719 u92 92),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z4232,Z7688,(R u1 Z201 1)⟩,⟨(R Z1019 u88 88),(R Z5314 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1989,Z6172,Z1989,Z1989⟩,⟨(R u127 Z3050 127),Z6891,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4496,Z7800,Z406⟩,⟨Z1291,(R Z5463 u126 126),Z1291,Z1291⟩,⟨Z2154,Z6414,Z2154,Z2154⟩,⟨(R u127 Z3261 127),Z7047,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4797 u86 86),Z669,Z669⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨(R u102 Z2376 102),Z6568,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3585,(R Z7215 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7483,(R u1 Z36 1)⟩,⟨Z889,(R Z5197 u86 86),Z889,Z889⟩,⟨(R u36 Z1825 36),Z6066,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2826 63),Z6753,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4290 u86 86),Z7724,(R Z269 u38 38)⟩,⟨(R u24 Z1078 24),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2039,Z6212,Z2039,Z2039⟩,⟨Z3097,(R Z6934 u92 92),Z3097,Z3097⟩⟩,⟨⟨Z459,Z4632,Z7831,Z459⟩,⟨Z1307,(R Z5560 u90 90),Z1307,Z1307⟩,⟨Z2236,(R Z6456 u92 92),Z2236,Z2236⟩,⟨Z3318,(R Z7112 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z714,(R (R Z4825 u90 90) u126 126),Z714,Z714⟩,⟨Z1516,(R (R Z5852 u106 106) u126 126),Z1516,Z1516⟩,⟨Z2476,Z6600,Z2476,Z2476⟩,⟨Z3641,Z7241,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,Z7626,(R u65 Z68 65)⟩,⟨Z952,(R Z5221 u126 126),Z952,Z952⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z6824 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4344 u106 106),Z7750,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R Z5390 u86 86) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2093,Z6256,Z2093,Z2093⟩,⟨(R u63 Z3140 63),Z6984,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4688,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1392 u92 92),(R Z5607 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z6506,Z2274,Z2274⟩,⟨Z3420,Z7142,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4888 u106 106) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5959,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),Z6642,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3703,Z7264,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R Z7653 u92 92),(R u65 Z127 65)⟩,⟨(R u24 Z981 24),Z5263,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1957 102),Z6140,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2978,Z6851,Z2978,Z2978⟩⟩,⟨⟨(R u24 Z365 24),(R Z4404 u90 90),Z7775,(R u24 Z365 24)⟩,⟨Z1256,(R (R Z5417 u86 86) u126 126),Z1256,Z1256⟩,⟨Z2137,Z6306,Z2137,Z2137⟩,⟨(R u63 Z3239 63),Z7017,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4773,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1447,(R Z5736 u106 106),Z1447,Z1447⟩,⟨Z2344,Z6546,Z2344,Z2344⟩,⟨Z3500,Z7169,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),(R Z5084 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5999,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6685,Z2594,Z2594⟩,⟨Z3756,(R Z7338 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7446,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,Z6038,Z1809,Z1809⟩,⟨(R u120 Z2678 120),Z6726,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4252 u126 126),Z7694,(R u65 Z226 65)⟩,⟨Z1023,(R (R Z5320 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2015,(R Z6186 u92 92),Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z6906,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4524,Z7807,(R u1 Z424 1)⟩,⟨Z1295,(R (R Z5514 u90 90) u106 106),Z1295,Z1295⟩,⟨Z2159,Z6426,Z2159,Z2159⟩,⟨(R u63 Z3267 63),Z7052,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,Z4802,Z690,Z690⟩,⟨Z1503,(R Z5831 u126 126),Z1503,Z1503⟩,⟨(R (R Z2397 u106 106) u126 126),Z6578,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3595,Z7222,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7571 u92 92),(R u1 Z40 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5203 u86 86),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u36 Z1829 36),Z6076,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u127 Z2849 127),Z6761,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4300 u86 86),Z7733,(R Z273 u38 38)⟩,⟨Z1084,(R Z5350 u86 86),Z1084,Z1084⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6222,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3111,Z6939,Z3111,Z3111⟩⟩,⟨⟨(R Z481 u12 12),(R Z4648 u126 126),Z7837,(R Z481 u12 12)⟩,⟨Z1343,(R (R Z5568 u90 90) u106 106),Z1343,Z1343⟩,⟨Z2241,(R Z6468 u92 92),Z2241,Z2241⟩,⟨Z3327,Z7128,Z3327,Z3327⟩⟩,⟨⟨Z718,Z4851,Z718,Z718⟩,⟨Z1520,Z5858,Z1520,Z1520⟩,⟨Z2491,Z6612,Z2491,Z2491⟩,⟨Z3665,Z7245,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z4028,(R Z7636 u92 92),Z87⟩,⟨Z965,(R (R Z5228 u90 90) u106 106),Z965,Z965⟩,⟨(R Z1893 u38 38),Z6110,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),Z6830,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4354,Z7755,(R u79 Z328 79)⟩,⟨(R u24 Z1184 24),(R (R Z5396 u86 86) u126 126),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2105,Z6268,Z2105,Z2105⟩,⟨(R (R Z3175 u117 117) u126 126),Z6988,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4704,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,(R Z5636 u106 106),Z1398,Z1398⟩,⟨(R (R Z2289 u100 100) u106 106),Z6516,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z4897 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6654,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z139,Z4176,(R Z7657 u92 92),Z139⟩,⟨Z985,(R Z5285 u106 106),Z985,Z985⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6147,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z2990,Z6864,Z2990,Z2990⟩⟩,⟨⟨Z375,Z4426,Z7779,Z375⟩,⟨Z1261,(R (R Z5424 u90 90) u106 106),Z1261,Z1261⟩,⟨Z2141,Z6326,Z2141,Z2141⟩,⟨(R u127 Z3248 127),Z7026,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4782,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5743,Z1471,Z1471⟩,⟨Z2349,Z6550,Z2349,Z2349⟩,⟨Z3519,Z7183,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z767 15),(R Z5103 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6007,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6690,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3761,Z7348,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,Z7456,(R u65 Z27 65)⟩,⟨Z864,Z5179,Z864,Z864⟩,⟨(R Z1815 u100 100),Z6052,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6739,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4260 u86 86) u90 90),Z7702,(R u65 Z237 65)⟩,⟨Z1046,(R (R Z5326 u86 86) u126 126),Z1046,Z1046⟩,⟨Z2024,Z6194,Z2024,Z2024⟩,⟨Z3085,Z6910,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4536,Z7814,(R u65 Z440 65)⟩,⟨Z1299,(R (R Z5531 u90 90) u126 126),Z1299,Z1299⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨(R u63 Z3274 63),Z7096,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,Z4809,Z696,Z696⟩,⟨Z1507,(R Z5838 u106 106),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6584,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3616,(R Z7229 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3946 u106 106),Z7584,(R u1 Z44 1)⟩,⟨Z938,(R Z5208 u90 90),Z938,Z938⟩,⟨(R u36 Z1833 36),Z6086,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6782,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨Z284,(R Z4314 u90 90),Z7737,Z284⟩,⟨Z1093,(R (R Z5362 u86 86) u126 126),Z1093,Z1093⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6232,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R Z3120 u92 92),Z6960,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4656 u106 106),Z7845,(R u76 Z486 76)⟩,⟨Z1356,(R (R Z5580 u90 90) u126 126),Z1356,Z1356⟩,⟨Z2245,(R Z6482 u92 92),Z2245,Z2245⟩,⟨Z3376,Z7132,Z3376,Z3376⟩⟩,⟨⟨Z722,Z4855,Z722,Z722⟩,⟨(R (R Z1549 u90 90) u126 126),Z5902,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2504,Z6628,Z2504,Z2504⟩,⟨Z3682,Z7251,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4044,(R Z7642 u92 92),(R u1 Z101 1)⟩,⟨Z970,(R Z5233 u90 90),Z970,Z970⟩,⟨(R u102 Z1899 102),Z6126,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2955 113),Z6841,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4366 u126 126),Z7760,(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R (R Z5401 u86 86) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2121,Z6276,Z2121,Z2121⟩,⟨Z3200,Z6994,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z600 76),(R Z4720 u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1405,(R Z5656 u106 106),Z1405,Z1405⟩,⟨Z2312,Z6534,Z2312,Z2312⟩,⟨Z3467,Z7155,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z5062,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨(R u113 Z2539 113),Z6664,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3722,Z7283,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4192 u86 86),(R Z7669 u92 92),(R u76 Z172 76)⟩,⟨(R u24 Z989 24),(R Z5292 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6155,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),Z6873,(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126)⟩⟩,⟨⟨Z390,Z4456,Z7786,Z390⟩,⟨Z1280,(R Z5436 u106 106),Z1280,Z1280⟩,⟨Z2145,Z6346,Z2145,Z2145⟩,⟨(R u127 Z3252 127),Z7031,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4786 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1483,(R Z5752 u126 126),Z1483,Z1483⟩,⟨Z2355,Z6554,Z2355,Z2355⟩,⟨Z3559,Z7191,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z787 79),(R Z5111 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),Z6014,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),Z6699,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3765,Z7380,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3794,Z7434,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R Z5141 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1772 36),Z6020,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4210,(R Z7678 u92 92),(R Z190 u100 100)⟩,⟨Z1012,Z5303,Z1012,Z1012⟩,⟨(R u102 Z1972 102),Z6167,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3037 63),Z6882,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4484,Z7793,(R Z403 u88 88)⟩,⟨Z1287,Z5458,Z1287,Z1287⟩,⟨Z2151,Z6410,Z2151,Z2151⟩,⟨(R u127 Z3258 127),Z7043,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4793 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5822 u106 106) u126 126),Z1495,Z1495⟩,⟨Z2367,Z6560,Z2367,Z2367⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7474,(R u65 Z32 65)⟩,⟨Z886,(R (R Z5194 u86 86) u90 90),Z886,Z886⟩,⟨(R u36 Z1822 36),Z6062,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2806,Z6748,Z2806,Z2806⟩⟩,⟨⟨Z249,(R Z4282 u86 86),Z7717,Z249⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R (R Z5333 u86 86) u90 90) u106 106),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2030,Z6204,Z2030,Z2030⟩,⟨Z3094,Z6916,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R Z4552 u126 126),Z7824,(R u65 Z450 65)⟩,⟨Z1304,(R Z5540 u90 90),Z1304,Z1304⟩,⟨Z2223,(R Z6452 u92 92),Z2223,Z2223⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7107 u92 92),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z708,(R Z4818 u90 90),Z708,Z708⟩,⟨Z1513,(R (R Z5846 u106 106) u126 126),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6592,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3635,Z7238,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,Z7617,(R u65 Z65 65)⟩,⟨Z949,Z5216,Z949,Z949⟩,⟨(R u36 Z1838 36),Z6098,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u120 (R Z2910 u88 88) 120),(R Z6820 u92 92),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z300,Z4328,Z7744,Z300⟩,⟨Z1168,(R Z5369 u86 86),Z1168,Z1168⟩,⟨Z2084,Z6250,Z2084,Z2084⟩,⟨(R u63 Z3127 63),(R Z6979 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4672 u106 106) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1388 u92 92),(R Z5601 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2254,Z6496,Z2254,Z2254⟩,⟨Z3415,Z7139,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z731 15),(R Z4882 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5954,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6637,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3697,Z7260,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R Z7648 u92 92),(R u65 Z117 65)⟩,⟨(R u24 Z976 24),Z5260,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1954 102),Z6134,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2966,Z6847,Z2966,Z2966⟩⟩,⟨⟨Z349,(R Z4392 u90 90),Z7769,Z349⟩,⟨Z1235,(R (R Z5411 u86 86) u126 126),Z1235,Z1235⟩,⟨(R Z2133 u106 106),Z6292,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3235 63),Z7004,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4769,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1416,(R Z5731 u126 126),Z1416,Z1416⟩,⟨Z2338,Z6540,Z2338,Z2338⟩,⟨Z3495,Z7163,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5081 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5994,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6676,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3741,(R Z7333 u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,Z7441,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5167,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,Z6032,Z1783,Z1783⟩,⟨(R u36 Z2655 36),Z6720,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z213 1),Z4236,Z7690,(R u1 Z213 1)⟩,⟨(R Z1020 u92 92),(R Z5315 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1993,Z6174,Z1993,Z1993⟩,⟨(R u127 Z3051 127),Z6902,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4500,Z7802,(R u1 Z414 1)⟩,⟨Z1292,Z5499,Z1292,Z1292⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨(R u127 Z3263 127),Z7048,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z4798 u86 86) u126 126),Z671,Z671⟩,⟨Z1500,(R Z5827 u126 126),Z1500,Z1500⟩,⟨Z2378,Z6572,Z2378,Z2378⟩,⟨Z3589,Z7216,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7485,(R u1 Z37 1)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z5200 u86 86),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R u36 Z1826 36),Z6068,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6754,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4292 u86 86),Z7726,(R Z270 u38 38)⟩,⟨(R u24 Z1079 24),(R Z5341 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2048 36),Z6214,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3105,Z6935,Z3105,Z3105⟩⟩,⟨⟨Z466,Z4634,Z7833,Z466⟩,⟨Z1308,(R Z5562 u90 90),Z1308,Z1308⟩,⟨Z2237,(R Z6458 u92 92),Z2237,Z2237⟩,⟨Z3320,(R Z7113 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4827,Z715,Z715⟩,⟨Z1517,Z5853,Z1517,Z1517⟩,⟨Z2477,Z6604,Z2477,Z2477⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,Z7629,(R u65 Z69 65)⟩,⟨Z960,(R Z5222 u90 90),Z960,Z960⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u49 Z2932 49),(R Z6826 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4348,Z7751,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R Z5391 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,Z6258,Z2095,Z2095⟩,⟨(R u127 Z3162 127),Z6985,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4692 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z5628,Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z6508,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3451,Z7144,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5960,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),Z6644,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3706,Z7267,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4164 u106 106),(R Z7654 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z982 24),Z5264,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6142,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2981,Z6852,Z2981,Z2981⟩⟩,⟨⟨Z366,(R Z4406 u90 90),Z7776,Z366⟩,⟨Z1257,(R Z5418 u90 90),Z1257,Z1257⟩,⟨Z2138,Z6310,Z2138,Z2138⟩,⟨(R u63 Z3241 63),Z7018,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4776,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1452,(R (R Z5737 u106 106) u126 126),Z1452,Z1452⟩,⟨Z2345,Z6547,Z2345,Z2345⟩,⟨Z3503,Z7171,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z761 15),(R Z5086 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6686,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3758,(R Z7340 u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z7448,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z6040,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u120 Z2680 120),Z6727,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u86 86),Z7696,(R u65 Z227 65)⟩,⟨Z1025,(R Z5321 u86 86),Z1025,Z1025⟩,⟨Z2016,(R Z6188 u92 92),Z2016,Z2016⟩,⟨(R u127 Z3062 127),Z6907,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4528 u106 106),Z7808,(R u1 Z426 1)⟩,⟨Z1296,(R Z5517 u90 90),Z1296,Z1296⟩,⟨Z2162,Z6428,Z2162,Z2162⟩,⟨(R u63 Z3268 63),Z7063,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,Z4805,Z691,Z691⟩,⟨Z1504,Z5833,Z1504,Z1504⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3613,Z7226,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z7573 u92 92),(R u1 Z41 1)⟩,⟨Z917,(R Z5204 u86 86),Z917,Z917⟩,⟨(R u36 Z1830 36),Z6078,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2850 127),(R Z6767 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R Z4306 u86 86),Z7734,Z275⟩,⟨(R u24 Z1087 24),(R Z5352 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2060 102),Z6224,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3114,Z6941,Z3114,Z3114⟩⟩,⟨⟨(R Z483 u12 12),(R Z4652 u106 106),Z7839,(R Z483 u12 12)⟩,⟨Z1344,(R (R (R Z5571 u90 90) u106 106) u126 126),Z1344,Z1344⟩,⟨Z2242,(R Z6472 u92 92),Z2242,Z2242⟩,⟨Z3357,Z7129,Z3357,Z3357⟩⟩,⟨⟨Z719,(R Z4852 u106 106),Z719,Z719⟩,⟨Z1529,(R Z5859 u126 126),Z1529,Z1529⟩,⟨Z2501,Z6616,Z2501,Z2501⟩,⟨Z3666,Z7247,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z4032,(R Z7638 u92 92),Z88⟩,⟨Z966,(R Z5229 u90 90),Z966,Z966⟩,⟨(R Z1894 u38 38),Z6118,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z6832,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4356,Z7756,(R u79 Z331 79)⟩,⟨(R u24 Z1185 24),(R (R Z5397 u86 86) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2107,Z6270,Z2107,Z2107⟩,⟨Z3196,Z6989,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R Z4708 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1399,Z5639,Z1399,Z1399⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨Z3458,Z7152,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R Z4900 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u24 Z1617 24),Z5968,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2533 113),Z6656,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3718,Z7277,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4184,(R Z7659 u92 92),Z141⟩,⟨Z986,Z5286,Z986,Z986⟩,⟨(R u102 Z1963 102),Z6148,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),Z6865,(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩⟩,⟨⟨Z380,Z4428,Z7781,Z380⟩,⟨Z1273,(R Z5429 u90 90),Z1273,Z1273⟩,⟨Z2142,Z6330,Z2142,Z2142⟩,⟨(R u127 Z3249 127),Z7027,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4783 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5746 u126 126),Z1478,Z1478⟩,⟨Z2351,Z6551,Z2351,Z2351⟩,⟨Z3525,Z7185,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R Z5104 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6691,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3762,Z7349,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,Z7457,(R u65 Z28 65)⟩,⟨Z875,Z5183,Z875,Z875⟩,⟨Z1817,(R Z6054 u92 92),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6742,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4262 u86 86),Z7707,(R u65 Z238 65)⟩,⟨Z1048,(R (R Z5327 u86 86) u90 90),Z1048,Z1048⟩,⟨Z2025,Z6195,Z2025,Z2025⟩,⟨Z3086,Z6911,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4538,Z7818,(R u65 Z441 65)⟩,⟨Z1300,(R Z5534 u90 90),Z1300,Z1300⟩,⟨Z2211,Z6438,Z2211,Z2211⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7098,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z697,Z4811,Z697,Z697⟩,⟨Z1509,(R Z5839 u106 106),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6586,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3618,(R Z7231 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,Z7587,(R u1 Z45 1)⟩,⟨Z939,Z5210,Z939,Z939⟩,⟨(R u36 Z1834 36),Z6087,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 Z2891 120),Z6783,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u102 Z286 102),Z4318,Z7738,(R u102 Z286 102)⟩,⟨Z1129,(R Z5365 u86 86),Z1129,Z1129⟩,⟨(R u102 Z2071 102),Z6242,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3121 u92 92),(R Z6971 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4657 u106 106),Z7847,(R u76 Z496 76)⟩,⟨Z1364,(R Z5582 u90 90),Z1364,Z1364⟩,⟨(R u36 Z2247 36),(R Z6484 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3378,Z7133,Z3378,Z3378⟩⟩,⟨⟨Z723,Z4857,Z723,Z723⟩,⟨(R (R Z1550 u86 86) u126 126),Z5911,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2505,Z6632,Z2505,Z2505⟩,⟨Z3683,Z7252,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4048 u126 126),(R Z7643 u92 92),(R u1 Z103 1)⟩,⟨(R u24 Z971 24),(R (R Z5234 u90 90) u126 126),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1901 102),Z6127,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4368 u126 126),Z7762,(R u79 Z341 79)⟩,⟨(R u24 Z1193 24),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2122,Z6280,Z2122,Z2122⟩,⟨(R Z3201 u54 54),Z6996,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4732 u126 126),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1407,(R Z5662 u126 126),Z1407,Z1407⟩,⟨Z2313,Z6535,Z2313,Z2313⟩,⟨Z3488,Z7157,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R Z5073 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5987,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6670,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3733,Z7284,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4194,(R Z7670 u92 92),(R u76 Z175 76)⟩,⟨Z990,(R Z5294 u106 106),Z990,Z990⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6156,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),Z6874,(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126)⟩⟩,⟨⟨Z392,Z4464,Z7787,Z392⟩,⟨(R Z1282 u90 90),Z5441,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2146,(R Z6404 u92 92),Z2146,Z2146⟩,⟨(R u127 Z3253 127),Z7038,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4787 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,(R Z5817 u106 106),Z1490,Z1490⟩,⟨Z2358,Z6555,Z2358,Z2358⟩,⟨Z3560,Z7192,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z788 79),(R Z5113 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6015,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2624 113),Z6700,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3771,Z7383,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28375 ok28375)
