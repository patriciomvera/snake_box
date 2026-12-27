import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s38970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 122608835002438) (lf 57349)) (node (lf 221199) (lf 1116999921649516590) (lf 1044938474622779428) (lf 221199)) (node (lf 532543) (lf 83569326686232) (lf 532543) (lf 532543)) (node (lf 13282196226605860028488) (lf 7896134317226884448332) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9740205138888510980100) (lf 3293515) (lf 6936741458422261956616) (lf 9740205138888510980100)) (node (lf 1400875) (lf 113260637044800) (lf 1044932977064706098) (lf 1400875)) (node (lf 58829979623499) (lf 1080949679992602652) (lf 58829979623499) (lf 58829979623499)) (node (lf 70926084186217) (lf 122604673974280) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3424633) (lf 747674511742386188) (lf 9731956871)) (node (lf 100617462112403) (lf 136350381572192) (lf 1062960570519355466) (lf 100617462112403)) (node (lf 131955221430416) (lf 9297978767246163886132) (lf 131955221430416) (lf 131955221430416)) (node (lf 13872496543863466164280) (lf 129755190755348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 878300893584719896) (lf 1062947375842476052) (lf 14429905047)) (node (lf 66524816023605) (lf 7600959357463881646096) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088922144) (lf 102261024358458) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 105015306387506) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3326247) (lf 14966227026) (lf 1335431)) (node (lf 1237135) (lf 981891933230809140) (lf 127551134302244) (lf 1237135)) (node (lf 680003) (lf 927825092565123096) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 9150666037728258162766) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3342675) (lf 8560136001704948105224) (lf 2885787659)) (node (lf 4093992973) (lf 136352529055808) (lf 1044936275599589432) (lf 4093992973)) (node (lf 8634058123378647646346) (lf 1116978477548699676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 860280996711710732) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 3441023) (lf 7305739392490930634764) (lf 9731956877)) (node (lf 33538661834773) (lf 8043465042451602014224) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 900818887963639860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255332443) (lf 6375899172) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805780617) (lf 1080971123154092056) (lf 5503483924) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 9298275985030361579536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 927851479636181056) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 1044957721445335096) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 630578719186059272) (lf 4630683653)) (node (lf 10805780625) (lf 981891933365026870) (lf 8560199068592405823526) (lf 10805780625)) (node (lf 98531217821735768226848834) (lf 7527055294175667142684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389501029) (lf 122606687084582) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1062924286635638792) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 112156629106723) (lf 909830483788464188) (lf 11142112669538808283150)) (node (lf 13758980237) (lf 837765192497971246) (lf 13758980237) (lf 13758980237)) (node (lf 112434676557187077582389300) (lf 1044940126306500620) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422773267) (lf 138549404860483) (lf 8707754992490189996044) (lf 3422773267)) (node (lf 103366442524850) (lf 7379481334988652527632) (lf 103366442524850) (lf 103366442524850)) (node (lf 67626072694859) (lf 1116991671688233012) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 12818743332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 918823944650850332) (lf 801731996492808228) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 7379481339386699038744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 1080977167783411776) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 108864469516356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 765686706262540296) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 981886984287633466) (lf 891806189405896746) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 7527091322972686172188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 860280996443275272) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3375473) (lf 76970377641996) (lf 702640716170477700)) (node (lf 1974417) (lf 117658683703382) (lf 1062958370958917700) (lf 1974417)) (node (lf 13893197967) (lf 8855355985369596788782) (lf 13893197967) (lf 13893197967)) (node (lf 16712130775) (lf 122607894986772) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 918841536031588368) (lf 846767993437601812) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 9150404794865009737744) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072781) (lf 900819987475267638) (lf 2072781) (lf 2072781)) (node (lf 1153060609606910140) (lf 860285396771553322) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10478020867438799962124) (lf 1135014318951071772) (lf 828760191729549348) (lf 10478020867438799962124)) (node (lf 68723839311901) (lf 7379517368183718068248) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 8043699260418551283784) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 12818743364) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3490079) (lf 1044957722653294666) (lf 90119)) (node (lf 516111) (lf 837768497676632116) (lf 111055641018404) (lf 516111)) (node (lf 1564859) (lf 7527172385566955733016) (lf 1564859) (lf 1564859)) (node (lf 16175145161) (lf 9298086866831360507980) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731907719) (lf 3457357) (lf 8707628889501600137224) (lf 9731907719)) (node (lf 58827026554891) (lf 117660831105088) (lf 8560199075189475590194) (lf 58827026554891)) (node (lf 58829979607051) (lf 900805693824106524) (lf 58829979607051) (lf 58829979607051)) (node (lf 1657395039200723052) (lf 1062924286098661384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3187075) (lf 765688907030675468) (lf 13892706439)) (node (lf 133603213631667) (lf 1117024662070427760) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 9150422829054728552500) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775456441) (lf 91263693275172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759301641) (lf 89620398735384) (lf 891813885987192852) (lf 31337759301641)) (node (lf 12416639157) (lf 9298059812248247402512) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 900822186498523194) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 1062954527366152242) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3391789) (lf 127556167565416) (lf 1597579)) (node (lf 2214830105) (lf 1080971125033140276) (lf 8560054953404329705510) (lf 2214830105)) (node (lf 11953940561512800755778) (lf 8855401009271242670104) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16846250187) (lf 1135024762163822678) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3490135) (lf 909801896486141960) (lf 2885902347)) (node (lf 7315365925) (lf 918844288233209928) (lf 8560181064089500958776) (lf 7315365925)) (node (lf 42336231399437) (lf 9298275991627431346204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896979) (lf 860290892316508172) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 107212584542232) (lf 828739305035202572) (lf 9731940489)) (node (lf 64324987412501) (lf 9297843639466133225488) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 918833286473154612) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 122608834625572) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 909835981346619412) (lf 1269787)) (node (lf 138001394393267) (lf 702645109048705048) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1080973869248479296) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 105015977476156) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3277113) (lf 8707493781512778776584) (lf 1105927)) (node (lf 319523) (lf 1116992774085738550) (lf 6936777505910978658346) (lf 319523)) (node (lf 98531217821735768159698950) (lf 6715425576528734748700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639757) (lf 127556167467103) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946263563) (lf 3195235) (lf 828739301008375820) (lf 1946263563)) (node (lf 11745452199) (lf 1117004870861127756) (lf 891816085815869500) (lf 11745452199)) (node (lf 15906480269) (lf 927837185984954414) (lf 15906480269) (lf 15906480269)) (node (lf 13724936103172250566708) (lf 1062926485121916940) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 8707908114877520871436) (lf 12013723795)) (node (lf 12617949362) (lf 6715425569931664982032) (lf 12617949362) (lf 12617949362)) (node (lf 12765570287405265141786) (lf 9298276004821570879540) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 114852675792889672658419772) (lf 1004396186532397094) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 1044926379994693668) (lf 14698111115)) (node (lf 35738222026781) (lf 9150368770466037219352) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1080981565829988416) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 111063492804676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 74771354386440) (lf 13356032135)) (node (lf 12282355879) (lf 1080971125435793466) (lf 8707755008982864412714) (lf 12282355879)) (node (lf 1477237857281687560) (lf 7527109337371195686940) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449927759) (lf 860290892048072712) (lf 7449927759) (lf 7449927759))) (node (node (lf 918820095354028164) (lf 3482023) (lf 1044912086343516172) (lf 918820095354028164)) (node (lf 30240126951443) (lf 1135024766928781398) (lf 1062977062656868420) (lf 30240126951443)) (node (lf 13893214409) (lf 9298086850338686091310) (lf 13893214409) (lf 13893214409)) (node (lf 16577781975) (lf 6375899156) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 981874338628845584) (lf 828755793682972692) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 837748701971038224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553096503452) (lf 9150503894947532996662) (lf 138553096503452) (lf 138553096503452)) (node (lf 1056863) (lf 105014769516586) (lf 1056863) (lf 1056863))) (node (node (lf 10537361549) (lf 837765199141748782) (lf 97862038208548) (lf 10537361549)) (node (lf 8389107741) (lf 8855256894083166552088) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 9298077857433082495048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 909835982755938374) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 111058459811914) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 98960543318068) (lf 7785185316) (lf 1319063)) (node (lf 11806492703664705601592) (lf 9150485864056349065240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 1117004865827766348) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 3440975) (lf 7305739390291907379208) (lf 10268778629)) (node (lf 837765199679471754) (lf 10939531328) (lf 846777889579302968) (lf 837765199679471754)) (node (lf 99740291233316286277107722) (lf 918820092333621276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 122604674252808) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 3416479) (lf 765688910251900940) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 1135043458626453624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512451469747699730) (lf 927840484519837748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249018041) (lf 122606955348004) (lf 17249018041) (lf 17249018041))) (node (node (lf 31338296188937) (lf 918823944382414872) (lf 103358656905236) (lf 31338296188937)) (node (lf 16711622839) (lf 927820694518611984) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 9298077849736501100602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 105015709040696) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3457327) (lf 129750157590623) (lf 872488965)) (node (lf 2214797329) (lf 1135014320561684532) (lf 828753595465138214) (lf 2214797329)) (node (lf 11953940561512599404548) (lf 1080947480969609240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 1117024657037197408) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3473755) (lf 74774575874056) (lf 10403029131)) (node (lf 1351139265865924644) (lf 109962102308936) (lf 8560199078488010473528) (lf 1351139265865924644)) (node (lf 1495237412451287052) (lf 7379508373079091216430) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 111830139851395719213236274) (lf 891817738975625228) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805715081) (lf 107214597963811) (lf 8707709956493916209164) (lf 10805715081)) (node (lf 31339638464533) (lf 7379400270195359711248) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761433) (lf 927840485727911988) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 12818464804) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 108859436351508) (lf 3959644179)) (node (lf 102816351084699) (lf 702645111196188696) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 963882476215304256) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 122608163635260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 828737101985120264) (lf 4764803079)) (node (lf 1400995) (lf 102265520652346) (lf 828755794488393770) (lf 1400995)) (node (lf 118211393151111) (lf 7527082315773431414812) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 1004379691844468744) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143965709) (lf 3178857) (lf 1044912086343385100) (lf 42333143965709)) (node (lf 16040452263) (lf 981897981551394894) (lf 8707773033276978577468) (lf 16040452263)) (node (lf 43435743043599) (lf 1116988373153087534) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 12818087956) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 837759150552727568) (lf 97859890610196) (lf 15944596496389)) (node (lf 30239992635415) (lf 7600869285471334072336) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698504347) (lf 927841584031465526) (lf 14698504347) (lf 14698504347)) (node (lf 14020102025498824900668) (lf 122606687125542) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 15944730714125) (lf 89620667432988) (lf 828755793682972708) (lf 15944730714125)) (node (lf 4094124061) (lf 7379508360984463310872) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 1117012562409111616) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 6376013892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338247) (lf 3162439) (lf 1062924286098178056) (lf 40133315338247)) (node (lf 1515687) (lf 109955995140131) (lf 6936804531906789441586) (lf 1515687)) (node (lf 13490512009) (lf 9150422815860589019164) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 122604673859592) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3178869) (lf 6567788564747913576460) (lf 1140973575)) (node (lf 32439284424723) (lf 1080983770423492698) (lf 8560199086184591867974) (lf 32439284424723)) (node (lf 13893181585) (lf 9298276001523035996206) (lf 13893181585) (lf 13893181585)) (node (lf 2039929) (lf 122608834625556) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 107212048171024) (lf 1044928579017981972) (lf 10268893331)) (node (lf 1515577) (lf 927820693310537744) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1080963973644025910) (lf 778327) (lf 778327)) (node (lf 974911) (lf 1044957720505810986) (lf 974911) (lf 974911))) (node (node (lf 12684894365) (lf 900827139535339566) (lf 846777889042399268) (lf 12684894365)) (node (lf 139100905971869) (lf 7527109335172172431384) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642341) (lf 981894676372734024) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 122608834723910) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 129755190755410) (lf 1335429)) (node (lf 1269911) (lf 918841538447507508) (lf 1044946171204288548) (lf 1269911)) (node (lf 1597507) (lf 8855355973274968883224) (lf 1597507) (lf 1597507)) (node (lf 8255266891) (lf 963883576398102606) (lf 8255266891) (lf 8255266891))) (node (node (lf 13490135177) (lf 3162451) (lf 846751501300236296) (lf 13490135177)) (node (lf 8633913991695749628042) (lf 131952334995520) (lf 846777892800528440) (lf 8633913991695749628042)) (node (lf 120410416439435) (lf 927827291588378652) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 105012755988492) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 8707664920497642422284) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 684626312492679184) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 1080962874132135988) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 122607894986788) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598984) (lf 963877532842246168) (lf 1062952873400696852) (lf 10330428900450345598984)) (node (lf 1116994424628740248) (lf 1080943082923098128) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876163) (lf 1135009369001033786) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 1004411580903374904) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 6124949611188743929864) (lf 1409392645)) (node (lf 6509830161) (lf 900827140072210486) (lf 846767997195878438) (lf 6509830161)) (node (lf 43435608825863) (lf 9298239960631389061144) (lf 43435608825863) (lf 43435608825863)) (node (lf 68727060930637) (lf 105012756471820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3375457) (lf 891787500795248648) (lf 13624270987)) (node (lf 1433647) (lf 1117002671837872200) (lf 8707908139066776682552) (lf 1433647)) (node (lf 1679563) (lf 9297969756748374245422) (lf 1679563) (lf 1679563)) (node (lf 66528306159669) (lf 909804096918732812) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1812111379) (lf 119859854393379) (lf 1044912086343778316) (lf 1812111379)) (node (lf 64325524299813) (lf 9150287701274697891856) (lf 64325524299813) (lf 64325524299813)) (node (lf 2039961) (lf 981883681256456244) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 127550328922148) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 89620667170844) (lf 1062977062656868372) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 6641611576436974796824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 1117004865827602496) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1062954528037240892) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1044909887320129544) (lf 9597689991)) (node (lf 1368103) (lf 918841538850160698) (lf 846770192997908522) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9150395794262824747036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399366860) (lf 105012487553032) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 765688905285795852) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1080977173353726030) (lf 1044938475428446268) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 9150485876150976970798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798679) (lf 122606955347988) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 79169334018064) (lf 108856349065236) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 9297969740255699828752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794205) (lf 1116992771199598646) (lf 1794205) (lf 1794205)) (node (lf 17249050861) (lf 1044957720237375526) (lf 17249050861) (lf 17249050861))) (node (node (lf 33537050976269) (lf 1080971123422527516) (lf 93463991631908) (lf 33537050976269)) (node (lf 35738221977629) (lf 8855247886883911794712) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 138546787385408) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 127558314950724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 747672310437429256) (lf 40133852209157)) (node (lf 1515657) (lf 112161125400640) (lf 8560136024794692288562) (lf 1515657)) (node (lf 15638012041) (lf 927827290380304412) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 909832137216704520) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3342709) (lf 7305658327697637818380) (lf 5301723147)) (node (lf 92487031319406406334308386) (lf 131948912312355) (lf 1062958371496099910) (lf 92487031319406406334308386)) (node (lf 16174915729) (lf 7527091336166825705524) (lf 16174915729) (lf 16174915729)) (node (lf 70926621024313) (lf 6376013844) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 846774590507466772) (lf 12282159251)) (node (lf 35737953558553) (lf 1080943082922835984) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 9298276005921082507318) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 93466273767466) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 981891932828155950) (lf 1062950674377408548) (lf 270359)) (node (lf 138551150198940) (lf 918817891968090136) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044900) (lf 1135017065582428232) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 1062958370959122502) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 111057050419274) (lf 90117)) (node (lf 516123) (lf 1135002774548742190) (lf 1062952873400696868) (lf 516123)) (node (lf 516155) (lf 1080947480969347096) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 927853679867445324) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740205143286557491204) (lf 3342667) (lf 765686708007419912) (lf 9740205143286557491204)) (node (lf 3959808043) (lf 113254932701248) (lf 1062947375842623538) (lf 3959808043)) (node (lf 50032947060747) (lf 1116978477548437532) (lf 50032947060747) (lf 50032947060747)) (node (lf 13577380161132323242088) (lf 1044940126038065160) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3449251) (lf 6567806579146423091212) (lf 13892722831)) (node (lf 133602945179827) (lf 136352529055840) (lf 1062977062656868434) (lf 133602945179827)) (node (lf 131955221397648) (lf 837768491032854580) (lf 131955221397648) (lf 131955221397648)) (node (lf 13872528070710259417144) (lf 129757338238996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 819744752580083736) (lf 97864319909908) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 900799096754339856) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922144) (lf 1080966172667019322) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 891817741525762098) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3162411) (lf 1062977068226936936) (lf 1597575)) (node (lf 1564823) (lf 98966986031156) (lf 129750157590564) (lf 1564823)) (node (lf 1630403) (lf 9150512885654113337368) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 9298276019115222040654) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3359063) (lf 8707709954294892953608) (lf 5033271307)) (node (lf 7315365931) (lf 138549404860480) (lf 1062950674377506872) (lf 7315365931)) (node (lf 8634058124478159274122) (lf 1134992876326617116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255348851) (lf 765688908842614796) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 3506559) (lf 7453313345080875483148) (lf 9731956873)) (node (lf 64325524299827) (lf 684626314640162832) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650887) (lf 8855337974269622157364) (lf 16577650887) (lf 16577650887)) (node (lf 8255332411) (lf 14965833764) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416458905) (lf 1116982327987077144) (lf 127550328700948) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 6420169582758764707864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 963880277192015936) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1062954527768805432) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7305541231908302716936) (lf 4630814725)) (node (lf 88521156264080) (lf 100066497658934) (lf 1062940778772971558) (lf 88521156264080)) (node (lf 98530627489893313900199942) (lf 7600842270470639566876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 12818571332) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3514795) (lf 76968230027276) (lf 1155085)) (node (lf 11142328850567594852390) (lf 112161125564492) (lf 1044938474622844988) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 9150422825756193669166) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936103172250681396) (lf 1044912086343999500) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570256915) (lf 878285499884830736) (lf 8560199054298754662412) (lf 5570256915)) (node (lf 103366442524850) (lf 7527055287578597376016) (lf 103366442524850) (lf 103366442524850)) (node (lf 50033349713947) (lf 1135006070466150452) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558125) (lf 7785406500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 918841536836894748) (lf 846767993437601828) (lf 14698127515)) (node (lf 1548349) (lf 7527055291976643887128) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 1117005965339246656) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 108858027065412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 801715503818375176) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 102265520914490) (lf 1044928579018194986) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 9150404801462079504412) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 860285394489851912) (lf 7584210991) (lf 7584210991))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 891789696731217932) (lf 7526974222789667537028)) (node (lf 16107552912) (lf 117660831187030) (lf 108859436351556) (lf 16107552912)) (node (lf 16040714439) (lf 9150503890549486485550) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 105015977410580) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931263069331460) (lf 927831143100301328) (lf 891803990382395412) (lf 10182836931263069331460)) (node (lf 135801968418983) (lf 9297978747454954586128) (lf 135801968418983) (lf 135801968418983)) (node (lf 1679517) (lf 9150485880549023481910) (lf 1679517) (lf 1679517)) (node (lf 1056891) (lf 860288695306485802) (lf 1056891) (lf 1056891))) (node (node (lf 10478020865789331144716) (lf 810743601377476654) (lf 846774590507466788) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7527091320773662916632) (lf 4094074909) (lf 4094074909)) (node (lf 16577781959) (lf 918844281589432392) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 7785406532) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 1062960575552520266) (lf 155655)) (node (lf 778255) (lf 878304193998700596) (lf 5503483940) (lf 778255)) (node (lf 1564855) (lf 7600959361861928157208) (lf 1564855) (lf 1564855)) (node (lf 16712016073) (lf 963882476886474828) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268778631) (lf 3490125) (lf 801715508247674888) (lf 10268778631)) (node (lf 90068884532267569981440010) (lf 119857706909760) (lf 8707908135768241799218) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918146) (lf 8855337961075482624028) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723048) (lf 1062972116733624328) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3219847) (lf 7305676342096147333132) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 1135039058432458864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63227757748243) (lf 9297996781644673400884) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130745) (lf 105014500835364) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 107212584779800) (lf 1044936275599491092) (lf 18143619751945)) (node (lf 101717107974297) (lf 918813495263854608) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 9150485882748046737466) (lf 843843) (lf 843843)) (node (lf 2023647) (lf 105015306780722) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3457325) (lf 127551134302303) (lf 1335443)) (node (lf 2214830097) (lf 1116991671687872547) (lf 8707628905994274553894) (lf 2214830097)) (node (lf 11953832472922519257092) (lf 9298122867041077215256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846250155) (lf 1080983764853325914) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033385995) (lf 3539287) (lf 74772294172680) (lf 5033385995)) (node (lf 7315169293) (lf 963880284506996808) (lf 8707755016679445807160) (lf 7315169293)) (node (lf 59928551710733) (lf 6715425586424339398702) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 105012756250636) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 107212852977692) (lf 846753700323491852) (lf 9731940489)) (node (lf 33538930286629) (lf 6420169578360718196752) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 8855355988668131672116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 111063492804644) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 878297595318222876) (lf 108857154650132) (lf 1946378251)) (node (lf 103916399583387) (lf 7379400274593406222360) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1117002666804314176) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 103360468910140) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 630578722407284744) (lf 1006706695)) (node (lf 352291) (lf 1116999922186387510) (lf 8560090984400371990570) (lf 352291)) (node (lf 118211393167559) (lf 6862999529118679597084) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091621) (lf 12818743391) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143932939) (lf 3260771) (lf 846753699786293260) (lf 42333143932939)) (node (lf 11745452175) (lf 1135019267223158860) (lf 8560181066288524214332) (lf 11745452175)) (node (lf 15906480269) (lf 963865983540789294) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 105012756643852) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 810737552788455440) (lf 1062926485658894348) (lf 12013756563)) (node (lf 12617973941) (lf 810727102059282448) (lf 12617973941) (lf 12617973941)) (node (lf 12765696389844703002650) (lf 837769590544482358) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 1004403883113906214) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698373275) (lf 981874339434151964) (lf 1062940778772611108) (lf 14698373275)) (node (lf 68723839311931) (lf 9297942723055982067736) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 1135024762163740736) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 111057050353732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 891787497707962376) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 1116999922454822970) (lf 8560199070791429079082) (lf 12282290311)) (node (lf 1646791) (lf 7600896313666168111132) (lf 1646791) (lf 1646791)) (node (lf 7449927727) (lf 1004406080123928584) (lf 7449927727) (lf 7449927727))) (node (node (lf 918820095555379332) (lf 3506545) (lf 1062926485121433612) (lf 918820095555379332)) (node (lf 63225610018867) (lf 119857706958938) (lf 127551134302276) (lf 63225610018867)) (node (lf 16174932173) (lf 1080959575597514798) (lf 16174932173) (lf 16174932173)) (node (lf 16577781943) (lf 14965833748) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 981891930814890000) (lf 846770192460890132) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 9297996761853464100880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 927841585239539766) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 122606955561002) (lf 1007735) (lf 1007735))) (node (node (lf 12684861595) (lf 878304193596047406) (lf 1044932977064558628) (lf 12684861595)) (node (lf 103916399665309) (lf 9150404799263056248856) (lf 103916399665309) (lf 103916399665309)) (node (lf 1908841) (lf 927851480844189768) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 1004413780866187334) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 127556167467090) (lf 1106053)) (node (lf 1319055) (lf 107214463828020) (lf 1044943972181000228) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 9298059816646293913624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1135019264605683788) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004101) (lf 3457359) (lf 8560117987306438590472) (lf 13490004101)) (node (lf 1053944579064422562) (lf 6442999872) (lf 7305757431078695960632) (lf 1053944579064422562)) (node (lf 99740291233317385788735498) (lf 8855355975473992138780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 105012755857420) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143082815497) (lf 3441021) (lf 6936777489418304241676) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 5756068777307456864272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512453668770955282) (lf 963869282075672628) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712016057) (lf 105015306240036) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330320810210796666888) (lf 918841536568459288) (lf 891816085010481172) (lf 10330320810210796666888)) (node (lf 12416622745) (lf 9298086833846011674640) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 8855419042361449857082) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 101161445654584) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 129757338304620) (lf 1409359877)) (node (lf 4362346521) (lf 878304194132918326) (lf 8707691956389057855526) (lf 4362346521)) (node (lf 1630279) (lf 1116976278525444120) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 1135039055815114848) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476770955) (lf 3490139) (lf 7453376393276635529224) (lf 11476770955)) (node (lf 1351139264657915916) (lf 109964249792584) (lf 8707773031077955321912) (lf 1351139264657915916)) (node (lf 12249124496039062568972) (lf 7600869301964008489006) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880243) (lf 891789698409218060) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187977) (lf 13086752803) (lf 846753703544717324) (lf 1187977)) (node (lf 64325255864357) (lf 7526974222785304559632) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868569) (lf 9150512901047276126260) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 6376013860) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 837759151358033948) (lf 1044946171204288532) (lf 6107127827)) (node (lf 138001260109995) (lf 8855139800492854706200) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 981896874993221696) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1044940129527726140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 846751500763037704) (lf 2617368583)) (node (lf 1466531) (lf 107214866481210) (lf 8560118005998136262698) (lf 1466531)) (node (lf 8486466157489772093634) (lf 7600869292068403839004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080994218402152652) (lf 105012487421960) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5167521805) (lf 3211625) (lf 1062926485121302540) (lf 5167521805)) (node (lf 16040452239) (lf 113260637192270) (lf 909830486607085628) (lf 16040452239)) (node (lf 61028197556239) (lf 1135002771931004974) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121147447) (lf 14965571604) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 878304191582781456) (lf 101158828146708) (lf 29139004497941)) (node (lf 65424633258023) (lf 810727104206766096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331803290) (lf 981884780365217846) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599021) (lf 1004411579695415334) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537051025429) (lf 85768349966364) (lf 846770192460890148) (lf 33537051025429)) (node (lf 8389107771) (lf 7527082313574408159256) (lf 8389107771) (lf 8389107771)) (node (lf 7449927719) (lf 1135026961187029056) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 14965948484) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852209159) (lf 3211591) (lf 74774575611912) (lf 40133852209159)) (node (lf 1368201) (lf 109955995164736) (lf 8560118010396182773810) (lf 1368201)) (node (lf 1908937) (lf 9297996768450533867548) (lf 1908937) (lf 1908937)) (node (lf 16175194319) (lf 891817738707189768) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3195253) (lf 6789149493632830849036) (lf 3154255887)) (node (lf 63225878470707) (lf 1117012567442522202) (lf 909835984165224518) (lf 63225878470707)) (node (lf 16174932113) (lf 6863008549512073887796) (lf 16174932113) (lf 16174932113)) (node (lf 66528440393833) (lf 111057050353684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 1062942977795899412) (lf 10268893319)) (node (lf 35737953558581) (lf 963849490866372624) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1116992771199860790) (lf 778319) (lf 778319)) (node (lf 909407) (lf 1062954526829281322) (lf 909407) (lf 909407))) (node (node (lf 12684861581) (lf 918841538044854318) (lf 101159633616932) (lf 12684861581)) (node (lf 103916332548252) (lf 837753100017549336) (lf 103916332548252) (lf 103916332548252)) (node (lf 66527500738633) (lf 8855419050058031251528) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244315) (lf 1044943978019749958) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 129749620613202) (lf 1597573)) (node (lf 1269903) (lf 927848737702264884) (lf 1062960569982205988) (lf 1269903)) (node (lf 565315) (lf 9150503878454858579992) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1080977167783559246) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379382255801213173892) (lf 3195219) (lf 7305757404690416893960) (lf 7379382255801213173892)) (node (lf 4093992997) (lf 131948912074816) (lf 891813885987291192) (lf 4093992997)) (node (lf 8634058124478226456770) (lf 9298086840443081441308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974509) (lf 76972189581324) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 801717707270930444) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 7379382255796850196496) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 1116991671687970868) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 105015977410596) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345582600) (lf 981891931351760920) (lf 103361878130708) (lf 10330428900450345582600)) (node (lf 1531963) (lf 1116971880478933008) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 9150666026733141884986) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 105015709155384) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 6272523563778688778248) (lf 2483134469)) (node (lf 6510092321) (lf 918841538581725238) (lf 909818389160558630) (lf 6510092321)) (node (lf 56630687899719) (lf 9298275989428408090648) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 14965792788) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 3408225) (lf 8707773004689676255240) (lf 11476885643)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 1044936276405190712) (lf 25841409253391)) (node (lf 15906480331) (lf 819750793988456494) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867109) (lf 105012756365324) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 10939531331) (lf 1062926485121695756) (lf 3422724115)) (node (lf 64325524299797) (lf 9297861653864642740240) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711753881) (lf 9150566944242804670516) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 127558314950692) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 85766403784732) (lf 127551134302228) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 6715398552731947221016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 1135019264605519936) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 105015977869372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1062924286098046984) (lf 10134560903)) (node (lf 30239724199943) (lf 927843788759089210) (lf 8560136020396645777450) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 9297969746852769595420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 74773166325768) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 3244397) (lf 801717702841630732) (lf 112710479093899)) (node (lf 1433745) (lf 1117005970372755534) (lf 1062952873937961020) (lf 1433745)) (node (lf 12322920488879339913230) (lf 9298059828740921819182) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 105015306240020) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 107212047908880) (lf 127550328438804) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 819734301314039824) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980336845) (lf 1135007169977516086) (lf 16980336845) (lf 16980336845)) (node (lf 141304224653501) (lf 1062954526560845862) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 1116999920441557020) (lf 1044928579017981988) (lf 85835946946058649289785356)) (node (lf 68723839311925) (lf 9150395792063801491480) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 1117024657037197376) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 129755190755396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 8707610875103090622472) (lf 40133852274697)) (node (lf 1908921) (lf 112155286855744) (lf 8707709977384637136946) (lf 1908921)) (node (lf 1663051) (lf 963856087936139292) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1004413776705437704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3252619) (lf 747674509460684812) (lf 3154239495)) (node (lf 92487031301390908245950482) (lf 131952334995552) (lf 1044946171204354122) (lf 92487031301390908245950482)) (node (lf 16174882961) (lf 819754094670823476) (lf 16174882961) (lf 16174882961)) (node (lf 13872528070710259515496) (lf 14965948436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 702645107102547992) (lf 97861098684436) (lf 14429642899)) (node (lf 66524816023607) (lf 1116971880478670864) (lf 66524816023607) (lf 66524816023607)) (node (lf 193522637217886) (lf 900822184887844922) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105583) (lf 122606955954218) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 95668451147822) (lf 101162854842404) (lf 270351)) (node (lf 1135011022429913244) (lf 927825091357048856) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282160193960349040712) (lf 9150666034429723279432) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473693) (lf 1062972120894373958) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 1044946177043005514) (lf 155653)) (node (lf 188431) (lf 1135014320159031342) (lf 103361878130724) (lf 188431)) (node (lf 516151) (lf 1116976278525181976) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 8855365009061525962828) (lf 16712016101) (lf 16712016101))) (node (node (lf 9740205143287027277830) (lf 3375437) (lf 7305676339897124077576) (lf 9740205143287027277830)) (node (lf 3154468875) (lf 113262784528448) (lf 97864320057394) (lf 3154468875)) (node (lf 58829979639883) (lf 1134992876326354972) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 1044957718224109576) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3506553) (lf 6789167508031340363788) (lf 11745222795)) (node (lf 133603213615283) (lf 138549404860512) (lf 1062977063193772136) (lf 133603213615283)) (node (lf 131955087179920) (lf 7379535397975390371892) (lf 131955087179920) (lf 131955087179920)) (node (lf 13872528070710125199416) (lf 12818743316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1253401) (lf 878301993096364056) (lf 846777889042399252) (lf 1253401)) (node (lf 66524816023577) (lf 8855337954478412857360) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 1116994970222854202) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1044940128856637490) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3326251) (lf 1062977062656868447) (lf 1204363)) (node (lf 1826967) (lf 98962489499700) (lf 6936741474914936373286) (lf 1826967)) (node (lf 1663171) (lf 9298086838244058185752) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1080981565830070358) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3424599) (lf 846751504521461768) (lf 2885804043)) (node (lf 7315218445) (lf 138551552344128) (lf 101162854940728) (lf 7315218445)) (node (lf 1679437) (lf 9150666010240467468316) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 860285394758287372) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187983) (lf 3539327) (lf 8560117989505461846028) (lf 1187983)) (node (lf 29140480991253) (lf 8855121781696298680336) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 9298059832039456702516) (lf 14430036119) (lf 14430036119)) (node (lf 8255266907) (lf 108864469516324) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 129749620391956) (lf 12416393353)) (node (lf 103916399648939) (lf 6641530511643681980440) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 981894675969933376) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 105015709433912) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 7453115184498247565320) (lf 9463472261)) (node (lf 1335331) (lf 107214598307894) (lf 8707908129171172032550) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 783712103512260636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630630988) (lf 122608834625599) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1140957195) (lf 3539297) (lf 747674506507747340) (lf 1140957195)) (node (lf 11142328850567594852366) (lf 112163273048140) (lf 1062952873400762428) (lf 11142328850567594852366)) (node (lf 1941709) (lf 900815587818078254) (lf 1941709) (lf 1941709)) (node (lf 13724918087124272316468) (lf 1044957718492545036) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 8707773006888699510796) (lf 5570453523)) (node (lf 103366442524850) (lf 783705506442493968) (lf 103366442524850) (lf 103366442524850)) (node (lf 67626072694811) (lf 9150666023434607001652) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 14966226980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 91264028819492) (lf 12550627475)) (node (lf 35738222026805) (lf 7895990173451506008088) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906709733) (lf 1135020364117164096) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 122608834625604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 828737101985251336) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 107214866743354) (lf 1062942977796112426) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 837755296893321244) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 860288693024784392) (lf 7449960527) (lf 7449960527))) (node (node (lf 918813498284261508) (lf 3441009) (lf 909804095509135372) (lf 918813498284261508)) (node (lf 1466419) (lf 1080981571400237142) (lf 1044946171204288580) (lf 1466419)) (node (lf 13893165199) (lf 9298077843139431333934) (lf 13893165199) (lf 13893165199)) (node (lf 16577880279) (lf 122608163454996) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 927848735286345744) (lf 1062940778772611092) (lf 1237015)) (node (lf 135801968320663) (lf 837748699823554576) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072733) (lf 9298059833138968330294) (lf 2072733) (lf 2072733)) (node (lf 1056887) (lf 860290894329774122) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799912972) (lf 878300895061114926) (lf 97861098684452) (lf 10478020867438799912972)) (node (lf 8389107765) (lf 7600878297068635340824) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 8855355999663247949896) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 14966227012) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 1062960569982378058) (lf 155659)) (node (lf 86441664369572614215221262) (lf 98960341893155) (lf 127550328700964) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 7896107267041817853976) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063176) (lf 981896875395989580) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004103) (lf 3359055) (lf 6936804508817045258248) (lf 13490004103)) (node (lf 102816082649227) (lf 119859854393408) (lf 1044932977870307378) (lf 102816082649227)) (node (lf 99739700883462732043010058) (lf 9150485866255372320796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200706664) (lf 105012488208392) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 8560054939110678544396) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 1135039060579942512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026183699) (lf 900818886352961588) (lf 63228026183699) (lf 63228026183699)) (node (lf 17249018089) (lf 122606686879780) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338296188949) (lf 900827138058944536) (lf 1062950674377408532) (lf 31338296188949)) (node (lf 136901614297269) (lf 9150503874056812068880) (lf 136901614297269) (lf 136901614297269)) (node (lf 843811) (lf 9298059835337991585850) (lf 843811) (lf 843811)) (node (lf 2023615) (lf 122607492825138) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3359023) (lf 127558315049064) (lf 1597587)) (node (lf 4362346525) (lf 1116991671687995444) (lf 6936777503711955402790) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 981868288093667352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 1117012562409160794) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3359067) (lf 1044909887320522760) (lf 5033517067)) (node (lf 7315365901) (lf 981894683016511560) (lf 891813889074315320) (lf 7315365901)) (node (lf 59928551661581) (lf 6862999539014284247086) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 76972189843468) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 89620667195420) (lf 7453331359479384997900) (lf 10805715085)) (node (lf 33538930286613) (lf 6641530507245635469328) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761481) (lf 9150503893848021368884) (lf 1761481) (lf 1761481)) (node (lf 16980599019) (lf 111057050353700) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 810737553593761820) (lf 1044943972181000212) (lf 3959660571)) (node (lf 138001394393259) (lf 7526974227183351070744) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 1135017065582231616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 122608163520572) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 74769206771720) (lf 1543577607)) (node (lf 417827) (lf 1135007172595253302) (lf 801734199945347114) (lf 417827)) (node (lf 113812943986823) (lf 810733699129049116) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091597) (lf 860264503768612872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140957189) (lf 3309923) (lf 76970377510924) (lf 1140957189)) (node (lf 16040452267) (lf 1135019269370642508) (lf 8707755018878469062716) (lf 16040452267)) (node (lf 1695823) (lf 95663954591790) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 76973599350796) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 878300893047848976) (lf 91262015537172) (lf 15944596496403)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 900819985864589366) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227553852) (lf 860290894061338662) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 91267250044964) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 6715425574329711493144) (lf 4094124085) (lf 4094124085)) (node (lf 7986815079) (lf 119853210615872) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 122609103093828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3293509) (lf 74772293910536) (lf 1122313)) (node (lf 15503646887) (lf 1135009371618508858) (lf 8707908131370195288106) (lf 15503646887)) (node (lf 13490512009) (lf 837755299040804892) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 105012487815176) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3539313) (lf 76973598867468) (lf 1171471)) (node (lf 32439150206995) (lf 119859854442586) (lf 129750157590596) (lf 32439150206995)) (node (lf 13893214353) (lf 1116988373153349678) (lf 13893214353) (lf 13893214353)) (node (lf 16577650871) (lf 108864469516308) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 79171279937552) (lf 93463052107796) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 900799095143661584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 9150512902146787754038) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 891817740988891178) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 95668450885678) (lf 1062947375842476068) (lf 103914654638221)) (node (lf 139100906021045) (lf 9297978751853001097240) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 9150512912042392404040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 108864469614662) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 127550328922194) (lf 1138821)) (node (lf 1564833) (lf 900827139937992756) (lf 1062958370958917668) (lf 1564833)) (node (lf 11806492703664705601568) (lf 8043699234030272217112) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 9150666036628746534988) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268844169) (lf 3490127) (lf 8707691939896383438856) (lf 10268844169)) (node (lf 1053937981793255562) (lf 13087014976) (lf 8560136028093227171896) (lf 1053937981793255562)) (node (lf 113813212455051) (lf 9150503880653881835548) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177961) (lf 76972189450252) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 801717704049704972) (lf 10035172900632860393480)) (node (lf 1482805) (lf 6641512492847125954576) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 981883680853590068) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 122607492284452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428900450345598996) (lf 927848735823216664) (lf 909830483788398612) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 963849491537641488) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 1080966172667281466) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 122607895085112) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 630578715964833800) (lf 2483101701)) (node (lf 6509830169) (lf 100066497396790) (lf 846767993974652966) (lf 6509830169)) (node (lf 47834058006599) (lf 1134990677303361560) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478797) (lf 1135043453861691488) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624254603) (lf 3539291) (lf 891787498513547272) (lf 13624254603)) (node (lf 1351139265865924620) (lf 1080973874818842696) (lf 1044936275599704120) (lf 1351139265865924620)) (node (lf 1495254455082893324) (lf 810743596881182766) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16846315699) (lf 1004411577950584844) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319057) (lf 112163272884259) (lf 891789696731480076) (lf 1319057)) (node (lf 64325255864341) (lf 7600761199080276983824) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040009) (lf 9298086853637220974644) (lf 2040009) (lf 2040009)) (node (lf 16846315707) (lf 14965948452) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644171) (lf 878304192388087836) (lf 1062960569982205972) (lf 3959644171)) (node (lf 138001260109979) (lf 9150287705672744402968) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 112156629106752) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1044938474623066172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 74771354255368) (lf 4764852231)) (node (lf 6778429477) (lf 900827140340645946) (lf 8707691958588081111082) (lf 6778429477)) (node (lf 7896134315035445444742) (lf 810733701276532764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416012) (lf 74773166194696) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1946263557) (lf 3260777) (lf 76973598736396) (lf 1946263557)) (node (lf 131403384971431) (lf 113262784675918) (lf 1044938474622959676) (lf 131403384971431)) (node (lf 12322920488879339946054) (lf 7600959373956556062766) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896983) (lf 122606686879764) (lf 7986896983) (lf 7986896983))) (node (node (lf 29138736029701) (lf 79169132453904) (lf 103358119837716) (lf 29138736029701)) (node (lf 93696104730989123407855638) (lf 8855247882485865283600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794253) (lf 100062001102902) (lf 1794253) (lf 1794253)) (node (lf 139105067180221) (lf 1004413778718703654) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 107212853477404) (lf 93463052107812) (lf 18143888187405)) (node (lf 68723570860061) (lf 7600869289869380583448) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 131948912312384) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 127556167467076) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3260743) (lf 6936723444023752441864) (lf 13745036271621)) (node (lf 1908903) (lf 109964249595968) (lf 8707691962986127622194) (lf 1908903)) (node (lf 1646729) (lf 900805692213428252) (lf 1646729) (lf 1646729)) (node (lf 16040943823) (lf 891787499385962504) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3277173) (lf 6936723446222775697420) (lf 5301739535)) (node (lf 63225878437907) (lf 1135026963804553306) (lf 8707908146763358076998) (lf 63225878437907)) (node (lf 16174915785) (lf 819754092523339828) (lf 16174915785) (lf 16174915785)) (node (lf 70926621122665) (lf 122609103093780) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282175639) (lf 1116999919636250640) (lf 93466273333268) (lf 12282175639)) (node (lf 31339772813337) (lf 981863889644290064) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 1135007169977778230) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1062972119015325738) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846764701413228684) (lf 927848737299611694) (lf 891813885987192868) (lf 846764701413228684)) (node (lf 138551150198964) (lf 9297996766251510611992) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642313) (lf 1080973869248675912) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 1044957722384859206) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 129757338239058) (lf 1138823)) (node (lf 1564827) (lf 963877534721294388) (lf 129749620506660) (lf 1564827)) (node (lf 581699) (lf 9298077831044803428376) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1117005965339394126) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3277139) (lf 7453331357280361742344) (lf 1138699)) (node (lf 2885984269) (lf 131954482479168) (lf 909828284765208632) (lf 2885984269)) (node (lf 8043708269824413548682) (lf 963856088607408156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974505) (lf 122604942032908) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 6936804511016068513804) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 7526956208386795044880) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 1135006070465888308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 122608163455012) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 89620398997528) (lf 108856349327380) (lf 10268893321)) (node (lf 33539064487979) (lf 1134986279256850448) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 9298276008120105762874) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 122607895199800) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 6789032397843495747592) (lf 4630618117)) (node (lf 10805813401) (lf 927848737836482614) (lf 1062940778772856870) (lf 10805813401)) (node (lf 56630687948871) (lf 783712101364776988) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 14965792804) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 3440993) (lf 8707908112678497615880) (lf 13624369291)) (node (lf 61026049810471) (lf 927853686511222860) (lf 1062950674914705464) (lf 61026049810471)) (node (lf 13758980237) (lf 9150404811357684154414) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 76972189958156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 136352529055779) (lf 76973599129612) (lf 5570207763)) (node (lf 64324987297813) (lf 6641611572038928285712) (lf 64324987297813) (lf 64324987297813)) (node (lf 136353804779672) (lf 9298140896832749518900) (lf 136353804779672) (lf 136353804779672)) (node (lf 9298289549712696230074) (lf 129755190755364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 107212853215260) (lf 129750157590548) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 6862972505321892069400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 963883575726948416) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 103361878417468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 74774575480840) (lf 11208302727)) (node (lf 56628540203047) (lf 927848738104918074) (lf 8707709972986590625834) (lf 56628540203047)) (node (lf 1646665) (lf 819740898383806492) (lf 1646665) (lf 1646665)) (node (lf 7584211051) (lf 122604673597448) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479126669) (lf 3211631) (lf 828739301008506892) (lf 112710479126669)) (node (lf 1974447) (lf 1135020368882270286) (lf 909835981346619460) (lf 1974447)) (node (lf 13893198023) (lf 7896125293534955274286) (lf 13893198023) (lf 13893198023)) (node (lf 16712130803) (lf 122607492284436) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931263069331474) (lf 900827137522073616) (lf 129749620129812) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 7379517363785671557136) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698520733) (lf 7527172402059630149686) (lf 14698520733) (lf 14698520733)) (node (lf 17249050813) (lf 1062972118746890278) (lf 17249050813) (lf 17249050813))) (node (node (lf 10477894764999764770828) (lf 1134992876326117404) (lf 1062942977795899428) (lf 10477894764999764770828)) (node (lf 4362575901) (lf 9297969744653746339864) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 1135039055815114816) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 129749620613188) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 747672312719130632) (lf 9739988966106397196292)) (node (lf 1908873) (lf 112163272884288) (lf 846774594265645106) (lf 1908873)) (node (lf 50033081294923) (lf 981870486714056732) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 105012487929864) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3375481) (lf 8560036924712169029644) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 131948912312387) (lf 8707908148962381332554) (lf 92487031319405306755432466)) (node (lf 131955221430472) (lf 8855256909476329340980) (lf 131955221430472) (lf 131955221430472)) (node (lf 113643749955258445950943288) (lf 127556167467028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 891810587452260372) (lf 12282159239)) (node (lf 66524279136281) (lf 1134986279256588304) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556818464) (lf 918836583665762362) (lf 193520556818464) (lf 193520556818464)) (node (lf 2105567) (lf 860288695843356722) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 107214061436974) (lf 103358656905252) (lf 778273)) (node (lf 138551150149788) (lf 963853888912883736) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282196222757368004680) (lf 9298239987019668127816) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490077) (lf 108864469893190) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 1044946171204460618) (lf 286725)) (node (lf 516119) (lf 878301994975412276) (lf 108856349327396) (lf 516119)) (node (lf 516143) (lf 1134990677303099416) (lf 516143) (lf 516143)) (node (lf 16712081641) (lf 9150512914241415659596) (lf 16712081641) (lf 16712081641))) (node (node (lf 9740205143287027277828) (lf 3391821) (lf 8560054936911655288840) (lf 9740205143287027277828)) (node (lf 7181033515) (lf 117658683621440) (lf 891810590539431986) (lf 7181033515)) (node (lf 50033081278475) (lf 7527172387765978988572) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657386792662171752) (lf 1062954524547579912) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3539321) (lf 6936741460621285212172) (lf 11745222791)) (node (lf 102816619585683) (lf 138551552344160) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026216531) (lf 837768493180338228) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130793) (lf 14966226964) (lf 16712130793) (lf 16712130793))) (node (node (lf 13745439023113) (lf 878304192119652376) (lf 101159633616916) (lf 13745439023113)) (node (lf 11511308769138242404404) (lf 9150485859658302554128) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 942181) (lf 1135009369000771642) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 1044957721042681906) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3375405) (lf 1062977070374420584) (lf 1335435)) (node (lf 8191210140627507527822) (lf 107214464090164) (lf 7305676356389798494246) (lf 8191210140627507527822)) (node (lf 55530505183301) (lf 963853889584152600) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943787) (lf 1117010363385905238) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3473751) (lf 891787497708224520) (lf 5033287691)) (node (lf 4093943821) (lf 918844280247222307) (lf 891813886792613944) (lf 4093943821)) (node (lf 59928551710789) (lf 9298239962830412316700) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 860288693293219852) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 107212047671312) (lf 8707691942095406694412) (lf 88520417976457)) (node (lf 64324987412517) (lf 9150269686876188377104) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 8043699249423435006004) (lf 16577650839) (lf 16577650839)) (node (lf 8255266875) (lf 108858027065380) (lf 8255266875) (lf 8255266875))) (node (node (lf 828750302635278472) (lf 1134996726496591896) (lf 7785185300) (lf 828750302635278472)) (node (lf 103916399648923) (lf 6715317487938654404632) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 109957605818432) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 122607895478328) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9396355205) (lf 3506487) (lf 8559919828922833928200) (lf 9396355205)) (node (lf 303139) (lf 1080971125167358006) (lf 1062940779310055462) (lf 303139)) (node (lf 98531217821732469624815622) (lf 9297942725255005323292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 127558314950719) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42332338626571) (lf 3162467) (lf 765688905285664780) (lf 42332338626571)) (node (lf 11142328850567594819598) (lf 1080976073842098252) (lf 103361878196284) (lf 11142328850567594819598)) (node (lf 1679501) (lf 918829986595995694) (lf 1679501) (lf 1679501)) (node (lf 13724936101522781798452) (lf 1062954524816015372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 82814444134824463330082835) (lf 878287698908119056) (lf 909804098328018956) (lf 82814444134824463330082835)) (node (lf 12349513906) (lf 9297942718657935556624) (lf 12349513906) (lf 12349513906)) (node (lf 12765696389844703002698) (lf 9298239976024551850036) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020102025499227619436) (lf 860280998456541222) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 891803990382395428) (lf 12550627467)) (node (lf 4362575931) (lf 783709904489005080) (lf 4362575931) (lf 4362575931)) (node (lf 15839592677) (lf 117654187327552) (lf 15839592677) (lf 15839592677)) (node (lf 3178761) (lf 111055641018431) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 846751500763168776) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 1080966176089964602) (lf 8560181056392919564330) (lf 10847144912192639614982)) (node (lf 1477237857281687620) (lf 7379535384781250838556) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449960495) (lf 1004403881100640264) (lf 7449960495) (lf 7449960495))) (node (node (lf 918820095555379338) (lf 3457393) (lf 76971317166092) (lf 918820095555379338)) (node (lf 32439284441139) (lf 1117010368419266646) (lf 111058459639876) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 927837187193028654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 12818350100) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 91267250044948) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 7379535378184181071888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980222109) (lf 918834385984782390) (lf 16980222109) (lf 16980222109)) (node (lf 1056879) (lf 846770194809847850) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 878301994572759086) (lf 891810587452260388) (lf 103914386186381)) (node (lf 68723570810909) (lf 819738701508034584) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 9150503904843137646664) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 909835989198389318) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 111063493148746) (lf 286739)) (node (lf 1319067) (lf 98966985769012) (lf 129749620391972) (lf 1319067)) (node (lf 11806208975238779568160) (lf 900803494800850968) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 1080976068271931468) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3408207) (lf 828737102790721544) (lf 9731907717)) (node (lf 129205167055019) (lf 6442975267) (lf 1062947376379822130) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 9298059818845317169180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107241) (lf 74774576095240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3391869) (lf 8707628891700623392780) (lf 1187857)) (node (lf 8929043885775664726162) (lf 1135043456478969976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668972421186) (lf 918833285130879028) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956185273) (lf 105014769303588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 918817891967852568) (lf 101162854842388) (lf 31337759285257)) (node (lf 12416639129) (lf 9298077826646756917264) (lf 12416639129) (lf 12416639129)) (node (lf 876579) (lf 918836585008037946) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 860290895269298232) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 129755190820972) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 1135006073083625524) (lf 6936804525309719674918) (lf 6509830173)) (node (lf 11953940559313576148996) (lf 9298140881439586730008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 1135026961187078234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3391835) (lf 1062924286098440200) (lf 9597722763)) (node (lf 1351112876378849292) (lf 109957605818403) (lf 909828285302128696) (lf 1351112876378849292)) (node (lf 1495254455082893380) (lf 810743594733699118) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7718199347) (lf 122604942295052) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 107214463729699) (lf 8560136003903971360780) (lf 1187981)) (node (lf 64325524332597) (lf 702640711002193936) (lf 64325524332597) (lf 64325524332597)) (node (lf 2040023) (lf 9298077846437966217268) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 122609103093796) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 878300893853155356) (lf 1062958370958917652) (lf 6107144219)) (node (lf 138001394393243) (lf 7895909108658213191704) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 927853678659469376) (lf 1876069) (lf 1876069)) (node (lf 141304157634800) (lf 909830485197799484) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 801715503818244104) (lf 2617319431)) (node (lf 1368227) (lf 1135014320695902262) (lf 6936804527508742930474) (lf 1368227)) (node (lf 127008023109831) (lf 7379508363183486566428) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590605) (lf 630578720997998600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946296333) (lf 3342691) (lf 909804095509004300) (lf 1946296333)) (node (lf 11745419407) (lf 963883583041880142) (lf 8560199080687033729084) (lf 11745419407)) (node (lf 61028197556295) (lf 1080959575597252654) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 122604942688268) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029715) (lf 878301992559493136) (lf 93461307228180) (lf 29138736029715)) (node (lf 31339772796967) (lf 7527082309176361648144) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119115) (lf 918834384642506806) (lf 16846119115) (lf 16846119115)) (node (lf 14020088513050675347516) (lf 1004406082137194534) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 85768349704220) (lf 801734195516096548) (lf 1286173)) (node (lf 68723570860085) (lf 810731500105793560) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1080983764853276736) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 12818464836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 1044909887320260616) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1135014320964337722) (lf 1062942978333311018) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 8855274910680699322396) (lf 15638012103) (lf 15638012103)) (node (lf 110620845065368920025317422) (lf 74773166587912) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973579) (lf 3424627) (lf 6272640659568023879692) (lf 1140973579)) (node (lf 63225475784723) (lf 1080983768276009050) (lf 909835981883523142) (lf 63225475784723)) (node (lf 16174932169) (lf 1135002771931267118) (lf 16174932169) (lf 16174932169)) (node (lf 9150697582724241866934) (lf 108858027065364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 89619862126608) (lf 891806189405683732) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 918813493921579024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 963870382258569270) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1044940128319766570) (lf 974959) (lf 974959))) (node (node (lf 10805813389) (lf 107214061174830) (lf 97864319909924) (lf 10805813389)) (node (lf 139100906021021) (lf 837753097870065688) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500755017) (lf 963880277863219272) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 108858027163718) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 127558314950738) (lf 1204357)) (node (lf 1826977) (lf 918833290969448500) (lf 108859436351524) (lf 1826977)) (node (lf 11806492703664705568800) (lf 918817893310365720) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 9298276018015710412876) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490069641) (lf 3539279) (lf 828737106011947016) (lf 13490069641)) (node (lf 1053944578863022218) (lf 131948912050211) (lf 8707709980683172020280) (lf 1053944578863022218)) (node (lf 129207314800843) (lf 9298077833243826683932) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 122604941901836) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 8560090967907697573900) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 6715299469142098378768) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 98962489475124) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 105015708942372) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 963859940656201752) (lf 1044938474622779412) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 981863890047156240) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 1116994970223116346) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 891817741928415288) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 630578717038575624) (lf 4630585349)) (node (lf 4362346513) (lf 107214598045750) (lf 8707709970787567370278) (lf 4362346513)) (node (lf 56630151028807) (lf 9150666008041444212760) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194661) (lf 9298276037806919712880) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3318163) (lf 8707754990291166740488) (lf 11476787339)) (node (lf 1351139265865875468) (lf 1117002666804314147) (lf 1062950674377621560) (lf 1351139265865875468)) (node (lf 1495254455082844172) (lf 9150395804158429397038) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 68727597867123) (lf 909832137485139980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 117660831105059) (lf 76971317428236) (lf 1204243)) (node (lf 33538661720085) (lf 702640713149677584) (lf 33538661720085) (lf 33538661720085)) (node (lf 1646745) (lf 9150548929844295155764) (lf 1646745) (lf 1646745)) (node (lf 16846250203) (lf 127556167467044) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127819) (lf 85766202220572) (lf 111058459639828) (lf 6107127819)) (node (lf 138001260044443) (lf 9297861658262689251352) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 1080976068271767616) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1044957721713770556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 891787497707831304) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 918836589504331834) (lf 828755797709619242) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 8855247889082935050268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598604) (lf 122604673466376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167620109) (lf 3309929) (lf 747674506507878412) (lf 5167620109)) (node (lf 131403384971407) (lf 1080977171206242382) (lf 8707908141265799938108) (lf 131403384971407)) (node (lf 12322848423038629232654) (lf 900815589428756526) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896951) (lf 105014769303572) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465157) (lf 89619861864464) (lf 4563697684) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 9150395787665754980368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072795) (lf 1080963973643763766) (lf 2072795) (lf 2072795)) (node (lf 16980598973) (lf 122606687240230) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537319477269) (lf 1080953531236483100) (lf 891806189405683748) (lf 33537319477269)) (node (lf 4362575925) (lf 810731502253277208) (lf 4362575925) (lf 4362575925)) (node (lf 16040927463) (lf 136347495694400) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 127550328922180) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133315338245) (lf 3293511) (lf 747672309497905160) (lf 40133315338245)) (node (lf 12416508041) (lf 112155286831139) (lf 828760195756130354) (lf 12416508041)) (node (lf 15638012041) (lf 918820090991345692) (lf 15638012041) (lf 15638012041)) (node (lf 16040911055) (lf 1004411577682149384) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 3309941) (lf 747674508521160716) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 1135026965952036954) (lf 1044943972986585158) (lf 92484965266054652776169490)) (node (lf 13758963857) (lf 7379517383576880857140) (lf 13758963857) (lf 13758963857)) (node (lf 66528306077753) (lf 12818464788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 1134996725959720976) (lf 828760191729549332) (lf 14429659287)) (node (lf 66524279136309) (lf 79171280175120) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 9150666024534118629430) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 105014769909802) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 963877534318641198) (lf 1044936275599491108) (lf 270363)) (node (lf 1135011022429913244) (lf 900803493190172696) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 108807751488355205487820872) (lf 1117002666804510792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 1062958376529264710) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 12818743378) (lf 1204359)) (node (lf 1826971) (lf 981883685752750132) (lf 1062977062656868388) (lf 1826971)) (node (lf 614467) (lf 7896134288639582126104) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1135020364117311566) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3293523) (lf 846751502239760392) (lf 1006739467)) (node (lf 7315218469) (lf 136350381572160) (lf 101160573239352) (lf 7315218469)) (node (lf 8634004080183119200394) (lf 1080949679992864796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105585) (lf 860278797688422412) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 828739301813977100) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 7895891089861657165840) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 7527172400960118521908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 12818350116) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393367) (lf 107212585041944) (lf 111055641018388) (lf 12416393367)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 918844280247222336) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1044940129259290680) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 6936606350433440595976) (lf 2483200005)) (node (lf 10805813393) (lf 963877534855512118) (lf 8707755006783841157158) (lf 10805813393)) (node (lf 47834057990151) (lf 7379481341585722294300) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792429645) (lf 12818571300) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624500363) (lf 3473761) (lf 1044909888126124040) (lf 13624500363)) (node (lf 61026049777679) (lf 963882483530252364) (lf 891816085010546748) (lf 61026049777679)) (node (lf 15906480331) (lf 9297978763947629002798) (lf 15906480331) (lf 15906480331)) (node (lf 13724936103172250681444) (lf 122604942409740) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422740499) (lf 138551552344099) (lf 8560181039900245147660) (lf 3422740499)) (node (lf 103916265447603) (lf 783705504295010320) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 1080962874132398132) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 129757338239012) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 900827138327379996) (lf 765703198936973348) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 783709902341521432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 113256140750912) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 122608163913788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 747672307484622856) (lf 13355786375)) (node (lf 56628540137479) (lf 963877535123947578) (lf 846770196219133994) (lf 56628540137479)) (node (lf 57729259987013) (lf 7379517370382741323804) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 1004393985495842824) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093893) (lf 3285391) (lf 846753699786424332) (lf 112710479093893)) (node (lf 16174669969) (lf 981902379597906006) (lf 108857154650180) (lf 16174669969)) (node (lf 16040714443) (lf 918829987938271278) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 105015708942356) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836929063844724740) (lf 918823943845543952) (lf 7784923156) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 819734303461523472) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980336797) (lf 7896107283534492270646) (lf 16980336797) (lf 16980336797)) (node (lf 16980484285) (lf 122606687518758) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799962132) (lf 1134996726765027356) (lf 93466273333284) (lf 10478020867438799962132)) (node (lf 8389140541) (lf 819738699360550936) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 1135043453861691456) (lf 16040911047) (lf 16040911047)) (node (lf 3522835) (lf 129757338239044) (lf 3522835) (lf 3522835)))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 6789167505832317108232) (lf 79791760533807327459983364)) (node (lf 127555698213000) (lf 113254932676643) (lf 909824986230325298) (lf 127555698213000)) (node (lf 58829174317131) (lf 85768349941788) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856946281) (lf 74773166702600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3408249) (lf 8707610877302113878028) (lf 5301985295)) (node (lf 102816619602099) (lf 131954482479200) (lf 1044946172009840714) (lf 102816619602099)) (node (lf 113263389507728) (lf 9150404814656219037748) (lf 113263389507728) (lf 113263389507728)) (node (lf 13872528070710259515448) (lf 127558314950676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 1044932977064558612) (lf 14429642887)) (node (lf 35737953542169) (lf 7527172381168909221904) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922144) (lf 927843783054721082) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 860290894866645042) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 1080971124630487086) (lf 103359596429348) (lf 221207)) (node (lf 1564735) (lf 981868287690801176) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044872) (lf 9298276015816687157320) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522845) (lf 108859436556358) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p38970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2006403820c8fe7202c10647df900a08323e1c801041906ee3f981ba828f1f7c0a340118f8600423dfc7bf00211eee3dd80108f731ee400847b58f6a00423d8c7b100210e8620183a08747100c1d1454b8ade152a28dc5710a3514762b8851c8a4315c4290451f8ae2147a26bc57309ad13562b984d489b715cc26d448d883e1232248c41f0921122e20f848a8a271084289457b8ada15ea2bec56d0af94f9e12893e6a80b08ec2bf53db88124f6a9e4c4092791500e11c8580a8031e9c9bf5399884a4e629c3c425270d4d7e20d935ea6fb100c9be538d884a4e329bac41d26e90b6620682d889cf15e4273429184a20a4214ac25105290a4e128829289471094251449d884a127224dc42509350da6205836886db102c1b6436f88160dba1e0c40907810eee20483ba877310241dc426f849e09ba14bc251052d0c2e129830a861f094c187445988461162295c5770a550d9e205836686d7102c1b5431384a60c4a186c25306190c4612983108533094414c44578846115a229c42308a511562118454893f109424f44a1884a12822a9c5750aa5116e211845aa78309449e0536388164d8a9ffc19527fb22f43f6c9030fd9200e401820ca7f7010421753f982c24fde9db842ea7eb04f49e54837906e242447886c49153230c45448439206210a9f9d3eb0d894fc60e081f4a7df1b149f6c42f27d721b447b53e982764f2a9f3c2cb016e0a529f2c7e711ed17762f285dd0e294f8e323864b0b59116e03485e708b5041e0838105005d10be20d842e8aff15b43d3857ea7c308bc46281df0fff218c3ff53df84764f4a9eec241034d4f6e39883ba8b0715b42c153d9881605d41b353d7917a24064818900a7ab129c2569146a797106c020815f276e10ba638d3cb19060f1c63853d38ada1e9c2bf9381011d0ef620483bca7a3083c10c81a6904b215441253cf8bca17843c942fb849a0bea9e6c23d034d4f2e1e883dd1b094f2639883bc8ce31eac33853c781064cde46b87cb916e1f2a416d33710594f1607982c6877f10241df53c388121cc41df53c18c5a02fc14b53bf8ace14129dec7950d7a1d2a9ddc5b50bf9321e5bf80cf190d33fe5cd80cf19412f6e23285b5085d2f365ef8bcd17b633d41c28cfe97b70de41be8d1a979b2f7c5ed8bcd06f62f3a9dcc03d086316ec218486d916e21b23f3c8b70fcd4ede43787e990aa1fa29dac59d0b3e1cf29d9c663080e03cc16253b18f2e1c7431c874d0d124ebe487891111c510563cc840104760f7c20a53ad8cc618ec34453ab8f36104a2c0c56d0f4616029d4c82310194e9e9d187e0a74b4e3c3d487928e1f108c2bc857708b51c26384870f0f254cd6353813b0d8e4cd417e53a3921220da9d0c63b0c7a384a9cfd39f0b8216f4976539fa41e16e49084355880a0d529cec7c910cd4dfe200937ea73700dc2165399816a12720bdc57702f600bc0de8226a72f215c9cac91d10594e4e2b6858103ba4e4645d87f792221fda9c7c72d0e5616b2075c6250cf5039e073801501d54e3605a849ea717080408d5389835e15329c3c0b509414e162e286210ca54e0e2b6823b26fe16049c0c85f1183230c460537f8476105a9bec72903720e829bdc4090e7219c63388792a6f30ca409d8160a6ef16dc12b53758baa015c223537381024d0e40787c992161f22469c865085d1ede43387b711a64d0a9b8c7310f254dbe451891d0fd510a620d8428a6d701149b5536d883610c29b5c12b01c9236e47d88da824f07b409380e0a6d30ce49b3c7450d8d4d9611e83f28f7b1ef447a86c6a6c71bb40c0836a90fb21f44848864a6c321f4484880ca6bf16fc0208430a6bb04f40b0535b845e08342bf8801123a22e29acc4210d4a04f42895357921e24443ea535582c24d4e40987e591be1f929a8c16b0da20664381934f8fde230c482534d880a05a436983570e0620fc48e88fca69702cc070534988e618349a3c7070e1a1e4a9a2c4250c5a02fc24f53438b1217f29a0c0b305920a5299fc5650ca94cd641b890911e14cc62e893350bfa20669988818a67b15e433c84e6a67700dc01a803322ad20860ba838b034d1f163e28820a673207c43bc8b710ed4cde48e88e090e3242443e47b38f6621c299ac00700021744132533390e24cc648488d0911323a444448239212208a997c177044d22763de889ca65b173c22248818f6e234a41cc7bd107121ce3db88729037242c40d47c18f822202995c79d0dfd4ca64848818a64f17442fe5325823e1f6645f865991d21f620bdc17b02fe00ba32ac6590b2a1952991c17d02f200ba990c17302e200ba98fc0f302394c7632180d30969082610482010e3e0e8c3a6931b90962474486408f88021052044c089011e00ba5f5c0cf02292f7e5f5931b07060ddc5ef531b97d635641ba8c0497d70e041b9837f17d54c6698c92b3095a4a7298cc4ab09524a8a960c4ad25814c5e12780230b4209ba98ac35b07310c5e18b9277a4ee4c3a988d11321be0c9c8995277a622481418c927c862f49dc1978317065647ba989c77f0eee07041de5311863a0ccc8f1530fa61e49de93b83230672478293bd1fb063e49da987d1f124e20c9c94c530d86fe0e044d2530b80c20194113442b883610aa81ad309206a00c401a90c2a06b4c24826803b20694c260198039007e40da983c23b0825) (ReplayFast.packedGroup 6 0x35142798d3309f234b4a4680ff2996531469d82810abe070c6a483cb29623422a51c1ad294535166a094cd1a89524641686889a8b52ec6968d451a821e8c5158583117e237c31e94910d11535e0de81bf005d52ee6a094bb299b08ec68d54bba9763502a51c3d5294552eea6694baa9ab05a40cc54bb9a8a52ec62c8d1b07ba50daa5dc7a32759200632c8800a95722bc4474b57a90e0472515d4ab16ae350451594d71a5a034ca5d8239291a03cc08d87d30cb24e5445f85830ece1e641628d4905020a0c6848d3783824f0a516c2390b0528ae5ab8d411a8a5354a6b8d2d0a02141433c810b08ba133431e80d30f4608e45168a2b28064e0c45e88bb117e2294443865911be12d425b811b0d121a1c23d80370b6a0814077876f0cba197c2738433089634dc290842f10ca21c440485070925535ea6b8d40a9b321f421754d796ae08e4a5594cda99a346aa6acd4516ae32dca69c7a30472500ca61c66301e622e445f93950cb2237c9d994c3023553463cd83df2931533e44684d8a99b159c9e983df1a911b963728792a99711f4a64c66d09b1531e3598792a98b19b416254c3854a1a22a60c5fd297f220440754bd8c560a62a5dc2dd196d52e60798663266952de0d683c903c1513e1f0944ea96b505408d54b387ba4f4aa58c73b077d52be079811aa957316468d83dd295552b61f09472a9572d5c6a0822b27a552a6079811b294f196445f9402a94b06b4a51c71f074552863118292a65f15dc997549f8f365276047874d2937237442c5499846e034ca33549785060e8aa4ac8951195524e452851ea923198c16d8cb6a91f01ec08e548d9a820f0c9ef8d1aa8335064344548b8b064ff40cc54898cc651963d29464a90f1fb43eb548584ae520e40b886ea64b01ec99254818fb2160aa3fd3950fa551f611081a6a8f71ca423e854ca8f3104ca3bd41d033151d607f84daa8e708b49e954718e76154aa1ac22f019e500ca1a88bf0402196408d546f886a1b6c0b7851ea8db05d41b5542f8cc250baa35c0f509b6118c345546981e6519e047943b02355196a219463a8421a223fcc7f90fda065248cc7f710051ffe3ff8918a8c306e4a2fc729074551760f087fb0235516e0dc854ca8b30c1c1b3545782ea0db2a2ac2950781514e3cc864328115146a1d808ea89f1e6c047544d8a46007422c544b8cc21362a24c5e708b1511e38e854ca883215448b5435845e50d2a0dc7972882500a48fc71f123e198c14188e1272a212ca0d82c484131c7c3a68209121a1fc69ca82c48d1b1fc445a46878d1a1d9c3435445845e160aa21c22d287d510645d88bf11ba237ca1e543f8f4a023aa1ec74d0eda1a22a1dc7db10bd50e604782b710562172a1bc7a7011d50d6a01939103c150ce4608832a86306bc0f0542f81ea1362a16c659023950aea0c868aa853237c3455427835a0782a12c1e12722160aa11c763011d508643088eca83f035c31e82b6a83b1fbc42f4469886a11a2a0dc201074550662c19417918223aaa0ac88d0fa5504e33682c6a8231fa440347fb8cb21feaa07c89d10d5503638e854aa75f4ebc3a6540b898e039aa04c583280f1d349f7c8dd11754f16a0193b98fb204729d6c85f275723042c1539b90da20129c9c8c711714e263e188b8a70708e40699325a64a160a9bcc05900b6089a9bbc7bf10094da641582b6a6b74e2c0f0534da64a500a9a0c20d11954cd608d86890fba23b2996c5bf27dd4c1e07a811c97d71e642c14bdb85020e8a469c5bf11a524962b6935a9247093499a4921845e4e4a48fc797275924761be934c923717049b4491188024e0a487c22b17d5242e25693b8921300dc5ed46718e5a19c2481c407278923ee20093aa8863106c21848f588364e6a477c56f271123a620e932c91cf091c9bb4127808a049a461c04126f122de128934085ef093417b44178802105a162c40705890a2e125828a8927107c24948b3846e4c7a220c41d0881111e20e844686af10141ab42678492099a131c24904c50996124826484c3092413042c7880e0b1a160c4070581123e20f848e86b310141ac42c3880e0b0a12bc24704ad0bf612682fc85f3093417c486388024c1a209c401082510462008410881f1004207442d883610b2288c4210a21110e20e8442888b10742224449883a1122287c4210a1d15262b785488a9b15bc2a644d98ae613622a3c56f0a8d1fce43187f2828f218c0a3486190c6218241ac86310691fc643187f08fbb218c3ee420d918608323fec8c30ff9222e461888a912b230c44a4855918622ca3edc8c30fb51fbe46187ee80232154008481790aa205a3e8c8550fa11f3642a87cc907b215441e47bf916e1efa44fc8b7113d237e47488e6912723a4449483191d220c2415c8e910551ac648186b0914b240c452487b920621ea46ec911121d22be48888ae910f2444443484d92222132414c9111051231e48e88c68f8724743e148ad923a22b2451c91d1145223648e888c90972474425483f923a20fa467c8df11e9212646f8848837723ec0dd47cf91f61f3a337c90b0cdd202648488088f6324243d84899921222623bac9250ee9233648f87749197248c3ba48c992421dd2463c91b0ee91ac647786b08cdf2374337459191961642405c8c90b2120264638590900f233c2c84805919a1642106c8090419)) (q (ReplayFast.packedGroup 6 0x10c73188e6ab93102420695fb1e263e24ae5859d053e5722731d4b104e6398aae5c40908161034137801d053e572aafdc40908161034186830b0b3e007c13755f7ab8a5676ace8fc108c65782aced5c508be1194afe4f639ec63f547cfcf37204609cc74195c51fe61184021959d200a129c47a886f102e09c412b83191f3d579e0598298ab3b57bcaf34f63ab3a3d8cafb55e184e639b27b1cf6304e63a1a7b1d6011ec639e61398e789ec757bc13995e09cc3010c20d95ff049a1024403881711ce0c6414f95fb27823d8c13b8e60ac0311ecafd55ffab8a102c20685c90b9e09bc02e8e72abf71e1c204879108161034afd859d0c5e09bc00e8290abfb09cc73955fb8812103414f82932bf309cc73055f7ab3a09cc72c559dab8a5672afad5c52bde0a7c7b646ab806e173c2318051083a09342538613085a219443788670f6620243e686aaabe700dc231886d085d52c601b8463102a21b447a84ad094e52c2af8d5f308c657c447a55f3806a173c2318051081a21bc43387cd110202042fd810f0cfa0b8aaf8c0350b9e118c028841d1212219443788670f661f3444088e9010602042fd85fd046203d4069879d0c7a198499a54b18b9e118c028880d102a203c3d987cb110223a404180810bf608c407a867f296157be204840d2bdb18b405f8298ab3b10242068fe11ffa3d04817804308ca01442e7829f1eee57ac47a84ad094e3b2c80780b52b3957ae205886f10ce1f3440b88810106239c2fe8185062a0e0c37883991f491aae44088e9088e1abc35686ab010617ec2fe86612a961e7445488caabd300d419388e6abc7173c20e95e2abcf0a7c7b755e5853e40baaf1c7b3101223a430d8615099a127c80555e1853e3982aefd4bf0bf5577630a8808abb709d474f55d98fce0582aebcc1b2ba7574c6b455d58f624eae4068256908f4eac42355d386f20df46dc54c18b6e530447355d1806a239aae7c57301fe0832ae6c8730f692c5e58b837b1631572e1488f60ab930a4c7b055c78f7e2052ae2c40b081a570e2f3806904dd4d4e01f8331031e4d4aae0c59d003a09baadfc621270d56f604d95a5803a038aabec40d0d3604bc1714f5b902e095a7a6c69d09f93d1e26e93448883173c2204f0b80be116274fcf0b08125694abe8f4d1e8e0a7c14e8f5b1d3e1d7caddc1f307f156e634a8654ab6f04ac04d55b1839e56c2adaccbb06fa2efaad9c133013555f678595a72b4655f2ad8c73f07f1569678582a905365692ad7cddb06fa355aad6c40d0d3a0b8aad5c8e10d1556a641a8774ab4f10242069598ab4b3d6c7a395a388121034a5055a182be4f94362559f881207cc1f9559d8c5a0a62acdc40907e956660598290ab2f17d4515535382be4d4c47355958de20e62ac9c4630b9e56460288446ab1f00fcac6c15f2b174d4c12b558988be173c9dd558780865512ac2c5db08b1560e67b8bd106f23432ac0c2572aff1b144678812aafb3d6c1558e9eaaf71a9c36255798cc61a22abbc3db11f555d6201871f118d55ceab98d0d07963412ab9c3cf07b635eaab8c83f10ad55be3d29467846e519aab6c23b04722dc2a63c6b5298d55ae38f874caad3034411581e0aacf1b4437d54c981fe5322ab2c89d0b21558e460857aa9c353843a353ef8e3a1e641178beb07ce4fbaa79c23901ea53cc2c148a781ea229c45188931172136c3b38a2caac300d42e083332abf020caaed34304ad556e0b595598f3e555e11a9555832a1fb445e8582aaa750ec20b40cb819606ac0f05551835a1c7c1d0554f8f4e28b2aa6c2391a6552961f482832949552e0b586d10a3955262648654aa8f0b941a455458b8610baaa1c22f035e5092aa0c37d02d254fe3698356a7434e8471986431c1d54f60c0852aaa771c74a045539846a0662a9bc6d10dfd54d60de81f4a8bf06bca2f55338c7a30e2a98c79f291708d4a454d938e3e1c746c9552f83820fac0fa552d84660f6c3cd837f082552763cd871d293954ae20481c1044d54a60e083beaa4f01eca6a55258c7653d2a1bc23b10ae50daa91d3eb0d7d53b60b794ecaa430f1ca8fc28328c15476306827eaa370e8c047884d10b15396a72842caa33188c14a5517a72e0b1269bc3ef1a6d545611d9436904f0a0c1e382b5104e20ac9ca885d058a1d9c047551383824f22a88c37316c1543e9ca8857082d543610d93e7077d53ae1d194eb03c14d6e11587db0ffa4d6aa85c0f5045654265f595078fb2046a68dc7a30472346a400c8010235541611c94810239540e02280e0aa0308ac0a9807b16ae066aa7fc04f04cd53f603d8198a9f718ac14b54f982a608a40ef54f7845e2faaa7ac71d0e991fe63fc81e4a9e71364a78c893117d53be173937ca7df4fbc3a5420985060822a04c799281153b636d8354a927033c99a4891a926224244bc7f3112d1ffe3ff81e0a9d71ff4429541b8c76506aa74c1b10741539e3e8886ea9cb17f4a71c88110cd51dea3b8416a9c34fbc2c154df87ba3512a6ec7ed29b7216c20b54cd8bc61162a5dc7f703c152ce45288bca96352d426c548d8fb252ba6a4c8af117535160478d4183c234ee3fe885e9a6703d408d4d2da90610ba68dc6611a1303d499a4cb78c7252e262cc8a31172160a515ca2b1a8a350416f8d1b04763504a598c59196e35043d3858327a622e49ca888d1456) (q (ReplayFast.packedGroup 6 0x205c44082670106239c9dd8377030a0c5437883991dbd3fb67828ef7008601742e8840908161a9477683152c060c2c00f8fed085e219c44095f90bf53fb6022845d02563fb2776c0450086239c40a881310da233c21786c508ba117c37b8eed1dbe04ac02f8fed834a026a346cfc90086106c02e85d104921024205900f11ce203440a88130fce21b44678ff326be2424217845d08be56fc3468e7d1fda0114095805f013606140d2815f1f3604dc37b83130d421b12346c899027a1a949ae815f1012144428986c50d8e08a40b584810e3a23bc37b868d033156fe44c805d04923aec7268eb1027a1a9402f88090a22144c28a848108aa137475b4ff39fe63b2a80fc017003e56ca7f9cff32b4e3dda7f9c04311ce3fcc80f502f825611d42824ff3902a21b43f3805d0ba21024205813d02c24db40e784a51fe60c4c00b8025025e038a7f9c6a11fe5403e204840b081a0c5419e833706160c3401285a505323ddc7dd829f07ea1d7c8174ff388360174124880d102a2264404886d0a26185430d936d0a7e40bc80784a52b7d3f267e48fe1067a3b9a7e4cfcf08423aac02e85d104921024205840d1fe60c2c1868137004a3b9c35085a5007e0a644738f69101a226440485130c2a186c29f8fdb1f92130e26195be9fe73fcc473803f1dcd57e633e840d02520b8a7f9ceab1fe655f47ed55ef8812103431195e69fe701742e8880f1102204c4678eab1fe617e433e812f1ce53fce7f08fcf0dee1a947c8833f12363ea274fc8430fad39e62318f829ce710341714e6181024cdc2fd405d9d3e017473096051d3e39e4739829d2bf13986739805d1d3e39e4aed95ef0b6e39847f955db9d560a747b4405d898e0172730c86f102e3a7caff8e732bde16dcaed8e6111cd58161398e4cabff3a7c1398e73006a010c73655efabb60174aff95ef0992408aaf7ce732bb63a7c14f95eeabff576c7608e732bb63a7c14e95ef9cf23dbaaf0c0a3091d3fce739803500ba12947f9842c9ce7578473995ff1e3d5716ae2803700623aaaae2ce6d007a3932802cea12bde3ada792c5cf0bf539ce78f95db1e6e16d402e84a51d3e57141398e73085a219c44082711e4a401478b4ff3abb63a7cae2846508c23fcab01c333067a3b7ab00c257290610b202ece9f04ea0172affc043006e3962afec693270957ee6a6837d1b5557de2d28298abeb04f480f55f3827a3cc2af8c6f10d8957ae1998256ab9300dc217939d01015706349860cab3b21dc4024ffd90ca10ba43ac7bd10e93f0601b886f10ce1f34440808306fa4eea739c45f08ca39ca7cbc59d0cad39e6204840b081a0a4cae0829080bb0174355c6ab0b6e16d478f46ab9faa170c79b405d9d3e39847fe805d1faa010cae28ff304ae205443682731d061184217405d9d3e3ff43558e612b3a39e420d804304ae205443689090d5639847fe804304ae203c44095c508161034aff8fc100ba09dc13785930b3a3e5c33e86529f2f17e42fd86f708be3e5a7e0c04304ae205443695c51ce6117c2174e799d3e39e4ae482569cf33a7cae28fc10b9e203c4408e790bf217ec37b84631f2209dc7364e79901e220474f95c51f82173c205840d0cfa39e42fe84631cda017413795e98b2616743294e799cf23a7aacece9f2b8a567474f8ffd1cc2572c7f055e38bf619f432a55e184e63a7aae4c0352bc1566e0b59537269f4d3c0ca4ffd9e3e3ff479b55898cfa17eaa5fc62127193ff6ae28f2508be3ff472c82771e2e401446b886d085e01047685005ab121bdc7a04ffd8b9e014422f841b121221943d98445099a219c440886f0f9a00dc0408fe78bf6043c33e85009f3f04ec0af4f858086401412b4f8380a2020a7b6c6f714553d8e01f818f2abd398618a95fb1cc23db47f04e61862a57ecae2840b1cc23cdc7928f1308be3d8c78b82771cb200dc0288f410d4e0c8c78d959b0e7e10bc437886b0f9a233c04186bf1efb0614aca4f63863a3d02730c3151efa398418c80432b8a3ff48148fa50b9e117c13b8e8d00a257ac2174e61abf63e2a355cf631cc20c54afd8f6d0d563cdc1938f848d570c54afd95c51efa3c9479e8f130d4e1aaa7bec3152bf60c9c19982711ef93db678f83271f0139867b195c51cc23f047ea8f1f0b9e09cc7368463006a095c40788810bfa39e637b82711f21398ea5f85f89cc33d8cae28e630d4e3e7c7c18f251fee398423295f52bd23f9c40a84a710da23d2730d5c51fee58047308e790c2a57bc7b64f839f3e3e0c79e80432be23a1c13b8fa304ae1bdc802c80f110256227c1cf9f0d4e3e0c355c2731cb238fc2e7824d08360ffc3558f2b2bde3c3c30a95f31009398e20d8f632b8a398c7f98f372046010c80986a504ae2054409886d119e10bc218890b123611842538ec11f663a0c8028045025602d40f980e29cc7106cae28e631e4a3fdc12380431fda1a9412b880d102a204c43688cf121210c436395ff0c6b18d44044e6388be398cae48f3d2b97010c69655c988be173c20d8409081610347c18f310d4a5724137859d0b3e0c4c01282991da23c3c020824b0c2a4e6c21755c988be106c204840b081a012400e801f00ba0c4c72c85a512120a644328f0f0496578a7c1c04308be34b669682569ec73d8c81495f72b923f8418a8f41008634b44734e63ab8a3e047c18f131f12) (ReplayFast.packedGroup 6 0x95a71cce391d513d86406881510264e8c3f38f2b919e0bf446183d50d8d3b6e2e18e938086095a724c053031a3b6c7528e931d961a9c192813b1c913b6e029818d2afa569c76d8ed7053e3c0276dce3f2b4e3b6c79595e51eed3cae09d8f689db73d8414f8f889c7f38fc76d833d1f153b9e0298eab831a3e047558ee71e5604ec1928fe11ed31a9c7244f2b9f0201747738f2b069e3e44192803f1f523e6c12b85bd1fb657bc7b44f9b9f023b9c09d8325007e102c40a88130fce233c0af818506923f841cc85c10d4e57c2795c03f064a04ec7f08eed8b821a9c12b82fb27462032724c03f0b82392412b4ebb894e3b1a741d44f1cdb1f0c42b4d45845a3512729c12f01cd3926204881510261f9c46781612b621b1a721c5c3008652142e1841b12123bb47294e3f864e0c9478242f38b86010c20d824904b6575212ec05d0492102420682f3079232bc12e825b100e1ec4307809d053138e614d82a91d42568c7634d4b8536569c7b0489f898e40ba2c8c861120d014e0c68f131e3e3a642c88f1700a60d247688f1b064204ec78f841b00ba1024205840d2b4e3c3c1ce8cad19e6097413d82790d563cdc72c846512124f2c433818511020e6437885fc907b0bf441e880690771e8437f89070d47218420b439f8f42105a029c18d1e263c7c76880531d321a8c47b8f410d4e0ca41cf46a38fce3d0420488c3039e0fca029ce9908120c547688f4102760104353839f11ee1f9c0b081cf00a60fe21cfc5bf08121b1c39f95ba80a73d0435385bf008204ec18a83c308363a6471f805d07fe1cfc36395a711e223dc47c8f0f27461f9c17d82fd02c2057c0b4839f0452014c3e187f503c1014e12480a500a60042350c409081633cc67a83c9189116462c885bf1e8116467688f131d321644798468d8f8a21ba2c8c31b008204ec02e834f0d5e0bec41d87e710da05840af936d085e073c0c2818f094a117472c812b1f4906360c68f41031a3a642c895a71e1d16460c68f1f0d1a3a64350889f1da20104204840b0626009409b80171e621a9418a8e390d8a164425284cb26be3cf443793670fd23c6c0b0815f067e08a43518f168b23063479886a50d1a3a6435083151e3e227c768840908160c4c00b8137004a010401682530b22352c79e84c30a7e144c45087e91c91352e0c68f310d4a1a3474c86a1062a3c7c44f8ed10812102c1898017026e009471c86c70e7e4d9c6a545919e621a9471c86c50de20a04020841b00ba09243c387911e56186c741886b0b22390c21785c90ba218bc22e8e6d1e6d3a0e02087e51c9305840e780e89c87106c02e824910d616449af85c90ba2129c2d68f370b8a3cf271cc04111ee1f9c436816126be073c25280e8913f3cc43528315083616942cb95bf1e1e227c79e8e390996390c36388f11132144c29f93871e56186c7244e7d8f621f82721c73f1c85392602e82491012174479b86950ca5227e44f8e39abe63b4244fced10b4a3cc43528315113e23dc363873f1c71227e352889e9c7310243a28d4bab763c6a350c40908160c2c1868017026e0094acf86a0913f21b444f84a526bd227e44f886d0a264d7c29f84a7270e3caa350cf411e623c7c76880410d423c6c19d8e391a963cf4721c4cb2bcd38e63c3877f0e7e1d8436384cb11ee03a43f381cf26b9352e020840906761d149b38d0b1a3a23dc1e495d892374ca4132468d831a1a342df8f1e8d1b3d040c6c18d0b8617047f0418d8d1a390c0c6891b1d96390c346818d12363a4c75d813d1c72010c204840b067a1a9412b8fcf102a204c3f388cf02be058436286c70452352a48dc91b1cfa404c814833d027a392402182571f9e20543f3886d02be05849af842f030a063c0e784a508ba3e947414edf802e00940724e7d808609ec76f833d04ae20543f3886d26be10bc252845d26a2073c9ae81631f3606140c78e7d2b7b011404d9551803a039276fc0432bea3b7c12b88150fce21b40b0936d039e4d4625280e69f4b0114ade4ef7802e00940714edf86623e9248dcefd12363b0613d8ede92373bdc0218ec11dc60cac12b8813119e3c14352891b2bf23c027eac86d26d93b061b880431e0a580c12b881510da4db42528e8d83e6039a0c6c18d025e3a4a0c6c05d1faa043c72180430d1a0cc412b881510261f9c3e588cf2c0a3b040c6805d0086043c1988257102a1f2cb0281291d190636204840b025239f409e86a526ba057c36286c7031a352e1be83850d460f546a546a385ca1024205837d070a352c0d681e10fea212c1d095510d461b1a760c05d0086043c1988257102a1f2cb028ec104fa39327eace4300861a340978e391d763a4c7658fcf867a4d42736c5c52b81390e3468fd51c863f3c773803f2bfe56b47f08e6d26a3095c352813d0842017412483ff101a205440988990fce233c288851326ba057c36286c70da205ac38e81af04521e543819351120a013c42a820d0f62029c2a64e6d821e00fc755805d04ae20543e59605025239b2b02c04f031e01f2affc33d1fc157e6206869505c54d9e35293669ed30a6c7b44f5b9eb623e25ddc37b070a2eeaaf3c5970b4a195aadfc409081a579a807c4c70a093fce34e860c9fdb013c0414fc98dee1b12346cfc90d1a3a4c021841b00ba17442058fed1ca6013c232890910ca21bc43393290f9a)))) (q (q (ReplayFast.packedGroup 6 0x6642a680a7022203620afc003205a405c35285bf26da219444c8eff027a14440b5815f0836391c36884d3066a1af40a981d52012150c30b87df046a2abe3cf89dd8b064f5c38147df9c26159464846178ad615e42b085631946326c4ee82350f3e160c617938889a715dc00181850de21a942df936d10ca226409e85110a7a1b440b5886b119e21bc3f488711c8e15ac9ae86c704521c743ca84d30e06063c23a8e8489a706bc48288fd10aa083446388ef014e134c30b848e82bf057c80b41d9914a1f7a0afd02d0b7e4db443288990d4a144c09e8efe82af05ac11a87992aa9000e77f8157001a000c7cb886f0fd2057c45a902c82af3e5c43787e91fb23bfc0208b1f03aa40240ec8613094e21944388491202e14240ad8543091e107c0ab8e47205a14dc29c8f871d0a3e847fa8519086a01442688011155e2adc3cf89249f4315dc2bc845b08aa3d64024824900211c3e02f870e9f2f07647ec81d52012129c2188f3b80823bfa612c04f0f611ef63de886a83b3409c0ec8ec5205a3bfc45a8fd90b7e132c0ab85770af2405c09e853709fe04ac74293cb2bb2118439f8ff508a6164c7cb48b5867a3cea0ecc1d9204d1e16254936c83b340b477f88b50072405c09e8fd926be309443781cf03b21e143f48fb70ac2057c18a83fc9f0f055c0d290171f4204f419a815e916b075480484a91fb11e162ba81cf03b215a43af8fb68d431a844374517897a4e62251c5750af202fc31684a2898312ec9b841d589724dfa0abc1570f0a12946128eff1fb2405c816813d00821a949af886510de22643f4851302be1c7419a8517201223bc25f84c1116a22b48138ec510c222e43a181d52aee160c60045178f0a12946129017205a1a9477f813d1fb24d7c43288990a2606bc0ab871d10e2010420d8b1f1c8e15dc2b58579098e1314762902703aa028c3a18d4b099e3fd422d846b1eb2115412480490f61133e28c851709a2133c9a04f71803a03823c2c1570e7e15d42b481cf0f0a309677f8fd9202e40b4020935f027a30a23c2c57502ae1cfc2b481cf0aee3bfc7ec9017205a0104abe85bf027a1a940ad90090fca1f9c254886b11ee3b1421781f308ba3edc29e833b2be1055e612902702ae1e14af28fd88f0b055c61287850efa30743b08157182e30742b28bad045e15d460a81af184a409c1e1902d0afa3bfc45c88bb2baa212c3fb832903c23e1c9be8bf1054a0e947b855e5aafa129c80455238ece160a617c0f901fa1ec20abc561186a158c5db822f0aea30bc77f84a5184a409c58f902d0b72579437895d91fb2405c0ab84310a0e548aaf2cc35163e30ec368879f0b06576445e833512021c0a612c5750af213149b890092bca30bc612847d1839579677f875f205a3edc19d902d2bb33f6480b80410b7e04f435295b0abab40b47ec804126be21bc3f4815f027a405aae0c69b0ca1562e1d283f482b3562c0ac55bf874a0fcaad8c15f27cb4f94363426d84da16b2acfc45d27952c7e58f8fa11fb23bfc0209017205a1a9409e8335195a14429bfc5750af24e649a293711d8a3dc415290269c0303fca624cdd88e24d42613c22f28552c7e58f84c5163e409c2638c271d8930a69db815a963f30a458f959f06e21a6c2bb85791c02382c813812f05be3b146d88cdd054a1e9c9bf951781fe19b4a8b559fab3e402434d95b0ab7704f43529376ab63409c255812f1d89567eabe8fd8963f2c7c2bc853709fd55f62ba857927324dc476284ad204d30a658f8c290af254f629b84fca90b2f1420b54498f46500ca14d4170d1530a62528b1f098a409c6138ec5025e3f642dd85790a06117404c82711d0a3cec7ac803511ea013c9ce9448984f0aac79d4c1f8f4a10425e2d42910b92c7e79d8577184e15e460f8371163e30a433087a30d1623b4430940117f92c7e17082dd17fa2c7c5e287a70476105c07a885f10ae1f6c9ca94af053a5312a24c579010601f422e810f0a054e9ea4d874a91ab233c46a4f2b8d4e04ec217886510de21ac9d187e91e554e1e19e82569a1308c468453718aea15e49b3c62109354d4602f8454a0c71b440b587a1070a105c42d87ed114a24040cc851f08c61c0a827c73b03960efa817d3d70b0540a60349448a0270fb49e44fe18f564dc27e7c38f06d93eee09d86a70652057c9d382fc9f53538c2fd4f9b80ae09927c8c69b0ca93e3e14e90889f173e2c193832920993e2e827833d20c53e062ed84569eff169414b4f77874a4f027b4c3a5052d3d8631186529dfb0b24a8c4ee78d36194a771c62d09413b5e0d1819f044d3b062e8804f04c9352e05186131a95392e2e7846300a21112724c5d129fd390e3e288069c7f173c23185fc9c73206c3da4d4b8956123a656c8a10d431fa40af449f895a10b2179c6ed2a7909762ca859309ba115c00e849e83af206c40741d380a606347738e49069238fc71c81d31a963dfa0e9c5c30086106c02e840907fe10347218f051f76392c09d8257101a205440b87e702c2073c0eb81d30d420d4412e8d03195a0bcc07b87f31a0e23142bf425d839e1a841ce825d1eed390e02e840908161a9c7b08ee32b4e3b5c721839d1dfa33cc1a78ec09ec31a9c2e1804300ba102c09d8f6104ae203440a881327461f9c46782fb02be1b141a781850de20e647c74f6182761a9c2e180431ec2) (q (ReplayFast.packedGroup 6 0xd9a7a5d321034d3d260d78f149e7708bc0ef4f15845e078277fc22d296d39de1bd83791865397e3cf95369c8b10743d9880908fe392a696c6a705f531663cf823518b2552a60ac33d06523c52464c45f27f522ae2bc812f0a05204e09e958e8fc700fc9aa82568c2f15e430b46198662095a300c79f2a85162e2f580a704ee3d4422f858b0b6a10bc433888110d6233c43787e91eae053c7af86011eba18643f1833b1e9e1d7caf147e38d4a15d49ae86c70e1f073c39f85688c3318042628f5c8c033d5c13b8f5108be162c2da842f10ca3d7c35286011eaa10740a786131012091c786460184ee10740a784a309823d247fd8f5c8b9b158c27e458b80863c3213bc2770a8315dc2bc854084ef17ac13b80a68a8715dc2bc8f3a84ef150c2c58e5f0b9a4d4c13b82711e9509de2c58e5f006a16dc12b8813119e205443685772b1a0614300845d0a7a1bc477f82770d8918062178f508b9b0cf477f458d8b6e0cc49a9800b1ec5162e66e8e768ad7577c12b4543827a4dfa13bc6a526fd076601f9386829f17ac2e485d10b9e053c72f870f014e17442e7814f1cbe1f8c7a98619066209dc7a5414f8bd6029c2e785d11f0e119401b8d2d0b9a16142c4856b085e219443788990fd21f349bf814f027a14440ad8513035e07620a7c5d10b9e1f8c9bf8f8708ca00dc2c2842f10ca22642c4814f0a26062c2e785d11f0e3bfc3f1814f0b1634b40c3856b0b9a162423280370b0a10bc432889926fe144428f88ab0fe6229443388810b96150c2a28fc51192130437a8c150d0218022c5c465006e161421788650b16163402587b101de57220ecc087010608ac026804b03b2147a3f1cf870b9e174477f87e3008217bc30c4e41808210bc43293a302760becaa093ca9a5b15dc2bc8e4508b639022f7c5850bdd1f8e2f580a68bdf34b42c285890bde56023e4c7c90fc54e2643488db0c894dfe2bb85791eae116c7f84e7784e63d4a72fc5770af239dc22d8e5e9e9715dc2bc8f9908b63d2a41ec247107a202400293aaa6e34ca43e3534d8d8e010c9f64fe7809e17f440c82648c3315dc2bc86189eeb02cc14a4f038f9a21e276cc04f2abd029e0538e971db23c0c77ac4c90af21a6c9b84ed9814e3a5c9bf80031db23dd47754ed99da6091c76c8f07269a000c7f385b7083e20144368eeb0086129c2164ed98c26185477a84a31db14dfe28b8ef4a6e304bc280534d8d4a3bea46ac8d50bf140b62bc9027898e134a804c23926993fee12585b12bb93fd618783c09f830dfc71dc195283a104a704c2e10ca9029e05384c1014e128c0018e090b623f9c76c824b0c2a3bec7838eeb084238ea7dbd4e3277538ee352939b1215382679f80a70946382471d4c158aee15e42e885cf18293dd6813845f1de13b5628393769c770aac14e8f749c1313040534de188ca23d260acffb08b63d72560c4651f812a9e3af9008931f188c14b47d1826613fa30cc5d10b9e1506786845b1e51146611d84d18f4e105c9c09404814f3bd430c80a7098a382478140a79dd600f400185b50952117c2168867110221ac467886f0fa2028c7f385750af23c1c77d86a5014e17dc35f867d0e7e14042b4810f039e0362053ceeb007a16d4254845f085a21bc3e888650f66028c20f8fe71c7615ac2ba86f10dee1bd47708e471cae0144725844709a214645538537182a3edc2a185411582263c49280a6954f37845538fb69c8f15dc23a81a50a79186630c8eea9c130aac769450d8f621434404461980063bc48138ef5095200f42da85790aee116c76a8fe726da219c44086190ac2337472b804f1c8d186630c8ee51c120ab47814e098aea085c10f80c303ea402230ccef5095200f400185b526da219c440886510e221b477890271fea15e42bb845b1daa0924051841f1fce38ec2b58619100a123c39085fd0bf61e743308e08a04f15dc2bc845d08ca115402f8e569c13219c4408865265217f436688cb112a136c07e80ff04c91866254803d000616d49b6886f0fa23fd405185750c2618642428f0320120f0c2bc81cf0ac603647018e09202f08e4a044ff59fea000a804c4c50ad13fd62bc85771de2116c76a8fe71c7615ac66e8e571dd612a478385b3009e00c40518465085a2194433932910e222041338265092212342fe85fb0da603fc33186190dea525426d4fe78aee15e42e885cf1daa116c7784fd990e6392a7e2c5770af217442e78f5508b63faa44bc89709b13ede284843f0f6133762bb857919b93b162da8ec49f4311940414c158aea3834aad8c149f2f03d4a824f878aee15e42e885cf1e773d4422d8fc49dff15dc2bc8f5f08b64002762c4650bf93a1609985029c8f15e47f395c8963f505c3444ab78a6a140a45ac0452b6d145e2ba85790a2d1bee37d89011191075602b85d50889057e35293e526b9000e7ec815f094a40b42df8003030a15dc2ba8ab71d0a00dc77f88b5202e1a9409e81d50d8e1b1439f86f10ad214f40e7845d27f1075677f8fd902be1294abe9009156e3a1480b813d205a1a9401b85bf083623c447b88f9113221b4289842f0906117423081d4956f3f640af84a52afa40242bc84a91d8a185e095847509fd134e09784fe82bf3f6479d902d0b7e4db443588cf202e1a9477f815f116a1b120eacfa11fe9029e11a8583117a22e43f688ad0f86) (ReplayFast.packedGroup 6 0xc241b456eb83960fe2b74c16f2c3938ee1198e3aadcf0dccb3a561f82d208d41ba961eac2317d49784e3b82a60f6471d430386060daa978c37b2c211d96909846124191c1611a96bf117a22943f686d102d6147ca988195087e00cc04047018e0a1d9438050b3a1664bc423292dcadcb1e642bd4eff81ae3bfab71c10d044d5b7e35e879f2dbd5b861178b2ead1f035cb4756df8af65b7645e88bb1202237437f876b27795b6611796d8ad6f5adc2be56db81ae550ab6cc57d1176035c3fb8f48adaf02dc14a54aba8f652aca6556d58aa6086429556d39176035c3fb9426912303fc0b78890a3cf05ac8f356d1909a200ab67c90111ba5ace35e96b2912310d436d8890ad9b0bcc29e56cb827a1f8ab64c8dd29e9557606b83e32ab958a61ca9628ad8f0e249b156c58ec60e8a9a7d34f0dfd5b0e1d28292ad831e7c1f286430d7a1d42b5fc79f0b055af6012801f02195aee9c8857ca7ff4ffc2be536385fe4d8ab5cc18106dd5abe8be915908c607e29f0c16f0a394a369f08582a2fb4a348be96af24415ade9c88f14ad6b0144ac996479e0602020fcc1f92c8d5ace3a4876b0dfd1a0e2fa8682ad63054c0ca56af86520cf48f556ada6ea3e6ab55c48726ed224644884daad530e141bc8d76a6df4dbc0cc56a782d2522ab52c2ff20255a8e06b9426ad430bfc809969f84320dbab4ec16929bd509e11783d1284d5a6e1eb8862ad271e7cb495699886a5a5e368851ead2b237447f5693846a211ab48c7a30af545f6946915aa2b345f48ac568f845e0f8ca1256078bea581ab46c20509b5211e4239540ad1723eca4d94f4ad130f8c640568788ca118c903555d82a6066a03ed55d00f95a162e794c0ad07010c9b6568180a2585c792567f99ae17d4676567d9bae1a0c6aa567b8f221e3c3c4836f0762089ab3cc6d306fa1c0ab03c7a32c0e160ab3bc7a72915448e98c9127223e129c891567587b2218a7a5c59b0b323d2a224c5d5089159ce2538430ace304f4288566f91a24ca47cd566d9f36075c12b566b83020db2b34c01f0135599e01a803b209159962309266acc742f4974846125e9598611c81178b061f6408b4f9b8baa3e6ab1fd2fd229212a4974508b829658fa7c5c22d07c223ea3ffc1af0ffe53d20fccf8b20ba0c9484541e589b24d8424841e3874a0d1a0cdc1e303ee07920cbc19b03f2065ab2fc1ff03bd44661939118acbb30246cf83851bcd596e1d283f8acb314ac29e565796b60ddc5a54089838a0222b2ac7a123cd594e60183831bb551e690f907108ca483a90bd2b9212a119495151e7846651e28acd21722b20ca48f35631816258c290dd20f21d612a490d56518c7636ea6f4c63b0c7a37a2b27c1cb07815936027960cac9717447609649903217eab23cf8b20e555c63d082332ae1591611996438826164438141bb9a32218c69f4155a17242fc22f90b081571af43ca80f50ae608c437f890511fa1fbc44a820d2aea231c0ca819909b204e4055871d02a6055403781bb0f715906033852508b158fe1d38310ac7b08d436981690f3e160c45e87ed10862404a6f819506521bfab1dc7c7010158e63ca86bd0dfd4d063698169268158de3cf9635846a160a7b8c0131ee158ae8f9962b20c958ce34688c8ac63079c070562f8e3a231a9bac81f10ee4dd2afcc0152bf158b602895c8aae35504ab88412ac5711848fa56298ef61e2430287148d071e743415627806641a2b12cc2f11e1588e1d58296ac4308ec4ee561f82a65552b0ec4350a3d586e0ca81ff03b55866231846525c1218ea02938110c5585e99b8080ac2b158c28056139d8245923fcc15304521fe27e7c2691f9d58463698702ac1b00dcb06560f89720972b06c0812c174e7447a560983820ef2341c6d30d061c0c48088e4ac0f22fc46f8682ac0b21b46f0520985aa19ea896d12d094e44aa872d0e5241212ac87050e5895a129c8725603895244c2affc0b301c939f673e8160abf3007404d55f5a5da4c04254914aabe300dc23295ef809e3b049b88080abcf08fc0fa55e580be115aaf1c6a702760bf2aefcfa90859098e994834d04c55776346842cabb304ec69655d581760a52469c41b11a54c9611893249f9316cc7e4539b846e4e6a2f7c0430bdd3bb61938eeca96316eca584f858b6a3e127b1c3311ec5549e1189526923f0f4c48f5469846e51a2491c329124551ae2eb946aa95308e4a544619807e18623c2c03d0f0923262da88c89fc310247f055cf880e573aa65c0ff299551ee0dc947aab6f08dca57558d87d250d2abec5c32af9513e1ee94429f9f05d47e74f59845a513a485c41b1215242620d890890c71e9c431458b8b163d62abec0430859557e1fe81c1078137862da8de08bb3175c2ec8792a9bf1b4c1aa54b786620cd4839549580ce1152a35c61d0b8a16b29fcc5df08ad4f960318226a75703d426b539b881e4e5c481539982761f8a943c5d104c945f68be8327064a46c28bed17d067a4a1a946d399251a0cf48bf5399864e0c948dd537fa98e0c429aac5790206089a9a9c2330329266612784230bce4e3a4cbc997133216b27e2c22d046e08cc5894f878cc203d442f885d0fb6225446f946b02393d7e33a85ac9ebb08bc3d394de9eaf18ec3cb86889eab03d433084da9ea702f42a884a09ea302cc14b4f4f8e620bfc1f683bd0432))) (q (ReplayFast.packedGroup 6 0x3244bcd8c68af3f0f446be4c6f87ba0f1c6374ba7870a2e9a074c019004e03a2bcec63d28315e6e1e393deaf0f0a0c70057678f061dec3b054298b0217d4a1457638bea1a2ab87cdb91bae3744b6c8c82994b5e2c65287a1011d39de73b9787070a2f9a89fd13f2ec53cee0d78f3aac531e9420b541786f60e145f1513faece0e14b87407980f206625d5d691107b505c34345939ae20de46184303898a0c0a2bfc77b0f120e5438a4303826604d417082db0c3a194c2e28303072620f413f430385b60b8430e86530b26138c27885c52c5204bc09983030c62159432d979b0f1215fc13f8259227e5d143cf94191756211ca1397251aad44fe6ea8db518fe369c06b85f5208e44e43c8c461227d15febcd837107121e44ba2879f2832509c1f6857eaf3730146ed8dd72f1b08d49d656d39b6e3204b698d82a84f36dc6408d8301ae509a9d6c7a3283115fe3c897451756551c2bf4bab9806581c5fb457f8f2208d42be879f117a22fc42188df2d3a1a246ab43038aca1314181812f026604d417082db0c3a194cb1485c504fe15fc41ed76d034d15fe30e86530b2613c4318865b0f125e2c2bf87a1107a5c94149978d275a1e8420b808f070a0f745d5578d8f425e3434488ed10c2105c047838507ba2ec2bc6ce0f193e30c46758d9501ae0e141419104907b18c430e86530b2613c42bf978b0cb65e3441e430385c20b6c3188371072a0e241c9978b107a13b427b84d10cb60c0c3d0841710b6217c42e87ed112a237c3448df51ae2327c6188ceb1c361b4c0b483dd28ea59142318198907b5e2c30e8631062a196c32985af0afe1e8420b885b10be216442e88431202230441488df0d12160c3d08e0f1ae2327c6188ceb15fa035c36983dd056a55c4b4e8287056e591437f82830ba21a9c41e457faf16196c3c4857f19495e661ee8c6d878e31b2bcbc77b0f121c52bcac5d129811a163d286852dfb5084a1f430399420f746768e3129123282136c3892dfa0604b35830304d95e361c2837b2f195c169ed970527915e4e1c49724994b5e2c65283712f265c946389515287e38c2bc9cc632f0e0f74a8a457f90be217446088df0afe38c4bc7c7a50d11329620784170f4a32925d5cbab2f1e2ec2bc8cd8f0506337abc7d60717655e365f08be72c0e2fa228dc6d10a3532961ee8ca4af175d14119822d1761318e631837917695e2644388baaf0f39dc6b95763aec626926bccc3b06f235e2817c79f205e397abc2c219044203049905783a9be07fc1d0547b84725e0aa20c79b079651eca20956aaf070344a1257818b2258e2055c3830da205ac055577f80ae099ab8ed71d29455df62ef867aaecb1e84bb2577b81ea03cc673484590622112bbcc04501c55dde38f8b68aeeb08cc1148b2eaee70e04b8557718476160abb7c79f0da22772bb5d76b17ed2c9ebb78b2716f60e0c58c4b2786fe0e04593576f94562d2c1c28b1499570e041bd8caaacaf0dcc65e5511aa22595c5bd5511aa220e041bd8b48aa235444515572dae5a14aabb6c1752e915c8e17f97230779590e369837b2c85112602b844896c3011404d4b1796c22c5c1c2837d16b52d865bd8b2706f22d82b10c239155d11463d0962080d71144035561b8452054cb0d43d9845a0f6269dc1ff1a750f661ec9642889b113403555a580265692bb5c3831a195b563c187892da95da622f8f24974f2ea41bd8ba6aecf5c3c1bd8984aecb1e546ec576395420de4525576188be461abafd5cf10bd5d7695c9125095a4a82044c1c701115d6e3d08412aeb312a48d257578c7254eabaac63928115d4e8ae832923d95d463cf87a11ba95d3e1939180ac871e84b21574d820201aaba5cbe906f6300aad7d6a92b5d59163d09644ae930194b93574584765d12ba3cdd52ae235c2ba2c22f046a2ea2b29d6531a315d0e6ea823518055d062ef8452ae6f04040be806a8b27164cb9b573f80420074009826b264601aa986cc0f070a37da6f6c3851bd9357e0b581691abd284e509930d14560e144c04a1394262a841c1898aae7b1e84b9a573b980208a463f4e3b82d638ea5e8c38507022f42b9cd4ed05ce3602b3ec3811ac51e466ea8da70bea59f23c7c7910f061e3c3bd85d92de65cde2ca867aae6b1e6c71a57338b76583269dc22d07b25c2c69d81daae4f1e443c1878f0ef65c9ab98c0b1015e089ab97c14b074e0c2ab96c06308ad5a3636884352d1a147ab95c62705295ca605d8226ae4f4f3c137572585fe404cb91c21906d55b1642596c4a84f5aeca13572180260074074571f84a2094c545964f14a150c606b9430ae3b4c6cab5571b803a115ab7bc6bd0f3e5bda492c1af12495b4eb698582ae33189c14957179152217ab8ac05b03055c4e31d863d1a5d5c461be83851aad5c3e4c5837d146d5c36129836ea9e310d42c194f128e95c2e11683d9082559d61c09674ae13167c2d2867aacbf08a4209885b10be1fb43fe965ea69f05a4369934eae0f0dfc51555d5877657541de5705838e0a52b81c43d26ed5c063cc96f982a65be2b7fc1c107d60bfc1de56fd849e094c1b456fb8c4e3dd2b7cc2290b0622f445d87ed0fee597eb2f8194adef5b742c156f5921a1d2ab79c5d70c194ff630e86529ebf19dc7af4305860a0ef20c9d3fd0325580e968960325895bc600d802901d15bbe1bf8e3aaddb) (q (ReplayFast.packedGroup 6 0x1e5417383772dea20fc4259782b097500c9c09628b09312ec7a35425845e5092c23c5db08a560fe022983ea9371d2ca4d975aa8e3072c39d83bc8b27164c6ea472f8e5e154a39bc1cb28e11cce39987370b59503e2df940eb08b00f4246887d0859610e2b9856f015a186c2494fc9866a3f229b0d3610925610622087b311a512362b9856f09191ae635c8808a81f10bca07850f8d4a15bc2b8850eb07f02d4017583d816600ba357c56f0ae21a94218940f0a1d122e2b9856f0c26122a220c5730ae21102246c0a309190bee35782fab077184c248583980620202560c5d1009e2194560932929fd60de2c094b30a3d60d620586e30f253b8e05f8ee2b06701a4c1b56878dc21c52b32c019004e0392985d30b04dd45eec19833d064e45ea931c4652cc94986930926308c6420a3b2d8352d0e1d92c1bc5e708ad60d6837906908be41aaa7dc3ad29f560ce8ab832923c960c6a63830cb05f0cf43f1531ba6360e8ac16c22b07d2033c0f0582b8e620f02c14c237304f0f7c04754938456524ac12c237078e023aa09c0ff2825608e42f88c1145960862e2860cb03f1b7c36e85acb03b105c102885b0fda53f2c0dc23706f25374a9349038cc6240ac0cc6231ea14f8e3d693e30dba1c52aa9c2372aa5605e3688702aaa7554c08e58158dc63f3ab4bc16b2d2d53f611894fca83b5074b1458138ede1a2a2a2c3852801021e33684070ade216c42f8857114a573c46385450a3902160438001010960461f5952882f7108c02f809102f5603e2299741301b178c3c9482d81fe20b2c05c5d90c195ff6ab997fcb0131ca4a8d5807849e0b62c02d3c105b15fa613897e8b00708dcbe6580180c61152bffc237011d5ff66d683c51b195fee11b87a51f0e023a416c6630d1220b416357638f3a5d8aad4c573080e19b4ad482c6aff324043eb57f7aaa6046abfac175034d056601f8158afe709f413d81a6aa3b093c2d1859b2a395fc6bf88d0d07be3492bf8c3d707ca36b2a28d451023d5fbe38f951aafdb0a8c90057eb84560fa406787fea74f0f6c3cd93a72a59126e314849aa8531e74a1457e984e6069a488c7a11221546e1e382830f4a198cbf482c503f60804a8d57e9905e4e544268857074607dca1f54639c025324409c8951065058e3d29463082105762e18812800b058c002815c984f1e8c61357e784021362bf2c7a30f3237722f0c6270bc15ef62e197bcade718c4b7957658f3e5d92a2fc73128bd5dd61189774aea31e74ba8569d86fa5a72a3ac66d28e959ae376966aaa270fbca89450d88421432267c573099d225e2b988969c8b173c72257e3a24a448422f911ea7f3138c9fc57e18ebe0d2abefc2ab23a1064e11a8192af475f74bd15109a2120aac15291d4a213442414f90e0afbb5f7cbee46258c4a126abd7d21f2f5e4522befc2ad05460aa486c57ddaf9e437c14f9106af9f0aacbe757db80be4fe2becc5d70cf55f5e0cc941d081d58062e180432c014fb62df804127da1b22bead7d52fa12c7e3d18b1f2d2135be0b4816b1add5f1ebe396288d471e9411986a311d9482617f93da8bc3178490457d5a3a20a9486e57d38b6e118c0289372afa347e4893829d24a95f3e15282ad23a55ecebd982a505564182bccc5df09c619ea9ffc23527fd53aebcc94eaaf9b5f1ca1f57cba07a119488f57c9a086117c82352f788ca118497b50638466418abe3d4212f1d40ee14d903aaf8b0a8483057c3a6424f729e5c13d0b7e4f2abe0c5bf24415efe0278051238d5ef62dd85b5243d5eee2db85bd0b864ba2bdcc03726595ede46797b58d4a1b1ab5bc22f2d6d3d2e1e48f4aaf6740ec14f9036af630dec5f257af853a49b27c7d0491f1e41c2bd6c04f26e55eae02797aa85ab0b54b9557ab8b7a4dce01a937304ad5ea6907926505364b12bd0c051009e48fabcec6a52f17010499640c18ac20302bb6c6a50d815cee01f9054ae1f16f412b56f38b764e7ab62d0a325ae480c96280371bc2520c47354ebade631fa83fd07f053e4192a13d251053e47ca633cc6718ea0f446bd4c6daf165cea181c385182d03062b282e105b60c0c060857f0bd614e43bd87830ec20fb41e1865b18da5cec2ab94eb284e50ae3d1942a98db1dec3c1876107da0f0c32d978b27be31b4b8781ad2a7a383c6758eff01ae0a0c3fa96c51a8954f63d28bc528853296239827e81830b84060953d19495d169ca8e00ade70f446c04c6787ba0f1c63340c1994a14dc0604f4b835a35126c7c22d2c85030616d83031b1e5c646528393012a090408182e1025e137c7a593d101813d2e1c981a72eda09fc0238f4b2de5363e3c1877b07da1d82636cd9518da363ab87d7a1193e31b63d2863d18da1a226a8c37d1aa1517e1f683bea69f4ae415591f698c70df49a74ba7974e318a652d74507e20fb41e182e105b6196c652855728bd5b4e3d1979ca8bf0f0c1f683f12e7653acb8796d30f3a160c45c884b2f3a331c63b8d7d1b660a0ca2f54eb9b9a360463f8db5199a06bc39480d7050653aa652c2db05c2155c3c48ca510ba237c42b884b0cb64f7cbd4978f0c7a38346c7952119bd5ea67158d952a4233aaba2c3032ecd5d0e42888311c015ceeba2973aada73754ba197512da531b647588ed118221842c1943f289e31b2bd3d12f2f4b0aac90057a3a262497414e9202af43) (ReplayFast.packedGroup 6 0x211c4f7898b154a157c546802d004600a400d94ab0ace264aa31c0290b4e29d614a8d36911f256c01680230052006c53a84f1310e262c552888f115f155c546488f950a2a544c58aa5108e27bc23e94cb2956223c4468a53115e22e4a7989bd1a6e0a04a3154f391de1d8ca22495b93162a94011801b005a00a44ad85611325256e4c58aa5108e27bc4ad80f3152a08e42be88bf0cb215944de80d102351cbe212872e946f08e408d498b946e262c4de85630c8629f251bd4f330fe29f4c6f8a372dca2a5251bca952a462a743cc898b137a28dc42389ef117222ec44688dd29961d3454283c33182638610d821303e9637e06198df025e256ac6fca950f32211c4f798c981e6631e11c95070b0561fe4c589bd0ab22a32104c3d3041153ce4c594f2aa472a5442389ef0cc62c7a550c6632759262e4c58a94946f109438f98c69317548cc3f898b15421e5451b884713de101c212856d045e160c45c88c1119655d4c63587f908e27bc331866d153a13ac542498baa46632454a879930fe2a342978a89108e27bc203892502d614e44c558c9908e27bc07980ff12b613b4542587f8aaa548ea91987f31be13cc54e587f952a08bc3cc8a7d108e27bc2128a850b0622e445d888d0fee2374a6594c9151a1cdc529987f09566322a91ca95045e1e6453e81cf0e7e10944ad85830ad222ec39b87f72a46294ac6fca95045e1e6453e81cf0e7e109431c858111762374c648a5331bb1cdc2b4484785b6211ac43c4f71325460ec439182b1b708e49d658d98ada15cc56a57eb8f2e5faa3fdc7fb1e914a363d181af02a64a32c6bc42302d205acc6aca4531a70bcc57158d18c7655aac67d8cf16061e8c58458cf8f3a1e7c57f58cd93620bcc4e4503ba07e40ec81b58cb8cc24eb2a91c0d130fd28de21186d30da228dc1798a8891132214444888d117e548c26c58c58cb25532a79c56313793b5617f8342908f0b7442398c30a0124cea148aa0908f2a74c618a8512b60ae4c6285030a6a14dc550845d152a1e8c11c86610846262cb1b806f00ea22e445f941929e6223432c88df0c263d54aa6868b0146173c2d889330a2a0bccb568847146d24ce4c58aa1152a24cc20c8a8918b2155454685091da963164ad8a9d31862a14c628a94b1930f54ab558c38cf2630ac63ca530e3a1cdc54658c581ea4f1611c93c4914f10d4453946eb187108c212810b09cd630621184250ce6139a9c0c7a72a9e4e04c1258bf8f06139ac5ed54d28fe380299ec10b2679442617f9108b1770b7414a58b98c724eb20f1c1e30695486e11e952aa1cb439490d58b7b16e0ce48c158b7b16e457c1919150b16f0c8419d91eeb16b1d643a98792b16708d411d8c02b163178c3768f0aa84b06b41e880d728494a36117928cb15f0f2cab5500b895a12a480558ad845e5022c55c7a90e2962a62f186e11e155f6e266848ea50b19ccbed517ba2f64a12c53c61d0c3e1e4ac52c16906fa54e2b71d7312dc5628e4529696b07b0f7459d4be997d260f41bc83751a3162861988720af775eecc4fd7bd241e16c4906583d97b20dcc6014be999fa2fa41bf8d569f5310a42e88fa8ae07094402f8423008a60f2ae5d15b064247aa9b7c5bf0b6a4aea17ec6a705f91c962da85d12bbd1c862e195ca81fb05ac9b7969681f311f40d788ef01ae15243b687210e4a12c40ee84b50a12136426a85bb008203e407e97029a9306bc6a4589d8ac20ff2c4dc2392d7d4fde9fb8004ad731bb4b5c4fb788ca3edc6f05285a50a4842075c4df01d5626600e80152b654cde99b85fcb12f13fc17084fcb12b392c99c8ec0a3cb12b415591e48a9f18a42a784a0b1271374c195891817e18b414a588f8172138424e4f4d894a3d32c46c59f0b2e183224dc54f093518d62dc86a50c6a5ed2c45c69d0a0962263d98e4ab10f0c9c19c833d22f1460e8c18325066e49f28c1d19b063e460ac42c0cf0235514611b83dd019e5142c41d43b02311a0e1be8682b1030de4be3587f835a0f540f04d49845e16046a4854ab0fb0de4a6a425fa7460924353813b10121ec412f8d2c8dcb15dc372587ba98e0c4ac3cc0d71a895686352813d2b4107ee31e978e823f56bc61b4119823207ec08f58138f3a216c42e890111be604c38147f3880a05a43f9587784320ef2c3ac79b30e706bc6a2556f81ea55bac38c47d0b0635242a6586f88d6139abf5c63b2fd5538ea718908860b1cd4182586d81ae190c15b586b8c621d82c34c5b508ca5722c33c83d28055bd61e796f4b0cb07ec3f888e0ae530a4405b9728b0c7198ca24499394fa29e401749919326264401754dda9ba5c1c60d54dd87020e145e942fb846653720a2c14505f5618631084a0b0bf2fe46a783751a1d617630186050b59616e2d4859b0cad443e875829b221d539ea7380d8b0b3168c2cd860cb0af0ab486e4d9187be0f1c6c85285a2f64a1419291a6af8316d4be04e378c7a190c71b580787864ec2aedc59d0b2a1832932c251300d4426371836a86030c041b34fdba9ae07d278fd10924ca483c14e913a9c7338e41324eab9e3e3aac78f80c30556576cad18fdab0ab17442fd5853a6520982c28c233046e2c8ac27c79f304522463368890b09b092c05087b09eb717047ad97b4ad9f171434a865091f71e6c1c088fb10b65b3c42c57838d4a144ab7ac6bd0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c014801b000e25f42b185591322266c38e8073132a11f42bd88b9111a22b4a65944712fe0804a2589a100f20b7c4a140798f3215ec45d8887263901ce4d2856d0b5616642d385a1318625fc20380730a5a13c44cb89430da208e42c188b9118e198c27789a080e7630c4bf8407134a15b421184250a7a0bcc2bd8985117222fc3698659118e196c27380ed0206250c11c80d30235001ec7c87990846109411a800713b6158c2ac858315922bcc45e88b90e3a1fb4421888d00e62b9c179852d14962ae403c8adb02ae63042738b090cb662e20abc42305e6292c0818975227e549a03cc169127a08d420c9871299611f410081b3036e280426b84d9108e10dc21c876f06f20d5c03c8e3880e708d43cc85831172223438e851502d614f4039876f0ee21b6c525815715b661c423e97e682af08d42b698c309e228044ba80f30f8606e453583eb05fe04e61c4834480e7145429e87990b061c7445c856d00e62b6cc618a01080e231c4ad84ef161101ce3cc8583118a218445c888d0e3a61c4a65847d04022804a258847161213ecc148974800f001c007c7ed117a58da003c23531f21e6418a84190846109403982f331fe18d429e85630ab211742c188bd1172240445680070d9a1b3c3688937157e2b7c00787010d7607fca9c8195006604e43f087e50f6620244358481085e564496e413982c24d740d9940c801f108c17986d1157e1dac11a87990b0622ec46e86f30c861d1a003c2350f32160c45e8901114a108c17984250e0604e4003800f0492093449c8937126a05ac0ab96972a7205843f087e50f6621ac725890908fa49fc91d835b253904e63cc82350b0622f448086ff0d761adc38188b9115a229420c82030eda172c0ff9539032a00cc103954b157e2b7ca06854702721204a088160840f00cc2e5813d26ba1f843d98899101214443328e4b2d2d07fe20c81ff02d6059c55f8adf281a511c28884812ac9080e3cc82350b0622f448087030dfe22e445688a5118215b4101892b0cce0664103816b0d5124ae11a87990b0622e42b6819502ae081c354d62f15bd080eaa58adf0e3a503410188ca8ccf00cc35b88bd114a230420c8425027a4d743f087e50f66226443597830a22242438e9697119601447258fc7090e1ec231ac2350f32106449598cd139205aca9c8195006614f422e8583117a22e44528901111a5a5caa586a90dfe1c0c2e78051027a1aec9ae87e10f66226440487b111d25e0c2448c2f0cca1362039d13f046a1e642b684190846160c45e88b9120201cc45698a5033226c4498816503fe081c0b581670ac6156451f8a3b148214ac38e9447281a1b2c46384810d521bfc38185cb0a221aecab24073846a1e642b683150832210c03986a90c6a05a4369969d2cf255040ca86ff049a04ec2d985d1009e00cc9ae87e126524e8c4048583250e0bf445c86672ae918d63cc80730d52229411a8315083226c449885630ab2160c51d8a411176221c612813d006605843f087e50fce226443588f70a225a5c72f98170b9e232435d86351c8a12ba354c6a90d6e1bfa612c2350f32160c45c88ad084610940ca815702ca07fc51f94470a5a14ac23e8a390f1228f403d84e70206253a039c843114a08d418a84232a9601cc0ca8169147e14b48d091ab08c228e2039c2350f3215b420c80330b0622e44629901027205843f093a3184a4b7c0dc81b705fa24c451f87b10a5a01cc51c42fd8da65a7417e86fe984b106421287370ab226d449589b1036a3094aa05901915a00cc212940d25be1cdc2ac89b5319a26c4aba87032d3a1fccaa082bf0b9604ec025826502c21f9c40f52df88462b7c520852d2cf22ab4231846525bd63e64d48b11046a1e7c2c188c510c263e2c7fc385111d633621186d10da66332c7ec88f31f70f7c9ef58f98a8a223ac7bc84712fd63d6303827eb1e717ac61358f18f4e1e6c58358ef87c261d2c76c4fd0a0a63ae08184e6b1d31004203884713f9639e21a9474b1cb2bb4c71c73714c9637e3d2868ab10f1984331987f95aa630c4fe498b81ea03cc4c558778ac62752969c4a925a52b3614a83b89387270c2b185651599270e4e1856113c15dfe4609444ad5713cc275897101a22b12b05c3710a3152a606894a8aacf198c56c552387ba5d6a0efc22d035e077a3a5c71d0f361d2aa79c401080e4eae42389e4a723033c6a2483793aa51444b8421f843e1e4a0a2c5bf0d4e20dc0a24ac18dc60da2552c87110ca1e12214c7bd08512a760e083b8952b170c3c24a898022220c2494a7d81ea29f450d98c313c92a1679d9391288929f607980ff129a13c450d4a538fb656da4f7c2ff06d20d9c3c09876937b2b046f0498b93e6630c55e495b8cc6198456d98c3140124ceb058082915f1754bbf4669898e039228dc71508cf1e043b0416d8472160c45c888d117a2404452887b086a5a34b4c95670a3605b49d584670cca19a42df85072d55223e4c58aa5115e211c4f78a7d150a03fc3368a9514a626f4117888f0ada256c203802d004600a400d8423035e15f445c888d28ea532c3e184351326059454484f90a562a74370893294fb2a5452989bd045e256c42389ef09e613b454e8a7d151b198cb694a53952a256c42389ef14a62a1427984ed153a29f4331863d163d294e4c58aa5108e2a34a318a52951b) (ReplayFast.packedGroup 6 0x1e445d87f7110e18d406086b7132203e4c75899481f324a420c80f88d6f1584003463592fa250c06789430aae266c4be8079117e19641178601295e0f74c7b40879172267c03cc79f2889003e24080070aae003c4e6822900f222e42ab96bf15d901e600385570902003c4e684131146552c2ab8aed0e7e63fc3cf822902d65554817976f029a5e0c2d9889911e25ed202ac9d531d225c40d781b70f85003e007800702d612042b88055111e01e4200856113aa25c456281af036e200c3fb83dd2ad10156007800702d6120436885150b32169c21298ff111e1e84119856113aa14f456284f115aa11f402a82df15fe5bc432980d70c7a451202ac9fd010e105a007c00702d6104c36885150e7e1e7c11a8055021e14f422e800f31fe0664b5f88bd114a2404aa596970dfe1c0c28380510b66199c36388f70f961c1202ac6350902104c28a800700aa117429e46a98806101c4f54055846a05ac2b896bf00aa22f442188b9128e1aa435b87c301ea03cc4e398c313551ade0d481b9136a404cb5282e52d3a26c2354c401080e211c4d54055846a5afc45e88a52a961424283879f02d606bc02a89250802223a02ac2352d7e22f445296970ac21cfc354892731fe015411a816b08325564817976f02a216cc33396250d8d1aa611a96bf117a2294b4b8055117e19643cf873f131603d406889210d5240bc333976e8d53063c08c46678b6621d4474463582d612042098515000e155ca7989af0c6a28844a68a270a7a1e7c53e89248c6b104c24089af02d608a428a853d144e31643cf892f29e6001c39f841909e2286c5099559205e5dbc0a8814d0aae1a942d98a210d8e589449244818aca001a209c413000e00b40118029003615942b0855712fa267c4c8899b0f3e11a61f196da882705ac1c186d1000e223c3d082331c76104ca6d83830fda24040ca833b0dfd104e11987a10706104c42f88c10aca50144ea445193fe291c56c8891156901e61148231128d001e003807914622c4422889a90706223c3d0823307ae104c42f88c1280a2c1a228c00700f22c44518888f07021e842988ae90da2108c29b8b07157608ec4319771205e277445e833b0646210ca768a4f071e5d848c44439884a231caba871d31c90fde331866d145213cc50d407980f20f7c447407980f2223a081c26f04fd01e63cd80070b5600b421281030e6e156418883f708720c5c1b8841110be1ff42aa93df158a01e44ea4439a7be289a081c00727be2c0c5138aed040e0e0435e874b2d2a58e2003c10331fa001a1eac799304660a20b6c7f73059001e08180070476223a003c88f000e05b44f0823d162214c457486d102061e7c29b8abb07aa11442c1848106f622f445f8979149e21ec32c882100da11a44598add318628121eac16d13c2040c58880070b3200a42d3801b084a270c2b186570a32120437b897901ca57d40699147094e44f20b6c10302da223c1ee886282db040c588879f000e14dc55d853115d20e4c21c848112f228b44628861111e0dec527944f161a0f5403b807102da01b4c6082132fe905b655d89790f3e24fc20c8add09fe05b42aa8af689032c4412080951042293c1bd888e88731e7c55d86f7111e0dec527817508720f5404a93dc8873108c232846325c50f56a288978874319b4a78420386f62442081c10313aa2c1c1f480070a6e2acc08189d5160e2c0c3ca82030742223c1169643148a20840368095106d0e86120888f12e227545838795084a0e84532873715da06bc9c843a192e2223c3ca81ad2721080e4ea8b070f2a14c457185f515fe0e845328203035a10e21d0c88f13aa109439b8aed035e4e44170897084072c1c3ca89d514ca0f5444783a131b22b541c981ad0e3e108c21a82030dee0fe49494439911e09049c889708743630c27996ab13fa51a44b8410382062c0a101c20315fe223c1c98a65040e63a41d086ff06f62914410806d012a25c416e89fd0cda22cc3ee87748743081cc74890511fa22a442588c72d325ba41d0866d02ca291417289fd04d20d9a101c20731d2621c2fa86fa82072c1c2ac8aed040e1e542b18ac50206080c57f4103911e158c2ac8aed158a2c1c2a3864309e62b5423e94410c6a0fac5324007800e040c4ea84390ab22bb221cc007160e2c0c3ca899f08722bfcc7f8481158a144444786670786104c42c86432d91199e4478ac50a8e13cc56a847d0c6b2b1458385990b4e109432b864307be4b422a3c971036e2b14a688b068a2308cc4474481800e040cc3b4439800e2c0c103810313aa2c1c3ca856304062b12103c4230da21b4cc6a42038e3a15bc31c988731d2231c46588e104062b54c61957913f9080e44a885508fa5f9ca2341ff8ae215bc56f4157884610948594103800e2c1c0038103133e2c0c562820712e2055c4fe84ed15aa03fc33681fe82af081c4b88795108e0f84101885911ba0b7c57f952502ad081ec6b81b703fe621c57f84eb15aa19b44fe884707c20e14b2a807b09ea2aca101c3851f1507fe0ab87950452635cc7484230ade1c740d7820d2682232c52286d131a506de07a80f330fd055e2aa8aec8207001c44783e10f3608b44cf8b03070a104c42f87fd00f312940e784251dfe638c2b44007b1f2001c3cc822f0b0623144308f59111d01ce3fb81af3059001ec7c8799005a)) (q (ReplayFast.packedGroup 6 0x1c371972531e20bfc560825913fa2c1ca09939510ae60a235dc9e50ee2109439b842305e607fc50e816b14421bec0d789af0e02380441988c10d751c061408d3714620f5451346fb846610043e188b90d7728b451342d587ee223c1bf83710d76109439b842305e607fc119840105aa279450e8a1b02d61dc438081a90f8622e437d47018ee2001c38282210d6e09643a3870110bd1dc63d38a268e8f5ffc3a3870110651d1e1e182c105024f0c1ef8a308e0b108c21298c109ce28a432d87830f4a1c14419885f058a5ffc14083c3077d1c16c608a290f4a1c0646086fbaee2289a16ac0070052108c212910905fe08641108ac10df60b5427346fb800e0bfc884821902ca1b8cb9284250e6e108c17981ff046600a42d38ad115ba1b3c4e386f387d62b32367c401035e3a0a35dc00731861b3a1fbc88f06fe08cc1bc8371000e0fdcc6186bb01ea28f4367c6cd14351aee447837904660dfc1fb86bb05b6253a35dc88f06f208cc1bf83f706e2001c35d86cd85fe09a456046bb911e0de4119837f07ee0b6c4a643f786e2001c35d86e30d9e1b34b9289e5129a0fdc07f8a1b09e6080c51489af144e63ccc5546cf81da001c01485a70846109407980f513ca27d488482ff0e011b3635d80ed06e21b3c36698c105c2252407f89648d9b1aec0768371000e00a42d38423084a1b343798949129a442417f86fb0e030864273878328a91bce35d86f313fa1bee07f8ad48de7001c37184250e6e01e4276865b0f062b145768a2715fe601cb9146cf800e00a45028a3112f203fc88482ff15ba08643798ac08d9b1aec1b8800700521b3c3668a2913fe442417f80ff04322b0456c86f380f20b563c182d507811b3e00386e301da108c2128949129a4f7c07f83c312ca62fcb9146cd8d760804212873706e21b344fc9405117222b4a2386cf13e613b41039405117e237c7ab46cfa80a22fc46f847d0c7227d4bc7865b00f11b3607f86630d9a286c27698b914311b36331800722120bfc10c8ac104b250149ef88b907864e541dc828105851aee4f38a0701e603fc4a78a3d09e601e42768a470cb6030451d98f1148a506431c8a4e8d6f1b8c1b6463581e62464c164601806e24ca2bdc79f0af51446028807e89f31b4c1bd86fe89af034caa644818e625bfa234c1af07ba61e2213d5f527aa4b9c255913c83ef07dc98d4207840e559c4fa44139452198450d43d9846658a21a2c2393136034ca4642078cc219b44ff4203b186518a07cd5070af901569998e3e801f054c79d4007911e003c58187a72ee22314430823b011e003c00383dd0aca276a007c0f90a62015400780070406259c4478911070228742b283448407080c07c8241071e0254bfa4203801e03e42988a3f00aa080c4474157947201ec4a740f9884603e41798055111e44fc28c40f980aa003c00385ab0b32169c2d0899701f214f4572855715be58dc45c88c5111a21842b08abf0aca27240ab98c309e227dca54896682af2afc5728acf299627dca27884681f301542d385a1001e16642d58997046a001c2ab8adf0f3e14f42b285610b06272455f88b9035e223427d84ef12ce2b3c07a847d30e21db426c4055801e001c211820715c60bcc2988a45133e0df402a8157319e2bfc2b289d507b21fbc48287030bea03e21ecc531133e08a421182f3148a05a4003819502a6289c29680c100f20b7e2b084fc82af14442798ad506fa05a42ab8aed0ade63a40ab82df13fa03fc3e181af03722754a318a6482af215c2b289d52a46223a02ac531133e108c1798a4506fa05a42ab8aed12e208c402a87eb2a4e03e62968ab280ab25c40db856f31d220fc3e1805529be06e4172951314c9003e003800f01f2055c4b883d90aae2bb429b80290b4e15942b089d5158a13fc06b81af0456630cc6089fd052a086ca5787d50fee55a41e183d1278629921ecc00f02ae0f6429b8ab287b3001c07c845d0ac214120abc0070ac21e7c0ab8a2d117e196411c80070aae1cfc2b2834507b2104c4e184d701a6211ca5789aa882708e4067967507c652bc423860113f10f6611c8a19144226bc0698087295e4eaa1a2c79f145a2314430888f270250041bd951506e20f0c1ee8345136a0bfc4d8415781f2001c2ab896b0aca15844a38961010e223a07cc00f0a6e03e455980f9000e155c0078aed0902061439f8423084a223c0ab8a27018201e42b08ad5158a10d423e92ef25e646a496e85070a12010421395b082af0e0436889d515da0f642f585f515fe13cc04a8ad5086a13e40ab847d158903e6007800701f211a4447841309ae15944d744d78f3e5dc4462886104760e0420b44138f3e5dc446288610aae104cbb98a2088271e7cbb888b9111a22f4452967509ae2794c618a1b2d1a104c330847d145213e450c44d784761e7c1fb83a1143613cca148a2888d303e43cf85370aae28545568565137e11a42b08aa8882722e444688bd114a135a07cc79f0aae1594060888f04765dc42b08537117a22e4452888d00f203e42098087138e26fc23e84d7ad3210d410284d6882701e43cf8aad15a20e84b4689f90cc20b7457840f980f21e7c55e8aa907425a344f9866105ba2b1a043c3dd2db101e6211842531d5003e0038557005a008c014801b084610942098481001e26044cd897d010e2234456899f045e) (q (ReplayFast.packedGroup 6 0x47cc0c297bb2b1d1d1e0168007072a008c211929b0d9a4a84379801b156a118c847872f8a7256ca366c007005a181c3668afe8e0300b4a6a46cd8a32223a268c0070722134235dd677144d19a60168423211e424422f869d2125134644781d708720b8426889710b5700b428c44d1805a08dc26880070dc6181c2d5802d000e267c0db8ab3315601ecc7895528b5700b4014801b084a13d40728547958a1a6c8914439911e075c4d08233005a134457f42d5a122117c8494207805a108c101c46108ca4aa2043d07f212900b64478401005a001c04398f10406081c1ef82d5133e2bfc29998870c762b8c7ab857111c2238c21c88dd0ed61d3216ad3df111d081e01680070a7226a2101c2e10406021c44780290036081c583897904764e049e98a6f07860f744f081c1047a19a40fa4207911e0f7c10393df12e1081e00382030a66223c04398f1040e60a442f88c1112a553c571854709d62b5421a947505ba27f2101c087111e00b44cf98fb1351021e04382d5000e223c103802d040616ac4a1897312e214cc275823b0f4e259c4b283a105ba25222d5c2d5005a16ac17089a08b570b840038533040613b416a888f040e2bfc56c82db15ca08ec3d383a113fd080e04382d5111e081c01680070b56268457f89730a660b6c11d87a715ca27fc9e983a107ba0f1c56c89d9040629a22d5c08705c2223c01680290036250c4b880e504764f4c1e183dd078e251c4a981c10b1308f40fa4087911e08dc16a80870b122bfc9e983dd0ace27622c4c88f046e00b401485a705ba0a540eb899f27024f4c4c383dd0b11021e4478237021e0b54103845d0b4e021c5638ac527a64e041e184ff14b26304398950c810f043c447820708ba00b401485a70a0a0b7427f82953182086c39781d7133e266c9c08087130e162669b897c85ab0b5433e8207021e11742818413b1860b8a16ac2d5005a075c4cf42d58cfa223c11d93d302ae0f5c1ee82d505b6223c3d29771118a218411d93d30786001c3d480290b4e0a542098d370e621c04331986b2759104e447823b040e00b4003898713d6282c29980c114be01e41d08a5c85ab00a42d382d512a629d44a342d5b186081c0168007128625944b889730a6660542c08967129e52cca374207805a1bcc0ffc98d03af14e4003402d83fe00b42c48235111e0de40ab8a32805b16ac1b8802d0de6223c11980070dc619f40ff86bb0b02231443086cd31561c5416d877b00f2081c27e81d705aa158c2098701a89e26aa366c02d0b560dc40ff888f04661aec2f58581117e237c3d282db27a61a2c1e3866313d51aee44787a514ca621c35d85eb078e2f1404746bb800e1b8cc5582db160e247c4fe45ab86e2001c2d586e30d76186c57f46bb8b5607fc1b8888f046a001c371861b14d21aec00386e30c3629a42b289d907924f4a35dcb0d07964f4a30dc7ad0c0e1c522d5c02d111e0de435d4589948a0de444742d58c762b720ebc2332759055e1e393d2805b1bcc01698c305ba140a016c2d50846055c1a6802903fe169c14c80230036061404d8371000e106421286cd04ea2b0401690772156429c854908320d242c412480570baa099c352861b0b82390a016c5ab03fe00b418883150846162485c907320fa075c45745898b5607fc0168311062a001c37884230b7e1c0436285890d4a41e485a906d00ae099c0ebc1d71db51c0647888f92652205c749905f115e41aa0a2c31d02891b3600381570dc60dc4366800687ef5ecc7c742d585aa252403d89f085ab0b54011801b030a026c1fb807b005207fc2d3829912a60a0c13a842324c64982354c46524cd0fde16a825903120644211815705e607fc3548a5512ba2aac079857107ee0834419828305810fde0dc81ad155a15644df42d5800e008c00d818501360dc416a807b13e20fdc13f46cd8e2a1eb417143f78bd6181c55a986315650b560ff818f0052169c14c895312ba2524211828322de11848b64157911e0de40ab894f13ce22cc32c88bf2a9e29120ffc88f06f20fdc0ff82d5129e1b344f38a450f4e1bcc0ab8a2d0df71f6445946f38a6a001a366c6cd05ba291a366c94f0466001c3d28a45145a22fc32c811d0a6a055a16ac88f06f207fc1bf8a0705b6279c16a86bb85c2291a16ac2d5147a08cc52284138f4a19b4a0c8581117223149ca88611c020a8ca1f42d589e601e42768a470cb6030451d8a45149e18e458f41ff87ee223c1bf82330802109439b842305e60b540ff894d144228740b5841309e601e427687711452196c50c8a27124a62e44d782031461104e4a682db1436108c1798a1d084a1cdc510894d0466279451387a70742285427b8583143222e444694ca83ff0dc444783f7000e0bfc5608269221208643719725084a1cdc0ff8af715da1aeca5689cc83ff001c371972505fe2b04134910904320594212873708460bcc0ff823308262c1c35d86cf13a91aee01485a70de5104e00386e32e4a63c4bb8800705fe2b0413491090432231443080290b4e0a541dc83c32a290b5600383f7111e0dfc119837105aa1aec36684cd05ba28a420987a50df623ac34585eb0e0201b408e8659144e1c1645f8a2c8e0309a413f46fb9182500c51346bb85aa0fdc447837f06e21aec00382ff15820964371972531e21bec51688b9272a504c1ea8a048df7) (ReplayFast.packedGroup 6 0x9441dc81c113be08b4207885710be06dc57a856f0df629340d483bb0e2e04e44bb840705760e5c58787a10da6231c33182e116150aee55189df045a28bc0ab8407049e269c0b48153041a0aec8b041b582ae2a8c1298251036a0a0c53681b707721bec0e08af5035229344ef856f045a0b9c5178373107221d642f840e85cf094c1a141b59546094c1278251244a4924927834f149a1d3c9ec8b0f070a269a09cc253036a293409c815704a22a8c43a8a6d078e0a0c8e98253249228bc12dc32724bd06d60ab8251154621d453683c705063d9c8e982532492093c912823701e625042038245069e096c1a882e705e2103c9278a2f10be09e413d8393041a420492d89a7036a01d443dd5c72ba121d6551823702ae03cc087840704a6009c1278251003206dc1dc86fb03822bd40d48a4d01c2277c2b783dd019e43d4889834f06a239b420748478e2e1c7438f971e9073055c2038253049e09441b99271245e493c1a882bb041920de3cd97ff1eb225121a9c353118d200e12983488e9f094c127839115811bee129824f04a20eec1dc87812d3d1b3691291c3053e48da334c9b3019e2542176d66530b61d3a0abc157152219a416e866905b6055c57d87a50cd21b3456986610df624ec1298245049e09444b782372ade5f34bfd97ff019a033c06282ab054a18ecbe7885f13a246fc8e78b050fb62254a8983f1260e3d545318a23009e5ab421e82ec8df7055c33483c30df6298c1e38a9082af19a416d81568e53034c53c4701a2ba0c6c8f64157900608ec9e987010cd2200c394823b07861bec0ab89508e5308ec2c088bf0f4619a4c2593d306e20f0c37d872911be19641278661260e1a2c03685eb04fd200e33486cd05ba140c280870112ae2a044018837156e2a7a41bc66104721e8cb1b9419117e18ec32c8aa32a9a033c2b389b8900714dc4c447018cd20b7454c880315321c049ef48038df61fbe1e193de8e531b3439447eb87120d9a3f0d82b07e51f763cd98288ef71984be347718ee2275c585987515dd1dc63d2863b13be61cc57a42ed85da38e23a8c3c707ba26ca3a7c25107ed1d1e11b96288e5f2a8c1e98a508e530f1c52d470195320f1c53346fb84a609441dc83bb04361e0c93246f38e3e11f4a2d43cb87965ffa366c10b0cf24992334c9fb0d9a19a49e989ec8d9b27b411d89fa8d83198411d97cc8d771a6c17146a3825e0382334c9ed078e0f7c1eb89e9140616ac4f146658a4611622ffc25322ee0c9c8a945ef8f2e63420dbc1cb036d16ae129825107da4f6a2d3c7510ec61d3a23fc435111a228c26d876f2c390be637d954e812b001c04a97c28373210caa3969c836306e439483a3056a20ac42841918d4e11842ea85bf006e106c0278249063a0d3c457881f103a206c43b87cb10da20e440581d51f0602042168d2d05f2199423f80f5032206240d888968b430ef41dc85998c563dd22a3cbd90c762f72268d029084b62c4a2b44238ba216dc2fe42078082081a209c6df0bd1081e614842e83ff348428c8d0c83af08bc116822b16ed06de12982510e760f0208bc22d0456255a043c22f01a2045a03ccfc5081d00b63d29484805300a484c8463258500a6230845f2141006e119941d26a5001e44780070de616ac03c86f303fe001c2d5801b0f4a19f40168971046e58a47c3841315a9001e0db8007111e00a41ca85ab144d00a644780290bd6075c00d802d0b56267cc4386a331bd00a64478029003619f401685990b4e109409784f70b56194c2114029826600a42d382db052a223c00d867d005a166413f931709a21944043812f0b563c7c1038ab289a3001c228c6e3315510e62df842e883308bc2c041b783ae06dc4cf802d2d36223a0dbc88f003600b43d2969b07ae08ccc4398d72f9a5bbc31d863d1385026e11c94b880f3635c559802d12e206dc03d823116ae53f2011c4632535006e00d80790046026c03d888f005a5a6c4b882e10871006e011801b0872026c03c807b05c2253204dc88f00f2006c268802d0136281c0b486ba81371344016809b2d36291204dc3d700f208cc38087ed10b600b42074079911e001c29c801b005a2604b4d899e80471bcc03c401b8036026c01140ada24a117c890401b80361bcc011888f31f62aca04dc02d0832223a011c6f3004601e644785ab1565008e05686cd000e0e542688023140a2c3452787ad0a8e5a1c56e889115d1008e00383950d9a02b437984d10f525e5cb43801b15ca114403c82e28037001c1ca86cd0136081c379802300361cbc3344547805a00a400d842509e613ac072888f0b56151a211d123158902b604d86cd000e0e5418a802d0de202b495a936f25765db401688f9102e3a4c8fb40ad815a026c379845f05ba2ad2056c09b0d9a001c1ca8315005a1bc421192a9254e16d495686a50d8223cc44085f9084600b42f791f4813702b404d8847005a0b74586841987be218c57f40ad805a108c003839525361b3495085cf253e0c54378873f254a1a942d988d50d81026e01485a7052a001c1ca802d24a21d1c212929d015a108c94d84d100461684137923100ae092436692a10b9e4a7c37986f10832006c8c3813d0ee217fc46887b100660b8484781d701351dc60038395005a4a7c8c3813d0e8e008c211929b0d9a4a8418a86f30036118c84795b30d36)))) (q (q (ReplayFast.packedGroup 6 0x1dd63ba89ab153d1dd60ab866d108e1e642b684070da61dd441a978693570e6c39f80e904a60fd44d4c395068d269e0ab840704a6093cb5c874f150e2a7c36893933135269654c8afb0fdf1fbc07449a18f4e265a4cfc06727c9266e068935a932f033ca33499582361d9ca6787d2932308f49e881f4931b481419491e2931714347fe498787ba4f7a4c2c79b0c860f7cb454445ab3a11124c0c13d0a2525fe6578d0d1a2233d44488d1292fb08bcb6949798e3a231c45c8bea92eb4dd445749738bbe60324b8d3391f3525ae13a82d892cf0f949de496587025e04abb4007800e61724b0c007307d1cce003873292bb001c7ed495b800e535a4a9c00727c5253e003981e929b001cbe14949800e5e12136c00704d902260038088928f001cb9f4943800e3d7a4a0c00728d524fe00393a4927b001c9c74939800e4c8a49bc007264100be003802e8b5b001c2d644bf897e4d9a15ec253049e0af451a4935853e0aac8774931a1ae24c48e54933a1ae24c615291be925f48ac14e90fe925b08ccbeb492b84a25f52494c03d0855087e10e821e924f1e5c65b4925846e105a1e5c79b079517be1e985ee92331e6cc57490d8cc6637a482c3c3316d23ce254984491ab08ecc2548d38b6e57aa393c7a10e4d232e2e197c0915316dc30c489784766142180c1790601223e2658e8c90a31e9cbf2483987da482241bc0b329f5041e00382b902ae041a418c4052681200eb8897468ee31e54b5947518f2a5b72397c04311a51c9e1c28e3a8df70e14b2246cd8f42584235dc3e72e011a8e23196b4889b0424226466986f255c2326c7a125e119061c1963c8c6b1e9ca3444f3a506479488a40f78b3616a477340e981ee159407443b981a618f499a409b8f46026a1a9d63705e306e445e42e7953e1d3c51a42bda7b2262215dd515272e0b1a12dca51035a26e20fbc8b9280503de07b825304a203a49ed8157004e093c00c82831366298c0fb825b053a0a7c15d80e112a25e8c87a80f3057a1a6c53387a329250aee170825304a203a49ed89b304a6094407493db14a2055c129825101d24f6ca448a6684b707dc0ab8283004e093c00c91c3057a1a8c129825101d24f6c4d997dd2f46437c06b8a570c9a299ca328a5083ef094c12880e927b6055c14189b307ba29420dac15702730ae417140f784a6094407493db01ee298c528875127bd03de12881b507a2474c12992490272055c170825b152224ec57d944f0cc6546c42b87270e464e5416280fb01ee07dc92783190686288a12dc12f04a20f4417081570b3616a4bee97a30ca6096c54c86630f4613b454094911c01096e12883d10b52166c17097a30ca65f7411781ad2a2a215c42583a30eda13b40ab951510ae4e5470082e12f9a2b5a0dac13913a206d41e389b8836b096c1288157036a275c12792250cc624b413c89b921025454a8d804f10ae1c9c39181f7272a03dc162425b84a2474c1299249249e0c641a189ac83ef09448e982532492093c912824504f609e492d90810ba216dc01a880510161efc40d82f129fd06d6129825101d24f6c0ab89b90ea2545442b93951c020d4a09cc0270032038409c89b904a20f4488380cf12ad04e600c802701c2094c12880e927b6055c15c87510d765e8a074c25b036a03a452893df14c503a607481b502ae0944141813924ba1314c2d413984a206d40ab828323a6094c92481cf027219048b5813b064a1f8a074c25b036a04e40ab802704a2006407489b913660a0c38f951b13ae07dcbee82e101c107de38f879b315e07dca4f40e984b606d409c815701d2294414181ad05cd03a615d825107725f742aa80e88773055c09c8f5910ae216442594a511ba08b412d81b504a6009c00c85a7077203843348803262228221dcc139036a527c3b6825b04a6166c2d4825105c2194453397a3240649ec34280e902520c9c2f584a52d890aee09c81b504b60aec0ab89b9139626cc38e82832a42546c428884b13ae20c442b8e01106e0d4e27989c48577096c0da813902ae094415d8a8b14c21e6c141971d1e960aac8e942bb84b606d409c8157035e0aec528828305cf5294429885110961ff4418890d305a17bc4ab8a9909e6380454042bb835e06d409c82510f3608b46a297cf2939096e12982510772070415d80c305ce096c09c879b03520eec38b81b7036a35141a982e10ee10d4ea4f823b13a10aee12881b50b3616a415d42e784a609441dc81c1036a166c01385a90032038415dd5c12f45096e1298251077206a40e086fb036e06d409c8157080e009c1278019151628d44dc856f04b6255c0708117019e18d487a83512225096e1298251036e2a2c2b786fb146a0eec38b81b5049e096c15d86cd036a04e412882e724ba18ec1708a9885cf055c0da8139080e094c15e82e115321e5c31d874d24f60d4c48642bb84a609441dc81c1099203a212dc1b50b3616a412897a305c219420dac13904a609441ef83e90e5e2a744dc413984a609445518139078e0f745368a9d13bd04e655181b506e204e41c48393072a29344d38b0f04665d6c0dc885a8273055c1298251145e04e453682832492096c8e94139945e06d41b8813912ee2a8c129859b0b5209441dc81c10352277c116840f10be1ff415d924923a60b84192865103b6030cbd142bb836a0dc4551815704a6) (q (ReplayFast.packedGroup 6 0x255e19493e892a311943904827830a209a4a5c94b008200dc72b494b9dd600cc73848858b860cc4442494586ea3552495c5c306322212215c04102c24edc215447988f2069449545ab8b563bea495c5770e2614f2237c5770af211bcc23490f8d4a3cd2459c6130c2a3cbc2518f10910b5a0c423d4831db520d62da804126d91a869af80410d41209e239853c8ff73b6c2e194832d051fae2df93f32d051d3631196ce8e53100407a87dd046e39b215dc0ff0cda0aea327c40301fe5b44a4b4649a9ba36e45fc83831a1d18d62bc84fe8c1305acaab45ff825e3b7a2d5d021067a3cd22d4c5a91e0e3b4c1938edc8b5330547c683251e89166e2d285970ca509de027805104ed15360099550896316cc2db8f4486a31a947e942ed835e11f42588885111a22b426c876d0a990ba607a94c485cf1e5c1f4863b0e99096e36d93e083c35d4c19e974e836f452c14e926e836b1924327894e827f07b49a541398462550474f811a80ab0154ac941178b864d32015c313061e0cfc8274019822e03a41e18157005600644bb894b0b560fc44ab8951128a08b40d6813910a6217ca11949682731ff408b8019129603a4015897707e225142d58951035a255c11683c303c2006408b894b005625dc07483f1128a055c09c82b901ae257c013c4eb05c500660158117003228bc50780270f4e288a013c15701e603a41e197ff10ae212c01389971359009e0ab80f301d20f0c1f78a092a42287c2ad9499142d00660ab80f301d20f0c0138019036a16ac1f880e104b604fc4d981b72ffe215c42595211396156ca4c89c0836f03a41f887a713a104fe07481b50b560fc4013801901c2096c09f82e7036e217a173c0e90786545453141b7819e294c0ab413f819e045c07481b50b560fc4013801901c2096c0db815701e60f0c203825304a20a0c0d6882721b2440c75182e70b7a1ff43ed820d03b6243c09f81872b1d096e0db815701e6101c129824f04a2096c4dc8a51019e0a0c1738ea3220643bc106835102ca1fac51a41b7846e08ac4dc41b5805606d411b8aa2836b00ac0ab82b901d206d453681b707d60b8c57a89df035e033c551815701e603a41e182e9121e01b46a080e90786093cbff840f0f420dc4c7a8b0e85d32bd44ef80cf01d20f0c3ea87f71e922c120dac02b02ae03cc09c8283154606d417487d30cb24e5442e82c50ece6092174c15709d652bc0698aca85cf055c14180e9078620cc4298287858a1db4a4b402b81d20f0c0158021004e00644b18609050e264c9ef8ac2850f03a41e182871522211c15ec643202d0a1e07483c302ae1e6ca3493df12550a1611d863b2f9909160679508822f094c127811706e209141428287057a0e044d193d914910a1e1a6837710690a16122874f0a7222ca122c38306ea0dfc17341178e52045c074859b0b52094431a83ef12c6599432b85ff04f209ec17697bb1e3e106c01b87fb02ae094c142828712d2091414f9118848b094c122824f21ae436c874804f0ba20ba24b4d0ed053e452a2ffc5ff2251258e0da84eb027118d60ab872901d20f0c4b1828312a2294431a8a6292c706d439481390ff613acb3247fb84a609448819111064e4362394c7fb036a04e44b180e9078613ac431872892c713ac495c0d315851fee08b89570ff608ec4b747fb92ae03a41e1840f10be215c460884b0ff625dc5f5896e8ff7055c07483ef12a254842af8968822f0c5407483c304a609441f983fd305606a43fd894512ae045c207885f0ffa078406b856112bd1fee07483c302ae1fec4dc8237081e217c3ed95b7062a03a41fe80d30ac227023fdc0cf0456055c079831501d20ff41f9825104a660ac0d487fa8bff17fc495493b867a45da459c98906e6260a41aca4906e62a7a177c2a524450ba61778e4905d20bac9bb42ef903e206c3df82ef10151dd64408e49069a1dd22ffc33d0bfd20be0d794f8886b18ec9d6413982ae10d433e81388ff70f0ca2e47758bfa3df4041476382d205ac4ba44358c121d8c21a80e907861fec3ba93df13711dd611c80e90786055c3ba80cf295e196445f885d29ee54545518a510e625c7a3fdc15701d20f0c53189d1019e06dc11594af15d61f540d794ba8eeb08e407483c302ae033c3fd94ae8c1325bc07483c30c111d8e3ba87628fdf0a0cba194a48ec710d407483c302ae25144b1896f045e06b41418e01106620bc460884d292e1d8c2c14775886a055c3ba8ad313a20a0c11580cf1c0251fca57477582ae03cc21a80e907861dd44e289a115011dd607483c302ae0a0cc5e8e01019e4e54a1b89b8886b269407483c3086a25bc304d3df12ad10d60748157086a18243f78b0515a60fbc53182831c0220bc2af884d2a422baa304c0e90786055c5408aa307de29441418e01105e157c426951f151510d60ab8775086a15b43cc87ef1502211c51a866d134d10d607483c302ae2a44569879b28d25ffc42f88570fb622549ca88b328ea504c018824f04a6290cb5c8ae1086a2ac403681570cda24ec2038245115e1d3c304881f160209fc3e583891f0602ac511477581d20f0c0ab877515222b4c3cd94692ffe215c42c939511ba380441a8a63036e2bac15294f4906b0a0c0ab477581d20f0c9ef823901d20f0c0ab8a810eea29440db8a8b17d654ec45c88bf272a196470082a52a99) (ReplayFast.packedGroup 6 0xc9fc46d5820e0b62362c2c931211afe032806101f919c62d993268c6b16fc9fd4617865257622fbc8c3276e10e22ecc0bb01f916ae6f48de50c8637f2001c003133d16a600189728b1f000cc18458b80065b8a2bcc003314d15de001921a8aeb000cc5a454380064d1a2a0c0031dad145e00197288a27000cc3d450780064dfa27fc0033015134e0019730899f000cc0744c180064c2a25fc003306912c600185d88947000c7f0448f8006531a244c0032a55121e001937888f3000c338445b80064f3a13bc0030e11089e001893e842f000c9bd414f80064d2208bc0030f2503f60018226814f1d7c1a8409d8006267c22b407f870a1462001c14f042e027422e8003205a15e42bb811726a2117c75a82771fd612a42da80a7008201b403f883520023fc4432886f10d61a9409e88990fd2233c7e486a12ce24d7407e86c4829f027422e81170af21a74742409d813a11d408b409d88b640b42bb853d030a085c03f814f013a1c84769414f842e01fc75f8e9d08f23a5a04ec21700fe02740a78f44813b085c01e807f0b860a9c9fa93f705563ec40e7809d2039116e378845a88df141c36a851c88b7085c03f87211e6a3b4cbce8f4486a3131432a42179e46085c757811708ea15e422d835109fd116e099811686a313142444277822e15e425c87d0844b14d45154217822e131c30b4117822e0d4413b807f090d045e1a88e7104ee3a4422e811706e201fc112877d0aee085c3c58579034e14f437887151d021a947a687ea86a309dc08b837100fe08943be8577042e1e2c01a845b08ba069c29e86f10e2a11bc4b485c12b020d4435284611fe1116e08b827700fe1c847758fe5031e045c13b807f0e421704ab0843100a2150a144c00b02b109de72e811704ee3b4c0c786f100fe3c8c2c5800308de3ca47a28461121e5e2a13bced31cba045c1b8807f044a15dc10b818f034e14f47a2845d1e46053e9e58f34822f053c791814f1cba0a2403f81170de21c4c0018f4508ca243cbdc4117829e397408b8e9d04ee000c2378f2908c23b4c03f85771e8a3cd42df882727e909de769841b006238f403f827708ca16d42c5818b0b5212942178f451e6a2194437886b121e04f443888990fd2233cbc596710a261b1c0b0984d0dea06bc38e8f1109463cbc05187b10b1e092424784cf0a81053e144807f08b612c40a7872100fe15dc22e846508c214f4001818508de3fc40ae8ef0829f00d403f86f10e26000c0a78465298112c6775845b006a091c08b807f0aea15e425884bf1d5e3f3420f80a31fa604f41538fad0982000c13b887a89831d7c14e874d1ed512c6757848985563f7a22dce71022e394403f8847152a242c73d84c11d15045e22d84c71d023a443528e711cba01fc2bc8489022e11742694489898e15d439f856903e639ac3a28ef51d15116e28b845b000609dc0a7807f098e252c05385a9048e16dcae884b1101a205440b8899083e3f947e98351027a144c40384890f7d16a603f85751e4616d44848f451e6a21bc435890f027a1fa446786c70e1e05822c5c07f1e4616d423293f51e69145e28b8e7b1f9a3cbc258800308b711cc22d44b18b8601fc13b846526e6043c2e1807f0af2053cae89601101e129444095890a01121e3908e7088f3170c9fa445b8d3a22aa144c225042e399c0d3845b08ba0a2222dcf191f2a01fc3904431806a3b621fdc5bf12ad0a267d3807f0efa15dc3c5853d1f3a3b8437887150d4a3e54237978b08c23e6207ec22901f9081e3528ffa813b15d4553407f92c60a241fd8f451da601fc3788713000612c429a8f23029e243c2bc88c908be21ac43388cf11021afc2fb867d09fa131431d8f3e80ff258c72383fb1cba01fc22e8ed30b563d14487828912c60c541388f0d013a081c0c2839904f60d3479180032c6622ba04ec2490066014409e84210aea15e43e387cd0f6622643d8886f03aa260404e84871e5e130424e8f3f094a10c4791420785120fec7698e5d0066014422e808280ff16ac1fd8ed3027a3d14144898312c60c542bb853d030a06944a58f231cba16fc0288461040e10bc0e7886f0f9a01fc087989d0c690fee1fd8963067a25ba1fdcf07007e16ac09e8247051210cc21085a91306258c18a89a70b86116c23c89ab12d2014421788650f6257244af810f018a3dec76783a503e6039c2b083fa88b7269c00182891e0e2324432886f0f9a219c440845b1d22117c0a7896327761bc4723445b8512117c0a785c31e0e00fc2d5813d048e10842bc805101021ec42fd810f018a19f4767961528150a264b183150aee15e414489ad08b611bc66e858b000626ac0a789a7121211944d2886510ce061499488811c923b141a69594851316ac2108f45121e3ca42a08ed308de337409e80031cba12c413b8033051221944848f22851309243d8809d029e092499488090f624a1c459828905723cfca8c8f10935b3bc419e900093573a4419e8e56934f3f9419e8eea934b00d4aa2939d1325268e2b183fc93430114094934b1313158caff498393063d147df83371e0d260e4c18988932700d47f649899e3a0cf4772498386720cec769496392c63e9c78c833d1dc125de012829692df09ec05349699d223f94230900092c7258c7a283351da5258e19883331e0d257e14f829d20663b3c265875f2b71))) (q (ReplayFast.packedGroup 6 0x309692791f1053e4a5a497c92f239530561fc83fd05fe0f02605c0430e492f1614f82ab22192f061ef9438969316dc5a44b5d96ba4184151906696bb0a7c154908096af5fb48ed4b49806a5a0258ad7a3221e0a8415391dc96230a6c8514b0f8b865932586c3fd07f20cfc39d4b0ba37e0a8c8e14b09a4aa0a6c94b4b07a4560a6c91b4b0595965e8a567c62b05252b2e5658acf18ca0f4c6424b03854a0aac7874b019a5214646874aff8c56045a57bd03d20ca0aac84a4af5854e449a579c2a905564472578c2ab25452bbe69093df1a192bb653784be95d32ba48964a7d88120ec453e4aeba1d20a948ed4ac98522286428b43b7959210244d983b7099e283cb4349b3800626cc07e4ae795ce4b6a574c4ab25812b9e962919907f649ea572cd8d1bf25e6c6d64ae3a58a428c23292d695c31e4435482a513ed2b7e3c889f7055a271a56ecd0f27be34a256dd7d115b60a94bef4adba1ba0a7c8824ad99bc64f7c6cf4ad794de2b2420485a915920eac04e4ad58eca27dc569c2ab0f212b460c086ed05fe0dba567c3c707be31ca566cd911afa0f4c6dd4acb87ba0fa41e88d8695930a4c148859d2e352b165628dad07a635ea563c7ab0ec12b161ef83c71b192b0e7928819115d2aee55d8c1117c20dec5fb4ac187ae0f8c1f28c84957f37dc6b08d8f19112af67168e1d1b2e52ac6764abbabf60de41c28d62957337b46054ab79b3e14646f14ab5abae1faca0b8bf88fd71facae94ab387260d1a558c0bb2c452ab61d2830d0b4a3d42555c02505212aa610a8223034d2a9e2e286529547422c07e47038f3a1c0a54fc5bf0b865bcc9114a99816a139a54ad15922f607e4b16915922f611840fc415d831e0572545c2ff07f11ce62e1960c8e6b1cd439c800694a3102408b821714a11bae3c086ea950f4a8c84a846125551d6e3ad8516950326acafc45dd8bba1c54371826e94df18ac53746eb8c5e1baa53ec0fd14f30524455473b8e76593a1b5c36b097d229e65d88a71995286600e8a1894eb148c29e401383ce134c2c5801301c929be1d6829294db345c35e8dd694d7343c5fc8db9046a5bda534cdad1a1a1af46d54a6780061162532c45b0981298e29a8537073128e63ab8a3894c31bac08b436b8f020ea41b5438d871a1c5252fc3f901820fca52ad1fb23c20ca48a9479194aa5f24232879094bb63741fc4a21a3f228848c64a5b8dc60e34c554a598f5212fa52bc38b28d9295689a913908c641024a2cd17128a3002529c3930425294639a85ac8dcb1b9437485ac92d325a46eb4a4f96fa2dd4a9d8b76949b4a0c19291a494972d2c58a8379169127864f08dde89f714f427d824294934dc40414a059aaa28146eb4a479b4e01ec6004a4596ee2d6c5bd96931631290e11a8b1880ab1bdc02a4a418146539a51fd13d0dee44e251cc75d022d1fae3f58a38947b5d648da4a3ba19a434c25390ce94730df46a74a3583e2090a519c6432a6528c61d581e707f1115e2d48456945f28bc8d1905908c246b2517ca2f08ca117c82b4a2fa0aa118c8ce46eb8dd61b9c2d64a29a17a421c14f906e944f0a5c511c5a50625064e0c9963494430c9493a48039862200c7184a1fa15e5f4c9704a1da3e647dc22f91f4943745ec0fc846522f928660128182942f149c29e4a1587560fca4c7c3ab0176263a3adc3ab01f91d563aa875b022d284e2a08399141f1c2c388811694171ad439e4a099a9a0ddc6d549c1a25e27048954a07b06627da502c37d1801280e1f48c06940340f488f8461224114a6033852893ff02dc08649fdacd614f24fdcc8107a2360a4fcccbd06f22f221dfceab1cd211947d9408981d202241df49f7acc65864857845f216d27d601b85b52d011aa693089f50d5242124fac45f08c2421a32bc6570e5616b24f9c94f0e2927c606b80d3166127b60678c74938f00a44e392be93d75f2c89249e996ca0f4c5be49e78dde15d24f2c9dd0f0262aa4f1c73113b9168605985a1052127866ad837d180d275e0678c7693a3275c4e849df84b2017407e8939098127763d4876093b71e043bb8714936b276c4da8c7493b70f7c1ee8c8e93b307bc0f480fc8bcb149c2f28365030614ec37749d787be60f248dc037009e246a4eac4cd2689274659783e916f9273664583dd1b51246e040960d0b0b1f1c2c2891a93970cc4ac749c9827a60ba4e3d2cb08ca426a4e2c33d0e41270e94c833d23092706232903e937f173c4d849b9a9c63c924dac3e91b5926ce2928454936316d4aef49afa402119483349ad809e174473049ab833a068407e49a7866a48124d2ccc517820e1466c499f89a603924c6c9ef18cd260e4ad80fc824304b409080fc92e725cc87585b121d125ce2db85bd229125be5ae8b8706f62db24b4c3771aa9258e1bd8a2a92bf0ff4b2d834692af05240c1411fab5e5d2c08f494b9b860de46b641d98b82076249fcda706f63582487c6232d8522ce352957e9157123c1874835906a22ac8a0829d24d122ae14f82ab221521ee1db829685330edc14c4847824603f241ad0e3242a0a948eb4827838e071401745298a525332250c0bd09411fae1bc83851ad1084e109947c8fa3102c0ba80fc8f27557c1dd478b847e12223bec40d02ee08f499781a70122256a3a6d183131a4552387c47f2b55072e0e593c08e130e2c9e646f5822e) (q (ReplayFast.packedGroup 6 0x37625aecdd9078e3662588c3df176d1cf61d9873c82ff2d74588406b82fe01aa5e8d06117a230445154a99815e2a6283cc79913c101ae084806a92e325c40ea4affab4e2bfc7a85077a61a369a58dcb87070a2c6a836cba718ba2ea41be8c82a0c35dac6d54023a542008c84750578ab23b8a82ac2ab2c5540f634e827e924b2494a1d95b6817302e407e4c33a07a41546198c00a0ab0e0c1bf8dd6a0a3034c06b8b3727be2cba6becd7d27be5e426beccc7050635f2822c30327be39748224b6b9c0250ccb1b49e993d20f7c5b543039b6a0c0c70850458afa4f7c8284a518bd229420e4d0450ad263740e48290a0a322e46d79745198d4116c6e8acf1c8d40f65158d17070a2f5a619c38118652dae5be83c716d540ce3ec857ca05b1e042f45021847208bc5894fbf8c861c7c7224c25a84e4a8a57acaf51f7e309280ec0d32b6d2fd65fa8c0707a62fba80bc3e507ae36ea6f6cded0695404e9e385faa003256c2c540e389a6038a7fed097067a414217cc07b05f13f0600f8fc09ff71a6c053473d8c561cf27fad34f22490db6c19836c9fe305241874fed899257fa7f5c64303613f9629484e69fc3176c5334d8b9b1636acbcd8df69fbf476487382a524393f6e33c933d021660127e9c0f327710db6b358453292a178c1b64fcd9d8257c440f80d32c093f2633c8fc885ef04ec17b4fc982160b627e3cb83019e32227e2c4c71d19039625e80e497eb0f7c1e38bf49f8300740e686be85df43b417791de9f7f0a8c15491d09f67306431d8c1c9f6318ec61d4fad83e63e9e2638e52961313247294af5961247e2361c6c31ebe2bd48fc4f9daca236da7ccc4c901cd3e560a4831295e718ec6fc46c9825e3a32361cf5f15e6615a2c3c6c90b0e1b0a3e4c7c900093e3e5f593c511720804456940c9f1b3d5407a94b49f1702cc7c3c2cd2e55309e3318c26907b18f441e85809efb217446f8f6a9ef70f5c9ef4f6b8c761a1a7b3c0cf1e91270e4e191f09ecb05241884f5fa23a47c415592969e9b58a420b97511c613d2e99897949e8b0a9c8a44f3faf4e4b5a79dd139241a0aac97446518b4a19421e7cd81079e376279ad5732ffa3492797c04504e61b52794c7a12a1e3802174c89705d115ae2db85d10ad537466e18cd11ba252ac6c24b15afba2c52482c3ad07e90e9e1ae83a701f91d36482874c9e470c7c9004f1d81ae0ad22a4c1af0a9127d610c89f485d3105c28c8857272a2e2c66f82e91c0507c60f881eb01f93c660f681e701f939b6c0883128dd71e243754c6f86225c242834149829239b24fdcc6f13f53bc61708ef10ca93c463c6877f0e2928f68c591f7064a49ca51dca3b147a12ac256919e991f052c0a48c8f0619065e0a981969e1b0e14b834f07844e1d540744efb95820fa41ee8d1c9dcb010c7724ef58eda527a530c40b14c13bc606085749dd70ec4773d5f706252a2e1a58a8b068d32de01e8cb69dcb00ec01f90cc9dc33b8ca3895ec9dbb198cbc646518b2e1942769c7a11da50c7e76e8337063e45fa76ed279064a465a76cd21925120c948d94ed7827638e24fac21103e9179622f89f480cb01942f247298ae61ca24cbc3dd132d3b4e1c291e68d9f08b43674ecf84663b3a4aec0e912b92d262318b488c970f5c3254a79844629e22fbc0410bed13e63d084f892d719e44b5470987d261b2136c6ed04d9025e0bc9458812705d4384408d8126023404b8019005d116e12c845a82f708f40bd4a89883e2a2271cc2491c711b3e2b786ce9d9f198cc404ebf84663f023a8c6bd0ea13ad61ee9390982b5bac60a4eaf866e0ce48c74e9f92b6540a74ed7650f32377a257c4af2f12160a74bcbf702a631d2728cbf91a1e367c7288c7694d329a46d28c7527de36b2717ce2f1c3e33bca558d989d2729b46ec4e918d7a3a2e3ca949a9a0f34e46988cb52956341a741ccaf1a063454a558d1098230dfc6084a0994120dccb3e4d699d0635a467c89631a1d35a67428d691b725b9c64a4e8587020ddc6a74e839c2234a41c08db49cef0e141bd8bec940b39dc5024945928a2f9e7418bd706e62f9a741c37906fe33ea740d58306e60dfc5f04e7b986a0de46ba4e719ac2303c1bc8da69cdb052c07e4e6b804a071c7fa4e698f5a1c52733d295211a11949484d8f9a2e33ec5158d8f18a92afe55f8da69cbf391cc6e94bc9cbb08d45fc4e579cae411425390489caf12b425490ba9ca3054c5174e478aa615a2722c799280e5b92721c79929c1211e09888469c7b118ca3a46e58dca045a71dc3ed158d23ee1ed88fa9bdb0d1c1f68312817b02f424e4de987520cfc283478b87fa1e2c1fa4d91845a105a6c6c2812e892b1e3988ac692a7254c4f24d6d82d651da6b1c7a108211f863f083fc92a7254c36f98aa88b7017422d42178b3a169437782169a8316a45334d2d853a4202634cac1189a0f7c62d4c4bab4634b24f9c3d118991a661e383dd18d1192e1e383dd1895191e32586470d321a544f9436f881624e401780fd02960dba696cf1b1d520a747b24cdd81fe56a2665ce6311cd32f61fe83f914af0bfc52b4cb78082430a374c6e90bd129ae9ef8a6b1b7510a64658428991f102407e4b5796ae0aa45ab829f24b52c46588907080fb00d403e4b07960e472a639c5d12c923922585cb0b053e0aa49124c298b6e26b2588cb112111) (ReplayFast.packedGroup 6 0x10ae82889d6801747ec27a847508e60ba4235852d09de117416e849d03e60fac1c4833f07860c540058d7d039e162c14880b7143207c4755872108563b422c5cf1f0e4210ac8a7449d89ea13bc2c5400b87b6162c0e7855900161274c479345143220d478f83f703e201440e980d32b91162e52e934523bd0ba61c4847307b647ec2e3846b08ea14d429684f509de0dc422e801906920b7434f869104e240b417480c301ce15340e989570b150ba618a8b1505024d140e481cf001647a47088db52eca0ba2005ca3b21ca1c843f190a922f6002c0699372a05b1d84816893ca15342bc85484ab2081481607381ef133d47ee8fd85350d3647828fdc69b06a147d668e8d171a1e2d2c657879923db034cc6451e98a322fe46dc823505e1290e11c8a4285e31464b5f8d4f05e22fe277bc3df293d22ae77b88aaa2f744dcb6590e093730f6c8be915922f626e40fc51e7969614645a9442b885604f409d91e8a3cb02bc08651e387d250228f0c75f233d477e58685689df73bec1fc513fa27e5ddc5ce51ddaf622fea8b7c45b04dd44fe5918b77274e2e72855cd8719a637146e994ab1b753bae8b78d168bd3045c2f487329cd3343c4318d289bd344fc515494f929e39a26a8d0ab2321252e6a8894a92c356944b0477781763baa33bc7771bd1113e33b844ea3b31e6cc13496b821625aa169c62705a52bee00c82e115f529ae3248a6a85fb0df417e470f8cc21c3a12fc32904bd193e2b9864e92f315bc4bc4445883a11121c6c6e30719277e12789de9bd31e0c6f4495381d2254a8ebc65d0cbe20226a8c3851aa127e64fc8cd0a3a719846735021a042160a8e8d12925320a8492b51cfaf8a419a8dac0cf18a9192e1f1864b079a3192652c475194946b61388fc905c546ae7c38116a3530f5c1e683e51b0d46861f183d718fd467e262808ca33b035c0698b36a16b32541ee8db8a123188cb8294a087670ecc08b408d811a195417182cb059a4244881408d811a0b8c13890b4811b0d2c046518b81722864c30408d8a6e02328c4c62329425b5c7f89704a30f0804c63518388d64cf2810c2352041052e187830d02964f0a884c25904fd27ce13482e2889b192c4f98d0285af1e94234408d811a4cfc073845d05ae2f341cc9109089a035c8bbc0d31659113688f872121b90b5e32a855705c609a416b8ee30a0219e4085910285af42d4171408da67e1d34197931507320cbc3a6835f06ba102c2cd865504860234311857508160b4cb3d8f6485a70b5cb6b408d865e1d341af840b01ce166c32a8575011a3d9416982e2811b0cbc3a6835d00324f0c18381c7011a011c017844d0a0102e625080b930c1451e1c797f4a2171d34197838f061d3abe134966a8ce31bdc3384bb99c6214646ed49c3977228aa4d3d88910c91ba63748caf2216345a197c9c3065b451c19689a722a90cb6197832d22bd270e4e18eaf23f60cec8a9516f84722d2a8b6c2392dc1451e198832b0666466a326c57b117a24045d58cfd0c9a34628a2c2752cd52ee64bb8385177144fe6268385174944d668c838517b144b60a4830aa243196cb0348cb802e59a21edc3db119648442d9920c9c73028c71c511d86be0ea408b5119a3220cf49634ef788120c2a4b0c0191dee2582031c0b700c60432530c94114c10f261e491068f931f2404151138eda4eb2887c34d0731433e86792c6a21b00dc020904ca2172a8468c51099a562d3c68788d51a51441e68688631a413a0e7418d0e8793341468683c9189d4416ab58d8294d329a46865103b0de1402876d0a525b261a496350e786ba0d7c1da821f01f9436e32d8b1ea1b31d340ff45798af25e6408b50b98292144a374c5191a7e42e465a444f889e1ba283fcf5320fd42ee85d93aca19f4b4c89946b58d6a54a2767cd1719f632d45eb8ecf1a7d0ed607e83b51ec942ee3318cae9b33604c1ec43db919617042db92ea879f5c5cb4b43c5879e0f6c1e28d98a16342c4b1450b98cc65f1a85acfc90a0142ce0688118a163508434350aba19612a48ca50a7898a141284bd339115d128631084a0991f323c1875093895212b497e4a5785fe295c3c083ba8c5318a49c64977995e33441c18bbe8b1707bc0f4858a82ab055497b92e308c64baa43dc0bb10f50ece31583b312ee144a49fc93f1bed42462ab8ee28d331a64bcf8c7693af420c28c89d6a027013c2e89012a11f0ae4b25508998be0dec6465085b122072277dc73b0ad131a677d8c68a1072e2c0678c90a0ab41546ec83e918fd41561ef83dd19453f1e4fb82ab0ec9091611c82449d0b27b49ef8fc69bcf0b84a05496992d228ac68b837b19f535ce5bb838117350276272809c9abb03cca684cf78c861b1a643d0a308c24b3249ec93d0ec125a64b48373070235ca504cd5d1b3e0dec6f34a039412280a588cdb91d0a343a2ecc0b70bb1280e5018a2a94cf084c16c4a0399ee0dec68649f181be036c49b473b8e76624439b42d593e2321a101c20316222ea2101c3dd1405073622c8a67003a0732011c02304060b525e1cc1b17862fe45d687a101e6265a500d05514012f9e9ef8be6a10327dc354829f0ec93a06ac18e8117ee0dd46a6507f89c203f283ec561134507d626381f493af275c5b749ed93da2db2830c07b04724ee4b1a4e7b85ba6242608cdad18260de46b24bb79cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fd49e884c089ff0fdc78f846512c9126664493df18e90eb605d81490762289a186c0bb07623dfc7b242e99a324f7c69f4241829217a2010c133025e0c340108047048214c417085370a726234c2c82e904f65fcc2b1894d27a2084c4c88aa9178a05c42b283ad07d60c4c55943ad85c21ebc1e195db154e62342f5810f1fe20fd424c80bf075a13fc2d78a95145614444b493df0c9a2c443218d1c8a23448c580449995b6250c501430d8482451c0108241061a069c170853727a2158c27e84cd0aca05cc0b88aa9042614e4023853104fe547416d8bc51c125d2401784e7017e0f22186c393033e00840238241024a0c344ae85650f150c36010819f024a15dc1c982db0a6e0614170801d003e0a4418585630aca12647048f350f160c3224cc53900420b842b28e090c950dbeb86836e88cf1de423342e984f65fd2091c3d707c631d2081c373070235da04ac96319f900860978021012a088409193dc812b04cc04a802104825fd204ac02127ba05cc04a85390a6e0b8416d82e92bd2608408142e9898a025601082e9012a0d2a174c2410042025429885370a7215443e882e915524f740b8851109da008455482410a6e14c404a80e9178a011c4a68569093262fc2a9451185c21ebc16d8511158249dc2f4cff12e1222aa174c2db048215443e885390a6e14c404a802105c24f7455481730ac22f146138ff127920cbc2ab844d0bd2576c17445e98bd2271c501494995160ff204ac13301291f866d38deb19ae32246f88acd1bf117a60118ad91b165d4452193df1b5233143f18c74812b00842f493dd02e2090441082db012a288c1a3409580420b842f485370a72547402380950482208416d93dd02e6309c0b889490fc213f424c890892870fdc78f8461106924266f685688fc3008402393dd05c214dc29c951d097225223dec3351ed91bbec4882951f0e1674b2084e68bd30ff41f9873108120b6c37783c300420904170810f27ba084cbfa80470a6214dc29c817102e62f14a8e8c27129a0c3c73580bf0ac213f42739727128609fc2d785eb152a17a45158d8f1ad219349ef873b8c7a3462377c1330aa300849e8431f863e572c79140218266008205ec5510179168e84984ab25c912761dd8427067243921e4cf1f12ca0fdc41a89a712110efe68b83dd18a90ef681482d91f925d021ddcae92c050c362d58ae6820316fc3de402187260b8429c853702026164074825304a20dc4298819f071e0c3407b97bb07fa1cfc2d1802108b240d40878a95157a1272186c5a301d2094c12887e10436008422c82e130b213b439d4101872604020e4c74513ed04061c78101033e14dc1b8824105c209ec0e483bf1c12166c3a9875f0776102418683bd18950efe17083bb0efe10243c383f30ec231a41df85ab1f710eee170935509f9072612082db0a7214dc2989035030a0b8410d821d09fa13340e480a71c12166caf487590ea646247f886ef077615e422a89c70791072610e821b03925cbc3b58b14839340d402382e1021e29a43a68b15145607fc5808a5d1dc2072487284270bea18f439f8f5b260529a610e821b07e61d6c0e281c7143601240174a1b9e3e2594c3483f68c97286c55e44558c961132080c27b071e067c29c85370a620dc4276810108aa049439dc2db05c215842aa851118d21e2c4e3873b1ef629a2080c2412fd213b400f81012e9a114c2cf85610a221e2c8854c278b3e165c3068102978b3f84582d02904fd2bae1ef83dd1951288e1d28a232d852b3607f86ce8a230b8416d8c6912fe4f7c2888d20957f5e849b94abd86e20e4c51589650bea2972535c5b70b6616c49114a5d9a32146469f45e98bd214646578c4d184e34622f4ccb51a2e34fc2f48c548e77358455f8def1bea05bc39d4a518bea604a521cc891b4e11a46f845119456144469f49d7855a43a21dec74d077a11324b2d7af12ca2baa4dcc6431e3925965e297ae8fc7198c4be4777a17e416419e906e8a2317d46c743c9821e0f240fc917d22b214447818e4a8a2307e428891588ed703f40a487768e771dac6eb8e2d194233b470e8c1f035e1cea3b5d7510bea37c46448cd71b4e37ac0d7970b0e7708b4baf45e98cc654f227dc89714850d8644b87e304622dda055c29f2221002e27a84ef001647ec22e80190a5a14dc29a847508e611ac531869f0d2209c416e85c7015640b42b280e7206a0f0c39f83db081619f41b883f3223a26e4734849d20a24d1487284270e423d6c89b40ab8b8e19f41b080ab08160dc41e183f5223a26e45158b0123ea479cbb294990a325dea055c371003215a405581c114a21e041af83bc86c3171c20580190bd20d841af873b0ab20fd407384fb0a2e2c12055c0ab23522974566475183c2109a055c0ab160229ac4eb8e0d171638446da8e1304621c7474840ab94ba1d447178abd0d7a44fc055889712ca1dac74540ab9b8e2a4c6668a8f180202ac6df475190c6290c3a84a5d9d061464683475190c615f485587511ba102ae203866d0155275e60b8c1d2dbe306a3f1c897148630022c5cb6f0a322e2a215c29f24b1002e1c9800a85d30a4c58a400b89ea0c548fd837108ba14b429a847508e60ba41ed800b0e7e0fb41f880e709f640d41c482dd01ce0f0c24e8291016e28643ad842b03a5127678f842f0e4221ac7ef97b705dd) (ReplayFast.packedGroup 6 0xa443159608876b18ac14a43af93f62c44c6594ea805709ec015436f8ede2aba16bcd291a7e345c62a82d71a710b7e28c82df16010d6e33197cc85e334ec75f42df9a322a346574183a23247f20b1cda707ba3222035caeb1bbe0fa4641406780ce060a024c63d1bb900ae024802b00d6058c1ad835d06be049416d812f026a131407e804705c219542cd8f65076a071c1b787590af1058e035802b00920084170812505b604d41cc8c8f0b3e16942cb86b30ca2166c27687d080d700ac0b180490c620dc401082e10e9a0b7c1c8827105b604bc09a80470dd231b44ae84c500d65cda16fc1630e9a00ac02482e10c620dc416d8a1f14b900ae02484c50712058c16f8125026a04bc16d827101820e5402482e1005614b44f3402b87120b841a48149008e030401084fd00565464c48876b31d6149450c402b85c213f41c4859b062603041ca80e9278600ac25081c731d601ac01742df80920b841a841f9846a08ec5e7416380920b84053404984e2049416d812f026a07e40248163072a0e442358b1507760b8438882df09da0edc313977c85bf1c44385837105c213f427183b3141e087c3a68acf279231a41d7416388d62c54010816307320f6c29e416380422c541c483490ed6019c2928956809307e423581f9026a04bc16d812502c60e541c882df0092138c3858a3880931ea4170810f09fa2b5c178896514d60fdc252873108ae012427f960d1e3d0bc62b383f285bf0b843c5806727f20b7c27684dd05e229bc50743af85d25c4c50f42f180ce4fe41b8871114f213fc55b85ab0ea207fa16fc5cd07f9058e0fc816305be138c010853d0a4628e216fc2e105bd058e0fc8135025e0b6c092802102c60e2454a878a82c70b843d783c306e200841cc82f109da138c1d7952f0a2a259429e85590a46058c08b8717085237546ee8db70c863912214c02105c214647078c311c5638cc119898482c700841708163085217d455b8da7198a2fdc11a8a8c8a2b29bc3ad8529022d058e28c8c1f274221740b188df0cc659fc34343af85c21ebc1fc91df14de1d6c1d585290de90bc6010839905c21ebc1e1843306e213f456b8965136606a4178952f0aba0ebc5dc85151baa37746018ccf1b82355c6c182351b2605a4327451580420b8428c8d631c3630c46b88ceb10be08cc0b495ce875f0ebc21485f515ca331448f8d7a885333f4668891f1b090ebe28c8c1f1952217c2fa889519ae51d46f542f185c21ebc08783f9075e115c0248a1a84831e9475f41f9826a04bc16d812503f20bc41ca8391162a0eec28a84f709e20dc41708711048210a21ddc9f50776145a142c6610509145658a837105c21c4428a84ed04821d3456a81fe8a2b624417084fd31d61e0cbb386272e320eecaea83b11c8d0eee4fa848885e307e40748135025e0b6c092827106e200841788399128e2c541ed853d09ee0eec214804712b6579a1ddc35d077510a60108c6d05c21d345f086e887b75ae40c083bb861a03f2178c1f905b60dc41c4812f069204d40928b150ed60eb428a845d09ee14b41ed802113ea31b458a989106920c5481a810f12ae28640248e5f0e7e0eec21482f1216910a6559937321c90bc617887df07ba36d21ddc3bb129a43b47ad86a5085247f228ac9f5162a624418a802105c214f428a84a50ac22b544da864b2d89145617084fd31d60304b6a856883f304bc09a82db024a09c401082e103f20e241c88aa32d9a13c44988aa90a292a8e55184f708ba0f0c1b882e1021e0f6c5649891037639a431e8abe959320d41fb805114352a8e1b8802103fe2b843ad8a95830214f2498c10f22fa29ac54a451586ba05246378309154507e61e1812f206a04d416d812506e20084170810f0a2a0e643788931159a07e40dd8a1f0c7a39a427b8ad515dd287e01082e11d9e14645e78edd195d24c6570883512ca24c41fb41f9a2b207e48be96af1263173c028808114d64cda28ac12f206a04d416d812504e20dc41ca833f126213dc2768ad507860084170810f0a7a17a428a8c6b14de1d6c2b08165142e155455485630b5e045c3f0863b21b524c618a83c3143e2b2418a8efb2a5e24c2564c3ed12630084087852d15923c7c41a896507ee24c402b9868943f2b54170810f156e17a431e8c0d143d33f671a93df1bbd32b67018e0119bd32a628c8ced1c5a60246cb4c6b906a259435183f6984f38dc70b863b1c2928ce01082e1146600841708fb2926320d44b283f72fa624c2606c721243e4854838805130d1287e9748a1f241d2f8652e863d16012f1670e8e0119d92c465888c6b078e31e2588c3d107ba35fa035c02105c211ac27e806b0a7929d65078a748e7b123c39e811695d3357c606816f17c1099e2e882668bfb585c2fe4ae7851201f2566c3a522592afe8728abf1565279e2cd95e913cd16a62d484589583114cba085e3043d2af607485c712792ace72b90a895531d743d74703a7ae1c0a0a2c34f02890a6628c8d42843f02ec10f862b05312a7e051983a94d34bb4860846125f1290e6ff8dad06f635920f0c1e1251e488c19291bc944f2a7c9cf49a7995a4d624b1cc690e9a4f6c226494da592427c8ff97d325a90dbeba6836e8fa319ec783464da0320aac798464b8bd218ec2d745e99b524f7c6fa45af9bf24f7c6d64551855a419a288c25900ba)) (q (ReplayFast.packedGroup 6 0x3c3a24dc61d0cf50cb6196879f0f42369a196cdf70f4e36aa070c239290231ba026d1a7009a46f407084a5095a435402691bd025e3a348af82a923350b46235824189ba625a070c0e122bd03de02780370b76378423285d110ca1c94b0686011f6e4ca4340823118c63922075c4611f36038e34688f481c3038c82e91a7009a46f42dd80e108ba11cc235957d237646c443385cf1bca014444096011d8a463c1c1860081c303840758dec81c303ac86a80e1201d03ae02684d281c7038c86a80e1113d038e026849b237901368af890f025e43548d3813320ba03dc8dd8465065a1a5c2ca80e12bd2195407187750bc204d402684a90c1a46dc16880ea809b008408787392c02013415382408c1b0dc401091a71e0a12a48db98972fc215d483f83651d0103de2f080e11e0a13142e280f72bd24ff432b85430c19178623980e1121e13dc2cd865509e204bc86a813320ba04d4092915f1e0a46ec3ba829d054e45d48cd898f1dfa17843aa80fd004a0192487c90f137a4352487d15f098a243c2e28696921f46ec070896120ba457c3ba82e305920a748ba432d89924354252915f234e11943ba80e32c020a74196831922ea243c65b496181c211d42cf90d522be03846cc490f8592243a34bc0e1053a3d848ba40e3a31e09c43ba915e81c31a6c8de915f01c6038454a91bb20ba457c3ba8271231e469c23282dd0d3646f434b9175312256648db84a72c020cbc18c83a5196d1a5e8af869b053e46f2070c0e100be25848d840e385564352070c47501c603848d344d3855646f2070c2e11e0a1a5c86a804515e211745b081a1033a134c170801905ba267c07084eb20012bc68af827d237619f46058dd08d2f37c424dc2ab22bd038e8d384a505c23c144b091b100be4a1424d90d5008a2d8481381a1033a13944ec80e289370b8400c84ad237a1a5c24d4961a2be469c13e91bb0b6e19f422f8af12ed102d605a8019008a258402c893713b1126e2528f05095246dcb07862109ba126c6474df18d3646f26f6c12f21a9379613887749ba309cc8b34af191ae21b4ac347759ba21dd48b349bd89922bc23bac5b7006a013c2e891a708ca3784b0089bd10ca21bc43383150eea463a6e8d167094a37446f290d5025e2bc48de82a91f8a466a578c69b15e137962db803501a626b423291a69ba3129433e863d237a2bc486a8d99854e029c8cd4af1825e47ec28242d589ba52fa02dcaf105a901665b08fa500b2016c4ec43bda0523f24c0083bc81cb02d4072417d82fa0d9a6c9cbc7186a247c5f94195a90e06526c7c86510de219c3bad3290f9a1dd2103c20710c935de7fb8f85204535c62af8dcc8e471c8c17a94e89a1734fc1708b5282c301040b093b726d932ce8d48cb31a3a0f1c6854cb387a60f7c6814b11859209fa52ec965106a117c78f43af859a5f6210ec219043a1d6a023c565008e14d42b0855709e200843af8c6d0c620b84bf0832f14560b5c1d78aa131960b6c65943af80420b8489a8a5c808f011c12c805d1621011e2b0813305c2011c31195a3154e071e015827e808f11ac3af80e902660ebc9e18219038a071cba6802f025e011a1d7c3af04f632921d7c75f0aca04cc278812f04fe00ac0108c6d0c620b841d78c4a9ad304f4ae64ac9826609fa328c6510ac2166a247c48f1591357e6af82ab055243d26afd237054e43fa69dc5f500591b5612c966a8caf187c32b4015804a005414686d49a7314c49a8415d86620572042c8a9031e0212696c3350d41341e2e080352bd502169a1808499fb11acc194cb7996e446c67e8fad24f933f609791ef05520a6c947924d0d3633f265bd1ef05564a3c1538cb699fb60647cc95132a91223e0228fec8997223c265875f1c1132de7fd927c813b07b404e8f18995312f47a34c8f8dca16a25e4d8830e8d270e881850492ef270c4bb838106fe2f2249ec0e90f52180c302893c98df046c51b8360882f225c20b46fd8f421bf2635c5231a810b3e17182cf04fd3026424936c848330241208d9e930317d44f34485827a00cc2e787b31132475c4048e4b1302121461784d8981b08847f24be19e162c125dccdb501ae31fa588c13300552bc69df865495d708e498f4acd9fb60b8a564d0e7191d2a5613d8a94840f1084103400b85c2002a55fc693154d2abe5288746954711f4a174a9584ea40f253cca5713de0a0412c82c094b712e499e4a1f98d24f7a1c6c7350719286e45f820528592866395872d000e296a41dc2330da20e1441d49e7870a36624c2c23100f61e841c2981d2aa511fe07a930708fe1f4a4abca370cb222fcc4d494db09e15124a3c3b5022d24c68f98af1223d24b6a7d91aa921b431c869829f218521267728cb68fbf0dfc496438790920e1a3ecd6fd12191f463e88db50466305a3e8c23b1cb91f262768cc68ed734fc1bf8c308ea336d460b837f1a51164e01082e10b251bd68058ebb1d6d1ba61bc837f19f11aceac28b048b1f1f6408c435f822e0d7c2c7464f825e403a325c3292bc5019e29280668b9b1a6c739410d80b204322d5c0330f91167e26485048b2f40ec8e782a71a59077611580d103b901267ce8643009115e631d8aa08a5348dc7e692c48a2b149429e44fd85022c5222bd0a5258e119496c424184823792214c02105c21ba40fcc1f917ae08cc68b43b7852a) (q (ReplayFast.packedGroup 6 0x3dc829805f08ba17f41fd919901d205ec27282ab219601140598b611d3e26aa0bdc05301ee414c02f85fd07f6466407495e526a2167415590cb27ce02cc5b0817b2a0503de8aa8409232e185c232960107f6466407b83a322c103de6f088671102219423282470b76106c60585d101ee108c31986b88c2f0fec8cc829f22d610248cb84650b76129c31e91950d8a624484791608813185c13d84088c2f17f4252869d08e614122fec12f21960fec8cc82ab22a917deb37868c8b9b04cc1a14409a32210248aa442b82661412206c1290d3655242648f990b3e19ec1398d3708da2b3428043fb87f626f486543fba2aa1a6c1fd919723220a748b5825106860d5c235919f065e464c3788f8487f71a542e2865304fa0fec205c12f0b3e1324305808c87f746446a8905322aa0fec22e84610d2a464c2ed98210e26102619787fa87f74554b00827b065d0e8e138832e86af47ec17dc1330057014c01542d3824634341ee8c4e804f13b4013429580a60a52111c08b034d085640b81d8840f2504bcb41d38d2e487a0c8c05305a6251a0c6c2fb26a505164a591dd184501760458091005d014e0e98053028a0632029c05d04f2074c10a80531cb23fec1558e8680bb074c02e8f1703220aac7d1419180ba08541d1405d83220d5c0e9805d1d560614204840d040e088c256900b2bda0a747b942238556221478042079e7a12b476895f31a5a3d0202ec14500ba096413f83571d5605141fd831503a600f402e825904fe1744204840b081a088c2158f3d1e821bdc1ff845d0266232cafc83471da23b9c9af8f31040e3c3a215ceab028a0fec18a81d300ba096413f87fb0447088c3c684ad20163cf416884752cb21bc46bb43ff8b6a53921fdc14508163c445e6421583a60514355805d009e3aac01b806d04b2102c0c6846507f6043c010821501021bc43e6886f04fe0e6418a93731da218d47a043fb9d560514355818d1ce6017423280370cfa269c06989ac831b3cdc14e8f6f2b460aac8114053831a18c4ad1805303a50e8e7328357826617321a1c69b214d06460a2910900b9014e061819100a5085602780370b6a174423285fc831b074c061818d03223cf20c6c2ad05563c6a0a2c215031a09ec78b8145081656b4010834b179908560c6867704f63c5c0a28f1b0bd6102c29c821517d23d0419787870efe102c206894503f22eaca1586310e8a198c3b08cb8842b09ec0a2834a831b05141ab805d0812102c10a8ecb1d520634752832704f63a9c1a1834f19ea0f1c6794215828a0d5c1558191854e312c7dc414586ae3aac13e95ad04f619dc08781911d32396478b80a700ba013c204840b081a3cf42568b032e660a44149845d004a576c51186f11e263d040a2864c832356b4087827b04fa0d5c7558409081610341d1819105560a747d18f732bda0a4437a8025144624ac7c44191ab8a3aac02e877f07fe08542068ecb1d4e06347638e4d1d4a0ccc68397ab053e0d3c0c8880d08ba3a848028eed1d6221c42538613001a5f6c56b43a38cee029a1abc0c303a50afe3d28d9084bf097c154829b22e5097e8ae82a3229d093621597a883a3108409e8e7c820316fc795404b8b721a9c01981010c6a5e2c3a1874110ca012c433416185a23eba04fc04108361a9c09d84ad0d8e242c35081610e861d04432886b045207449d188cf0c2e192cabd816929461b4c4278853109a210c10688cd06ae027c308825e809717dc1fd82292746192c0d686170d4e04ec126804108360afc1d186151012012c3f985cb1061012e02580a50f610afe369840502d204ec12680410836213c429884d1086240410688cd1c8259e461785cb0cfe184415f866e9373146463a49a788ca1c92483c13d134d1fce3f989072cf1263e3d198c68203040421c49798b6a3ea2329c6210d3612ec32946c78b721b1c9f5890a92c30aa48ad43bbb1c20eea215c961055210aa4b0d1d5054647f2487d1231566063c51d48ef8502413a44fc235285522667ab863b0f2e4eba2a8d0370aa241c219dc9c702aa0cec517488f943229623fac2e1008e19523bac6c512c9168e2d184a7095644e434bc5a3094e1a5c7d381f305524b0a3aac6432f691a5e2d184a72419168e34b91430c62168a39cc6910a091a5e097940b0d2e4bfa02cc47500b11a5e97281f3259e073c8d980410b760cec3a2815f25f5189e19e85b90d4a4d6444c88f119ed087610d821c875f189c1d7468d8b6a5da2340c3e913710b4625c82d08cf704ac447467784fa2a5232bc78918190d8627d83608ca31e1c33b425185c2094211dc23b18da00848b64623a8023d3230ec4b920fd18363cc89788c0f0f4c7df41d5a12e07522f0c0c32cc115fe303857e83bb03d40d7847d03ba1fd444688ad09b21db447742958bb20a52293ca1b2a610b7e114822b045a2c62128c2db06a2188c128875f0ea61d64293840b29424244184813300560b7c2e28a6085bf011c2f080210ebe188c2938295212202ec0998c6d29425a9400e840b0eb218c42b08557065e09fc16b83630bba0b7c2ba8a2b17a2448489a45278ebe188c14a9091004a149cad1875f0042158402386510a7a0c3c778870b0695149ead18623052a02ec012875f21221584328830f1de20d2c2938847005517862b285630ca9134ec658d1080a72c5462580530542) (ReplayFast.packedGroup 6 0x3ab474a805500023b2402082d50ade3af435786271d35029e245887d2ce5016e02a800105aa129426384b91d923ab475c848b10e221949af8e9480ab0b543b485710ada01542dc80a7007a12b4357936d091a21943d9900309720b447058fef05e614bc298820b00b6359c708891d182d029e79082ab00a9016e2b98571089101560008fdd000201547fc82d50b7e1234168900c80ab00f416a85bf00aa000402d9025014e118474481332036143c44e886b26da1294c4540a7800200f416a940f2035016e01e820b05a9015600080551fba0aac790405588ba0b5401e940f0002406c24f88650f6601542358fee80ab11742208a19202a11dc73f400185aa07f402d845d00aa16fc2628001007a23cc053940f20064e1480a8f3308d63fbc22087b30e5d000622e85730ae23af4a07850f000200dc44d8e4f10e611b42218eb2814f15cc2b682e109de380c0698b9080ab016c16a857108e611ac23a8fd71f8639bc2d980551f2600ac8fd405b80b6029c774405b80b60b542df848d014e07f474a4161a81e400a02dc05b1de6029e02d81fd05aa029c12e803904ee3f2c1058fe91ff605841538f2c84ef0b540fe805b014e16cc12e848d1ff63eac1538f2084bb3ae412e887f30863a8c128834284bb15bc44e93591d79029e053814f1d85029e0539007029f131434985c5157e57a49fe861f029d029e05380a31fae131434985c50ae615bcadc8abf27fa1cfc307861f2bb6124c378827710fe3e4c46783350b0d029e2df848c80b718840fe84bb157e1a6c02d8ec31e72029c1538fb480b712ec16a81fd0ca6097434d857109523ab47908fc300b610ac737405b8076118c351810f00b512a62cf8eb309523a6a2cfc03d04163fbca0784650b9a39d2254c043041512362548aa5091910e62df84390f6e4cb21dcc4ed1b85082e22f984083fb04bc34d80c30c622c24aa487730ade07f410587690ada157c7159335172d0b56507903105aa0ee476684c98d36167a1dccf43053a3de4507903104a20d0c16ac2d508ea3a3a16aca2f202213247a18a0f20620ee47ff984905aa3de414e8ecc877328e48158f43006a16dc264845d141e1dcc0fe820b0ed215c422086a310f21ecc3e6881711a239e4ae88e3f1e4a0e0c1dc97c713b128e651790110992283cafe9030945f28bc7668f43141e40c451c8f790536132c7de4a39941e40c412891fa945f3d0c22e8a2f1fc513267a1845d141e40c426484bb1d9a3f8c8088a2f8b8623ca509c03d093d283e5078f42893f16ec24f4a0f9426283a50cc5730ae2014423084428917129c2454a1385523eb47de4a0f85563b324ecc56d1b6926f623b850493674e849ef8048935b5c4c69586431a8d26ae24486f4934f47cc25691f8933f00841708be9285625122cfc12f0b3d1446288903c91a71bdc73188d2930708dcbfb42eb80420064048808b05d5252e010801909ca017c17549479efa1f720ccc07b046222f445f87ed0cb20664102844687a308c406781ad07a204640c781da8007000c7c04941846a05ac368879d0b0260dca4588bd11720144480888d02d61b4411a983718b21e74a9b976f0c12522c35285f100661214b1d493b9c960144b23492d9abe435a1afc3a506bd24ae02891629217243415282ab229d23368dc915b05564342193ca55064e01341928cb6864f0c9c49d4867872a62aa423c15301ed016611c903315d5014e0298058838f014c0e3484580a63e52418c053150102d602980b4813b014c04e45d980a61762009c05300251fce0298c6a8f1b014c49643bb80a60eea1afc05306bd16a602985a8891f014c24743a780a60e9a1edc05307b50eb602983ac861b014c186478780a629d239ec0530e791dfe029912c8ec3014c90240b980a602e23adc05323150ece02983b28e8b014c85c461d80a618720e6c05303991d0e02989d88e83014c4cf46f580a63d92374c0531f810526029814883e3014c0f846e580a63c62363c053108d1afe02986e48d73014c3ad46ab80a63502353c05313651a860298a388d2b014c4d5468d80a6284a33dc05314c919de0298a0e8cdf014c35f412180a60482001c053000515d602985748a87014c2a1454180a6150228bc0530a2d144e02985128a0f014c28344cf80a6133a260c053098112c602984b0890f014c243447980a611e213bc05304ed089e0298226829f014c0a7411780a6045a07ec05301f909be0d78f5c825b014c13784c1025a3dc2326c37b18bd192e199804c8c2f0884b9645fd9682033c61f44478462523a0a5c14b27b50726119987c82ab05540e489c686470c84191804c881308d41148c9086df50a42fa836e87f72f4c1b98be287471ba4c2f42eb80a608f44c1417b8c82353a07bd19101ee414c139916101ee414c2fe83fb233245540bd8617232610248cb82ab2196011402b84a52bfe0e8a02bc5d500ae010c12485bb083655f460583ff2c022194319829f0f664ca440488e9088e3e6c4578e0106ee0bac0b7884529bd185e07b905308da05ec8aa804307f646642dd8279230a185c21684a5094e09048ca461780a617f407b905308da017c1fd91990556432c5b0886f102e3b6c14f831922d634e48bc81a12e0613940a4440981ee09f4829417b81ee414c0bd827d232d05ee8aa83fb233205ec1d1c29f22d505ee029845f2326)))) (q (q (ReplayFast.packedGroup 6 0xc9a00bc3a51ea202cc55685a508920c4484586f5002e05e4090813e8d470fb44f146858d0a141c7fe4685a0ca52dc82646758f4e41e2325c3df078e0e146ce426b8f4e3a720bec26b02f9189e4fc8bbb2b690a1e0d68283050d18866718e172826175e9cb87dc88ff05ac118807b08fd08a611483832d6115de16e8cc6893b033c2c5440998ee102428c8c90881331dc1b8840906f60e141c08c61175a314464880211666127464993df28060f0c34c88b913de295c9ca826905024ecc620449d8812008459987a105ba31040798a2d27be22e41e18699272a29e2204cc91093a31dc2eb8bad0aee324c648862118c20de41ec885f118210242c046218bae2eb46488c770a324f7c1bf83c30d323b5462845d78aee008429b85048aef324463b960b0d3a324463b93df078632541ef8953192d15b62f58133004513f631d84e389be0f7c3b697cc89bf18ec77b449d86e2146463b449b89fa38021d7c2510d360b8c1648251194a0d0a1b4c25106d214d48534369a3c2429a184c433267906262828a5b0a0501f613d807d312e062418a907d065d06262eb82e100fa04bcc4b849d05b61e3c24d83af162a0f0c27181890bd20c249ef8dc11a32030442883a10a5e3722184c18904f60b8403e83af0bae04bcc4b82db09362b6c58a82750f12043c685859306d20c2426f418985c201f41d7812f0bae09ecc4b849d05b6126c58a84e307862b6c09983f70f1e196c2f5802128561f646df8da71802345c07f8189018237643cb870f0a5e371a271c3c305c201f4c4b849d05b6196c2f584e328563334a9e83091889138e67593df199d137e17f8a5e80fb09ec170812f0cb617ac01086750cf213b413a807d0fa2137c19783c30c42383c2bb8cde89bf00843e8865b0bd60b8426f80c11a5250ac69544df80421f441708aa70cb617ac31383c301d215b41a586f109c626b4214407d85c219d42768aa7025e04cc26f827b0042043c03e8c6d039e289c8729123156628ec487850715cd1276010856318d90c26276861a80fb01f4252864b01d2625c33a827b05c204bc13a8abf2ece12741a58309065e3462184c65b0f1217ac01093df0a32267c659966b06d20c24003853c89c7196c3c485eb1456267c65996ed000d127633c86750f0600841708dd518622c54361804b0b260dfcaea82ff1a7d01f6252864b312e138c26f867504f60b84097865b026617aca158275157e5d9c9d0810f144e4394559849d2f42243c03e464bb12e137c33a827b025e196c2f5802107861a8ca1586850c963002342c5eb0c7a1a12351c3c3312e137c33a827b05c204bc01086a327be192c61846a385c20084601989709be19d413d812f0c972afc099890e8c4f008417087d10c4236d49d086851c1d1886a1593df1b6d186e2b198968aef50ac3ec8db48a23349431d8d2288b714dcc4b853108b6067c34f82e10a9a144427285a908b2185c2bb85592769144622d819f0e861a4434f845b034a14dcc4b82e1047a3b7c1b8869b0d3a086c0859147072622ac0f985a12102436222dc23d0d3e1a4429b8531312e186c109903d2052144454c84e70a9e116a30dc2e10c41144616e85108827163cc4d40678a6a0b8403384c70c42192c16e869d0f5a1a4432987810c4e104c351861b2fe20e541a5461b8e2e0b8426382dd0c362b62351c2e100ce131c310869d0d360b743d6864b0d22194c2cc90808c3716bc3218e451706335c6ae8da688271a7434d87ad0c362af413884128ca712fc33b916f04fd192e26382e10a99189e1708fc48c4311d40b0406180c2479230fc7a11305185e2b28fa6815f148c2d440678a6a131cc4b84e50a5e40a417080af0a720b8476f80e7207a0e4403387428b9b1a4408b459f8f021b842d44573a1c2433419291148ae3412481b82a9207d15be66b8925170515b61a586490d8514ae01a973a8a270d1c1f58512890f31a4a948cb2824f57e40228b612c62049c243450f8a56139430b45078662192a1b2c36501f905860228160897708e47e9989a8953012c28380250892052224fc6c315ea12360599502891703cc223447796162c1a229cbb517520e045d2444985960a42221c2eb27991106271845280970b34b8c40018002012a04fc001013d10ae0008800841b000410642f380021f0a16ac001118d09de02785d11b1d08560eb8e85130e36b45b694f7048a22ec10094ba841737e45c18c891b4e1e6c0fec99704023ad2095c71513b61b8c736830e8163123c3a6409d83ce0272057c05b02560064057846d008a24dcbbc894b312d02be236805f16c1029e25e84750169016e05780b11061015634f811680a712e4120400180023ba416a8f210ade3f449ac82151141000602a805b00a6082c05382d1000239542308eee800307f400082d50ade09dc2308e891cfe1abc3138e5a84ef0b4400082d50ade3fe47f786af0c4e3c9a053c05b00aa082c0fe82d50ade09dc0538ef320061abc3138f2c814f07f405342778416014c22e902700023a2423084651ff2409427285db2c8209763a18fa68417014c22e804502560586ade819d0ec1014e2b8856d02c204ac23a80530a6237ba0b0c00105aa15b40fe940f04163fbc23582d11bc60584253901a84170b540fe940f1df218d443287b3143239fa0fec0370082395205ac12b016a1384c4b405580aa) (q (ReplayFast.packedGroup 6 0x8f48a38d550da6030c1bb96391bb20f946eb86bd06ee0a0447e88ff107e20a4a7682af064a01320b7c53103d234dc6ec816f04260e4c68b823d228e0dc405c8dd71aaa1b4cb1c88fd107e23fc46e8dc729da0b943c9871712cd07a60b782130172375c11e91471aaa0e4c68b8d812dea37641b883cd03d214c46e341e99b02345c3058841109a53bc6b841c387d60d2a0b7c53702de024c010845b0a0905be11e91470126008400c89f104461b943bf874d1a2d02e60b7853b0172024c11e802103d207d4282416f80ce024a05cc1f30127159404980b902de0e4c1fa416f9bb202e41e1802116ee14e41f58dd70ac61eec6da4093812615942ac85631bb237346da871d1bb2345c05c83c300422ddc06986430a72375c74993bd009a44a448a833126d1024e05c83c300422ddc1f583f11b0237640b780930a7201b46eb97650ac636d406986432ad64d5c08c416f81720fc46ec83eb1b0214c46e383c300422ddc6aa816f0db60d1c17285590ac637346da937d01a6190c42788530362210c42a828105060d643798ccd04b23f246df40b993ea638405c82231a2d02e63e183150b12070c4fa823d27e215942b18db5078a14e474990cf258e02e425692da8f870c543e185391bad1f0e11e93f11a2e1bc42b28e93078a44ca3ddc0d30c861e5439f83fd047a29b42d38913122e24043ed811900da451c4b48d550da61bfa2f0c0ed0bc263822c7c58f0af91ee6076820117b60b62191c323065203da3bfc4890efd1ad64e387650656008a2efc13711960614ac7452b8aca379a1a1c4b90685110e1f3882e81130e4404442238726110a05ac4bd0169064605b819082e705cc11144498f021ee2220c5df08810eb605b8448843b010c295420f841e087210dc21b07590c3610d830c890b11cc35a442188421212009c1ed00251bbe11086ee8f0f1e243c3474594fa1d123dcc7790fe508be11791e2875b083c1d6430d841e0c321b3c2ff06cd0486090832e863b0c7419a91508637013465b831b064d1ede785877ba05240f23afc0cf169d1d6e06b815e848b3bd4be6416d848a53dc100816d11751d4ea0a954c87970f2c60e8bf907be1d4c5fc475987d208bc31d84350eda62b21e5cc17079630645fc87a50aca1024a27977f10bd1d4e9ef8c168dbf04cc4de43cb879614d41708b1d0dbe159416e8bc28dbf307460b8bf905c20f5458e43cb982e2fe428c83710796305c34e8bf927be0f0c1ef895318390f2e1708b1d182e2fe460d891131364f7c1b88649156a231443083cb26c614f21e5cbf917e21a641e5856518391b1e1ee80cf05691a3e6dc8bf91b5e2dac663457184fe01b498345518ae2154415582a72145191e07995b728ce18763e987670fe1182eb9c8d168b3f3c3461d838117b9166e19a833322b9040eb298f0d17b20e0461b4095812a040a1fdc3fb1956595c51543fb997632bc1bb8cd08207355c68c83771bb5025608180948747617c1d183fa8b0f2ed41bf8c82844f1b8c30282268aeb2d2c68c8d151a3a3e3c68b44b190923b94870803922ad0a1e9ca884b050d128684a82a91f5a423224ac01f075e1b0a06cc41b00721ee43dd87b10f9e1f9443280d902b601ec494401f95b61a6c00f8350889b119401b85bb103e4ca443688d1085a18f4c2a400186520002214c7c710ca60e4069842c8333066451643698e1a0ea43838afe86874d14316861c862322cc0ec42d79e7e0a861508f45243d0a8615489d6840f03dc4b091b8836b140c282849509cd052e19986f72d0902360238342802b009400a83108113182c22840478ac20b6c01082e10aca1d7c3188c6d0aae0d2c19782d7008e0ba49ef90ba808f1d7c197834b036a15d4170859b0ea61d64023808d0aca09442268963029602241b181c6836b1d4c3ac8047011a0084170801f0ebe18c432d979701820cbc5159135163e30ca046c2e10b8a4ff4387401f8ac2159434d875f003e14d4023808c803f007c3af81b4839b34c43bd8d3e836b0d2c19782d3220d057e8bb8408826308ec0eb8c7e803f1d643a9845d003e04c42e284b082631a6c22e84c5312e1d7c3188505026219e4060832f085104c62ba84c508ba1414010801f0a7a285c2ab8523004663b425086c6803f117400f85610ea61d7c0748543040e1a3c2cd401f8ebe03a43ac979731561144b438647036a1b7436f85390aae159409f81310046625c1b4850509ba167c00f972113d604d498486f10ebe1cfc0e6814b062a47442c388f710da057c94882a124a1057e2df935f0f0a035c0af92ae826362a428298ed02621d6a3c7c23701ea2654a3346978d2e46e23c1c04322191dce020803f2c4d1da68669157055646923b0c59d0b2a3fca387c543096312c47f9429d921624348ae829d22e51bd661b8dfb00f62e7a35ac5431fe50d7618586b5061d02c618a80b1065d05261a5834902920d74189411f8c4e41b408f87e314091a4e8e997cc899720b466644c3898a1fd2205c6550ebe02321d4c7350a850b3e1d483f882f324d4497413f827e05e4864413f8dea463434d86f5231a04fc20584cb098a04bc2648b092a9202342af979709860b3c4e1440b8dea4634265869308151bd60bc90c9025e131c74691850552454a357c46d00a505e68a982ab231a0a741d79168827f454c1d7840d22d20a748644121874a) (ReplayFast.packedGroup 6 0x13dc45d8db71052221c151c0d7040712dc3908708835300f416d81a904060a8a15fd8fb0fe64f7a151c2e110a208fc10498fb2c6a3204024887311720fa427693951b8238041529543049f15546e7423f85c21fcc9ef8ddc84070b840d4885105b618c401e8021026608fc31d82030ebe0124439963509da198c45c8dc5113e4e544468e0128ea17ac1408433025e2b82101c63d0c760b840d4885105b600f4010824f04064f7a127d63527be22e415183dd272a102462384ed1c02326a11fc1a905c218ec11f84f71466012403f8535184d08fe01e89b50b5d06a617093a109ee08fc579823f05c24e8427684f7007a415416d813303520e241b688750c7619846518cef1bb254f4a2785eb10be271c44a83f931ce5b1c71441a9909a08fc17093a109da13dc16d803d004231b443a863b10f219846518cef186a37646ba8395005a049409a82bf02d215b442f95cf03521a9a11fc2e1274213b427b82db007a33ac7198c9f1c3637546fa8f590fde217c42b8d95112a4e54c738e011c4a0a0415296c731de2134715904f098e2c3400f420980420b841018bb3186251cc601403d85f600f2074c02105c216543e4882e807b0d2c01e83c30aca093a01ec56505c20eec01e8851046a160c462886105b603a41a583c3011e08246698aa11bb9082611a8583118a218404788bb11ba0b84242910481d304bc11f952e807b0b6c1dd812f0aca08fc170803d2a5e165201ec03d0aca08cc1c2837904120f0c3e480e907be38d41ac8d74841300f42b2820906b6091467742098aca0b8457d859319d638c471983590f36527c6ca876d04111f261ef8b5c8b2b20b46ea4485846a4eb43b686610cc65d541f8c7c919910eee2b2812f047e0eeca97825287771594097823f2a5e00841708bf527be0b6c4208c0284a700841708c31186a30045f982db2fde2f1a01ec03d009704bc00f403d85b6094401e812f0d860fac53782930b3a16540258484807b09440e78133021e04bc16d98912246094c95192b9224e485c959803d0b6a2904216425385b6094c1dd83c3049f158c12743bb825e08fc1dd4253825e08fc1f883ba849f0b844d9408d849e094c12780c10cee023456448678b26007a129c78110cd093e38980c10a86001c1298346811b0234389824f0182001c2a1408d811a011e1ab8046811b14d409a824f0f520304099802b05b60234003889b0aae194a44ec8eb11da230443085812886369a44dc3f113c921f613896b890f701f4bcb48798c76198461a8dd91c6a08cc69d48759c3618ec70f487399a618ec6674855986a4f7c6034853868e078c5558a22909f00841708c0f1b4e335c6fa8deb2a2e0f62426c0210b2618ec5db48498c762b92420cbbf180e247c5f7483f9542632c664482f905a1a4c1198d928d270d6c349482d9bb2333448f8d808997132c6df482795c220d41fb893b12c91ba66db8ce11c0a38541198f288ca709fc374865290030b8402386548feb168cb1f4179925e05e449943a7803e0eac9e0419380f6064a194c107074d027e194809e8fe70b8465383dd1bb91ebe34f87ae8fe3345c685835b19691f9663f81531a2d1f8e8799233095a48c23e7c45d094a4c641208a868f87107c71c47018e0247e23ddc2ab14421e4e198831923011e164b780d1211231d21d9c2cd0765161e1bf837518b9114e6f484530706161a3bfc9a721b91dce33189708d171e8c331868b30ca50aa3afcc070eb22ea23a0c12f22451bf64cd88748b231bf42c8839e8e5b41a415490ae84bf097c07b46df8cc21b7a395c77322ad1bce07a80e08dbf1e7434544a1a0ca128457b46d98ac22b62357c11103b502361ca873107da02344ee4193847258d450d819286af1a6c1ab4299853234721abc35705f6429a305ccc50bbf146466b45d58ba20ffa2d4c05f0b51115622a873118d10f9e1f38846800f1cb4395800713b5146e11e8173132202444ae42958f5224f428d42158db2175428f40bf816e02fc273420b936a082c10a89b8842f145c10b829480ab141439c80548aa706842ec805c891b04a424643a383c60e8a1e7c233079e0e7a259d44f10ba237c42c882910be222c3ed83dd019e55bc3d2863d08d207eca4c941f21661a1c32e80ef12a257449b084b288b7529caa643d39bf201fc6d6408b803206740d080910116145c41389ff0d290f16315887a834b0134055c2ef055602aa026d223034a4bb4026914b144e09f413c9305257a22a440a886d07a64be422f83c487a71abc3c29300878b4bb40218a27085d06961e28475116a11d41e28045144e00840d2801900b6013495e802f0a0e177a1e2d2ed009a00fc02f92f90b8609e495e8619102a21b49b688c9094a4c1434e86de871b00841708c031902054c68c4377a84a15846db411f80420b8408f8ab486b30fac17f96ff26260e32193c8c131350c7611c857c863709ec8a242278c06089a0afc5610aca1024170815f1a52155c693826f1a1d057e0af875b0ebd07a6193831b06660c720e1cfb1186d0586026818f218102e6bbd94668127008404980b90132158c0b0416f8ac61d0205cc56502de0a0411e91471aaa02e46eb80930186008400c8dd9038636047a893c12dea0f4c3158d1707264f349e889f10aa636d47f58dcc838707a468b8393038507a62988dc71bb2024c0b780b91bae))) (q (ReplayFast.packedGroup 6 0x3a604682e101d2146471940e987ae023417d8047007a18f460f929710b204bc4149127003e0a04ac587bb05610236010808d01d20dfc1eb93df186903a601084a505c201246ec8ddd180e08d49d680d585c23774331823e811b0b8406a837f011a37541ad80d506fe0b840468dd50f2e0f9432193b10d12373447587fd0ab2557463f408d81aa0dfc1f2864305c208d404694532a761db421a85591b9d035601082e101aa30040468c0301d2040633182db177d03a61f293b10ab22ffa06ac3e50c86008417093df186203549d897cd185a156463640d58042198c16d8bc68197011c0998a69025e137421340c1851a1e32046c2e1094a0124023803d07fa31a4097913101ae0afc6404085806e10ba025c3210201011e2628357100100f6025803d05c2021402389cd0bd1011e042808d008e0a04025803d004231b406081631b4e322444e82db0c16213c33184ed03f62ada060c085011a011c140804b007a008463680c101930b6c30540c18b0222e49ca8519151a380455b84ed1b41021604680d5008e0a04025803d004231b404282db0182160428c836f117233449ca8a8d1c020ee46dc40c18266008417081a90cc603046eb8c012ea217d4bb188e511c200ac48093952cf20b0c29e86d51aa9030617086232f8e215c528863d272a2f142768e10810b023406a8047050200f40108c6d05c203046ea8c9f1c62188cba8885f0ffa0b6cc48808509da383c77f84691b2a1cdc71540c1811a035401082e10a32376c60197512c6a0b6c45c939505c2035404685191bb65d4401e8c81008e0a040648133199e38046e084ed1b6e50946c183ed00560d2a046c0d5019200f417080c1011a032c4fd93df1bb6360c640975106ed030616d81ab008e032c9e080d504a20a04025803d004231b414995990ec203042c080e911720d349ca8627023e380427681448183008463694eb0352198c0e38dd701825d8c3fa88e106064e542768e011b7d071e33180210f4a5f343ec808f0c7a17d442b8303272a13b45e241a999da33344c08bc681d306ac06580d5008e0a0401e802118da0c540e380e90351071e2c088b9272a198c3459429058a0b0c63880fb04ce4f7c1c3881c8357011c06580d50502012c01e802118da032483b8c6705b616049ef89a5117235ec546884b28c259742ad8da481970b6c06480d5009600f4010853d2d8e032a046c2e1011a37520d4cbbd19820e1466140e9804231b42c088bf11be1e8cbcd8cd1187a17d436f942507e1030683b85f51bad023601082e11c620e146184047811a011c064408d8192023406082db025e00f406481330056007c065c561023d030616d812f00960324060803d026600841c48839035203a4276836d003e032c5708c67065a269483b849927be51146bd8da1117203fc14340e98192030407481a98e9e223a074c12f0096625c26680c9018204cc08780cb0b8e0e2481a827f104e624c81489990c5e09b2065c021063614f2025c473009502166758e1b1baa38049cb8622809713dc27884c3007a0084170812f05b606a413880d500960a049a280e909e213dc9a282810266130c22e803d0042043c06587f5156643940428a3a8197102418189870d1d012e0d480d505b604d4092812f09ee13c4064803d0042012c08f88390356032c34c8d7c835713dc01e80d5023e13c4261845d01920304099810f162a0fdc4b281ab21ca02f41b286a08357021414e404b835209c402541a98266071a074c74108120f2c37480e91b6a32b49cb944e81d3146434740d5811a0322065c6992089032601e802118da0c5417081a9041203a47198c9f1baa476442f8859111620a4064845d09ee0a8c70740c9862a00f40108c6d0352082482a80e905c238cc64f8dd50196625c2528df51c36476442f949d1c56216446e8829112a2be457e8133293e24642d387170eda1c6c38c8d95005606ac06180c901aa07641588281209e305443341d98b82095c40688711012124421b84d48357527c38d876d23b2216446e85a710be527444a87fd0f362f046a2819b0b8200fc12b820103560792065d1d910be527442c882911161ff417084cd09da383c06b8709293e032c25a84b71db61c6c9b040e9807a082482a81a9004231b407484cd09da080c63f8dd9177236d43cb87ff06b61a2444c88eb11c61c6c3fe888b10522374065819b096a0adc2d3936103b10d6e33182db1999080ebe6835b0eda0b6c26f8cee81d300f4104905503520084636831501d2117427b82e718fe37646df8bb91b6a1e5c330868911d6238c4458829040503a601e820920aa06a40108c6d02660b9c6ec8da71b7e2a4460087970cc21a24475889505b603a466684cb31ce09646e38ad11aaa1a0c6eb839504fe01f603e83a885cf0b6c3494209807a06a410482bf130e00f40108c6d0352082415f84e305b62a8462342bf85c221440108c6d0b064eb445d876d0cc6237411f82e705b630f211fc2db19a508be0108c6d09da08bc3ac98cb1b8908bec658c7884130b8442881a9007a0084636831502660afc22e823f041258d4c7d88b9117632049ca888d0fee20a444388dd07d208bca7a871b077613b46e082db199e3804a3a828108661314263894287770fa46db989701ae032c25b8709099a12d49b08eda857f0b8401e8315057e32046ee8da929ee) (q (ReplayFast.packedGroup 6 0xb8470783d910be1ff401e8d2907ae000c204815303be155c70640478056000c023803d00420dc42b2807d011a4f7c4a280890e9e114443d822681d30374001804705f604bc3a085571dc6007a06ac3d7077d01f60158003007a00842b28c3327be0f74229402b80061584010802b180200f406a87e505c237540238db5177218f409790d280570084015807d01ba0f2a03ec02100560b8460180d5175204044be402b805600f406a8c4d05c2346406e8d0f12fa198c03e40dd8ac2000a065c5611a1d01f616d8cae8057000c2b2807d0006011c01e802b011b0f0c22a89dc8057000c2ab8235011a160445c884b005601f43718003007a04cc01080cb0d42196cb69942b0bd61584297853508823942065c003008e277407b873102a631f463285610a6a4df4204989718ea0c8c31e80ca811b08d4170808d1b9e0354b448c812d76003a06ac565000502362ab800280fb000c01e802105c201f40818ddb2c6e22f445d87ed0fee02346e7855f2d123204b0d80d70aaa36da046c2e100fa376cba880030aca00f4170968919020e34542407d805608d4001803d0042160445d87f700fa1174046837101d213b406e408d80fa023411a8581117a1fb4001836f032e03262b28c8280fb00ac1a6803d0042043c06a84f709da36ac5e88a7314e2368406482350b0222e4446939500f9035611a858111761fdc45c888d272a00ac1a68003007a008408780e901aa13c408f8db914f629dc6d782db198e01f6a09807d28e9047e31e811e81ab367c54680c8811b08d42c088bb0fee000c01e802101aa13b4074836f1b722a3404640e98aca1924aae845281ab1174015802101aa0dc406ec36d2d99035611a8581117222341b78dc30cc250ac2319475011b0b6c668402b846a000c01e802105c200ac1cc8bdf01aa1e8c06e808d09ee03a4320961f0ace320a074cd5906de353206ec581117e237c0238133021e18f4546909525461a1caf8812f0e821f8c362801e81ab376c3208d56811b05ec6dc402b826600ac0018557011a00f401082e10aca0dd42c38be91aa60f8c946408d800614d443d87a90a5e155c01e82e1025e049409a801f0e8a15842b28ee3261e63b43ab8a150d5501f64a0897480070234023803d02660084170800306e2035407480dd028a1d444a28c331baa2a4427b84ed06da18ec6d382db13ee01f4416414580420b840a284ed0fa201246db8aa105b6331a0a2c2e110a2037401e8021028a1f446879017009254ec2ac8db2828b0dc401e802105c213dc0a28be9180636a4c598dc12c6a0b6c45c8ccf272a03fc33683a1058e1b546e44145804218ec0a28bfb0cc23d5cab188ea828b08d408fc2db107d03761b88047007a04cc01082e11b7634746ec8ddd180e13dc27680dd06ea21446d68dc505b6356cb1a866119a60db445c889f272a17ac700828115c103a606a800306e2023401e813305c203a41bc837f0466047c6a18d471a5e340427b84ed01ba0db46928d350cc2632c9ef889f055a17ac3c8411f81d208cc001808d007a00841ef98fb0ea2047c27681a881d3023401e802105c20f2c27680e917ba151c5eb8bd917aa0f7c36040e9804202341e584ed000600f4170837307ae03a45f4894517da0a145f240e9804202341e584ed09ee000c1b8836d008e00f4099802127be2154619811f04a6303c4ce863b00fa27da06ac03d18d200846368003011a0354074875109da047c0d48d4306fe30d208fc03d00420b843b540e981aa00f450f40d58006023401e802105c2035427b875100920afc6db40d5807a31a41fe800306e20234023813300420b8406a8751128a369c6ec8dd509da18ec1b68c872589035601e8c69011a0b8442880e901aa36dc1c68a85049d0356074803d07fa000c1b8808d026600843ac875f1b7634746d6837509da356c1b680d50d6a17ac44f40e9811a0b840e3840880070b8400180e9023e05140d581bb038f3204642863b045d06ee1708851007a31a401081bb18061aec6ee41bbadf21d7a0d5c03d07fa008463f8c0107ce37620a2c11f09da00f40748c69004231b41708863028a327c65181a98c760b9a0a2c02101d231b401e8c69081e217c3fe8863023e13b4001814500420b846188e3308861554715414590c600843d282e70c7630d40a9965e823f00f40748c6907fa000c010808d0796211c20440e9811a008417080e90ac61f4408f8519009236ec6db91132811047e6da8e130a32383c9d0824481d3000c0468563202d000e097800304f603a427b803d05c2047c2888047026606ac0a28adf078606a20d5c03d05c2047c0b181a9837618ec14c416398d20704659400381d213dc01e82e1023e14442768047026604bc00f8125026a000c4f58023055a051410c878b1ccd051609a812509da13dc35340038d860fd41d580031401047e08f80e9811a00f4074411f807a00840fc82e109da047c0e68d16823f13b401e802103f20b8428c84d31a3103a67348d0f07be34ba046c03d094a0b8404689ad004207e40748d431a8e0b6c5508cb881d3023401e84a505c226b416d803d004207e4170810f01d2345c68c8579195d03a61ef93df0fe1023617d84a5008e00f404680e90c860f9494b812f0e820ff482b801e81d3023417d84a5008e04cc17080e9009204bc3a09127003e1f3c9a284f11b59) (ReplayFast.packedGroup 6 0x43434e8091016202fc49b816f09c2448c2048ab7093a5f8a0b7c4e701fa007c0e58ee2821b009c058810d0f6e16740b7821904421a520b7c5d931750436298802680bf009c0488563021a017cc4b802705c200644ad84e50d29057e01382e105ba022a086c027047a625c0ce801f0ce60434c70834309cd043633980bf0d360f0c086810b09c20a44891952f02422b72086c0fd074e139a058c69b15b5009e01382e105ba09cc03680b1021a27f41e18361179a189c58b8a0501e62bac3e98659272a22fc42e95150976160c3b38675058a0fb41418d84821b0b8434d80b1024e2b6c170810d0162049c16e869b312205bc891815f07fa158c580416f85ba009c139853d2cd60512086c2e104e6009c34d80b1024e0434afc8adb05ba0484148410d862a27f45e640b1865e0b84013806d2bf2232c13980b106960b7434d8a2b021a14f4b358af5061e1694c5d410d85c20432058c02705c20b740368341062e28ac058810d92ee30cc25d8b2681630b8416e95f90d36127c1db8af4804f019c170869d025612943d686f105ba57e4058928502060ed401395e50b9212c434d97bb0cfa3c7c4b285f91faa235a058c69d0d2202c43d689db097d02c617095f905ba1a74095869b0a5e009c08686910ac212943d68273119619f4b8a816f01623c7c0bc8965106a117c4bc40b18ac605141218c6912be02c45f3897e82df1a6c17086c3003e28d435c41578d3a04ae29c87ad00ce0b8434d97bb05ba09ccafc87390de219f40ab812b02de3c7c0bc89650ba217e446b886d181105be14883b5097e0e8a095c15705c20b74465806d0f5a0b8439c989700321a6c0b785c70e2a276c1a58347129e1b8c36e8a23025618bc24b890882df1eb4170873906c21c5437188ab128a07a4525903301a604620abc7ad00ce0b8434d84b104e6232cafc87390de219f40ab975d0fc61dfc89185d10a9e040425f8315115607a20abc2e10d361eb416e95f900ce1ce4c4b801f0d860a4437783c3074a0dac0f48add028b214c1a54135831e04ec4e5412f83e20fe2083c0d11a6504160018b848043055c0478145020e2f44010810505a64f7c5b68da9286a31d2082c107025e2f447e786e704d20dc49ec8175047a04144d5830701da362c09a93df078e0e046824135804206ec5b64107825e0dc47578269011e0b6c08384fb026a15940b785af032e06acc7d85e91092632c6d041ab89f60cb47ed84330b064f7c6c588bd17ee628c6d1419787d627ba0b7c3c313de2b1209ac12f04d20dc409a83c3131904d609782db06e209a4047813513de0fb40b74135865a13ec2c193df093222ec45f8b6d17ee35ec3fb865907a1041e097826906e205d47e783670f12041c5338135052e1d8413f416f893217a43ac85ae826b04bc7e7878906e2041c529808f05b63abc00e81350369041e1b8812f04d20c040478fcf0f120b6c757809109a2017408381b4820b4f34175810500b90516196812f06e2269466293df00422d040ba83c3028a4f34175806d0bc1051666283dd187d023e0978371028a065c047816f05ba331466c838119620b74662823902ea0b84a0293df117e06ac32c806d023a046407682230bf905be04782dd19ad023e0cb832d025e05140ba82e106e203cc0dd8237132e07140368091263e196445f885d011e0f0c0e3823d02de146a0e3d405191107160cb832d01e60dc41708145025e05d40dd8997279a32346448381189e06ac9ef41bb865a369c11c8583117e196408e811b00da4f344f641ab82ea4f349e889b52d4a319a0cbc2e1025e2db45c18b8707022d349ef979b07be0f745b38b8909022cc20a2c53d0a62065c0a284eb2cb905162989077065a04bc1b88eaf134a0b840a28b1b01e6631c29882e1028a034c58d41978a62051409783711d5e2694b3582591572504c41988c1280a41da0a2c12f0a620dc475789a505c236ac0cb814520ed065e1708b6d1b5604bc1b88eaf0a62269483b84eb068a59720bdc4eb1b3d05165b6966b04b23684a098327106504d681484590bc6515a097c135025e05142b29088828b2aec010896f025e0cb40fe4135948604bcc7d893e825f05146628135025e290c0bd8c750eb2369a0bdc67d025e05146628dab1a9a1b4c55d802112de00641b88093047a05ec11c817301da08143be8da3306e10cc0c4412f8aca04ba09ac2dd1b5104be0a28cc505ba36a455d802112de24fc0978a090ab604d46d089ed08b504be55d802112de24fca0188bf0cb204bc3c28d331b42155c09acabb004236ac4b783711406051466281351b4a31d408586790cfa500c45d87f71ece4024633806d27a215844e18ee328bd05ee55d802112de290c0bd82390351051655d802112de03cc0cb80930aca051411c8a430aba28240d4c0d32a11065e55d802112de03cc6d58135065a631c49f41459b4a2aec010896f01e60dc4049856514861c740a2851b07860af40bdc5631411051655d802112de08e40619508826b27b4067864c82672e0c5c082bb168104be115823718e9049607980f519a9047e2388cfd2079043e46581c50d29040e23881170a4616a2080c5b7199503a61ab83ae81bb17041884089835a083203ecda71a9a36ac1a98bf6808f444c721403d8fca3002015ce971a19000e023802b0a32000c2b280470056008406e80e90796))))) (q (q (q (ReplayFast.packedGroup 6 0xec06181050502011415a82af0b6201545a08e01170213ac07385650265015614082e1021204ac04781b510ae4e5442f87db0d3a025c061867d046e05740798115037a0b02022c03b05020b84084812b011e06d442b93950d3a025c06181050cfa01148f8827f211a16dc01a825901f62d0466c8cb10f42260cb7d98910b320b84076812509d6139c18b805506c6570a07dc2c1058603cc07d85cb1cc106d66b1840f046e2e1a01dc69b00762c520b7d7f10aca0b4a01dc1050d3a62440b782d3012e06ec0da85b700761a7404b85b7021219f413c8271207e43d40dec03502f506ee08282d30212023c34d8f5e836b1a7434d80970cfa06d20b7d891020a0424047869d0d3619f42b297f1012e3d7c0b781b5a1ca09e4138903523fa1c948e1416f8d3a5fc404b82810b6e05bc01dc03b05561a7434d8097021219f413c8271214648dc0bdd01318e60614887416f8d3a025c2db812b0cfa09e4138903f21ea00d461486472c9504160b7812b0cfa05ec275810482f70424047816f0e7e625c2b1817a82df05bc16e81ab821204ac196808f05c206ac6448b83019e15ba0d5c12b0212023c28c416f8aca0424095808f0d3a37fc6fc816f28020e4c11e885b007e20840d3884304fe35940b282592a7d05be6ff83d3182504ae095816f0212023c0bd41a5a3ee5804950417b85c2082a0b7c12b05c22db40b78dad1b4e186c16e8cc501e606a40bd416f8472369a099cb7f0c862e22095c2dd198a04241708b6d1b4e0cb48f685611b3d042609582e102de04241b88391072a0e5c1b081a50aca0b4c2978ae90266369c01593ff17ed069617083612fe206945b68da71b5a367c07981a8834b0b84099c40f0a32217c3ed8b83203a378a095c2dd09d615840d5810906e20e441cb85191ac2303c2b1855502d21f82084c69d05c21eb434d8133025609fc0339897099a1ce416e96870bba40a408484e731220f22099c16f05ba1eb434e82e109d615840d587150dc614e4013827f04b204cc1e1834b2fe104ce1b093df026637ac73881a4835715846d382e116da08e40b7869d09d6368433680f31b5a2fac45c88bf272a1964163930704b201b40d5839504fd06ae1708b6d047213ac6d08dad17d605bc45c93951c0203cc3cc98c7035631d4bf882a52a7615746d241ab85c22db40b68dac834b19b4207939b10be09643ed857082df0b740aec15d19b6159461f8cc5130e335a0aec2dd198a0f7c9ef8cd6820b01cc1ef82e105ba04149ef8b831aba335a082c3df15b101ce0018df5170a08e40828df3025237f42828beb0ac622ec0398c8a8253158405a4105820a155c6fe4105820a37d42ac816d191502c615482a72275029e0b486d705aa1ab41aa408d811a31a204cc12902dd025e04b8099252a0d5cbd292d6812f44bc0588099252a057407b835725ae4b0c2dd9201014e0b4496a90a1012e021443588cf25b20cf43aa40b181624b0a0aed2c301324a541ab92d70b4602c607b80b125b1026604c81a5258603dc25685a3225e480405392d502ba42820d2d2d7098a069204cd2c3013203da0d2c69b258603dc00181a108ba195439f840b25b21bc419a93ec83431a6c05ac0030a0902c69af886f102e16fc0209387240102664429200812f117405a89c6812302440ab405980b2026401f408b82d60f5c3ef405f89ea00fa02cc475004d00fe0138097030a1a74022808b00b2068401f915b21d200e434d8965016205140ce82dd0a2e0e6c7dd9220807f1a6c34e804500b2009c02f82730116025c4b280b1028a0f0c01f810d066206ac15581a5248906ae87e81a5869e33d49ef8cfa828b47ac88b82ab2515039617098970cae015202cc0450d3601640d2869b008a016478f829d00be03943de803f066a1bdc34d8045004e016434e97bb030a0104ad08fde80b3039402f82e100da0b7404b805881cb14e4013403f807e025c022869b01ca0a72086d0d1055646e201fc097008a1a7434d803f12ca039616e8144807f09cc34d80e5055600fc18a805f0cfa16dc02686f711a603742e8924281cb0114139869d00be039487e831522021bdc06e90fa81cb1a6c34e804512e6017c01f80970116009c33e80e50ba2234c1a3914b016202aa072c69b0d3a01144b9805f0c3220543f3803f012e0c540458027030a25940588f9f222d02c610d83a5075a1a5202cc14512d2544402c83fa812f022c139802702ea515c2128789012e0d9c05883ad2782139cc4b82230ac22522058c273004e10941a680450d3a1a6c33e896502f220d40588a6b1585025e139802728ae1de49ec81750d6e022c02f8097011e02c634e869b04e6009c212804514b9025e1d29365074a12a2045c04504e6009c17080190d36022c0ba945727b21de458a81a1069612a404b85528117011434d869f162a009c16e808b033a0684298821681170114013869b05ba1a7458a82e1025613ac045404581620114139869d004e0b8400c869b021a515c07285c70dd50436170810d02df016ca81410d83e6009c11e80b105c2030c02f806d0696043418b806712d254442098a2a821b0b841ae81bd03ea3b7a058c04505c257fc275815e80bf017c7d6805f05c2011434d8af51312127a02fc01f05ba017c275802705c2022a048c02709d614cc9a8405f804e0684c4b867300be009c17080190d36) (q (ReplayFast.packedGroup 6 0x1a7403981630a562a649b5837103c2055419d829882c71a7411e85892a6a06fc00c89c70aca058a172c69f0b99075e0d796b68263075c11d83c7026109161b1867a803f0ebc00f41e18d360d440d0c5610341077e2fa8baa8343068429a81a10d360ed2099c47b096902ee05d83a680070b6c34d83d30406000c0bd8121026608bc32181df037654b442d8843072214bc10c823f29da0b940f041df82f608bc32182db07ca1a6c12886bd25b60fd436481bb073202ac1d283d08267048400583d3000604840bd820305b6091409986bd04a20e44275852f03760864136823f2a5a216c452946e82670f4c001817b0266094416d82030d3613ac13682dd03760a1ca968857272a38041408067015504ce1e982030de2048400783988243000c34d82db065e04cc56d812107e904ce16d832f07a6080c09981f30395000e1e9820305b606ec1b083d7081e217c3fe85650396054c00181df02b90f4e1e9856505b60f4c0dd83d70396075c207885f0ffa0f9e2b08557045e50c40ae400383760b6c1eb81cb03ae103c42f87fd0ab6066c001822e87a70b6c0bd83e507ce06ec1fe85390f36104412888590d7a0f4a1f3c3e70a7209421f3c2db02f60f9435e8795253206ec208885b12020e3c27c821887a723743a583d2877f14e41df43d38ab205721e8c20304a209c441d96b9047d0e2e1c5805487930b74ae143c7846e072a10ec783043a1caa001c0032339043e001810e80bb000c379401980320172003c019000d0d6600c8358877f000c6b943bb800615d21dcc0030eb50da600c83688263000c0984189800606221dbc0030de90ed6001840a824f000c09340618006018202dc00300b5018e0018062875b000c4f940e1800603821d4c0030b150e9e00188308027000c00943a380321cd21d0c00318dd0e3600189c2870f000c56643818006105a1bbc00323590d86001836085bf000c16f437580063baa1b9c00320410db6001908286d7000c8284367800615321b2c00319fd0d6e0018f7086ab006435f4343800628d2199c00314890cb60018a4e864f000c4e84323800627a20ebc00303ad01e600180788643000c44b431b80321cca18bc0032ee90c460018b26861f000c58b4303800655b2180c0191271090e001824285f7000c59242f3800625b2177c00312b10b9e001895485c7000c5ac42e180062d2a16dc00316a500be00c802e85ab000c5b442d380062d92163c0190b590afe0018b2a857b000c59e42bb80062d1a151c00316850a360018b3e850f000c5a2428580062e4a136c0031721099e0018b7084a7000c594425180062e6a127c003171109160018b82847f000c5ca423580062e62119c00316f108be0018b8a844f000c5c6422380062d4210dc00316a908660018b5e842f000c5c3420b80062d3a104c0031659080e0018b2283f7000c5b141f980062e820fac00316b507960018b2e83b3000c58941cd80062ce20e5c003166d071e0018b9e838b000c58c41bd80062dca0ddc00316ed06de0018b7a836b000c59a41ab80062cea0ccc0030a0106460018b6e82f7000c5ce417580062df20b7c003171d05760018b96829f000c590414380062dd200cc0030031037619e80dc8267054c09f412b82d21b3a044c4030111049651087930e0103a60018502805300a42a880e90b2d00a6833802901ee0cf485241058c7601ca014c105005204ac05a4105a0ce12943fd9098805319f4095812500e605fc0828029024a428c8338ca92132427425387fa8257117484c906701ee27148524125824a000c34d919f0991049603380030a6a403a082c4732132041483380430b864294092903f0e2642341998edb102a21b40a790a3095a4db2092c69d0c9d041634e810504f64232082c371065e04148339099065e3b6c406827520ea3fcc2ed909b26523e6c08ac2b90213000c1714105a132171485190671db620344388003201e140c282903f099a12e46a5909c80e700ec03940298052426a048c0910ef502ae17780ab036d03ee2ab8624819309e402c400f801e0b841b8839100760d845bb8b9b20c60e7c5ca885b10be1fb43fe80c90aca0e441708b9b07122d4c5bb8361173a186c47d84eb0c862e2a064c2e116ee0e245a983d706e22cdcb0d80c320a2420c27580fa801f0b841b8839100760d841c481050192003c082839105c20dc428c838900760d840648b7b2c6e22ec46e8b4b16fa1aecb608b2f16de13ac30d400f86e21464170839116f658dc45d87f707122d2c2b28b2f07c6003c2ab8b748193146403d8199011e09ac51582dd19a203cca8080c8820b0dc428c82e107222c64602989b117e196408284eb07960d1416e8bbe820b0b8458c8bfb2a9a033c30d8ba881f70b8412186ed07121a6c16e86910d3e21f4247811703225af43288b1481cf101c9ca88a3282625d445787632a96207c17981430f7d023e293963680ab05d402c93cc80770b74084812b011e0b8401d8519170500ee084812b011e177c17081090256023c082803b03560f0c0da885911ba215c9ca885f0fb6216c48095b701a614640ff8ab71bee13ac6f58e012f0e0a946c4877107de37e201dc10502de0414084808f0d3a1a6c33e809700762bd413c827102fe03dc23b803302f601162db85b1240500ee17081090256023c0da88591052215c9ca869d012e) (ReplayFast.packedGroup 6 0x8ac0158a2b004e34640438d17011751242c0876f0e05021e1708071189a08ac0138d191a2e160445d8887010e198c33f8caf011a033c274933d0266343a043cd1705c201c4626822b004e34649d68403007b009c39d402b945634340138d1903d6345a013c03d004e3444277808a804f009c01585651a3900ae17080f50056343c68b82e1007a2f3c11881a8805713ac688816509ea3432013cd17007a2f3c170802714561e7c0158d0d00f605940438d1109d6343a015cd17004e28ac626803d179e0b8427784f51a2258dc68788bf01a26312013cd17007a2f3c1708161004e00aa0b2c03d179e0b8403d840a82c3345c626803d07f5022e0b08d0c807b00f468e82e11a2e01c40b68c4c807b345c0388c4d00ee343401e816480ef345c170808b1456626c45f865900ee343c2758d11019e553203bc40705c20344c6380f300ed05960388c4d05c213d42778d0f1a22034407a98c6807b1e642038d1d0057343427a855708ba0b846878c4d01a208ac68a803d09de344407a847d03ba0bb4444802b096a06142dd93f50a9222c44568893117213643b39444807b343c1708c4d01a234540d78d190f46248429b803d1899011e6878d19018e05947c88d151a3a18e417080d304b632bc33c80471a0632cc2f781b12262245c48a828106ee17fc3ed882b11be25ac94b8f2f01ee046415b868715c61632023c0c71a1e345468c8d1d04b632bc17097eb189a034c0b28f910e3a18e450681a70502345c11c85812a124eb41dc9867008e02d445c88bb040203c4077865d0cbe4cec2d9845d115a20a4443854b0a1a0acc39784b6834f069c54e425b85c25fac62680d329a6249c0498231179d069e7e483ad06ba17fc58a41659a2a347431c879705c20f0ca7a93b1122e245432e86630fb6222c41588df0d0e0fd4069931d056e0ad41cd8119090600d447393a90515031e1708d151a32343c6888aa3111a22e4a018d1680e301c429b8d0c80e30dd468b82e108ba101c2c188bf0cb2158c03880c3295e02d403bc2dd195d01c62ac81bf047a345c175806d034e05dc2b28d1d13220f0cbfa8cf51a261b6c20383750b0622f445281650a3e118c230843b04b610142b18d0f05c201c403b8a0d1422345429c846f0a121834a9d97571456184431f8d192c42201434e8a3f018e1efa175c563084906760ce82ea884b345c203837505c2343c2c188bf0cb2046406982e082c3345c1708bcf00f6102c68884eb1a1e101c1708bcf00f6021c2b283b91a39021e1708c4d02c2021a20ccd19039e032c686808d839e10cc62683751a2e078417080cf083234442258d13082628ac046943488331d4c7aa44138da260dc102898e819734641708413011628ac2fa8d1706ea20f406544138826313220bcc4d1a2e0b84ac68d1c8827347468c8d172b1a0b82205cd17080e3e5c170440785c21e7c3cc8a2b05d23472015c2e1179e31b4203802b00f6009c0b08a2b0f3e5412203c2e1189a13bc27a8d111a1e03d406880f882c30a541708c4d18da03d468884eb02c2343a14acc4d1a320a5420c440389d2343a01ec03d08050a5645f8659052a0b8201ec03d1a321e8c17081310ac2343c06885811176221c4be863d318e196c25a80ed08f60e32201c03d07f6054c0e2816d180d0fee5e782e11a3a033cac687992a1634649928d1109de3432174c157011504a63b68d48811704a4045870b08ba012c350867303431584c4b408b8a7211742b28c6d05d2022c0d0856108ba012c1e183cb016a1a742288be70df904a622e812885d31584013845d0169009e048804b030a11742b2831507e61cc403d80270d2219da013c0270d090a5606781188343068429c8c008343022c02583c30a72155c0d08bfe811715940488295191231fc29c81cb176201ec045852f19390a562b2804b07860a541b5856108110a562b2813101223dec63a81e50afa22fc32c811900f614e45d4409180960f0c29a856502ae024462693df18a902463d482950aca04c402583c307f60ba4295869d08060b6c68b80cf26b6217c2078371007e5a1c0488790880715f44c388bf05c21964067938b2d6d0fee1f88987286a0b821f8c2db1a2e0d5e3d281fc852b012c1e18aee83af040c58241578a6a055a0d0c0cf03ad055e0948395000e012c1f685650f5215fc16e869d0ac214e42ab81570486194a025c53503420d5c4ee8731025214ac16e8acf009506860d0829482c303442c74057809a0582020c45f00ad0006020800087a70f5cb4443d1948e06ea1e7c9af23f9041e1158106878f16fcbda43bb870a0f3a1dcc7992705012e1ab8b148083010402543b58d362b1a1d7c04d21810e9e1ba83ba844f1884113436f8a260d2a108c037085105261088148813f16e404f435f83c238ea1a8c5c113910886110850e86770cfc1af40138026394a185c7810f0d0a6625283b883d70dd41b741bf88ba05542b180b482ab1a74064803b0ac6625c0aa81f303c206fc2728ad4837f05540f5854082c7624453780e482ab14e41c98563033e05540b1989709ca1d0a0b1c23d0b1254d40df8019053216247a9803b047a4fc4a9a8371039e061434e838f0616058a14cc23d31c227d42d289ab0ec20554c4b8371039e061426e803b02c71d340f097bb16022acc51d87f508ca13cc09d815921c90556c4b86730cfa))) (q (ReplayFast.packedGroup 6 0x2c3c027899302261ec4088840f02ce1a7c348885f041a0cec0a0814480d301a434e869b0fe901a602984ef0141014e34e806905ba014c72980c70b46624404e40e7809631a2063c05305ba008c1b8803108120f742048031045a103c42f87db10c602e61178cdf06da56da046d06f0556411a029c2dd011a01a433e80730d3a1a6c05c85a33122014c84040b9804605541e5808d0cfa01cc1b8869d017201ec1d440b9a15a41bc3bb87fa811b09e40114069804609e4034869d0d3600c4011921f217a19f4039837113ee146434f8691312e08bc272807b0796068c1c981bf1a52123c8dc8e53064a0512034c69d0d3619f4039806900a627da034c69b0d3a19f403989f70d361a7401187f500ce409c2728e5304ba055428a40238d3a1a6c33e8059207a02e403980c700464ae485e91490a564ba44fb803700d2179c22c96410a46088498187430ad24c148dc853f031e0cd44834023818e19f405c807300b240f4011869d0b46624c0468790818f1a7402c869b018e008c05c867d00e6030c3fa82d113ed031e011869d0b460164061903d0d361dd205cc0b909de008c08f808c817313bc011869d0d361fd4050d345013b1a7434d896480470164050845d312e19cc34e803105ba028434d80b90796027484089f700461d9405f837f018e0aa4148809707d62b7204ec3cb08ba40f434d83c900d2179c22c84e50dda060417280e7022a02742cc825f15ea063c514411585ae29bc4b240e78486394c07e83c509fd02e616e80a101720346339869d0d3627dc3b2821309ce0a7cc4886a8818f394c56940b98142117481e80690bce14c422c40a181421a7434d8ff5019602e487480c72271032e34e869b25d2487c063d6010662043205cc03105ba028481e869d01720aac90640b9a06a1a6c34e97bb04b219f4155842d10ca21a4152887111b6476cc4892190c26011caf086450e3a0b5c3cd8a6f05ca1b2c66e82a307aa337a050d03d05ba14ac0188e53018600ec27782590d3a019c06397650142069428c8315202e02e409040a1806202841c280550795031e1138e06814314dc55a408d8cfa0234039805905ba1a7434d89f70b4662448404005831e0012046c69d00b209fc16e869b08ba02842d1808d2179028634f84ef06ce17fc2958629268a4e34172916f0b4a01941b180130682121c04b408daf76168c0e992f5257201447b18696803f00e4046840d003d023649889a1184901c619e813e808f12ac54f40398072078484a40398c621282018c191011a00e42778daf01ea36d422e823903c229dc53d8071117a22e445f89010cb24c1caa68031008e0f2c03780c71b7215dc3cf888d272a19f4700941328ea028407386412cf215ac1528725241d031e29a808c807300e4023c537011900e601c80471b7100e61e580c71b6205ac6da8191011a36dc3d182390b0622fc32c88b9111a22f442188a50fda045422e86f12d2e00e46a787eb2d266294a6f8609009e08544b88075027655343e1942e807304546638269019606446da83cb018e36c46db87a30472160c45e88a52d2e10cc08a8cc7319636bc99e8fc920ae00e2065c0390aca0122063c52d011900e60cc84cd1b6a064420480cf079636dc3d18373131e22f410287ed008e36e411480391b6a0644204816d1b760784a1a83c30d320d4c6a784672f25023605a808d0322367c063807b0a720f2a063c08d05ba331c6da81911b3e0ba46dd879904724c7c048c6590e09023605a8091032236d46dc989b117e196411c82dd198e03cc08d808d02aa033c204408d832236d46cf8db9313622fc32c8239011a01b416e8cc701e6046c061869d11724e540f0903d04b20b0414084fe811b06446da8db9313622fc32c8239011a0472048c1911b6a367c6dc989b117e19641e58447011b03cc66382dd016901c60c8831d1b69011e29a80b4804f0b840238c4d0072009c68c80f500e2343c068898f1a2d01c61708047189a158468b816d1a39011e01c84cd004e158c2ac80c6807334440158133007213a40468c4d00e22f3c01c845d0de2011c0488d1c808f343c17080d3004e346431e83751a2e1cfc2c083b93172011c45d8075283620f432f882929820f0c65988ef0565023601c808d00960f0c0138d191a2e1e8c17084e91a1e03448c3947a811b345c0138d1905c23474a7b88bb110e13a4687863901a212d423d8419267900e60138d1905c23434174803900e2105a01cc2e11a1a2f3c03d80271a320ba468e8797141a345c0c99325278a0a5401c80f101de073c0e88559074d021e13486b68057009c68c82e114561e740158d0d0bea021c5e7807b011a22fc5168d16811b009c68c82e10cb2237c08c8f6b019e34742b28c4c810f01c401380cb1a1900ae68b8a2b005634440468bcf06fa2f3422e8371004e34641709637117a22e445d88a5272a221c0b08d132d2e10cc0ea808709d24cf4687847b01a618f425a4087804e346404382e082c3009c68c82e12cd63abc12c8086811b01c46268133004e34641708d17280622ec44380271a320b8404680cf09d24cf4687847b007a12d2099c0270211021e4818cae80573444015845d1456009c68c8a0d05c2021c5e782311a2e58dc047808b117a22fc03785f10bda229446f852d1a26316481796970d4a199c222865d1ead021e1708071189a) (q (ReplayFast.packedGroup 6 0x1a7434d802301420ab4153947881430f0c277803b000a1a6c011855108ca027203cc7a700c200ac277803b09d60b74002869b01a64c9403c84650a324f7cc6380f30122027605890e081230dc429580671ca633c45e5837b00aa32fa03cc7a701220462034c1cf00c2035c1ee84ef004613ac729803b0d3a0b74348869f0d3613fc4e08791041e29bc17285230892075c0d1824280c300ac277803b09d60b74002803100c210240348131017208bc66f8e130cb2033c1ee82e910ba51a470886f9081d01a627580610812261c018406185ba13bc275803b005601a4030815500aa40f4ae180d080d300c41e5806927be0f74204856502de0be46724069806208bc70982e9130a3842015c4ef007613ac16e802b00621e6c03483610796476442f88c10fb658d4117848b19bd01a6015806109d600c439f84ef00761a7403c81550726394c2048c6907fa52b403440798056018427580310e7e13bc01d869d05ba40f4068902907921bb402a8cbd1ca61024a5683e100d30db44e0406189de008a02fc155279900ae277803b000a017c232864309d61a6c03086c92276034c01540618d3a13bc01d80230d3627dc275947905ba1a7c571824d016216641b380af05c9017e32184ef004600ec275869d05ba1a6c4fb824109ca2acc7d6825d02fe1664072402b805606ec1ef84ef00460b7434d805f00523eb41fb98911565017e277803b0d3a00ac0dd83df0c86008c39f869b13ee13bc01d800508ca1a6c34e84eb00460b7427292c51f5a13fc842816303e100ae32184ef004600ec34e869b28f213bc01186432dca231443084151176237439f84cd00c21bc4b60802b00be1a6c34e84ef00760e4c81e8069079227da034c38b1515017e26684ef0046190cb7288c510c2105445d88dd2d821bc4015860705a6017c81e825906665b1c29e406189de008c32196e5118a218420a82dd051a22ec41488b9272a00ec34e80050d3619f40db80672cce13fc140868103ca018429c903d06c20964161876d0cd6514c1f2810080c313bc0aa83710076073c16e800500be1e6c1c0851910b6216410182870fda210c41483df00060c541ca838904a20864b4e85f3037205a41f5935305aa4e6414182b080bf1cfc1b0837109de00ec002869b037607143cc8beb0c0e003c45d82d303ea221cb538465096e12bc23d80c30e6e0cb415390e480b31b241fb4053ad760f0c9ef8f490aae050a005c5370a6a0ff43d582dd09ea0f0c005864900a5002e02c824307fa0fcc72984ef08ea002c39882dd000a1a6c81e805f017a0f0412280fb022d017e2138a3b0f7a448a02cce5309de001434d9345084e28ec3de800b2245014e204803100f2261c42f87db0171011e8788325218900fe82583af055641ca017ce13045e175c656402384f200fa002c02309ea008c275800500a6005e01f903c800b60cc139867d00e6001434e8764800b005c04e80530046001427584f502bd0016029903d002e1a6c34e80052572008c25280cb09d613d45034017802e00bc29583fd062a001401184a50d3a1a6c3fd92e8805f1a6c34e8005012e00bc14d926c805f014c34d869d000a4ae404b832b002e14ac01184a518d22b2c246834105fe4ba481e82dd2b8627dcb0040178d3a1a6c00280530046016481e82dd03e6025c14d926d2b3207040f78060800b014c011869d0b7a0aa404b8017053e001402381cf00b2036c06f81e703da40f416e866f005e04dc030805f24a5018606f80db116e16744ef84eb00c1017e8439171031e0562023c02300a6017c01184a5002e1a7402980470ff64a82023c69d0046129402982a9012e005c002852b00d2011c1fc83fd05ba40f41ad829f0142492c17f82cf0d3e45ba050c3f9074a1fec94040698ff642b2023c69d0046129400b85bd026a1fec8d140058046129433e80470c261a7402982a9012e0aac2de809d224a434430c881111b6191439f895f0b7a1a741558053224a434430c88150fce005c0e78059000a411a00bc69d00a601a418c8331062a0aa404b869b053e45c4086801722fd01a618a82a9012e0aac892829f24a6005c51e40478d3a01a404b82a90d3a011a034c69d00d2011e34d804725f901a601180691cf612f404e40698b7a014c34e92b105560a7c8a1926b05ba14acacc8a311eea0e6c1d291b30b3a3b649448619101a4e8c17b834d069e490409681ed0981014e02984c70045014e04e80530cfa008c34d84f500e613ac34e827905ba1a7c3488115022e3f1c29184ce80a719f4011869b09ea01cc275869d04f20b7434f82d70f222b5c0d18342808f12e4011c69d008e1b2404b869b00464ba4154920c8047011c34d869d2f76008c3648279043a014c16e8207012e13bc22e8069243e0cdc3904069812e1a6c33e8b5705524d147ba81d30c1e00c421683df2711011e011827900a613bc04e934500d2117434e869b0cfa0b74bdd903505ae045479d842d10d2236c023914921d2450cb008613062a191439f958b028a0c94868404780a61174216886911b62194438841b0062008c13884ef013a4d1434e869b0cfa028490f906f23924864124964d009e028c30980471a9618043d886450366059c39440a180a61174216886f0f9a219420d803108021a7434d802305420b5c13884ef013a4d141b8824705564bf492290bd0146) (ReplayFast.packedGroup 6 0x22fca028cac80ab40d411b80d321ca534408d87d30cb24e5445f82c1280a339c677805507ba15946224055846e034c08d87d510521f4c4469499056a1e3c3b384a7227a052c26d4053aef6217c42b87db272a046c0698cac807b1a7434d89730006003c002867d092a09c4496964b01e656dc30e89828077030c29580670c3e5cd44c140238056409c34d869d002e00ec0118ad4802f000c007802b05ba1a4434f869b0866005c2358cfd007640f41b88519007a0a0403180530a825dec18582e50b3229bc2a8807b184201845e340539582148c10f403d802e11ac01d869d0d3613fc00b802b19fa40f41b88433001e000c11b82dd0a56019c01e87d30cb2223442e87dd073e388ca3a8cf0807b030c0078017005633f481e83710a32000c11b82dd2ef6046a005c69b162a0f0c34e97bb001e000c11b80050cfa2b6c207827110be002c0bc87db01a656dcb25401788da008a005c0050d3619f478f872502f1000e029803d001e00ac16e826d050e072c07f80551c020a04005817b1eb2217c44a801706e209e4001805f07260e245868203043204ac0ae4017807a00ac13682dd050e014c007805528260964064903c801700f4015826d05ba0a1c007805300aa504c12c8e0105025e1c16a869b0a562c541f6800300160dc400b405583960f740988833272a1ff442b8f5907ce05ea029c56500d20324029805510be225402f8857272a00f416e82872f0e504c16a825907d640f41b8800280d300f4015826c80bf014c01e802b000a19f4014805f00d251d41364069807a0b741434055807a05ec064803d001e1a4434f879b23b210441b88321279a01541df817106de0b6a02fc5e5169247f2029c03d001e0f7c0bd403d801e00ac16e803d117223149ca8861082a5454a0083c307ba0dc402980c9207a09642b2828528260aea029c69b035606d415f852b093500f6a02800f85ba001401e84f50076014c034828d0376017c1b081c500ee0dc400781f502d215f445e88b90fda223471e953880ef00f427a80690376017c1b082dd051a014c011903d04b2504c41988c10af9017e01e806903760b74146805309ea008c01d80770476055402f805502ee07d444881bc80ef1a6c34e803d09ea00ec011805305ba01a41468079117215f40dd406980a600f427a802300760b7434e869b01ea01dc66680a1030a024c03c806902621f4cc4240a186c20f4498f80790fa501de02980f5007a13d4011803b05ba001434d82390142028c03b8beb313628b4057826b180e019c23f807b1b960fdc2a886e114de0b92057c0f50d3614ac1748c0500f6111c1fb8d8d0fa5028e5df90610f3e1e6466882e919a5028602980f5007a13d4011803b05ba02840518c3d02da033c669895705d23342051c15500be01540bb88a6814308e4029803d09ea00ec00280770af901e69ca888d1c0251d41408433210101de45c88bf111a1964a3a846315d5014e01e84f5007600ac16e8267199236fc07980530ac631e2029c26702da033c6e2895705d2370a01ec03d0056014c6e28565006200ac01e826701a60b7466480f31b7e28dc3ea87f7312e014c6e2869b18f25a8cc638d7f0f3e370c02586a30015014e01582dd007a332413380f30062034c6df83032a1100f616e8053199a014c01e8659117e0b7418e828c80a700f43e9888d272a00c433680ff2f0e0b14a65947529920a0423d80530056625c01880d300ee08e4a8480790a56361c6e986c9209d01e622e80050d3a1a6c33e89731e4a235c43690e52b0e3c7a03bcd810e6e373201ec031007a06ec06981071a6608c4034cc01012631fa030c66d28ea204c162403d806200acc4b84d7007a0d8429d8053036e22e42bd403d807a014c45c85830f3e14ec0db405385ba014c146403d838a0b74146803d2c6e22e4029d395111a5e1ca6594c905a6050c23d8736807b14d40db402b80d2018401584ef00761a7416e86910d36008c03c84ff007a06ec0ba80770aca04c40f280d700a60ed203bc4ef05260a442ce8479003a199405f403d8d361a74277803b00460b74015806100d201e427f80d3014200f414982910f221674a268478807b0b74034869d007a333407984ef00761a6c0158061004601e405082e91bae034c27f82810d221594251813118fe1b2ca5787d70fa61f5448093950fee20a416082c504b21d9c81e837106be01dc8d082af0dfe0cf40cd403d847213bc01d82dd00560184034802301420ba406980050afa22ec45f87f7110e1964a57811902363344232807b04021e7c25b8bbf014630f4b51968f19820d7c01e40a181a6334c6ec80f3047203e203cc52b00ce05d46698dd9068a377a034c061005613bc01d82dd00d201e405780b919de328c06980f30142019c71a89850c3e30d41b8837b00aa35d2050c0af046e00ac03c80b900c2034c16e8cef295e1f5c3f684ef004600ec348869f0d36028471a8539186a01ec0e4855107ee2bb46ba40a1815e00ac03c80b900c2034c16e8cef01e65d9405040b9815e01e4034806109de00ec16e852b05d2159462280d3194203cc3d080a181425262057c07900d200ac0bd85650395028e29582dd0d3e055411e8055132240f40b9875722dd01e603c802b09d614649ef9405118a2184051852b00ce394c0fc83d70a8a0dec1718253071607ea051c4ef0076)))) (q (q (ReplayFast.packedGroup 6 0x9c2ab8252805b009c2b28252804f080cc7d81c4802f00b401c8065004e005c03f8a2b009663ec02c4017804e01940168017130e02fa00bc06500d2158c013806500f200b400b80d3130e02fc06a823d0de2626c45f88c50cb2218408c940100da451c04a406580ca00e407f804b005a009c28c93df07ba021a08bc47504e614f413c966a80cb03fc2b080650c7a045c29b8d1e822f00b43d18117023e0824a2288c510c2513c013411f80ca18f408b820b0ace03fa08bc02d007203fc0258a2b00ca18f40f09403117a119c48080270196261c3668fcf1892159c67c40ff80ca5c4c08f811705c5021e2b2845280cb047c01687a3007203fc0a082392806619ca618137029605540258cb902260194013851906e214e45ee93253036030c68089f5010d055609b802d028208e43d19403298628ac0ef802103fd052e6978d1f0096565a09bc02d0282636c33080ff023e052c0aa802715ba159409b4155805a050408f80ff31b619840a584e9004e261c2b38c52829734d42748d2e828303fc08f82e30ac2082a07fc11f005a004417180ff0aca0a6207fc02d023e00442528b1f2d22196c33086631176088c15e8887021612d423d80fe825304a44be40118f4608e4a0198db30ce034c9c188bd117222ec46294c30ede1db4330865f0cba631c42588ad1052221c100820501de03c499d84b5096e107c23285b50286051c2a584931512220c3e08141100a0bd439180110d61051e4c594d90925050e123824b056500462da8465083e050c40b81412ba20acc125839d0022052c249887f10e2233c43283c70c6a051a0a5c54b0a1a23c41e34143910623e424983c70a950506412881705165744159411f805a5b944628861082a009a08bc56300cb00b40328c5b18d2506a032c02d019e56342aa8d3d04de009a01cc3c3005a4f7c013402d805a350c032856507e23152016c02d06e200e45eb82db004e08dc03287a5128e0f7c31d91d92f9a21643b688dd0e921bdc06ac539145500b608b806505b609c406a8027019608dc3a397c710b219844148d311f920a043638c55005a0ad41ef85651a8500b603282db004e08dc06a97c70cc234c40a0802c81ab019431d8d430c7a1584694402d805a019416d80271792045408f402d9a42045c03282db00f62f5c1c7839719f628ac01381bf0da61e742fa82370e8e3154858802d0b22216c42f88570eda196c33185b910861ff44258cb501aa265c08f894704e2080410287b903b6248ca6f411785b60194013803917ae045c5158aaf0a6e348208bc0390a722f5a080c4a5004500e616d8065004e061408089450e8e216c42187a5022e33ec0b480cb0572050c01c806f00ea28940c682252a825a744f385d11dad04060a181011949050e013806505b608c4690898514560ba427e8d428073009c03282db0462061401c8c330286196442e943f0786012c3ee8d4282870b6c1188119260e34c40a0c4e901a634a201cc475007104ee760804f149104de1ee8408826b278473b8d78826748549038a1321c504b64b580ca82373e0cbe982312d0a392cac98f2501ea1b4499597f9023504ae18086e482430cfcac54105820a044a08fd1b505b504760a987a505e1044e0898df8822f03140778982822736b428c81171b5a304c0898c1106fe34942d789b506b22b12044c7fd035a1abc04441178a72044a08ac5630045044e1278dff313623144308113280236b2089c24f00e6534c01041118cc21dca001c0031005043600181c2812b000c04a410980060622083c003076d040600183ac81ff000c1c640fb80060e1a07cc0030c9d03ce001988c81d3000c55440e780060f4a024c00300910396001975081a3000cb5440cb80060422064c00301d1031e00182fa817f000c62b40bd8006366a05cc0031b8102d60018e20815f000c70d40a380063892050c003193d024e0018c308123000c11a4083800608ca03cc003043501de0018c8080d3000c5ec40678006376a032c0031a7d018e0018dd480c3000c5d9405f8006071a02cc0031a8d01560018e3080a7000c54b403d80062a6a01dc003180500be0018dc88057000c0cc4023800602d200bc0031a55004e0018c38801f141c2cd922280171bb439e96b8800b0f0c07340038006003c01582dd004613d40058005018614ac033803b019240f412c801307be005c6778cf100fe024200bd5b70fa619649ca88bf2826501470f4013a7be5decb9e9466800b002c009802308ba005c001800f000a1a7434d867d162a20d456d83c308ea173c1fb97bb206a3c7c0288f251362234446b88d901a61ecc3e5881711d2020c3c7837f08f65744872400b8026008c22e8003001e00ac16e837104f200ec0179035001500be009802309ea1a6c064805902fd004e064802309ea000c007802b05ba1a7c01785992b323dd472985ff06ce0b940e085a500760dc481e806522de004c1b185a080771464bbd803a805f0a0401184f508ba003c001823700560b7434d9035005e1464029840f0786154401e80d300c100be16e8003001e00ac01780f501e65dec3d393df03fa0f7c621856519d100be1b8903d04b2008c81a82dd31220a0427a845d001e000c11b802b000a1a6c02a805f0236033c204806127be15940174061802e001434d867d054e0ab490a89bf241d017e3e98659272a) (q (ReplayFast.packedGroup 6 0x3c03c94fb059a0b2c00286f115620d5434a853c801f07842e34005800a14e4007404b83c21da2003c1e111990016007804d000a001c1b480b0800f032c33c80c8800b013413e804b04f6003c3028603019600140f083f70e1a1c1c166870f0d4203044828007068d0136002800f00ca01cc1ca827f203e626403880ab074a0a5c2ce85a5062659ac5f0804c8157003c4d48073815601c4049800500e6562a055c0ab0195012e065806500da02b4025827f01570184007800501960b3405589050ced02ae007800501960b343ab8676809702b4065800500ca09ec0558565009502ae05680cb000a003c1fa83a301620b3405540ad80da003c032839504fe02b4058c12d019102b6007839500ca01b413f80cb059a180c30280ad000a0e942a18007800e18ac18d8a0a815b26a400740ab8a86003a04dc09b27be020c31d8174813705ec31d809080b707949ef81ca8033049c02d8018812b019413f4079816e02ea002c021000901ae0f0806a800b00b4065800f000a078413d87110e160e541c8809507661d3400b406b8162026c156920e801f01a400740578156005a007c00f00f2015c002806b04f606fc1c9801707fa02ae07b83cf067a115a035c11501960194055802c801f01e402b8005078602b4007806b01f22642056c1bf0726031a007c56500f2015c638800f002e4f440f1945e80f3001405f806900f202b403d81b701ab0f7c0fc40ad980a0f7c61d4079800a02fc083806900f202b406582b903c2019491b804f01aa025c13d920325b64a5c683880d26520984132834d0ba60c3c03d9803180903560f080ad000a02fc083806900f2015c2f58ae2818f003c00b40bf815a015c0f080f90aa102b606480ad019619e408584e70972008a046c1e1011a42f2056c53d019601c416685250a461a8406582cb0f5e030409740798c76043403d81f880e71594adf401d80ca59ac1de86b3003a3da40be407181960186032807880af032c0328079022a008413c806912bd013603280fb0191007e0f08017179a007c05687bb1439008613c802c801f0f5c1f18c82800b078403280050aca0414007827b04f2008483891cb243e627c04c4021804200142b2800f072a09e413d8017020a09540268021001e0e5400b8255000a159413d810503c20cf402b806101320eba030c1e100ca491a02bc1e1260901360f0806520b646e404c9164801f00142b28105039e0784026827d00c2003c09f92bd01ba4ada007c005039e1594082804d04fa0784007806101960ae40328071075e491c02b804f086216144c94071800a073c2b28105009a09f40f0800f00c217ac038905b138a42ba038c5c101960ae40f080651a0e2034994807122ca063c1448f6280e301cc02797ad0862098413283790ba651246d3406183c2003c0329071239647e48ae804f031e16aa026c0050aca018418a80cb057204140f0804d2f7601c47a592b923726284974407183c201949199165314248f2026c0050aca019413f810503c2487c8ae81e123f201948e5804d0ce2235c4368635241d01860658565020a078403280172fe20494030958b00f101869019297066203da002c00504f209f4080802113b65e5c03080cb096201c43d48103021101c603081e100ca041403883150696257c4b281790baa5e549074071801e005a002c00504f600b4002802100e2032c13d806502ae02ae4af807880e3032c002827b00ca012e00b83fd017e07a2007c00f23f201c495e40058042019413f83950196005c00282b900960ff4055917d017f56fc7e481a08157008400280cb0572012c1fe8073015618f436c40ab83c229ac00b80ab013241c41d7833d20b502ae00b81e100ca472c923833d22c9026606582b90ba23f9a025c1e100ca012c04b8029020a480c91b842310323b0203ccfc9019101a62b08022804337dc10b823900e61e8ca0194c31b56008428c406583c2026403280bf062a09d4139806912ca02ac37b8079015502fe00b809903c20194034809d853a0cd4055409b813a44aa04cc2c9019502560bf824d08ca2d5c04b926d053651e2049c34703d2005a043c537002501e64b28f1f09fe40d421c406984e22b6a032cfad04e200b2008c0110795018623a80988077113c064402d865e0d2c00b401380220f2c009856300c1004e0498027079605b42b080128023004401680130aca00440498061130e00ea016c011012663ec01d4011802200b460040598f2e0fa44cd88eb122e50f2016c7a5004e00b400881fd176100b60088565005900e6bff87dd0e8e0f0c1b881351daa167a016c63d06c230042718c348023009c06980cb094a00ac25280110a5a008a008c011005a00e42b28c2a807363ec5fe402d804e1294011802d114607da016c02708ba18f468d82390f46500c41e9383318e636c45d820501de03c499d876f0cbe19744148887028612dc25a85b5028e11ec1848520802318f401380d3004e00b4ac6943507c60042016c4a5004600ac013809b174625ec22e84cd04721e8ca01883d2706636cc6388bd11761dbc32f865d040a03bc078933b114a221c25b84b50b6a11ec0a3933d0866112c2908bae804f031c01681d90072053c0d780270796080c16f87a30b0222ec3fb888701ae18f4094883d12423c5425b85b5027a0f8cacf8022804f009c2b082528073) (ReplayFast.packedGroup 6 0x22fc46f88bd120206141b080cb000a031406980cd006213a46e18dc50116023c7ab85f10bda01bc3d1876f0cba4cac29684e91b7a29fc54186092b76316200dc017001e500c45f86590f4606141b0805d3196135c15680310ac60052007c017030a032c002847500ca006c033879f004e0dc4c4d88bf0cb2008400e800e8043017426b80cf004200c2013c0cb000a14b400d80670f3e014c01e8017030a0d84017816b004e00c4069989b011e555c62c976f00ba038445e807500de04f407788a50f6a3f64b4b40278f3e005c0c280270172017406780218ac601da00dc51900ca0dc4786838501a24f7cbcd83c313de02f200bc0cb000a005c04880830a6a01fc02f4017802e032c00d8004802f005c0658005005a14d42b28020805b032c0028535005a4f7c03f80d4805b005c0c283610196001403281e50a6a00b41b8830f062215940cb817506460b4c31d871f31965d5413384e9006100b606580050a6a06dc01681bd05ce0bbc22e8940805b032c2968004802f261c0c280cb000a117417782e70a6a14b40db81bd12820e0c3d180cb000a14d418783710eb205d403280171e9e0b4ca1285610061006e0c2836108ba06ec17987a50a6a14b4128823f070a05ac6b683bb10760f6400d805110b6217c0198081114a240444a87c72a96605c35285b30841000e0088131002a032c002845d05720dc4001802d0376103c3d2811d0a6a14b442d801704a208fc3f68901071205ac7699353302e08640a895ef0cd1000e0c2845d00c614d4296805501463b4c41d87270da2005c37d83890b66592c001402d86e2004409880150196001422e82b9005a14d4296803b002e0e2401f956f1c3a38646b583bb12e219a201fc18501960ae45478a931b7e375c6e38d5501ea19847c680e5080a04e41d09493087a10fc13287d70fa618dc31987c51086029c403403b830a054c08e8dbf1b8e03d40b58195074100b61b88011002a032c00280651f92460c9e0802d0a5a371c0b5803b0ff2005a01dc0cb000a13a40f08e53006218f402c913107da3762016c0cb00ca3f24002918327820e6c1408371002204c400a840f0f4a047442d8859002e12cc421890110520e541c482af056a14b46b7801b02a20534b87880d2746009c70882fd1acd009e06584e90009004600a80cb000a009c29b80cb000a021c01684e90021009e0658005010e00ec00884e9004d00ee06585370009009e3d1802727be01745fd402d8a6e009c600956f1841008e065800508ea019400ecfc908e62c4200ac01d0196001429b80148043079403f81cc803b006418b80cb000a078400e80cf018a034c0668023139e31fc05089d30a6a14b42078365193a216c368816b1da60eec41d88a50df6147400d806f0b9e16cc0104023803a034c06780cd018a006418b80cb000a078429a852d0a3201dc4db89bb190631ec047808b205e17b4aad8c5900de17c4010c13d06a256ec06c8633241d007600c801d0042032c002846b03c25eec061805b06d6008c065800508ba0ae4032804b123624acb0640238752032c002845d03c201940a9856101365e84b069373241d0086065800508d6030c23a903503c25eec032845d05720234011836b085a2194994803f0042271482f80259f3641aa010d04d05560082011c1e120d20aac857401d819611cc00240198196001403283711949005601380cf17624f7c5d4401383c20194294400f817202bc4a680b4801701bc0c580331b8636fc6de8a7f0116263c62c84131c9603bc6b440058026003c002800b0d926274007800503e6002a002c0050de21d84079827b012600b400a896b0191003e0f0800f04f6004c00b8019013a2b6a00cc013002e003c00286f10ec203cc13d801903d200561668065074a005414b4019865e005a009c00f002609ec1a5401380c20014378800f0ec20b3416580f304fa09ec04981e31eee0a5c0128313003a139c064400f80c2003c165800b000a1bc4011801716220e4c074853d068600640098069025d008e18a800b004601a44d1402183c20194b09905a8017078400580f916290066292810880270b2c1d580c1142e03f2005c00b030a003c16582b9000a004c2a08393033e068c1868017063e00640df80570bea039a00cc065043a006401480f7027648b419291c28033048c1e683d7091235ea009c00f0129002e0f0801905ae003c2a882cb012a0b3415c80050de2019429e802300d21ebc009839907b6002c2ae824280270c541c48021000a1bc4009811307be01f2009c0050bea004c03d8115064d008600f8ec126522034ae891fd1f9a437a00fc1e100ca357c8e14019801e025400f83890596001437880650031007e00f828f001e025400286f103c201941cc853d0b8e0084182803b058d01362268ec080430ec41a4401f800a1bc4165800f012a007c1cc80b3052e16941a481490e86090c422401f8596003c04a80050de201941c480198a7a0f6c0c087430485003e01080790596003c00c82970b4a067413c80050de2407c08b831301250066007807929f609e403682cd0596001437881e107d607041d2810f07de005c34a80190f5e045c0818125003e0412007c279001e005cadf81e8801f01e400286f1001e013414b83ed0f5d0136147875d07f1003e03c94fb059a040c007862d051e4cf40d083f8801f))) (q (ReplayFast.packedGroup 6 0x41c47e6920e800f002400081e108ea599c00b80cb05721174bdd800d0036005400992e92292001cb0080d32f59006e23a800103c2117485783af138a416a009c1e12f76032c15c80151d82004c40f8021227500560f080650029004e0f097bb01960ae47608fcd26523c7c4068257062a562c526400d83c2025c014801322610026000806508ea005c06582b903c21174bdd8009012e00a49629237004a3b02004c45d08ea01940f080cb0572005c0008009001a005691e9165138a491a006c47500ca09fc10e845d03c2032c15c801700020024bdd8537001a4ba48dc89c52609003636484a501960ae40f085d1001a42bcb00842d07fe0c5443286f104c60e62006c6c9094a032c15c81e11d82026440f93290de221b440688f504ae0c5452683fd07ea0e6418381ed01be0ca2004d7bb2406487c8e5920f20e21b2476084a501c500060328475002e032c15c81e108ba000400497bb001a030c834920d238a087404c964b027657bc378863b08d6481c0058dd92ade6252006c0010012003412480cb0572078423a845d20d240d479d90e1009e3b04b2595ef0ba2207c40d8633018a21b42358133083a5ab440587b50a16482a006c0652389002600080650556003487b80cb00020aac2de800d002a002423a82b903c2410481a8f3b1d824ca44068257062a562c2b9401583c23c7a006cfad0013000400b8065246a11d400b8029000247f401a81e1012e011406582b91d824ca4406818304ad000600b80cb0572019400d801d0002025c02691c28003007400d81e12f7a019423a827f002e032c15c845d0012013c026800d05960b3400083fd07ea241401181c10d1a43a41a698530421000619f922122b600048f5400d81960ae400d845d002e019423a827f003a0024026804f03c25ef44b286c922b6129447a8865265209841a69221000247ac19f8a6280130784bde80cb057201948e480150d92453425288f510ca21bc41187e9004e46fc004833f003d002630a80c31e1200dc1fe83f5039e0e6c1458009001a02a4052986902b608c40c3842a804f4534090801fa38200048e6401583c2019486b8179002a284c0e7886f0fd2007c19f91cd229a230c8e0401f854a019478483712b1647048a6809f2399007600d81e12f7a019400b80cb05721174155829f003a007c013804d21de00ac18a958b008d00ae06582b9009a0aac01b806504ae52c423590f8804f1c84003c1e112ca0c54ac58145064a001a00fc097009a007a00ec01b00ca005c06582b908ba007404b804d01ee271491c4025903e00864368084803b0a7c00d803703c25ef4032847504fe032c15c845d0d921294b0088f5062a21941fe9329004600747cd827708d6499a00ec45d03c25ef400d84a511ea21943d9829f0556019423a827f06e214dc914846b244e01440108e4a803711d400b802900363eb400e40238d92037c06d81e71f1620dc165812b0d19007615580cb0572019423a9047207211ac82180410c7a17da00dc1e12f7a019423a80cb0572117482f801d206e006c509401d88ea019482f80cb05721174364821d094a10b400dc86508d64ca4012401788d611cc0f097bb01960ae4032847508ba005c3968783003641c482d90b720f60cdcb36401b80ca0aa4835905f20de17dc7cd863d2bb9005e239847500320784bdd806504fe005c1e1853701960ae422e801b05525efc00e8023238a471c2e7802711d21ecc43288d111ea18f42fd402788e60784bdd806508ea09fc1b880170a6e133401580218b9e00dc22e84a52c1a26fc1ff80e500ba03d431d802080470784bdd806504fe0dc406582b908ba0264760964b0f3a207c226863b10ee481c725821d2bde03d407080218c3e376200ec1e12f7601949098b57241a47240758971094a27540e9401b83c25eec1e180cb0572019400d92e9243e491497a80431f364ca44068207066e095a00dc1e12f760dc4032801b247a472c91f804322ca0cdc4e28257101a205440787b30f96220408d401b80ca0784bd080cb05720264760964b0f3a207c3e5801b242a483cc4a8111006e57c46848fa080373b04994880d103e1f2cb25879d06e200d412b89932bde0ce419b8231235e566cb564019802e0f0c06582b903c2019423a845d0aa225cc49682a11d82207c436808500d5005e15381e100ca0ab48e584750786030c2a880cb057211cc9078fcd0541003e2b280170016003c1ec88591052032c0028065002a00647e4802305020ad431e800309d2102200cc01700160054ab78c9906ae005a007c7a5030a0d8403283711e1a0e1450285652cd63d3c6508e2729d6365ca27945102d6217c0c780888017005c0c281e100ca003c3d19403118a218400593df11aa01fca2783c31e1a00642b2846718e25a845d34019830a00e4325400b802e003c00d80190016032c002845d0572078403280311ca6034c31e90ff08d625c48a0400b8196001400580cf09d231e200cc5650032005c0079403117e237c32c88bb110e20a445e89010f4606141b080cb000a1174032801d01c2046407682052676555c010803100925b4c343876f0cb6197c16c8281056a0acc19b94c12656271425b4021803a002e065800509d2003c3d180170032061407082052aae500c45f86590232006c0658005150614b4005401d8036006400b800f2806) (q (ReplayFast.packedGroup 1 0x40328473194a006429a80030002159423980190021000e2b2800b000602840078c7e800311cc06582b903c2019423a80010012001c875921f2396) (ReplayFast.packedGroup 0 0x1000a032a000c0010c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38970 : (runProg 6 (evenMask 217) (s38970,get4 s38970 0) p38970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R Z6600 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4364,(R Z7245 u82 82),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5008 u96 96) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u20 20),Z5790,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),Z3668,Z6782,(R Z164 u20 20)⟩,⟨Z1023,(R Z4522 u96 96),(R Z7594 u98 98),Z1023⟩,⟨Z1879,(R Z5145 u96 96),Z1879,Z1879⟩,⟨Z2870,(R Z6008 u105 105),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R Z6931 u122 122),(R u79 Z331 79)⟩,⟨Z1264,(R Z4714 u112 112),(R Z7817 u122 122),Z1264⟩,⟨(R (R u104 Z2080 104) u112 112),Z5520,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R Z3095 u44 44),(R Z6162 u74 74),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4068,(R Z7105 u74 74),(R u79 Z557 79)⟩,⟨Z1407,Z4860,Z1407,Z1407⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5659 u96 96) u112 112),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3253 127),(R Z6410 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z6672 u105 105) u122 122),(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4404,(R (R Z7291 u82 82) u122 122),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5032 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z5835,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z6836,(R u1 Z200 1)⟩,⟨(R u22 Z1084 22),(R Z4548 u96 96),(R Z7649 u98 98),(R u22 Z1084 22)⟩,⟨Z1922,(R Z5188 u112 112),Z1922,Z1922⟩,⟨Z2912,Z6042,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),Z3883,Z6973,(R u88 Z382 88)⟩,⟨Z1294,Z4746,Z1294,Z1294⟩,⟨Z2215,(R Z5547 u112 112),Z2215,Z2215⟩,⟨(R u63 Z3136 63),(R (R Z6195 u82 82) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4112,(R (R (R Z7131 u74 74) u98 98) u105 105),(R u108 Z609 108)⟩,⟨Z1470,Z4903,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z5709 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z6484,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z6721 u98 98),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4452,Z7374,(R u79 Z789 79)⟩,⟨Z1786,Z5093,Z1786,Z1786⟩,⟨(R u22 Z2771 22),Z5890,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z244,Z3762,(R Z6883 u122 122),Z244⟩,⟨(R Z1150 u24 24),(R Z4605 u112 112),(R Z7689 u98 98),(R Z1150 u24 24)⟩,⟨(R u110 Z1959 110),(R Z5443 u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2987,Z6090,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z423 1),Z3971,Z7007,(R u1 Z423 1)⟩,⟨(R (R Z1335 u74 74) u82 82),Z4803,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2312,(R Z5582 u112 112),Z2312,Z2312⟩,⟨Z3182,(R (R Z6230 u82 82) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),Z4154,(R Z7175 u82 82),(R u79 Z647 79)⟩,⟨Z1499,Z4956,Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z5729 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z6534 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z6749 u82 82),(R u65 Z126 65)⟩,⟨(R Z938 u20 20),Z4494,(R Z7444 u98 98),(R Z938 u20 20)⟩,⟨Z1822,Z5118,Z1822,Z1822⟩,⟨(R u63 Z2814 63),Z5970,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,(R (R Z6907 u82 82) u98 98),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4678 u112 112),(R Z7739 u98 98),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2007 104),Z5478,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3050 127),(R Z6124 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4016,(R Z7057 u74 74),(R Z484 u42 42)⟩,⟨Z1377,Z4836,Z1377,Z1377⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5613 u112 112),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R Z3225 u122 122),Z6298,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z695 u46 46),Z4188,(R Z7215 u82 82),(R Z695 u46 46)⟩,⟨Z1516,Z4981,Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z5756,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R (R Z6566 u98 98) u122 122),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z6620,(R u1 Z8 1)⟩,⟨(R u15 Z738 15),Z4374,(R (R Z7249 u82 82) u98 98),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5012,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2692 84),Z5795,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3675,Z6791,(R u84 Z173 84)⟩,⟨Z1039,(R Z4532 u96 96),Z7609,Z1039⟩,⟨Z1891,(R Z5153 u112 112),Z1891,Z1891⟩,⟨(R (R Z2883 u24 24) u40 40),Z6023,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z6936 u98 98),(R u79 Z344 79)⟩,⟨Z1274,Z4724,Z1274,Z1274⟩,⟨Z2096,Z5530,Z2096,Z2096⟩,⟨Z3106,(R Z6169 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z573,(R Z4078 u96 96),(R Z7109 u74 74),Z573⟩,⟨(R u84 Z1422 84),Z4867,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2515 49),(R Z5668 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z6442,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z6706 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4412,Z7304,(R u15 Z759 15)⟩,⟨(R Z1733 u42 42),Z5044,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2743 113),(R Z5859 u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,(R Z6840 u98 98),(R u1 Z211 1)⟩,⟨(R u22 Z1094 22),Z4556,Z7657,(R u22 Z1094 22)⟩,⟨Z1931,Z5192,Z1931,Z1931⟩,⟨(R u49 Z2926 49),Z6058,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3898,(R Z6981 u122 122),(R u88 Z391 88)⟩,⟨Z1298,Z4750,Z1298,Z1298⟩,⟨Z2235,(R Z5555 u112 112),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z6200 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4120,(R Z7137 u74 74),Z618⟩,⟨Z1480,(R Z4910 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R Z5714 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R Z6494 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z6729,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),Z4462,Z7412,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5102,Z1791,Z1791⟩,⟨Z2787,Z5943,Z2787,Z2787⟩⟩,⟨⟨(R u22 Z255 22),Z3767,(R Z6889 u74 74),(R u22 Z255 22)⟩,⟨(R u88 Z1156 88),Z4616,(R Z7699 u105 105),(R u88 Z1156 88)⟩,⟨(R u104 Z1966 104),(R Z5456 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2991 u42 42),Z6095,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,Z7034,(R u65 Z446 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z4813,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R Z2317 u46 46),Z5586,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3199,Z6236,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7185 u82 82),(R u79 Z659 79)⟩,⟨Z1503,Z4964,Z1503,Z1503⟩,⟨Z2594,(R Z5740 u96 96),Z2594,Z2594⟩,⟨Z3352,(R Z6538 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R Z6754 u82 82) u98 98),(R u65 Z130 65)⟩,⟨(R u84 Z948 84),Z4504,Z7459,(R u84 Z948 84)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5129,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2823 63),Z5986,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z298 u86 86),Z3830,(R Z6914 u82 82),(R Z298 u86 86)⟩,⟨Z1238,Z4692,(R Z7766 u98 98),Z1238⟩,⟨(R u104 Z2057 104),Z5487,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3061 127),(R (R Z6131 u74 74) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4030,(R Z7070 u74 74),(R u15 Z518 15)⟩,⟨Z1389,(R Z4845 u112 112),Z1389,Z1389⟩,⟨(R (R u110 Z2398 110) u112 112),Z5623,(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨(R u63 Z3235 63),(R Z6310 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4322,(R (R Z7221 u82 82) u105 105),(R u110 Z706 110)⟩,⟨(R u22 Z1520 22),Z4988,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2645,Z5760,Z2645,Z2645⟩,⟨Z3420,Z6571,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z6627 u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4379 u96 96),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z5019,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2701 49),(R Z5812 u112 112),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3683,Z6820,(R u84 Z181 84)⟩,⟨(R Z1070 u86 86),(R (R Z4538 u96 96) u112 112),(R Z7633 u98 98),(R Z1070 u86 86)⟩,⟨Z1896,(R Z5161 u112 112),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6028 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z354,Z3875,(R Z6945 u122 122),Z354⟩,⟨Z1286,Z4732,Z1286,Z1286⟩,⟨(R Z2107 u42 42),(R Z5534 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3116 108),(R Z6176 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z582,Z4086,(R (R Z7118 u74 74) u98 98),Z582⟩,⟨(R u84 Z1429 84),(R Z4879 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),Z5679,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6454 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z6711 u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4420,(R Z7333 u98 98),(R u15 Z763 15)⟩,⟨(R Z1737 u42 42),(R Z5051 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2753,(R Z5869 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3738,(R (R Z6847 u98 98) u122 122),(R u65 Z225 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4574 u112 112),Z7664,(R (R u22 Z1098 22) u24 24)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5421,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2935,Z6066,Z2935,Z2935⟩⟩,⟨⟨(R u104 Z397 104),Z3922,Z6990,(R u104 Z397 104)⟩,⟨Z1302,Z4758,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5562 u112 112),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z6210 u82 82) u105 105),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R (R Z7144 u74 74) u122 122),(R u15 Z630 15)⟩,⟨Z1490,(R Z4917 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z5719 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6512 u105 105),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R Z6736 u74 74),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4470 u96 96),(R Z7424 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,Z5106,Z1809,Z1809⟩,⟨(R Z2801 u86 86),Z5956,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z262,Z3793,(R Z6898 u74 74),Z262⟩,⟨(R u88 Z1162 88),Z4632,Z7710,(R u88 Z1162 88)⟩,⟨Z1990,(R Z5462 u96 96),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R (R Z6102 u74 74) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,Z4002,(R (R Z7040 u74 74) u82 82),Z470⟩,⟨Z1355,Z4818,Z1355,Z1355⟩,⟨(R u110 Z2330 110),(R Z5600 u96 96),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3203 u46 46),(R Z6256 u98 98),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z676,(R Z4174 u112 112),(R Z7190 u82 82),Z676⟩,⟨(R u22 Z1508 22),Z4969,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2598 49),(R Z5745 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z6547 u98 98) u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z148,Z3642,(R Z6762 u82 82),Z148⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4513 u96 96),Z7567,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u108 Z1853 108),Z5136,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2834 127),(R Z5992 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3842,Z6919,(R u15 Z305 15)⟩,⟨Z1247,Z4700,Z7773,Z1247⟩,⟨(R u104 Z2063 104),Z5508,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3071,(R Z6136 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),(R Z4036 u112 112),(R Z7079 u74 74),(R u79 Z539 79)⟩,⟨Z1394,(R Z4851 u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5647 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3243 63),Z6340,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u110 Z713 110),Z4332,(R Z7227 u82 82),(R u110 Z713 110)⟩,⟨Z1545,Z4993,Z1545,Z1545⟩,⟨Z2658,(R Z5779 u112 112),Z2658,Z2658⟩,⟨Z3439,(R Z6580 u105 105),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z6666 u105 105),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4388,(R Z7269 u82 82),(R u79 Z747 79)⟩,⟨Z1659,Z5026,Z1659,Z1659⟩,⟨(R u49 Z2717 49),(R Z5824 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3697,(R Z6829 u98 98),(R u84 Z187 84)⟩,⟨Z1075,(R Z4542 u96 96),(R Z7642 u122 122),Z1075⟩,⟨Z1912,(R Z5168 u112 112),Z1912,Z1912⟩,⟨(R u88 Z2900 88),(R Z6034 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,Z6969,(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,(R Z4740 u96 96),Z1290,Z1290⟩,⟨Z2204,(R Z5539 u96 96),Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R Z6188 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4100,(R Z7126 u74 74),(R Z590 u44 44)⟩,⟨(R Z1443 u96 96),(R Z4898 u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2528 113),(R Z5704 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z6460,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z6715,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4432,(R Z7352 u122 122),(R u15 Z767 15)⟩,⟨Z1772,Z5055,Z1772,Z1772⟩,⟨Z2767,Z5879,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R Z6855 u122 122),(R u65 Z233 65)⟩,⟨Z1129,Z4584,Z7685,Z1129⟩,⟨(R u110 (R u104 Z1952 104) 110),Z5430,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨Z2969,Z6071,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z411 1),Z3954,(R Z6998 u98 98),(R u1 Z411 1)⟩,⟨Z1306,Z4766,Z1306,Z1306⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5577 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6223 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4146 u96 96),(R Z7170 u74 74),(R u15 Z634 15)⟩,⟨Z1494,Z4952,Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R Z5723 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6526,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z6745 u74 74),(R u65 Z115 65)⟩,⟨Z917,Z4480,(R Z7434 u98 98),Z917⟩,⟨Z1815,Z5113,Z1815,Z1815⟩,⟨(R Z2805 u86 86),(R Z5962 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z269,Z3800,(R Z6902 u82 82),Z269⟩,⟨Z1181,Z4640,(R Z7731 u122 122),Z1181⟩,⟨(R Z2001 u40 40),Z5471,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3035 63),(R Z6112 u74 74),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z480,(R Z4007 u96 96),(R (R Z7044 u74 74) u82 82),Z480⟩,⟨Z1367,Z4825,Z1367,Z1367⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5606 u96 96),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3217 110),Z6284,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z688,Z4180,(R (R Z7196 u82 82) u105 105),Z688⟩,⟨Z1512,Z4976,Z1512,Z1512⟩,⟨(R u113 Z2622 113),(R (R Z5749 u96 96) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6560 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z156,Z3651,(R Z6773 u105 105),Z156⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4518 u96 96),Z7585,(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u108 Z1864 108),(R Z5140 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2852 127),Z5998,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3849,Z6923,(R u15 Z315 15)⟩,⟨Z1257,(R Z4709 u112 112),(R Z7796 u122 122),Z1257⟩,⟨(R u104 Z2072 104),Z5512,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3089,(R (R Z6147 u74 74) u105 105),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z550 79),Z4048,(R Z7096 u74 74),(R u79 Z550 79)⟩,⟨Z1400,(R Z4856 u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5652,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6347 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4352,(R Z7236 u82 82),(R u15 Z727 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5003 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2669 u20 20),(R Z5785 u112 112),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,Z6595,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R Z6607 u105 105),(R u1 Z4 1)⟩,⟨(R u15 Z733 15),Z4366,(R Z7246 u82 82),(R u15 Z733 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5009 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2682 84),(R Z5792 u112 112),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3670,(R Z6783 u98 98),(R Z165 u20 20)⟩,⟨(R u22 Z1025 22),(R Z4523 u96 96),(R Z7595 u98 98),(R u22 Z1025 22)⟩,⟨Z1880,(R Z5146 u96 96),Z1880,Z1880⟩,⟨(R Z2880 u40 40),Z6018,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3861,Z6933,(R u79 Z335 79)⟩,⟨Z1265,(R Z4716 u112 112),(R Z7840 u105 105),Z1265⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5521 u96 96),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3096 u44 44),(R Z6164 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,Z4070,(R (R Z7106 u74 74) u122 122),Z562⟩,⟨Z1410,(R Z4864 u112 112),Z1410,Z1410⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5660 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z6414,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z6702,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4406 u112 112),(R (R Z7292 u82 82) u122 122),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5034,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z5837,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,Z6837,(R u1 Z201 1)⟩,⟨(R u22 Z1085 22),(R Z4550 u96 96),(R Z7650 u98 98),(R u22 Z1085 22)⟩,⟨Z1923,(R Z5189 u112 112),Z1923,Z1923⟩,⟨(R u49 Z2917 49),Z6043,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3885,Z6974,(R u88 Z385 88)⟩,⟨Z1295,(R Z4747 u112 112),Z1295,Z1295⟩,⟨(R u108 Z2223 108),Z5548,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3137 63),(R (R Z6196 u82 82) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4114,(R (R Z7134 u74 74) u98 98),(R u108 Z610 108)⟩,⟨Z1471,Z4906,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z5711 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z6486,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6722,(R u1 Z45 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4454 u112 112),(R Z7386 u105 105),(R (R Z810 u96 96) u112 112)⟩,⟨Z1787,Z5094,Z1787,Z1787⟩,⟨(R u22 Z2773 22),(R Z5915 u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z247,Z3763,(R (R Z6884 u74 74) u82 82),Z247⟩,⟨(R Z1151 u24 24),(R Z4606 u112 112),(R Z7694 u98 98),(R Z1151 u24 24)⟩,⟨Z1960,Z5452,Z1960,Z1960⟩,⟨(R Z2988 u42 42),Z6091,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3976,Z7013,(R u1 Z424 1)⟩,⟨(R (R Z1336 u82 82) u122 122),Z4804,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2313,(R Z5583 u112 112),Z2313,Z2313⟩,⟨Z3188,(R (R Z6231 u82 82) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),Z4156,(R Z7177 u82 82),(R u79 Z648 79)⟩,⟨Z1500,Z4957,Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R Z5730 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6535 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z6751 u82 82),(R u65 Z127 65)⟩,⟨(R Z939 u20 20),(R Z4498 u112 112),(R Z7450 u98 98),(R Z939 u20 20)⟩,⟨Z1828,Z5125,Z1828,Z1828⟩,⟨(R u63 Z2815 63),Z5978,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z295,Z3827,(R Z6908 u82 82),Z295⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4680 u112 112),(R (R Z7740 u98 98) u122 122),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2009 104),Z5479,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3051 127),(R Z6126 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4018,(R Z7059 u74 74),(R Z485 u42 42)⟩,⟨Z1382,Z4837,Z1382,Z1382⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5615,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3232 63),Z6302,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4314,(R Z7216 u82 82),(R Z696 u46 46)⟩,⟨(R u22 Z1517 22),Z4982,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2634 113),(R Z5757 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R (R Z6567 u98 98) u122 122),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,Z6622,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4376,(R (R (R Z7251 u82 82) u98 98) u105 105),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5013,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2693 84),(R Z5803 u112 112),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u84 Z175 84),Z3677,(R Z6817 u122 122),(R u84 Z175 84)⟩,⟨Z1049,(R Z4534 u96 96),Z7630,Z1049⟩,⟨Z1892,Z5154,Z1892,Z1892⟩,⟨(R (R Z2884 u24 24) u40 40),Z6024,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z6937,(R u79 Z346 79)⟩,⟨Z1282,Z4726,Z1282,Z1282⟩,⟨Z2099,Z5531,Z2099,Z2099⟩,⟨(R u108 Z3107 108),(R Z6170 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z576,(R Z4080 u96 96),(R Z7115 u74 74),Z576⟩,⟨Z1423,(R Z4872 u112 112),Z1423,Z1423⟩,⟨(R u49 Z2516 49),Z5670,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3258 127),(R Z6446 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z6707 u122 122),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4413,Z7305,(R u15 Z760 15)⟩,⟨(R Z1734 u42 42),Z5046,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2744 113),(R Z5863 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3724,(R (R Z6842 u98 98) u105 105),(R u1 Z212 1)⟩,⟨(R u22 Z1095 22),Z4568,Z7658,(R u22 Z1095 22)⟩,⟨Z1934,Z5418,Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R Z6062 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3902,(R Z6982 u98 98),(R u104 Z392 104)⟩,⟨Z1299,Z4753,Z1299,Z1299⟩,⟨(R Z2241 u105 105),Z5556,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3151 127),(R Z6202 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4132,(R (R Z7139 u74 74) u105 105),(R u15 Z620 15)⟩,⟨Z1481,Z4911,Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z5715 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z6495 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z6730 u122 122),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4464,Z7420,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,Z5103,Z1796,Z1796⟩,⟨Z2790,(R Z5951 u122 122),Z2790,Z2790⟩⟩,⟨⟨Z256,Z3771,(R Z6890 u74 74),Z256⟩,⟨(R u88 Z1158 88),Z4618,Z7702,(R u88 Z1158 88)⟩,⟨(R u110 Z1970 110),(R Z5458 u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z3018,(R Z6098 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z3994,(R Z7036 u122 122),(R u65 Z449 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R Z4815 u96 96),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R Z2318 u46 46),(R Z5587 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3200 u46 46),Z6248,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),Z4170,(R Z7186 u82 82),(R u79 Z660 79)⟩,⟨Z1504,Z4965,Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z5742 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z6539 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z6755 u82 82),Z139⟩,⟨(R u84 Z951 84),Z4508,Z7465,(R u84 Z951 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5130,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2824 63),Z5988,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3831,(R Z6915 u82 82),(R Z299 u86 86)⟩,⟨Z1239,(R Z4694 u112 112),(R (R Z7767 u98 98) u122 122),Z1239⟩,⟨(R u104 Z2059 104),(R Z5503 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3062 127),(R (R Z6132 u74 74) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4032,(R Z7071 u74 74),(R u15 Z519 15)⟩,⟨Z1390,Z4848,Z1390,Z1390⟩,⟨Z2401,(R Z5628 u112 112),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6312 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4324,(R Z7224 u82 82),(R u110 Z707 110)⟩,⟨Z1532,Z4989,Z1532,Z1532⟩,⟨Z2647,(R Z5764 u112 112),Z2647,Z2647⟩,⟨Z3432,Z6572,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z6662 u105 105),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4380 u96 96),(R Z7262 u82 82),(R u79 Z744 79)⟩,⟨Z1629,Z5020,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z5813 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3684,Z6826,(R u84 Z183 84)⟩,⟨(R Z1071 u86 86),(R (R Z4539 u96 96) u112 112),Z7634,(R Z1071 u86 86)⟩,⟨Z1897,Z5162,Z1897,Z1897⟩,⟨(R u104 Z2897 104),(R Z6030 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z364,Z3876,Z6960,Z364⟩,⟨Z1287,Z4733,Z1287,Z1287⟩,⟨(R Z2108 u42 42),(R Z5536 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3117 108),(R Z6182 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4088,(R Z7119 u74 74),(R Z587 u44 44)⟩,⟨(R u84 Z1434 84),Z4882,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2525 113),Z5699,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z6455 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z6712 u122 122),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4424,Z7341,(R u15 Z764 15)⟩,⟨Z1765,(R Z5052 u112 112),Z1765,Z1765⟩,⟨(R u22 Z2757 22),(R Z5870 u112 112),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z6848,(R u65 Z226 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4576 u112 112),Z7665,(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1947 u40 40),Z5423,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2953 113),Z6067,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3930 u96 96),(R Z6991 u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1303,Z4759,Z1303,Z1303⟩,⟨(R u108 Z2278 108),Z5564,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),(R (R Z6211 u82 82) u105 105),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4142,(R Z7149 u74 74),(R u15 Z631 15)⟩,⟨Z1491,Z4918,Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z5720 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6522,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R Z6737 u74 74),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4472 u96 96),Z7431,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,Z5107,Z1812,Z1812⟩,⟨(R Z2802 u86 86),(R Z5958 u74 74),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u22 Z263 22),Z3794,(R Z6899 u74 74),(R u22 Z263 22)⟩,⟨(R u88 Z1165 88),(R Z4634 u112 112),(R Z7711 u122 122),(R u88 Z1165 88)⟩,⟨Z1993,(R Z5463 u96 96),Z1993,Z1993⟩,⟨(R u63 Z3025 63),(R (R Z6104 u74 74) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,Z4004,(R (R Z7041 u74 74) u82 82),Z471⟩,⟨Z1356,(R Z4822 u112 112),Z1356,Z1356⟩,⟨(R Z2347 u105 105),(R Z5603 u96 96),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u110 Z3211 110),Z6260,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z677,(R Z4175 u112 112),(R Z7191 u82 82),Z677⟩,⟨(R u22 Z1509 22),Z4970,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2607 49),(R Z5746 u96 96),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R (R Z6548 u98 98) u105 105),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z150,Z3644,(R (R Z6763 u82 82) u122 122),Z150⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4515 u96 96),Z7575,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5137,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2840 127),Z5994,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,Z6920,(R u15 Z308 15)⟩,⟨Z1248,Z4704,(R Z7775 u122 122),Z1248⟩,⟨(R u104 Z2066 104),Z5509,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3073,(R Z6139 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z543 79),Z4040,(R Z7080 u74 74),(R u79 Z543 79)⟩,⟨Z1395,(R Z4853 u96 96),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6342,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u110 Z717 110),Z4336,(R (R Z7228 u82 82) u98 98),(R u110 Z717 110)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z4998 u112 112),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2661,Z5780,Z2661,Z2661⟩,⟨Z3445,Z6590,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z6667 u105 105),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4392,(R Z7270 u82 82),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z5832 u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z189,Z3699,Z6830,Z189⟩,⟨(R u22 Z1081 22),(R Z4543 u96 96),(R Z7643 u98 98),(R u22 Z1081 22)⟩,⟨Z1918,Z5171,Z1918,Z1918⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6035 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R Z6970 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,Z4741,Z1291,Z1291⟩,⟨(R Z2210 u44 44),(R Z5540 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3126 63),(R Z6190 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4104,(R (R Z7127 u74 74) u122 122),(R Z591 u44 44)⟩,⟨Z1447,(R Z4899 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z5705,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6470 u105 105),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,Z6716,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4436,(R Z7354 u98 98),(R u15 Z768 15)⟩,⟨Z1773,Z5056,Z1773,Z1773⟩,⟨(R u22 Z2768 22),(R Z5882 u74 74),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z6861,(R u65 Z237 65)⟩,⟨Z1141,Z4588,(R Z7686 u122 122),Z1141⟩,⟨(R u104 Z1953 104),(R Z5432 u96 96),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2976,(R Z6078 u105 105),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),(R Z3959 u112 112),(R Z6999 u98 98),(R u1 Z414 1)⟩,⟨Z1307,Z4767,Z1307,Z1307⟩,⟨(R u108 Z2288 108),Z5579,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3166 127),(R Z6224 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z643,(R Z4147 u96 96),(R (R Z7171 u74 74) u122 122),Z643⟩,⟨Z1495,Z4953,Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R Z5724 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z6530 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z6746 u74 74),(R u65 Z116 65)⟩,⟨Z934,Z4482,Z7441,Z934⟩,⟨Z1817,Z5114,Z1817,Z1817⟩,⟨Z2806,(R Z5963 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z282,Z3813,(R Z6904 u82 82),Z282⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4644,(R Z7732 u122 122),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2002 u40 40),Z5472,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6118 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4008 u96 96),(R (R Z7050 u74 74) u82 82),(R Z481 u42 42)⟩,⟨Z1369,(R Z4827 u96 96),Z1369,Z1369⟩,⟨(R u110 Z2382 110),(R Z5607 u96 96),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3218,Z6286,Z3218,Z3218⟩⟩,⟨⟨Z692,Z4184,(R Z7199 u82 82),Z692⟩,⟨Z1513,Z4977,Z1513,Z1513⟩,⟨(R u113 Z2623 113),(R Z5750 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6562 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z6777,Z159⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4519 u96 96),Z7586,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1871,(R Z5142 u96 96),Z1871,Z1871⟩,⟨Z2855,Z6000,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3854,(R Z6926 u105 105),(R u15 Z317 15)⟩,⟨Z1259,(R Z4710 u112 112),(R Z7805 u105 105),Z1259⟩,⟨(R u104 Z2075 104),(R Z5517 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3092 u44 44),(R (R Z6148 u74 74) u105 105),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4049,(R (R Z7097 u74 74) u98 98),(R u79 Z551 79)⟩,⟨Z1401,(R Z4857 u96 96),Z1401,Z1401⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5653 u96 96),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R Z6348 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4354 u112 112),(R (R Z7237 u82 82) u122 122),(R u15 Z728 15)⟩,⟨(R Z1551 u86 86),(R Z5004 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2670 u20 20),Z5786,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3455,Z6596,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z6618,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4368,(R (R Z7247 u82 82) u122 122),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2688 84),Z5793,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z166 u20 20),Z3671,Z6784,(R Z166 u20 20)⟩,⟨(R u22 Z1026 22),(R Z4524 u96 96),(R (R Z7596 u98 98) u122 122),(R u22 Z1026 22)⟩,⟨Z1885,(R Z5147 u96 96),Z1885,Z1885⟩,⟨(R Z2881 u24 24),Z6020,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z6934,(R u79 Z340 79)⟩,⟨Z1268,(R Z4718 u112 112),(R Z7852 u122 122),Z1268⟩,⟨(R (R u104 Z2082 104) u112 112),Z5522,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R Z3097 u44 44),(R (R Z6166 u74 74) u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z565,Z4072,(R Z7107 u74 74),Z565⟩,⟨Z1413,Z4865,Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z5661 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6438,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,Z6703,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R Z4407 u112 112),Z7296,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5035,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z5857 u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z6838 u122 122),(R u1 Z206 1)⟩,⟨(R u22 Z1086 22),(R Z4552 u96 96),(R (R Z7651 u98 98) u122 122),(R u22 Z1086 22)⟩,⟨Z1924,Z5190,Z1924,Z1924⟩,⟨(R u49 Z2920 49),Z6050,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3886,Z6979,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,Z4748,Z1296,Z1296⟩,⟨(R u108 Z2224 108),Z5550,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3138 63),(R Z6198 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R (R Z7135 u74 74) u98 98),(R u108 Z611 108)⟩,⟨Z1478,Z4907,Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z5712 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6490 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,Z6723,(R u65 Z62 65)⟩,⟨Z811,(R Z4456 u112 112),Z7395,Z811⟩,⟨Z1788,(R Z5098 u112 112),Z1788,Z1788⟩,⟨Z2774,Z5918,Z2774,Z2774⟩⟩,⟨⟨(R u22 Z250 22),Z3764,(R Z6885 u74 74),(R u22 Z250 22)⟩,⟨(R Z1153 u24 24),(R Z4608 u112 112),(R Z7695 u98 98),(R Z1153 u24 24)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z5454 u96 96),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R Z2989 u42 42),Z6092,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,Z7014,(R u1 Z426 1)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z4809 u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2314,Z5584,Z2314,Z2314⟩,⟨Z3195,(R (R Z6232 u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4158,(R (R Z7178 u82 82) u98 98),(R u79 Z656 79)⟩,⟨Z1501,Z4960,Z1501,Z1501⟩,⟨(R u113 Z2568 113),(R Z5731 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,(R Z6536 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z6752 u82 82),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R Z4500 u112 112),(R Z7451 u98 98),(R Z940 u20 20)⟩,⟨Z1834,(R Z5127 u96 96),Z1834,Z1834⟩,⟨(R u63 Z2820 63),Z5982,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3828,(R Z6909 u82 82),(R Z296 u86 86)⟩,⟨Z1235,Z4684,(R Z7745 u98 98),Z1235⟩,⟨(R u104 Z2010 104),Z5480,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3056 127),(R Z6128 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4020,(R Z7066 u74 74),Z512⟩,⟨Z1387,(R Z4838 u96 96),Z1387,Z1387⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5616,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3233 63),Z6306,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4316,(R (R Z7217 u82 82) u98 98),(R Z697 u46 46)⟩,⟨(R u22 Z1518 22),Z4983,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2635 113),Z5758,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R (R Z6568 u98 98) u122 122),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z6623,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R Z4377 u96 96),(R (R Z7254 u82 82) u98 98),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5015,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2694,(R Z5807 u112 112),Z2694,Z2694⟩⟩,⟨⟨(R u84 Z177 84),Z3680,Z6818,(R u84 Z177 84)⟩,⟨Z1063,(R Z4536 u96 96),(R Z7631 u122 122),Z1063⟩,⟨Z1893,Z5155,Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6026 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3873,Z6943,Z349⟩,⟨Z1283,Z4728,Z1283,Z1283⟩,⟨Z2102,(R Z5532 u96 96),Z2102,Z2102⟩,⟨(R u108 Z3114 108),(R Z6172 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z577,Z4084,(R Z7116 u74 74),Z577⟩,⟨Z1424,Z4874,Z1424,Z1424⟩,⟨(R u49 Z2517 49),Z5671,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3259 127),(R Z6448 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z6708 u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z4415,Z7321,(R u15 Z761 15)⟩,⟨Z1735,(R Z5047 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2745 113),(R Z5864 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z6845 u98 98),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),Z4572,(R Z7659 u122 122),(R u22 Z1096 22)⟩,⟨Z1943,Z5419,Z1943,Z1943⟩,⟨(R u49 Z2930 49),(R Z6063 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3903,Z6984,(R u88 Z393 88)⟩,⟨Z1300,Z4754,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5557,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6203 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4134,(R Z7142 u74 74),(R u15 Z621 15)⟩,⟨Z1482,Z4912,Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R Z5716 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z6496 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R (R Z6731 u74 74) u82 82),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4466,(R Z7422 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R Z5104 u96 96),Z1798,Z1798⟩,⟨Z2793,Z5954,Z2793,Z2793⟩⟩,⟨⟨(R u22 Z259 22),Z3773,(R (R Z6891 u74 74) u98 98),(R u22 Z259 22)⟩,⟨(R u88 Z1159 88),Z4620,Z7703,(R u88 Z1159 88)⟩,⟨Z1977,(R (R Z5460 u96 96) u112 112),Z1977,Z1977⟩,⟨(R u63 Z3019 63),(R Z6099 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,Z3996,(R (R Z7037 u74 74) u82 82),Z460⟩,⟨Z1341,Z4816,Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R Z5598 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3201 u46 46),Z6250,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z669,Z4172,(R (R Z7187 u82 82) u122 122),Z669⟩,⟨(R u22 Z1505 22),Z4966,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2596 49),(R (R Z5743 u96 96) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6540 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R Z6758 u82 82) u105 105),Z141⟩,⟨(R u84 Z952 84),Z4510,Z7486,(R u84 Z952 84)⟩,⟨(R u104 Z1851 104),(R Z5134 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2826 63),(R Z5990 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3832,(R (R Z6916 u82 82) u122 122),Z300⟩,⟨Z1241,(R Z4696 u112 112),(R (R Z7768 u98 98) u122 122),Z1241⟩,⟨(R u104 Z2060 104),(R Z5504 u112 112),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3063 127),(R Z6134 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4033 u112 112),(R (R Z7072 u74 74) u98 98),(R u15 Z525 15)⟩,⟨Z1392,(R Z4849 u96 96),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5630,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6314,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R Z4326 u96 96),(R Z7225 u82 82),Z711⟩,⟨Z1533,Z4990,Z1533,Z1533⟩,⟨Z2652,Z5766,Z2652,Z2652⟩,⟨Z3434,(R Z6578 u105 105),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z6663 u105 105),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4384,(R Z7263 u82 82),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),Z5024,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),Z5814,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3686,Z6827,(R u84 Z184 84)⟩,⟨(R Z1072 u86 86),(R (R Z4540 u96 96) u112 112),Z7640,(R Z1072 u86 86)⟩,⟨Z1901,Z5163,Z1901,Z1901⟩,⟨(R u88 Z2898 88),(R Z6031 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3877,(R Z6961 u98 98),(R Z374 u24 24)⟩,⟨Z1288,Z4737,Z1288,Z1288⟩,⟨Z2189,(R Z5537 u96 96),Z2189,Z2189⟩,⟨(R Z3119 u122 122),(R Z6184 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z588 u44 44),Z4092,(R Z7120 u74 74),(R Z588 u44 44)⟩,⟨(R u84 Z1435 84),(R Z4890 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2526 113),(R Z5702 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6456 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R Z6713 u74 74),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z4426 u96 96),(R Z7343 u98 98),(R u15 Z765 15)⟩,⟨Z1770,(R Z5053 u112 112),Z1770,Z1770⟩,⟨Z2761,(R Z5871 u112 112),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R Z6850 u105 105),(R u65 Z227 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4580,(R Z7675 u105 105),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5427 u112 112),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2956 113),Z6068,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3938,(R Z6992 u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1304,Z4760,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5565,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6212 u82 82) u105 105),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4144,(R Z7150 u74 74),(R u15 Z632 15)⟩,⟨Z1492,Z4919,Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z5721 u96 96) u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z6523,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R (R Z6738 u74 74) u98 98),(R u1 Z101 1)⟩,⟨(R u22 Z882 22),Z4476,Z7432,(R u22 Z882 22)⟩,⟨Z1813,(R Z5111 u112 112),Z1813,Z1813⟩,⟨(R Z2803 u86 86),(R Z5959 u74 74),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u22 Z264 22),Z3797,(R (R Z6900 u74 74) u122 122),(R u22 Z264 22)⟩,⟨Z1168,(R Z4636 u112 112),(R Z7720 u105 105),Z1168⟩,⟨(R Z1998 u40 40),Z5465,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3030 63),(R Z6108 u74 74),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z473,(R Z4005 u96 96),(R (R Z7042 u74 74) u82 82),Z473⟩,⟨Z1364,Z4823,Z1364,Z1364⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z5604 u96 96) u112 112),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3212,Z6264,Z3212,Z3212⟩⟩,⟨⟨Z682,(R Z4176 u112 112),(R (R Z7192 u82 82) u98 98),Z682⟩,⟨Z1510,Z4971,Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R (R Z5747 u96 96) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R Z6558 u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3647,Z6768,Z152⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4516 u96 96),Z7576,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5138 u96 96),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2846 127),Z5995,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z6921,(R u15 Z309 15)⟩,⟨Z1254,Z4706,Z7794,Z1254⟩,⟨(R u104 Z2068 104),(R Z5510 u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3082,(R Z6140 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z544 79),Z4044,(R (R Z7081 u74 74) u122 122),(R u79 Z544 79)⟩,⟨Z1397,(R Z4854 u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5649 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6344,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4340,(R Z7229 u82 82),(R Z718 u74 74)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5001,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2664,(R Z5783 u112 112),Z2664,Z2664⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R Z6668 u105 105),(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4400,(R (R Z7281 u82 82) u105 105),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z5833 u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3703,Z6831,Z194⟩,⟨(R u22 Z1082 22),(R Z4544 u96 96),(R Z7644 u98 98),(R u22 Z1082 22)⟩,⟨Z1919,(R Z5179 u112 112),Z1919,Z1919⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6036 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,Z6971,(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,Z4742,Z1292,Z1292⟩,⟨(R Z2212 u44 44),(R Z5541 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6192 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4106 u112 112),(R (R Z7128 u74 74) u98 98),(R u108 Z600 108)⟩,⟨Z1452,(R Z4900 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z5707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6472 u105 105),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,Z6719,(R u1 Z42 1)⟩,⟨(R u79 Z785 79),Z4440,(R Z7360 u98 98),(R u79 Z785 79)⟩,⟨Z1782,(R Z5091 u96 96),Z1782,Z1782⟩,⟨(R u22 Z2769 22),(R Z5886 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,Z6881,(R u65 Z238 65)⟩,⟨Z1142,Z4592,(R Z7687 u122 122),Z1142⟩,⟨(R u104 Z1954 104),Z5441,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2978,(R Z6079 u105 105),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),Z3966,(R (R Z7000 u98 98) u122 122),(R u1 Z415 1)⟩,⟨Z1308,Z4799,Z1308,Z1308⟩,⟨(R (R u108 Z2293 108) u112 112),Z5580,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3175,(R Z6226 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4148 u96 96),(R (R Z7172 u74 74) u122 122),(R u79 Z645 79)⟩,⟨Z1496,Z4954,Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R Z5726 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6531 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R (R Z6747 u74 74) u122 122),(R u65 Z117 65)⟩,⟨Z935,Z4484,Z7442,Z935⟩,⟨Z1818,(R Z5116 u96 96),Z1818,Z1818⟩,⟨(R u63 Z2808 63),(R Z5964 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z288,Z3820,(R Z6905 u82 82),Z288⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4648,(R Z7733 u98 98),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2004 104),Z5475,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3045 127),(R Z6120 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4012,(R (R Z7051 u74 74) u82 82),(R Z482 u42 42)⟩,⟨Z1370,Z4828,Z1370,Z1370⟩,⟨(R u110 Z2383 110),Z5608,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u110 Z3219 110),Z6288,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z693 u46 46),Z4185,(R Z7200 u82 82),(R Z693 u46 46)⟩,⟨(R u22 Z1514 22),Z4978,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2624 113),(R Z5751 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R Z6563 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3661,(R Z6778 u122 122),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4520 u96 96),(R Z7587 u122 122),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1873,(R Z5143 u96 96),Z1873,Z1873⟩,⟨Z2859,(R Z6006 u105 105),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3858,Z6929,(R u15 Z318 15)⟩,⟨Z1260,(R Z4711 u112 112),Z7815,Z1260⟩,⟨(R (R u104 Z2077 104) u112 112),Z5518,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z3093,(R Z6158 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4052,(R Z7098 u74 74),(R u79 Z555 79)⟩,⟨Z1404,(R Z4858 u96 96),Z1404,Z1404⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5654 u96 96),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3251 127),Z6402,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4356 u112 112),(R (R Z7238 u82 82) u98 98),(R u15 Z730 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5006 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2671 u20 20),Z5787,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3456,(R Z6598 u122 122),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,Z6619,(R u1 Z6 1)⟩,⟨(R u15 Z736 15),Z4372,(R (R Z7248 u82 82) u98 98),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2691 84),Z5794,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R Z167 u20 20),Z3672,Z6790,(R Z167 u20 20)⟩,⟨(R u22 Z1027 22),(R Z4530 u96 96),(R Z7604 u122 122),(R u22 Z1027 22)⟩,⟨Z1886,Z5148,Z1886,Z1886⟩,⟨(R (R Z2882 u24 24) u40 40),Z6022,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z6935,(R u79 Z343 79)⟩,⟨Z1273,(R Z4720 u112 112),Z1273,Z1273⟩,⟨Z2095,(R Z5528 u112 112),Z2095,Z2095⟩,⟨(R u108 Z3105 108),(R (R Z6168 u74 74) u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z567,Z4076,(R (R Z7108 u74 74) u98 98),Z567⟩,⟨(R Z1416 u20 20),Z4866,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2511 49),(R Z5662 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6440,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z6704,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z4408 u112 112),Z7298,(R u79 Z757 79)⟩,⟨Z1724,(R Z5043 u112 112),Z1724,Z1724⟩,⟨(R u113 Z2739 113),(R Z5858 u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3721,(R Z6839 u98 98),(R u1 Z207 1)⟩,⟨(R u22 Z1093 22),Z4553,(R Z7654 u105 105),(R u22 Z1093 22)⟩,⟨Z1930,Z5191,Z1930,Z1930⟩,⟨(R u49 Z2921 49),Z6054,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z3894,Z6980,Z390⟩,⟨Z1297,Z4749,Z1297,Z1297⟩,⟨(R u108 Z2225 108),Z5554,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3139 63),(R Z6199 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z612 u74 74),Z4118,(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z612 u74 74)⟩,⟨Z1479,Z4908,Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R (R Z5713 u96 96) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6492 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3578,Z6728,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4460,(R Z7397 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5101,Z1789,Z1789⟩,⟨Z2781,Z5942,Z2781,Z2781⟩⟩,⟨⟨Z251,Z3765,(R Z6886 u74 74),Z251⟩,⟨(R Z1154 u24 24),Z4612,(R (R Z7696 u98 98) u122 122),(R Z1154 u24 24)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z5455 u96 96),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R Z2990 u42 42),Z6094,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z429,Z3980,(R Z7015 u122 122),Z429⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z4812,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R Z2316 u46 46),Z5585,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3198 u46 46),Z6234,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z658 79),Z4160,(R Z7179 u82 82),(R u79 Z658 79)⟩,⟨(R u22 Z1502 22),(R Z4962 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R Z5739 u96 96) u112 112),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3351,(R Z6537 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z6753 u82 82),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),Z4502,Z7458,(R Z941 u20 20)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5128,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2821 63),Z5984,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3829,(R (R Z6911 u82 82) u105 105),(R Z297 u86 86)⟩,⟨Z1236,Z4688,(R (R Z7747 u98 98) u122 122),Z1236⟩,⟨Z2029,(R Z5484 u112 112),Z2029,Z2029⟩,⟨(R u127 Z3057 127),(R (R Z6130 u74 74) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R (R Z7067 u74 74) u122 122),(R u15 Z513 15)⟩,⟨Z1388,Z4839,Z1388,Z1388⟩,⟨(R u110 Z2394 110),(R Z5621 u112 112),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3234 63),Z6307,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,Z4320,(R Z7218 u82 82),Z705⟩,⟨Z1519,(R Z4987 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z5759,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6570,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z6626 u122 122),(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R Z4378 u96 96),(R (R Z7255 u82 82) u98 98),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),(R Z5017 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z5811 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R u84 Z179 84),Z3682,(R Z6819 u98 98),(R u84 Z179 84)⟩,⟨Z1064,(R (R Z4537 u96 96) u112 112),(R Z7632 u122 122),Z1064⟩,⟨Z1894,Z5156,Z1894,Z1894⟩,⟨Z2886,(R Z6027 u122 122),Z2886,Z2886⟩⟩,⟨⟨Z353,Z3874,Z6944,Z353⟩,⟨Z1285,Z4730,Z1285,Z1285⟩,⟨(R Z2104 u42 42),(R Z5533 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3115,(R Z6174 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z579,Z4085,(R (R Z7117 u74 74) u122 122),Z579⟩,⟨(R u84 Z1428 84),Z4875,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2520 49),(R Z5676 u112 112),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),Z6450,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R Z6710 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4418,Z7332,(R u15 Z762 15)⟩,⟨(R Z1736 u42 42),Z5050,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2750,(R Z5865 u112 112),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z6846 u98 98),(R u65 Z221 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4573 u112 112),(R Z7661 u105 105),(R (R u22 Z1097 22) u24 24)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5420 u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u49 Z2932 49),(R Z6064 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3918,Z6989,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1301,(R Z4757 u96 96),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5558,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),(R Z6204 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4136,(R Z7143 u74 74),(R u15 Z622 15)⟩,⟨Z1483,Z4915,Z1483,Z1483⟩,⟨Z2541,(R Z5717 u96 96),Z2541,Z2541⟩,⟨(R (R Z3316 u96 96) u112 112),Z6503,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R Z6735 u74 74),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4468,Z7423,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z5105,Z1808,Z1808⟩,⟨Z2796,Z5955,Z2796,Z2796⟩⟩,⟨⟨(R u22 Z261 22),Z3774,(R Z6893 u74 74),(R u22 Z261 22)⟩,⟨(R u88 Z1161 88),Z4628,Z7709,(R u88 Z1161 88)⟩,⟨Z1989,(R Z5461 u96 96),Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R Z6100 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z462,Z4000,(R (R Z7038 u74 74) u82 82),Z462⟩,⟨Z1343,Z4817,Z1343,Z1343⟩,⟨(R u110 Z2329 110),(R Z5599 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3202 u46 46),Z6252,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z671,(R Z4173 u112 112),(R Z7189 u82 82),Z671⟩,⟨Z1507,(R Z4968 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z5744 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z6546 u98 98) u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3641,(R Z6761 u82 82),Z146⟩,⟨Z969,Z4512,(R Z7488 u122 122),Z969⟩,⟨(R u108 Z1852 108),Z5135,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2829,(R Z5991 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z302 15),Z3837,Z6917,(R u15 Z302 15)⟩,⟨Z1245,Z4698,(R Z7770 u105 105),Z1245⟩,⟨(R u104 Z2062 104),(R Z5505 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3068,(R Z6135 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R Z4034 u112 112),(R Z7073 u74 74),(R u15 Z531 15)⟩,⟨Z1393,(R Z4850 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5639 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6338,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4328 u96 96),(R (R Z7226 u82 82) u122 122),(R u110 Z712 110)⟩,⟨Z1536,(R Z4991 u96 96),Z1536,Z1536⟩,⟨Z2655,(R Z5775 u112 112),Z2655,Z2655⟩,⟨Z3437,(R Z6579 u105 105),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z6664 u105 105),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4386,(R (R Z7264 u82 82) u122 122),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),(R Z5025 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),Z5816,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3688,(R Z6828 u122 122),(R u84 Z186 84)⟩,⟨(R Z1074 u86 86),(R Z4541 u96 96),Z7641,(R Z1074 u86 86)⟩,⟨Z1911,Z5164,Z1911,Z1911⟩,⟨(R u104 Z2899 104),(R Z6032 u74 74),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3878,Z6968,(R Z375 u40 40)⟩,⟨Z1289,Z4738,Z1289,Z1289⟩,⟨Z2203,(R (R Z5538 u96 96) u112 112),Z2203,Z2203⟩,⟨Z3124,(R Z6186 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z589 u44 44),Z4098,(R Z7125 u74 74),(R Z589 u44 44)⟩,⟨(R u84 Z1440 84),(R Z4894 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2527 113),(R Z5703 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6458,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R Z6714 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z4428 u96 96),Z7351,(R u15 Z766 15)⟩,⟨Z1771,Z5054,Z1771,Z1771⟩,⟨(R u22 Z2766 22),Z5872,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z6854,(R u65 Z232 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4581,(R Z7676 u105 105),(R (R u22 Z1102 22) u24 24)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5429,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2966,Z6070,Z2966,Z2966⟩⟩,⟨⟨Z406,Z3950,(R (R Z6995 u98 98) u105 105),Z406⟩,⟨Z1305,(R Z4764 u112 112),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5575,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6222 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4145 u96 96),(R (R Z7151 u74 74) u122 122),(R u15 Z633 15)⟩,⟨Z1493,Z4920,Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z5722 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z6739 u74 74),(R u1 Z104 1)⟩,⟨(R Z888 u20 20),Z4478,(R Z7433 u122 122),(R Z888 u20 20)⟩,⟨Z1814,Z5112,Z1814,Z1814⟩,⟨(R Z2804 u86 86),(R Z5960 u74 74),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u22 Z267 22),Z3799,(R Z6901 u82 82),(R u22 Z267 22)⟩,⟨Z1171,Z4638,Z7730,Z1171⟩,⟨(R Z1999 u40 40),(R Z5469 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6110 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z476,(R Z4006 u96 96),(R (R (R Z7043 u74 74) u82 82) u98 98),Z476⟩,⟨Z1366,Z4824,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5605 u96 96),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3213 110),(R Z6272 u105 105),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z683,Z4178,(R Z7193 u82 82),Z683⟩,⟨(R u22 Z1511 22),(R Z4975 u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2621 113),(R (R Z5748 u96 96) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,(R Z6559 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z154,Z3649,(R Z6769 u98 98),Z154⟩,⟨(R u84 Z1004 84),(R Z4517 u96 96),(R Z7577 u122 122),(R u84 Z1004 84)⟩,⟨(R u104 Z1863 104),(R Z5139 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2849 127),Z5996,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R Z6922 u98 98),(R u15 Z314 15)⟩,⟨Z1256,Z4708,(R Z7795 u122 122),Z1256⟩,⟨(R u104 Z2069 104),Z5511,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3086,(R (R Z6146 u74 74) u105 105),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),Z4046,(R Z7095 u74 74),(R u79 Z545 79)⟩,⟨Z1398,(R (R Z4855 u96 96) u112 112),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5650,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6346 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4348,(R Z7235 u82 82),(R u15 Z726 15)⟩,⟨(R Z1549 u96 96),(R Z5002 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2668,(R Z5784 u112 112),Z2668,Z2668⟩,⟨Z3452,Z6594,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z6670 u105 105) u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4402,(R Z7290 u82 82),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5030,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z5834 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,(R Z6833 u105 105),(R u1 Z195 1)⟩,⟨(R u22 Z1083 22),(R Z4546 u96 96),(R (R Z7646 u98 98) u105 105),(R u22 Z1083 22)⟩,⟨Z1920,(R Z5187 u112 112),Z1920,Z1920⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6038,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,(R Z6972 u98 98),(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,Z4745,Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z5542,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z6194 u82 82) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4108 u112 112),(R (R Z7129 u74 74) u98 98),(R u108 Z601 108)⟩,⟨Z1464,Z4901,Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z5708 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z6482,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z6720,(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4448,Z7368,(R u79 Z786 79)⟩,⟨Z1783,Z5092,Z1783,Z1783⟩,⟨Z2770,(R Z5887 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R Z6882 u122 122),(R u65 Z239 65)⟩,⟨Z1148,Z4600,(R Z7688 u98 98),Z1148⟩,⟨(R u110 Z1958 110),Z5442,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z2986 u42 42),(R Z6080 u105 105),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),Z3970,Z7006,(R u1 Z420 1)⟩,⟨Z1315,(R Z4802 u96 96),Z1315,Z1315⟩,⟨Z2295,(R Z5581 u112 112),Z2295,Z2295⟩,⟨Z3177,(R Z6228 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4152,(R Z7173 u82 82),(R u79 Z646 79)⟩,⟨Z1497,(R Z4955 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R (R Z5728 u96 96) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6532 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z6748 u82 82),(R u65 Z118 65)⟩,⟨Z937,Z4492,(R Z7443 u122 122),Z937⟩,⟨Z1821,Z5117,Z1821,Z1821⟩,⟨(R u63 Z2811 63),Z5968,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z291,Z3823,(R Z6906 u82 82),Z291⟩,⟨(R u88 Z1218 88),Z4676,(R (R Z7735 u98 98) u105 105),(R u88 Z1218 88)⟩,⟨(R u104 Z2006 104),(R Z5477 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3049 127),(R Z6122 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4014,(R (R (R Z7052 u74 74) u82 82) u122 122),(R Z483 u42 42)⟩,⟨Z1371,(R Z4834 u112 112),Z1371,Z1371⟩,⟨(R u110 Z2384 110),Z5611,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3223 110),(R Z6292 u122 122),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z694 u46 46),Z4186,(R (R Z7201 u82 82) u122 122),(R Z694 u46 46)⟩,⟨(R u22 Z1515 22),(R Z4980 u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2632 113),(R Z5752 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3410,(R Z6564 u98 98),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z163,Z3666,Z6781,Z163⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4521 u96 96),(R Z7589 u98 98),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1874,(R (R Z5144 u96 96) u112 112),Z1874,Z1874⟩,⟨Z2860,(R Z6007 u105 105),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3859,Z6930,(R u15 Z320 15)⟩,⟨Z1262,(R Z4712 u112 112),(R Z7816 u122 122),Z1262⟩,⟨(R (R u104 Z2078 104) u112 112),Z5519,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R Z3094 u44 44),(R Z6160 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4064,(R Z7104 u74 74),(R u79 Z556 79)⟩,⟨Z1406,Z4859,Z1406,Z1406⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5655 u96 96),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3252 127),Z6406,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4360,(R (R Z7242 u82 82) u105 105),(R u15 Z731 15)⟩,⟨Z1553,(R Z5007 u96 96),Z1553,Z1553⟩,⟨(R Z2672 u20 20),Z5788,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3458,(R Z6599 u122 122),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38970 ok38970)
