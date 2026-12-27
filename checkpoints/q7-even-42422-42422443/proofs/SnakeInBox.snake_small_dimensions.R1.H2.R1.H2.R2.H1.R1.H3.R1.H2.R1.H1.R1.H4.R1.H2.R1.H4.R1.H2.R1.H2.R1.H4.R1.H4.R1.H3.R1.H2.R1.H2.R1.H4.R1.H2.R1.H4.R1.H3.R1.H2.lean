import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s20832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 684626315713904656) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 127558314950719) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834326425623) (lf 7231871355800711905300) (lf 47834326425623) (lf 47834326425623)) (lf 3359007)) (node (node (lf 2885902347) (lf 702645113075236888) (lf 2885902347) (lf 2885902347)) (node (lf 16308920467) (lf 909808494965243924) (lf 16308920467) (lf 16308920467)) (node (lf 106390194929471084095471648) (lf 8560235096289913225252) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408225)) (node (node (lf 46731190542357) (lf 1116978477548601372) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 1044940129259290680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7718199347) (lf 1098999263142838332) (lf 7718199347) (lf 7718199347)) (lf 878287699444989976)) (node (node (lf 88521223348365) (lf 981890277923520576) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197963) (lf 7231790284410349322248) (lf 13893197963) (lf 13893197963)) (lf 14020102025499227619388) (lf 963877535123947578))) (node (node (node (lf 1597579) (lf 7600842263873569800208) (lf 1597579) (lf 1597579)) (node (lf 303113) (lf 1004410478170505224) (lf 303113) (lf 303113)) (node (lf 136354475983000) (lf 7453367392674450538516) (lf 136354475983000) (lf 136354475983000)) (lf 3506487)) (node (node (lf 10537279629) (lf 864774698855563288) (lf 10537279629) (lf 10537279629)) (node (lf 134152768077972) (lf 909817291058266148) (lf 134152768077972) (lf 134152768077972)) (node (lf 1597603) (lf 8560172046994641551398) (lf 1597603) (lf 1597603)) (lf 3309941)) (node (node (lf 10268893331) (lf 837765195719196718) (lf 10268893331) (lf 10268893331)) (node (lf 106115624272032) (lf 1004418178778546244) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528306045013) (lf 8560280149878373056580) (lf 66528306045013) (lf 66528306045013)) (lf 878301993364799516)) (node (node (lf 86441664369572614215221262) (lf 963883575726997582) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028331806791) (lf 9002758780282980319240) (lf 61028331806791) (lf 61028331806791)) (lf 2056431) (lf 113255335444515))) (node (node (node (lf 11074183301) (lf 864770300809052176) (lf 11074183301) (lf 11074183301)) (node (lf 11476967565) (lf 1004384090159480844) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029609626) (lf 8560280123490093989908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342661)) (node (node (lf 11745222795) (lf 981868289167409176) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 882810541465698342) (lf 4362543159) (lf 4362543159)) (node (lf 16040911015) (lf 990889780730888242) (lf 16040911015) (lf 16040911015)) (lf 3359103)) (node (node (lf 10268893333) (lf 864791189650931766) (lf 10268893333) (lf 10268893333)) (node (lf 1459212463387459588) (lf 1099000917913403462) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781943) (lf 1098993765584617552) (lf 16577781943) (lf 16577781943)) (lf 837765199141748782)) (node (node (lf 2214830097) (lf 981902372551442516) (lf 2214830097) (lf 2214830097)) (node (lf 1513262256791076880) (lf 1098953083654373384) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8658034753) (lf 123151745450019))) (node (node (node (lf 13356032135) (lf 8265105194513416765456) (lf 13356032135) (lf 13356032135)) (node (lf 385041) (lf 105012756348940) (lf 385041) (lf 385041)) (node (lf 15101304989) (lf 90165322678308) (lf 15101304989) (lf 15101304989)) (lf 3277139)) (node (node (lf 87970662170760) (lf 837755300114546716) (lf 87970662170760) (lf 87970662170760)) (node (lf 16711622809) (lf 1098971775352168490) (lf 16711622809) (lf 16711622809)) (node (lf 7584210991) (lf 9002956965054864048184) (lf 7584210991) (lf 7584210991)) (lf 878307490117713936)) (node (node (lf 14698111123) (lf 864793390553235514) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 1004423677276291154) (lf 127008023109831) (lf 127008023109831)) (lf 17249018089) (lf 837769597188259894)) (node (node (lf 8265006124671490523280) (lf 9150566962934502342742) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1089988771729391762) (lf 882782497342455820) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3178765) (lf 123156241973344)))) (node (node (node (node (lf 155655) (lf 6715317483540607893520) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 1004384089891045384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248573974) (lf 9002776801278559600660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522847)) (node (node (lf 11476885643) (lf 6863008534118911098904) (lf 11476885643) (lf 11476885643)) (node (lf 12416606373) (lf 1004423673115541524) (lf 12416606373) (lf 12416606373)) (node (lf 17248821409) (lf 8117369124431514189862) (lf 17248821409) (lf 17248821409)) (lf 3514795)) (node (node (lf 10182981046451145187332) (lf 8265123215508996046876) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311901) (lf 6375997500) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443662515) (lf 9002902928456405270596) (lf 16443662515) (lf 16443662515)) (lf 878304192119652376)) (node (node (lf 8117288054694580748428) (lf 8043744292016778559552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663173) (lf 6125057697579801018376) (lf 1663173) (lf 1663173)) (lf 1056863) (lf 102265521045562))) (node (node (node (lf 872488965) (lf 783705507516235792) (lf 872488965) (lf 872488965)) (node (lf 7046733833) (lf 909832137216704520) (lf 7046733833) (lf 7046733833)) (node (lf 67626206978123) (lf 8560172037099036901396) (lf 67626206978123) (lf 67626206978123)) (lf 3522875)) (node (node (lf 1155205) (lf 7896134288639582126104) (lf 1155205) (lf 1155205)) (node (lf 31339772796967) (lf 1004423674189283364) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 9002956955159259398182) (lf 7047258149) (lf 7047258149)) (lf 3424633)) (node (node (lf 12282159251) (lf 864786793483468846) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 1044942872669577284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712114419) (lf 9002920943954426413126) (lf 16712114419) (lf 16712114419)) (lf 927848736091652124)) (node (node (lf 1564833) (lf 1117005965339295822) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 828737103596027912) (lf 113813078204559) (lf 113813078204559)) (lf 2023615) (lf 963883583041880142))) (node (node (node (lf 2617368583) (lf 7896134284241535614992) (lf 2617368583) (lf 2617368583)) (node (lf 11409850508) (lf 1004396184787566604) (lf 11409850508) (lf 11409850508)) (node (lf 68725987057755) (lf 747687702123823140) (lf 68725987057755) (lf 68725987057755)) (lf 3293511)) (node (node (lf 13892968591) (lf 1008889887736987672) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 122606687223846) (lf 8120639543) (lf 8120639543)) (node (lf 1908841) (lf 9002956961756329164850) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 12416458905) (lf 864791192335286326) (lf 12416458905) (lf 12416458905)) (node (lf 1613957) (lf 990902975072010314) (lf 1613957) (lf 1613957)) (node (lf 70926621122665) (lf 9003002015344788996178) (lf 70926621122665) (lf 70926621122665)) (lf 95668451049518)) (node (node (lf 4362346521) (lf 1008926169741606996) (lf 4362346521) (lf 4362346521)) (node (lf 63228026216531) (lf 9003056017858387312648) (lf 63228026216531) (lf 63228026216531)) (lf 17249018049) (lf 13087146068))) (node (node (node (lf 9739988966106397196292) (lf 981863891926204432) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 532497) (lf 1044940126306500620) (lf 532497) (lf 532497)) (node (lf 778331) (lf 882795692287361060) (lf 778331) (lf 778331)) (lf 3359063)) (node (node (lf 3422724115) (lf 8043645193033766928412) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 1004413779524010034) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911055) (lf 990899676335603772) (lf 16040911055) (lf 16040911055)) (lf 107212048072720)) (node (node (lf 8043618171440365453450) (lf 8043744288718243676218) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1908935) (lf 1099000918718709842) (lf 1908935) (lf 1908935)) (lf 2056315) (lf 107214598209590)) (node (node (lf 417827) (lf 1008923972597448790) (lf 417827) (lf 417827)) (node (lf 64327672045651) (lf 7748542315054057996300) (lf 64327672045651) (lf 64327672045651)) (lf 3178773) (lf 123156242071648)))) (node (node (node (node (lf 1204357) (lf 702640712344371216) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 1004393985495842824) (lf 7046750245) (lf 7046750245)) (node (lf 9076798001593970114710) (lf 7231952420594004721684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162411)) (node (node (lf 9887580933094851559428) (lf 819738703387082776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443138213) (lf 860278799299035172) (lf 16443138213) (lf 16443138213)) (node (lf 942183) (lf 8560118003799113007142) (lf 942183) (lf 942183)) (lf 3342691)) (node (node (lf 10268876933) (lf 9150593952646429409308) (lf 10268876933) (lf 10268876933)) (node (lf 516143) (lf 122610311200828) (lf 516143) (lf 516143)) (node (lf 16846315699) (lf 9002920942854914785348) (lf 16846315699) (lf 16846315699)) (lf 963877532842246168)) (node (node (lf 990879889489035404) (lf 8265123235300205346880) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663117) (lf 8117306057544056471560) (lf 1663117) (lf 1663117)) (lf 974943) (lf 927848738507571264))) (node (node (node (lf 4630618117) (lf 8264961079325340647440) (lf 4630618117) (lf 4630618117)) (node (lf 7046897673) (lf 122604673957896) (lf 7046897673) (lf 7046897673)) (node (lf 104576584825608357357895706) (lf 7748542319452104507412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506497)) (node (node (lf 5301739535) (lf 981868287690965016) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 1099000915631702052) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 9002812842170206535722) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 14429905047) (lf 95665028497454) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 909835982755938374) (lf 614467) (lf 614467)) (node (lf 8121147447) (lf 9002956972751445442630) (lf 8121147447) (lf 8121147447)) (lf 981874339434151964)) (node (node (lf 1564827) (lf 963883577471844430) (lf 1564827) (lf 1564827)) (node (lf 1071978770998050958) (lf 990866690986704904) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9445859000902036996286) (lf 1008919579315667022))) (node (node (node (lf 9597689991) (lf 9150512881256066826256) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 122604942229516) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 8560036937906308562980) (lf 68725718605853) (lf 68725718605853)) (lf 3293515)) (node (node (lf 44531361882121) (lf 7084333436405832597532) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023577) (lf 1099000915765919782) (lf 66524816023577) (lf 66524816023577)) (node (lf 16712016103) (lf 882806687403638840) (lf 16712016103) (lf 16712016103)) (lf 878287698908119056)) (node (node (lf 3959660571) (lf 8043744286519220420662) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 1098989367538040895) (lf 56630687883271) (lf 56630687883271)) (lf 13872496543863466164280) (lf 1008901984982138926)) (node (node (lf 10805813401) (lf 123152819290196) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020455122562727954) (lf 738667308729532428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3187075) (lf 1008923977362178134))) (node (node (node (lf 10268778629) (lf 1116971880479064080) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1099000914021089292) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 9002893903664964468772) (lf 1827035) (lf 1827035)) (lf 3539287)) (node (node (lf 10403094675) (lf 864776898684125212) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1044957721042681906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161873) (lf 1098989367538040892) (lf 7584161873) (lf 7584161873)) (lf 981891930814890000)) (node (node (lf 33537050976269) (lf 1008908579434659898) (lf 33537050976269) (lf 33537050976269)) (node (lf 1908873) (lf 1099005867393450088) (lf 1908873) (lf 1908873)) (lf 8255135803) (lf 100066497790006)) (node (node (lf 1466531) (lf 119855089844314) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 6125057704176870785044) (lf 64327135158293) (lf 64327135158293)) (lf 3375385) (lf 13087244400)))) (node (node (node (node (lf 1204359) (lf 702640714223419408) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 105012487749640) (lf 3825524745) (lf 3825524745)) (node (lf 1761433) (lf 81369229656084) (lf 1761433) (lf 1761433)) (lf 3309875)) (node (node (lf 1206980094371930116) (lf 837753101091291160) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443187349) (lf 122606552842276) (lf 16443187349) (lf 16443187349)) (node (lf 1892547) (lf 1044926379994873894) (lf 1892547) (lf 1892547)) (lf 3457393)) (node (node (lf 3691192343) (lf 1116978477817331740) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 909834883244310596) (lf 1564847) (lf 1564847)) (node (lf 68727597867123) (lf 1098986069003206724) (lf 68727597867123) (lf 68727597867123)) (lf 107212585271320)) (node (node (lf 221199) (lf 1008911877969543232) (lf 221199) (lf 221199)) (node (lf 1810573) (lf 747672308961034248) (lf 1810573) (lf 1810573)) (lf 2105583) (lf 105564055928896))) (node (node (node (lf 9463472261) (lf 837748703044780048) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 1044940126038065160) (lf 12550791339) (lf 12550791339)) (node (lf 138003407855819) (lf 1098959680724140052) (lf 138003407855819) (lf 138003407855819)) (lf 3195205)) (node (node (lf 9731956875) (lf 8043744270026546003992) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 860288695038050342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 9002893906963499352106) (lf 16577798375) (lf 16577798375)) (lf 3416479)) (node (node (lf 10330428900450345598996) (lf 1008901981559586862) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 1004423676470984774) (lf 1663171) (lf 1663171)) (node (lf 16712130743) (lf 8117513259410799607882) (lf 16712130743) (lf 16712130743)) (lf 89620667662364)) (node (node (lf 1564815) (lf 9150593980134220103758) (lf 1564815) (lf 1564815)) (node (lf 53331750412305) (lf 8117450172732132589576) (lf 53331750412305) (lf 53331750412305)) (lf 8658067553) (lf 113262784905294))) (node (node (node (lf 11208351879) (lf 1008885487811330064) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 891817738975625228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 7231952429390097743908) (lf 68725718556701) (lf 68725718556701)) (lf 3244369)) (node (node (lf 720655664502898824) (lf 7084369465202851627036) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622839) (lf 1004413778987139114) (lf 16711622839) (lf 16711622839)) (node (lf 7181262891) (lf 9002920936257845018680) (lf 7181262891) (lf 7181262891)) (lf 878301992559493136)) (node (node (lf 10537361547) (lf 9150593966940080570422) (lf 10537361547) (lf 10537361547)) (node (lf 14430101703) (lf 120952655151184) (lf 14430101703) (lf 14430101703)) (lf 16712130745) (lf 1116988376039227438)) (node (node (lf 12953329817) (lf 8322416724) (lf 12953329817) (lf 12953329817)) (node (lf 133605092909203) (lf 8560036924712169029644) (lf 133605092909203) (lf 133605092909203)) (lf 3318163) (lf 1008926176385433690))) (node (node (node (lf 1812045835) (lf 7084252369413516525592) (lf 1812045835) (lf 1812045835)) (node (lf 12282388627) (lf 1004400583371014164) (lf 12282388627) (lf 12282388627)) (node (lf 70925010313297) (lf 990882084149657636) (lf 70925010313297) (lf 70925010313297)) (lf 3490139)) (node (node (lf 12013756563) (lf 927827292662120476) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 1004413779926663224) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852679251) (lf 990907372917112892) (lf 7852679251) (lf 7852679251)) (lf 107212048302096)) (node (node (lf 85837127663781805736280084) (lf 7896134310629814681664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063694914) (lf 630578718649188360) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 138004951417018) (lf 927843788759089210)) (node (node (lf 3691372583) (lf 136347764326512) (lf 3691372583) (lf 3691372583)) (node (lf 64327135043605) (lf 7748371182666264117268) (lf 64327135043605) (lf 64327135043605)) (lf 3522841) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 155653) (lf 9150269686876188377104) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 860264503768612872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65426780905495) (lf 7748380189865518874644) (lf 65426780905495) (lf 65426780905495)) (lf 3408159)) (node (node (lf 5033385995) (lf 7084333434206809341976) (lf 5033385995) (lf 5033385995)) (node (lf 133602945163411) (lf 1004413777510744084) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450596896) (lf 9002956954059747770404) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3440993)) (node (node (lf 10182728842672787832836) (lf 85770229153820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 1044957721445335096) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577896691) (lf 891820483728162884) (lf 16577896691) (lf 16577896691)) (lf 783715955561054232)) (node (node (lf 121506840682645) (lf 1008911876090396736) (lf 121506840682645) (lf 121506840682645)) (node (lf 14698504331) (lf 7748299118475156291592) (lf 14698504331) (lf 14698504331)) (lf 114852675792889672658288700) (lf 981886984287633466))) (node (node (node (lf 1335443) (lf 783705505637187600) (lf 1335443) (lf 1335443)) (node (lf 860197) (lf 891817738707189768) (lf 860197) (lf 860197)) (node (lf 51133398278219) (lf 882786896194338836) (lf 51133398278219) (lf 51133398278219)) (lf 3522871)) (node (node (lf 1187981) (lf 9150449835259330035736) (lf 1187981) (lf 1187981)) (node (lf 134152365310100) (lf 1004413778584485924) (lf 134152365310100) (lf 134152365310100)) (node (lf 133056343589026) (lf 9002893904764476096550) (lf 133056343589026) (lf 133056343589026)) (lf 3252619)) (node (node (lf 10268893319) (lf 837765196524503086) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922744) (lf 990899676537126980) (lf 140750441922744) (lf 140750441922744)) (node (lf 68727329300565) (lf 9003002007648207601732) (lf 68727329300565) (lf 68727329300565)) (lf 837759151358033948)) (node (node (lf 1319067) (lf 981897974504915022) (lf 1319067) (lf 1319067)) (node (lf 44535523106831) (lf 8560054936911655288840) (lf 44535523106831) (lf 44535523106831)) (lf 2056415) (lf 113260637093966))) (node (node (node (lf 7231862348606289805445) (lf 9150449830861283524624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400997) (lf 1004392886252634124) (lf 1400997) (lf 1400997)) (node (lf 9224371956382669815962) (lf 9003001981259928535060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162439)) (node (node (lf 13892706443) (lf 981868289972715544) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 1004410480183771174) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577781927) (lf 9002893911361545863218) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 10805780629) (lf 8265006136212335362102) (lf 10805780629) (lf 10805780629)) (node (lf 1459221259480481796) (lf 122609103142986) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577650871) (lf 1098999263142838352) (lf 16577650871) (lf 16577650871)) (lf 864786796906020910)) (node (node (lf 4362346525) (lf 1008923970718318676) (lf 4362346525) (lf 4362346525)) (node (lf 12396716473473078771728) (lf 8117513223126915891208) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8657969249) (lf 123156241842260))) (node (node (node (lf 7305658333200028598407) (lf 963849492611383312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 925743) (lf 1004418175020449804) (lf 925743) (lf 925743)) (node (lf 123160135155868) (lf 990882084149493796) (lf 123160135155868) (lf 123160135155868)) (lf 3375445)) (node (node (lf 87970662154376) (lf 9150422815860589019164) (lf 87970662154376) (lf 87970662154376)) (node (lf 136902151184537) (lf 122607492366386) (lf 136902151184537) (lf 136902151184537)) (node (lf 7449960527) (lf 9003002001051137835064) (lf 7449960527) (lf 7449960527)) (lf 927831143100301328)) (node (node (lf 12550627467) (lf 9150449853951027707962) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 1044950569250971730) (lf 118211393151111) (lf 118211393151111)) (lf 17249018041) (lf 878304194132918326)) (node (node (lf 303139) (lf 981902374833176662) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 76971183144972) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3244301) (lf 123158389456992)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6862891436130552741904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 860277697908342792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134471) (lf 7748434233061047418900) (lf 14430134471) (lf 14430134471)) (lf 3260709)) (node (node (lf 13624500363) (lf 7084369463003828371480) (lf 13624500363) (lf 13624500363)) (node (lf 12416606357) (lf 1044940126843371540) (lf 12416606357) (lf 12416606357)) (node (lf 1153045214564941984) (lf 828753594928267302) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3539297)) (node (node (lf 10268876947) (lf 981870488190664732) (lf 10268876947) (lf 10268876947)) (node (lf 532543) (lf 14965932092) (lf 532543) (lf 532543)) (node (lf 16577880275) (lf 909834882237677636) (lf 16577880275) (lf 16577880275)) (lf 927848735823216664)) (node (node (lf 990879889489084564) (lf 8265105220901695832128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713357) (lf 6789140484234552836104) (lf 13624713357) (lf 13624713357)) (lf 1007735) (lf 107214866874426))) (node (node (node (lf 4630585349) (lf 9150368766067990708240) (lf 4630585349) (lf 4630585349)) (node (lf 466953) (lf 909801897895477256) (lf 466953) (lf 466953)) (node (lf 67626072694859) (lf 9002893894868871446548) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 1286285) (lf 8043708241229526974488) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123407855638) (lf 1044940127917113380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 9003001991155533185062) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 14429642899) (lf 9150449847353957941294) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 1044957722250641476) (lf 1597507) (lf 1597507)) (node (lf 16645005554) (lf 945864778902536262) (lf 16645005554) (lf 16645005554)) (lf 89620667334684)) (node (node (lf 1826977) (lf 113258019848270) (lf 1826977) (lf 1826977)) (node (lf 131405532684431) (lf 8560117987306438590472) (lf 131405532684431) (lf 131405532684431)) (lf 1958111) (lf 981897979403911246))) (node (node (node (lf 4764852231) (lf 8043708236831480463376) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1004400582834143244) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 7231871364596804927524) (lf 53332555816989) (lf 53332555816989)) (lf 3162443)) (node (node (lf 1187857) (lf 83571206127640) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 1004418176765280294) (lf 66524279136281) (lf 66524279136281)) (node (lf 8121032807) (lf 9003001997752602951730) (lf 8121032807) (lf 8121032807)) (lf 3539327)) (node (node (lf 12416393353) (lf 927841584434233398) (lf 12416393353) (lf 12416393353)) (node (lf 1630279) (lf 1004423676739420234) (lf 1630279) (lf 1630279)) (node (lf 66528306077753) (lf 9003056058540317540434) (lf 66528306077753) (lf 66528306077753)) (lf 107214061338670)) (node (node (lf 6509830169) (lf 119854284357716) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 6789068428839538032652) (lf 50033618214931) (lf 50033618214931)) (lf 17248821441) (lf 13087244372))) (node (node (node (lf 9731907719) (lf 1008885488885170192) (lf 9731907719) (lf 9731907719)) (node (lf 925761) (lf 1044912086343999500) (lf 925761) (lf 925761)) (node (lf 778327) (lf 7748515306650433257508) (lf 778327) (lf 778327)) (lf 3408215)) (node (node (lf 5570207763) (lf 8265006121918684200988) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232307) (lf 122607492530226) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911023) (lf 1044942872669356092) (lf 16040911023) (lf 16040911023)) (lf 963859940119330832)) (node (node (lf 1286173) (lf 8265105217603160948794) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 1044956066809110620) (lf 1630345) (lf 1630345)) (lf 8389615707) (lf 963877534855512118)) (node (node (lf 1351843) (lf 1008926170815397978) (lf 1351843) (lf 1351843)) (node (lf 51132995624981) (lf 990868890010124300) (lf 51132995624981) (lf 51132995624981)) (lf 3277077) (lf 123158389555296)))) (node (node (node (node (lf 1335429) (lf 7895909104260166680592) (lf 1335429) (lf 1335429)) (node (lf 466983) (lf 860280996443275272) (lf 466983) (lf 466983)) (node (lf 1843415) (lf 7748461254658811691028) (lf 1843415) (lf 1843415)) (lf 3309867)) (node (node (lf 1206973497100812292) (lf 7084387477402337886232) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16443138197) (lf 1004393987374891044) (lf 16443138197) (lf 16443138197)) (node (lf 942187) (lf 882796790993616934) (lf 942187) (lf 942187)) (lf 3441003)) (node (node (lf 10537312389) (lf 1008892086760243228) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 127558314950716) (lf 1581247) (lf 1581247)) (node (lf 16309182643) (lf 945863679390908484) (lf 16309182643) (lf 16309182643)) (lf 981891931351760920)) (node (node (lf 270359) (lf 981890279399964736) (lf 270359) (lf 270359)) (node (lf 1810629) (lf 8560027915313891016712) (lf 1810629) (lf 1810629)) (lf 115457138689183988937637950) (lf 963875884313002048))) (node (node (node (lf 2483200005) (lf 819734304535265296) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1004418174752014344) (lf 1400875) (lf 1400875)) (node (lf 121510733439179) (lf 9002920916466635718676) (lf 121510733439179) (lf 121510733439179)) (lf 3522881)) (node (node (lf 5301723147) (lf 1008889885857841176) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669479) (lf 860280998456541222) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274535) (lf 828755795293700138) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 1253401) (lf 1116988373153251374) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 1004413780866187334) (lf 680003) (lf 680003)) (node (lf 7986667575) (lf 9003002008747719229510) (lf 7986667575) (lf 7986667575)) (lf 981891931620196380)) (node (node (lf 1826971) (lf 9150548944137946316878) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 1044909887320457224) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105473) (lf 113260637323342))) (node (node (node (lf 10134560903) (lf 927820696397660176) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 882810539720867852) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057749) (lf 9002758795676143108132) (lf 68725987057749) (lf 68725987057749)) (lf 3490127)) (node (node (lf 5435957261) (lf 783712102706954268) (lf 5435957261) (lf 5435957261)) (node (lf 8120639513) (lf 122606955495466) (lf 8120639513) (lf 8120639513)) (node (lf 16644907238) (lf 7748515317645549535288) (lf 16644907238) (lf 16644907238)) (lf 783715955024183312)) (node (node (lf 6107144219) (lf 963870383332311094) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 1098989367538212938) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13872528070710259417144) (lf 1008913530592428078)) (node (node (lf 10805813393) (lf 1117015860944044116) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 8560027917512914272268) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3195139) (lf 117658683834454))) (node (node (node (lf 10268844169) (lf 79173159616528) (lf 10268844169) (lf 10268844169)) (node (lf 11289920813158002606098) (lf 1004392886789505044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 9002902910864219226148) (lf 1827031) (lf 1827031)) (lf 3359067)) (node (node (lf 12013707411) (lf 7896134290838605381660) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 122607895019576) (lf 102816351084699) (lf 102816351084699)) (node (lf 8657969233) (lf 120952453726268) (lf 8657969233) (lf 8657969233)) (lf 1008895936393117712)) (node (node (lf 51129237020685) (lf 102262903799866) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556637982856) (lf 5460866824533992112136) (lf 127556637982856) (lf 127556637982856)) (lf 16846315739) (lf 107214598438966)) (node (node (lf 1315106069256880132) (lf 1117015860944175200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045637) (lf 6272631656766815633428) (lf 64327672045637) (lf 64327672045637)) (lf 3408153) (lf 136352529088632)))) (node (node (node (node (lf 1335431) (lf 9150287701274697891856) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 122604673794056) (lf 7046897703) (lf 7046897703)) (node (lf 2040033) (lf 990873288056471572) (lf 2040033) (lf 2040033)) (lf 3326259)) (node (node (lf 10537246859) (lf 7600923333064909127704) (lf 10537246859) (lf 10537246859)) (node (lf 16443023509) (lf 882795693293994020) (lf 16443023509) (lf 16443023509)) (node (lf 1892515) (lf 1098969576328626214) (lf 1892515) (lf 1892515)) (lf 3482023)) (node (node (lf 5838675991) (lf 7084369475098456277038) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 1004413780731969604) (lf 1581121) (lf 1581121)) (node (lf 66528306159701) (lf 8117513256112264724548) (lf 66528306159701) (lf 66528306159701)) (lf 783715955829489692)) (node (node (lf 778267) (lf 1116998268758130752) (lf 778267) (lf 778267)) (node (lf 120959836651660) (lf 7231871349203642138632) (lf 120959836651660) (lf 120959836651660)) (lf 2105567) (lf 107215269527616))) (node (node (node (lf 10000343173) (lf 7600923328666862616592) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1044909887320743944) (lf 11745452171) (lf 11745452171)) (node (lf 9224371956933029675210) (lf 8117513229723985657876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227973)) (node (node (lf 9731956871) (lf 8265105198911463276568) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 1004403883113906214) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257863) (lf 990885382684540970) (lf 15638257863) (lf 15638257863)) (lf 3441021)) (node (node (lf 10330428896601853558792) (lf 1116988373153480750) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1728707) (lf 1044943978019749958) (lf 1728707) (lf 1728707)) (node (lf 16577880279) (lf 9002956974950468698186) (lf 16577880279) (lf 16577880279)) (lf 107212853706780)) (node (node (lf 1826959) (lf 1008919574550937678) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 9002893888271801679880) (lf 62127843434513) (lf 62127843434513)) (lf 8658067521) (lf 117660831105108))) (node (node (node (lf 13355835527) (lf 79172354080784) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 891789698409218060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305051) (lf 7748461263454904713252) (lf 15101305051) (lf 15101305051)) (lf 3342673)) (node (node (lf 720655664502898824) (lf 819740899725983772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184567) (lf 1004423674591936554) (lf 136902151184567) (lf 136902151184567)) (node (lf 13355992209000575352874) (lf 990893079265935416) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 837759150552727568)) (node (node (lf 12550643867) (lf 7600923351756606799930) (lf 12550643867) (lf 12550643867)) (node (lf 15503843527) (lf 122610311200848) (lf 15503843527) (lf 15503843527)) (lf 17249018101) (lf 1116999921649516590)) (node (node (lf 12953329809) (lf 136347764326484) (lf 12953329809) (lf 12953329809)) (node (lf 133605361344659) (lf 7231952416195958210572) (lf 133605361344659) (lf 133605361344659)) (lf 3326211) (lf 119857707090010))) (node (node (node (lf 2885787659) (lf 8043483061248158040088) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 882786897200971796) (lf 16308953267) (lf 16308953267)) (node (lf 53332555735073) (lf 1044925280483409956) (lf 53332555735073) (lf 53332555735073)) (lf 3539291)) (node (node (lf 14161436819) (lf 981870486714220572) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078634) (lf 122607895183416) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852679219) (lf 1044950569250865212) (lf 7852679219) (lf 7852679219)) (lf 1116999919636250640)) (node (node (lf 85837127663781805736280076) (lf 8265069192104676802624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 8117197971152999383048) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727731888189) (lf 927848738104918074)) (node (node (lf 100617059360903) (lf 122605479125012) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262509879316) (lf 8117306064141126238228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3391773) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 286725) (lf 684626316519211024) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 630578720997998600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104422856248672326) (lf 8117315071340380995604) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440927)) (node (node (lf 5033517067) (lf 783709903683698712) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 122605479264276) (lf 133603213598867) (lf 133603213598867)) (node (lf 17248821469) (lf 9003001990056021557284) (lf 17248821469) (lf 17248821469)) (lf 3473761)) (node (node (lf 10182981044251920580612) (lf 8043744272225569259548) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 122608700391484) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846332147) (lf 7748524331441874059332) (lf 16846332147) (lf 16846332147)) (lf 878297595049787416)) (node (node (lf 121506572181645) (lf 105560633147456) (lf 121506572181645) (lf 121506572181645)) (node (lf 981897982089117834) (lf 8117233999950018412552) (lf 981897982089117834) (lf 981897982089117834)) (lf 14020102025499227422780) (lf 981891933633462330))) (node (node (node (lf 1597587) (lf 8043564121643404345360) (lf 1597587) (lf 1597587)) (node (lf 3825508361) (lf 891787499385962504) (lf 3825508361) (lf 3825508361)) (node (lf 67626206978131) (lf 7748515297854340235284) (lf 67626206978131) (lf 67626206978131)) (lf 3359035)) (node (node (lf 10537246853) (lf 864774699660869656) (lf 10537246853) (lf 10537246853)) (node (lf 134152767963284) (lf 122606553006116) (lf 134152767963284) (lf 134152767963284)) (node (lf 7852597349) (lf 1044926379995037734) (lf 7852597349) (lf 7852597349)) (lf 3375481)) (node (node (lf 12282175639) (lf 864786791604420654) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231119008) (lf 1004423676336767044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13724918087124272316500) (lf 9003056050843736145988) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878304192388087836)) (node (node (lf 1319063) (lf 1008919572671791182) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 8560090965708674318344) (lf 61028197556295) (lf 61028197556295)) (lf 2023663) (lf 113262784577614))) (node (node (node (lf 1105927) (lf 864770301614358544) (lf 1105927) (lf 1105927)) (node (lf 1400973) (lf 860278797688422412) (lf 1400973) (lf 1400973)) (node (lf 1810525) (lf 9003056024455457079316) (lf 1810525) (lf 1810525)) (lf 3211591)) (node (node (lf 11745222791) (lf 1008889886931681304) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 1004411579695415334) (lf 66524816023607) (lf 66524816023607)) (node (lf 15503777959) (lf 945853783786258482) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 10268876937) (lf 864791191529979958) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 945866978798223434) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2039929) (lf 1099005860212703312) (lf 2039929) (lf 2039929)) (lf 878307492130979886)) (node (node (lf 6509830173) (lf 117655261069396) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 9002956938666584981512) (lf 1728595) (lf 1728595)) (lf 8657838145) (lf 123158389325908))) (node (node (node (lf 1122313) (lf 8265123208911926280208) (lf 1122313) (lf 1122313)) (node (lf 7583834159) (lf 990868890211549196) (lf 7583834159) (lf 7583834159)) (node (lf 1826911) (lf 1044925280483246116) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 1204243) (lf 7600923335263932383260) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780440) (lf 1004410480989077554) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7449927759) (lf 107757508788284) (lf 7449927759) (lf 7449927759)) (lf 927848735286345744)) (node (node (lf 14698111115) (lf 8265069188806141919290) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 1044957723190165586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016057) (lf 927841589735833654)) (node (node (lf 319523) (lf 1008923971792142422) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 990868890009960460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3260685) (lf 1117015863829921888)))) (node (node (node (node (lf 1106053) (lf 7084252365015470014480) (lf 1106053) (lf 1106053)) (node (lf 319525) (lf 1004392885984198664) (lf 319525) (lf 319525)) (node (lf 16577650887) (lf 9002812830075578630164) (lf 16577650887) (lf 16577650887)) (lf 3309861)) (node (node (lf 7453250302387237781643) (lf 819738700702728216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187379) (lf 1044957719029415956) (lf 16443187379) (lf 16443187379)) (node (lf 843877) (lf 7231952430489609371686) (lf 843877) (lf 843877)) (lf 3162467)) (node (node (lf 10537312403) (lf 981870488995971100) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 122609640030268) (lf 516155) (lf 516155)) (node (lf 16577880243) (lf 7748542345840383574084) (lf 16577880243) (lf 16577880243)) (lf 107212584943640)) (node (node (lf 990879889489084556) (lf 963875880890449984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1810635) (lf 738665109706276872) (lf 1810635) (lf 1810635)) (lf 1007711) (lf 102265521143866))) (node (node (node (lf 1409392645) (lf 783705508321542160) (lf 1409392645) (lf 1409392645)) (node (lf 860217) (lf 1004413776705437704) (lf 860217) (lf 860217)) (node (lf 50033349713947) (lf 7748524305053594992660) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 1171471) (lf 8265069170114444247064) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1044957720103157796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 7231925411090868355114) (lf 6778560549) (lf 6778560549)) (lf 3506553)) (node (node (lf 12282159239) (lf 864786794288775214) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1098986069003329604) (lf 565315) (lf 565315)) (node (lf 2023543) (lf 1098987168514834502) (lf 2023543) (lf 2023543)) (lf 107212853379100)) (node (node (lf 1269911) (lf 8043744299713359953998) (lf 1269911) (lf 1269911)) (node (lf 1071978770998051014) (lf 882780298319200264) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1958079) (lf 981897981551394894))) (node (node (node (lf 4764917767) (lf 8265069165716397735952) (lf 4764917767) (lf 4764917767)) (node (lf 3154468903) (lf 1004403881369075724) (lf 3154468903) (lf 3154468903)) (node (lf 68725718605909) (lf 747687703466000420) (lf 68725718605909) (lf 68725718605909)) (lf 3195211)) (node (node (lf 1140973581) (lf 1116976278794076184) (lf 1140973581) (lf 1140973581)) (node (lf 4362543129) (lf 1004423674323501094) (lf 4362543129) (lf 4362543129)) (node (lf 66528037642341) (lf 990893079265771576) (lf 66528037642341) (lf 66528037642341)) (lf 13086916643)) (node (node (lf 6789122479188201341064) (lf 1008906378532257846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687948871) (lf 1044946171204460618) (lf 56630687948871) (lf 56630687948871)) (node (lf 13872528070710259515496) (lf 9003056064037875679324) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 963877534318641198)) (node (node (lf 6509830161) (lf 1117012562409111636) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222141603906) (lf 666609716033650700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141303889002688) (lf 981902379597906006))) (node (node (node (lf 10268778631) (lf 9150593946049359642640) (lf 10268778631) (lf 10268778631)) (node (lf 925713) (lf 1044957718492545036) (lf 925713) (lf 925713)) (node (lf 778319) (lf 8117450188125295378468) (lf 778319) (lf 778319)) (lf 3424599)) (node (node (lf 5570453523) (lf 864776897878818844) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 1004418177570586674) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040714415) (lf 1098986069003108412) (lf 16040714415) (lf 16040714415)) (lf 963877532305375248)) (node (node (lf 15944730714125) (lf 981886980865081402) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908933) (lf 1044957723861254236) (lf 1908933) (lf 1908933)) (lf 8389615675) (lf 981891933365026870)) (node (node (lf 1368227) (lf 9150593986731289870426) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 9002956940865608237068) (lf 64327135158341) (lf 64327135158341)) (lf 3293461) (lf 136352529055856)))) (node (node (node (node (lf 1597573) (lf 8043483056850111528976) (lf 1597573) (lf 1597573)) (node (lf 319497) (lf 860285394489851912) (lf 319497) (lf 319497)) (node (lf 15101255833) (lf 9002839851673342902292) (lf 15101255833) (lf 15101255833)) (lf 3326251)) (node (node (lf 1206980094371930122) (lf 837753099212242968) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12416491669) (lf 1004400584444756004) (lf 12416491669) (lf 12416491669)) (node (lf 106994141370981130044981282) (lf 91264834306086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 702645114753925252) (lf 1116978477548830748) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564859) (lf 891820484734795844) (lf 1564859) (lf 1564859)) (node (lf 9224480056519836713138) (lf 990899676335702084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913529116033048)) (node (node (lf 778273) (lf 1008911877164236864) (lf 778273) (lf 778273)) (node (lf 14832672909) (lf 9002749773083725561864) (lf 14832672909) (lf 14832672909)) (lf 2105595) (lf 981891934036115520))) (node (node (node (lf 4630683653) (lf 7084387473004291375120) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 990866691188293640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 945837291111841812) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 5301723143) (lf 83570400591896) (lf 5301723143) (lf 5301723143)) (node (lf 7010591510958326464662) (lf 860285396503117862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 8117396148228301717546) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 31337759285257) (lf 8265105211006091182126) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1004418178912763974) (lf 1614019) (lf 1614019)) (node (lf 16712130803) (lf 945866977925791818) (lf 16712130803) (lf 16712130803)) (lf 1008913529384468508)) (node (node (lf 1237135) (lf 963883578277150798) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 1098953083654209544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658067577) (lf 113262784806990))) (node (node (node (lf 11208302727) (lf 963849490866536464) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 882782499154460684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555767837) (lf 9002776810074652622884) (lf 53332555767837) (lf 53332555767837)) (lf 3178833)) (node (node (lf 5435957257) (lf 783712104586002460) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 1004410480452206634) (lf 12953526455) (lf 12953526455)) (node (lf 7449960523) (lf 8117450199120411656248) (lf 7449960523) (lf 7449960523)) (lf 878297594512916496)) (node (node (lf 6107389979) (lf 8265123229802647207990) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 1099000918181838922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13872528070710125199416) (lf 95668451278894)) (node (node (lf 12953329821) (lf 123153624596564) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 9002749775282748817420) (lf 133605361377491) (lf 133605361377491)) (lf 3219847) (lf 117660831318102))) (node (node (node (lf 684626317392527492) (lf 1116971880747565072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11289920815357025861650) (lf 860278798225293332) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827023) (lf 7748542328248197529636) (lf 1827023) (lf 1827023)) (lf 3391835)) (node (node (lf 14161191059) (lf 8043708243428550230044) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1004410481391730744) (lf 138001260109995) (lf 138001260109995)) (node (lf 13577380161132323209296) (lf 127550328799292) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1008913528579162128)) (node (node (lf 51131384569877) (lf 1116994970491748410) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 6051162634893771505672) (lf 58829979639883) (lf 58829979639883)) (lf 16846315707) (lf 107214598537270)) (node (node (lf 1351813) (lf 123153624727648) (lf 1351813) (lf 1351813)) (node (lf 51132995510293) (lf 738671706776043540) (lf 51132995510293) (lf 51132995510293)) (lf 3424537) (lf 5756068777307456864272)))) (node (node (node (node (lf 1597575) (lf 6715398548333900709904) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 882810539452432392) (lf 7046750217) (lf 7046750217)) (node (lf 1843353) (lf 1098959680723976212) (lf 1843353) (lf 1843353)) (lf 3359031)) (node (node (lf 1155211) (lf 8043645190834743672856) (lf 1155211) (lf 1155211)) (node (lf 101167016476820) (lf 1004410480049553444) (lf 101167016476820) (lf 101167016476820)) (node (lf 1990851) (lf 7748515307749944885286) (lf 1990851) (lf 1990851)) (lf 3178869)) (node (node (lf 5838659603) (lf 819750797209681966) (lf 5838659603) (lf 5838659603)) (node (lf 4362575929) (lf 122608700489796) (lf 4362575929) (lf 4362575929)) (node (lf 68727597867109) (lf 8560235113882099269700) (lf 68727597867109) (lf 68727597867109)) (lf 878297595318222876)) (node (node (lf 188431) (lf 105561438683200) (lf 188431) (lf 188431)) (node (lf 44535523139655) (lf 8117315064743311228936) (lf 44535523139655) (lf 44535523139655)) (lf 2105535) (lf 105564056027200))) (node (node (node (lf 11074084997) (lf 864770298930003984) (lf 11074084997) (lf 11074084997)) (node (lf 12550758539) (lf 1044957718224109576) (lf 12550758539) (lf 12550758539)) (node (lf 8191345281055680184474) (lf 8560235087493820203028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260741)) (node (node (lf 11745239183) (lf 963853890657894424) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 105014501015590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 9002956957358282653738) (lf 15638257831) (lf 15638257831)) (lf 3506557)) (node (node (lf 10330428900450345598984) (lf 95665834033198) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613893) (lf 1044957722384859206) (lf 1613893) (lf 1613893)) (node (lf 16577880247) (lf 9003002010946742485066) (lf 16577880247) (lf 16577880247)) (lf 819750800632234030)) (node (node (lf 8191210140627507527822) (lf 1117005965339525198) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 990866690986868744) (lf 62128917192721) (lf 62128917192721)) (lf 8658034801) (lf 119852807913507))) (node (node (node (lf 11208417415) (lf 1116971880478834704) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 909832137485139980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977949) (lf 8560118002699601379364) (lf 123709890977949) (lf 123709890977949)) (lf 3162451)) (node (node (lf 79724123619464) (lf 9150404801462079504412) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526425) (lf 1044940128319766570) (lf 12953526425) (lf 12953526425)) (node (lf 1957999) (lf 1044936275599687736) (lf 1957999) (lf 1957999)) (lf 878304191582781456)) (node (node (lf 14698127515) (lf 864793388674187322) (lf 14698127515) (lf 14698127515)) (node (lf 15503909063) (lf 127558314950736) (lf 15503909063) (lf 15503909063)) (lf 16712114409) (lf 95668451377198)) (node (node (lf 15100813457) (lf 8265123247394833252438) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970954113218) (lf 828739302619283468) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3227913) (lf 119859854573658))) (node (node (node (lf 5033271307) (lf 8264843990133075312664) (lf 5033271307) (lf 5033271307)) (node (lf 12550824083) (lf 1004410478975811604) (lf 12550824083) (lf 12550824083)) (node (lf 12987084341976450695248) (lf 1098968476817162276) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 1008892084881096732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1004418177973239864) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255332435) (lf 1098993765584617532) (lf 8255332435) (lf 8255332435)) (lf 89619862355984)) (node (node (lf 86322065875085) (lf 9150512907644345892928) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 8559919828922833928200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329235005) (lf 102265520816186)) (node (node (lf 127005875364007) (lf 122606552866852) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 8560027921910960783380) (lf 1761367) (lf 1761367)) (lf 3490077) (lf 684626313834856464))))) (node (node (node (node (node (lf 90119) (lf 6420169578360718196752) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 1004379691844468744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248672278) (lf 9002758786880050085908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490079)) (node (node (lf 11476787339) (lf 783709905562746904) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 1004418175557320724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101304993) (lf 9003056033251550101540) (lf 15101304993) (lf 15101304993)) (lf 3490145)) (node (node (lf 10182981046450943836164) (lf 8265105201110486532124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 122608834625596) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662547) (lf 8117459212916736180292) (lf 16443662547) (lf 16443662547)) (lf 878301993096364056)) (node (node (lf 720662262378037388) (lf 105561438453824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14832722117) (lf 9002677715489687502856) (lf 14832722117) (lf 14832722117)) (lf 1056887) (lf 1008913531397734458))) (node (node (node (lf 7158066364012550996100) (lf 8264925050528321617936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 1004411577682149384) (lf 7046897701) (lf 7046897701)) (node (lf 51133398278171) (lf 8117450179329202356244) (lf 51133398278171) (lf 51133398278171)) (lf 3506491)) (node (node (lf 10537246853) (lf 927825091759816728) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 1004418176631062564) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 1098969576328790054) (lf 7047258181) (lf 7047258181)) (lf 3408249)) (node (node (lf 14429659287) (lf 8265006131814288850990) (lf 14429659287) (lf 14429659287)) (node (lf 140750441922720) (lf 1044942878508122180) (lf 140750441922720) (lf 140750441922720)) (node (lf 13724936101522781798484) (lf 7748542346939895201862) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878307490923020316)) (node (node (lf 1319055) (lf 113257214541902) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929432590) (lf 828737102253850632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023647) (lf 963883580894396494))) (node (node (node (lf 4764803079) (lf 927820693713305616) (lf 4764803079) (lf 4764803079)) (node (lf 1351821) (lf 1004393985764278284) (lf 1351821) (lf 1351821)) (node (lf 53332555817045) (lf 6789149506826970382372) (lf 53332555817045) (lf 53332555817045)) (lf 3227975)) (node (node (lf 13892706439) (lf 9150593950447406153752) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 1004413778718703654) (lf 3825655833) (lf 3825655833)) (node (lf 9076870068535266164902) (lf 990889780731052082) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 12416393365) (lf 9150449851752004452406) (lf 12416393365) (lf 12416393365)) (node (lf 11953940565910645915652) (lf 1004418179181199434) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528440393833) (lf 8560280157574954451026) (lf 66528440393833) (lf 66528440393833)) (lf 927848737299611694)) (node (node (lf 2214797329) (lf 117656066375764) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 9003001974662858768392) (lf 50033618231379) (lf 50033618231379)) (lf 17249018081) (lf 10939662420))) (node (node (node (lf 1677860873) (lf 981863891120898064) (lf 1677860873) (lf 1677860873)) (node (lf 7583686673) (lf 1004423672578670604) (lf 7583686673) (lf 7583686673)) (node (lf 794719) (lf 1098968476816998436) (lf 794719) (lf 794719)) (lf 3539285)) (node (node (lf 1543675923) (lf 864776895999770652) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1004411580500721714) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 945863679390810172) (lf 7449731119) (lf 7449731119)) (lf 89619862028304)) (node (node (lf 14698373275) (lf 1008908577555513402) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 1098993765584617535) (lf 1630405) (lf 1630405)) (lf 9445854497302812360888) (lf 927848737836482614)) (node (node (lf 352291) (lf 9150593984532266614870) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 9002893890470824935436) (lf 51132995625029) (lf 51132995625029)) (lf 3326221) (lf 1117015865977405536)))) (node (node (node (node (lf 1138821) (lf 7600761199080276983824) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 860278797419986952) (lf 2617548809) (lf 2617548809)) (node (lf 14430036119) (lf 828743699323617300) (lf 14430036119) (lf 14430036119)) (lf 3326245)) (node (node (lf 1155085) (lf 9150404799263056248856) (lf 1155085) (lf 1155085)) (node (lf 12013838485) (lf 1099000914557960212) (lf 12013838485) (lf 12013838485)) (node (lf 876645) (lf 828753596270444582) (lf 876645) (lf 876645)) (lf 3309923)) (node (node (lf 10537345173) (lf 1008892085954936860) (lf 10537345173) (lf 10537345173)) (node (lf 516151) (lf 120952453587004) (lf 516151) (lf 516151)) (node (lf 16846315731) (lf 8117477227315245695044) (lf 16846315731) (lf 16846315731)) (lf 963859940656201752)) (node (node (lf 990878240020267148) (lf 963875881695756352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14832722061) (lf 738665111048454152) (lf 14832722061) (lf 14832722061)) (lf 974959) (lf 107214866972730))) (node (node (node (lf 2483134469) (lf 819734302656217104) (lf 2483134469) (lf 2483134469)) (node (lf 860169) (lf 105012487913480) (lf 860169) (lf 860169)) (node (lf 104576584825608357357961242) (lf 9002902902068126203924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440961)) (node (node (lf 3154255887) (lf 963853888913047576) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 1098968476817285156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 7748434245155675324458) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 14429642887) (lf 1008901980485746734) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 1099000917779185732) (lf 581699) (lf 581699)) (node (lf 8121147479) (lf 8117513257211776352326) (lf 8121147479) (lf 8121147479)) (lf 963877533110681628)) (node (node (lf 1269903) (lf 8265105228598277226574) (lf 1269903) (lf 1269903)) (node (lf 999912930287337614) (lf 74772159889416) (lf 999912930287337614) (lf 999912930287337614)) (lf 1827007) (lf 1008919577168183374))) (node (node (node (lf 4765048839) (lf 927820695592353808) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 76972189777932) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 8117315080136474017828) (lf 51133398294557) (lf 51133398294557)) (lf 3244363)) (node (node (lf 1140957193) (lf 6862972507520915324956) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 1044957720237375526) (lf 8120705081) (lf 8120705081)) (node (lf 8121098345) (lf 1044936275599523896) (lf 8121098345) (lf 8121098345)) (lf 878285499884830736)) (node (node (lf 1269787) (lf 100063075008566) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 1044957722653294666) (lf 47834057990151) (lf 47834057990151)) (lf 13872528070710259515448) (lf 981891932828155950)) (node (node (lf 6510092321) (lf 119855089664084) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 6125057699778824273932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162371) (lf 1008923975214694486))) (node (node (node (lf 9731907717) (lf 1008885489690476560) (lf 9731907717) (lf 9731907717)) (node (lf 7583834129) (lf 1098955282677751820) (lf 7583834129) (lf 7583834129)) (node (lf 1843423) (lf 8560172045895129923620) (lf 1843423) (lf 1843423)) (lf 3490135)) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1044940128856637490) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407076245678) (lf 990900775847247932) (lf 131407076245678) (lf 131407076245678)) (lf 981874338628845584)) (node (node (lf 51129237069845) (lf 1008908578629353530) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613961) (lf 1099000919389798492) (lf 1613961) (lf 1613961)) (lf 8255266907) (lf 1008913531129298998)) (node (node (lf 1400995) (lf 1008926171620704346) (lf 1400995) (lf 1400995)) (node (lf 46734814781461) (lf 8560280119092047478796) (lf 46734814781461) (lf 46734814781461)) (lf 3326229) (lf 10939760752)))) (node (node (node (node (lf 1138823) (lf 8264843985735028801552) (lf 1138823) (lf 1138823)) (node (lf 860199) (lf 1004403881100640264) (lf 860199) (lf 860199)) (node (lf 2040023) (lf 882786895388966932) (lf 2040023) (lf 2040023)) (lf 3162419)) (node (node (lf 1206980094170578948) (lf 8043618169236979400728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443187365) (lf 1004403882979688484) (lf 16443187365) (lf 16443187365)) (node (lf 1990887) (lf 990883183661121574) (lf 1990887) (lf 1990887)) (lf 3441009)) (node (node (lf 1237015) (lf 85770229383196) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 1004411581708681284) (lf 1564855) (lf 1564855)) (node (lf 2007157) (lf 1044942872669454404) (lf 2007157) (lf 2007157)) (lf 107212585173016)) (node (node (lf 221207) (lf 9150593972437638709312) (lf 221207) (lf 221207)) (node (lf 1613965) (lf 6789149491433807593480) (lf 1613965) (lf 1613965)) (lf 2105591) (lf 1008913531800387648))) (node (node (node (lf 4630814725) (lf 8264979093723850162192) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 1004423672310235144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139035) (lf 990873288056635412) (lf 138003542139035) (lf 138003542139035)) (lf 3178821)) (node (node (lf 5301985295) (lf 83571205898264) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1004400584578973734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 93463857561642) (lf 16040927463) (lf 16040927463)) (lf 3391869)) (node (node (lf 10330320810210796666888) (lf 8265123225404600696878) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630403) (lf 990900776048754758) (lf 1630403) (lf 1630403)) (node (lf 16712130791) (lf 1098989367538090058) (lf 16712130791) (lf 16712130791)) (lf 107212853608476)) (node (node (lf 1826967) (lf 8265123242996786741326) (lf 1826967) (lf 1826967)) (node (lf 62128917192783) (lf 7748515291257270468616) (lf 62128917192783) (lf 62128917192783)) (lf 8658067569) (lf 113260637421646))) (node (node (node (lf 13355786375) (lf 981863889644453904) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 1004410478438940684) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 828752495416639524) (lf 68725987057693) (lf 68725987057693)) (lf 3211601)) (node (node (lf 5436088337) (lf 783712105391308828) (lf 5436088337) (lf 5436088337)) (node (lf 12416639129) (lf 1004411579963850794) (lf 12416639129) (lf 12416639129)) (node (lf 7449960491) (lf 9002893914660080746552) (lf 7449960491) (lf 7449960491)) (lf 819744752043212816)) (node (node (lf 10537361555) (lf 981884781841825846) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 122609640030288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130805) (lf 107214061568046)) (node (node (lf 15100813469) (lf 136347495825492) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 8117315066942334484492) (lf 120410953375891) (lf 120410953375891)) (lf 3285391) (lf 117660831416406))) (node (node (node (lf 1138699) (lf 6862891440528599253016) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 1004393986301149204) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 9002920925262728740900) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 12013723795) (lf 8265069172313467502620) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 1004411580903374904) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990771) (lf 134148203872316) (lf 1990771) (lf 1990771)) (lf 89619862257680)) (node (node (lf 51131384569869) (lf 927847081992372288) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081278475) (lf 6789032397843495747592) (lf 50033081278475) (lf 50033081278475)) (lf 16846119099) (lf 878307492936286266)) (node (node (lf 1368103) (lf 1117015861212676192) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 7231862348601457147924) (lf 64327672045589) (lf 64327672045589)) (lf 3490073) (lf 6420151563962208682000)))) (node (node (node (node (lf 1204363) (lf 7084333429808762830864) (lf 1204363) (lf 1204363)) (node (lf 466981) (lf 882780300131205128) (lf 466981) (lf 466981)) (node (lf 2039961) (lf 7305793440084505690132) (lf 2039961) (lf 2039961)) (lf 3424567)) (node (node (lf 10537279629) (lf 8265006119719660945432) (lf 10537279629) (lf 10537279629)) (node (lf 134152768077988) (lf 1004411579561197604) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990819) (lf 8117450189224807006246) (lf 1990819) (lf 1990819)) (lf 3277173)) (node (node (lf 5838921751) (lf 7084387489496965791790) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 945863680263340100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727597867093) (lf 9002956971651933814852) (lf 68727597867093) (lf 68727597867093)) (lf 819744752848519196)) (node (node (lf 778263) (lf 1116998269026631744) (lf 778263) (lf 778263)) (node (lf 61028331806795) (lf 8560036922513145774088) (lf 61028331806795) (lf 61028331806795)) (lf 2056439) (lf 107215269625920))) (node (node (node (lf 10000375941) (lf 8265006115321614434320) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 1099000913752653832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675162) (lf 9002956945263654748180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293509)) (node (node (lf 13892722831) (lf 8265123213309972791320) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 122606687060006) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 9003001993354556440618) (lf 16040911047) (lf 16040911047)) (lf 3539325)) (node (node (lf 10330428900450345582600) (lf 7084387493895012302902) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1459221260487139394) (lf 1098987168514752575) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781975) (lf 990907372917112912) (lf 16577781975) (lf 16577781975)) (lf 878301994572759086)) (node (node (lf 2214830105) (lf 113258020077646) (lf 2214830105) (lf 2214830105)) (node (lf 1513271053890756686) (lf 1044909887320621064) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8658034785) (lf 119859854393428))) (node (node (node (lf 13355901063) (lf 79173159387152) (lf 13355901063) (lf 13355901063)) (node (lf 532527) (lf 909804096918732812) (lf 532527) (lf 532527)) (node (lf 14832853149) (lf 882795691481989156) (lf 14832853149) (lf 14832853149)) (lf 3227987)) (node (node (lf 87970662170764) (lf 8264979100320919928860) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711688377) (lf 1044957720505810986) (lf 16711688377) (lf 16711688377)) (node (lf 7584211023) (lf 8560235107285029503032) (lf 7584211023) (lf 7584211023)) (lf 864780748316999696)) (node (node (lf 12550627475) (lf 8265006138411358617658) (lf 12550627475) (lf 12550627475)) (node (lf 14430036103) (lf 134155384815696) (lf 14430036103) (lf 14430036103)) (lf 16712114361) (lf 107214061666350)) (node (node (lf 15101075617) (lf 981902374027870294) (lf 15101075617) (lf 15101075617)) (node (lf 981902380672499858) (lf 8117396131735627300876) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293449) (lf 119859854671962))) (node (node (node (lf 2885804043) (lf 9150287705672744402968) (lf 2885804043) (lf 2885804043)) (node (lf 16308986035) (lf 1004411578487455764) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450695200) (lf 8117513238520078680100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375457)) (node (node (lf 1220629) (lf 85769423847452) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1004423675531460664) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8255332403) (lf 1044956066809086012) (lf 8255332403) (lf 8255332403)) (lf 107212048400400)) (node (node (lf 121506572230805) (lf 927847084676726848) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698537163) (lf 666607515668217864) (lf 14698537163) (lf 14698537163)) (lf 14020102025499227619420) (lf 107214866645050)) (node (node (lf 127005338427527) (lf 122609103093823) (lf 127005338427527) (lf 127005338427527)) (node (lf 65426781003847) (lf 9002749779680795328532) (lf 65426781003847) (lf 65426781003847)) (lf 3522845) (lf 8043465042451602014224))))))
set_option maxRecDepth 524288 in
private def p20832 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c623484308c0b18d430246338c6a18ca314c6350c51188e31a86228bf318d42fc41a18d1206822fec6890bf9194e34486528c571a2433c45f78d1217da005c62b0015183e315860e8bcf18ac2f3461b8c56186a34cc69b0d3119b6355866c8d3f1ae435b46758d7219d2332c6b90cc91a36361868c8bb71b0c2ed46738d8619ca312c6c30c491a5634a869e8cb31a8c32c45e38d46178a32bc6b30cad125635884948b9f1ac42e7465d8d6219722c9c6cb0b251a4e36285928d231b242c9468f8d8e164a346c6c10b25136e34984da892b1a3424a46098d221252303c68f0929068630381a08c0b18240d046018c0a06822edc6010341002e2ed800a8ba7174c00545cf8b9e002a177c30d05dd0bc618682f0885f11a4217440588d61012203c46b080d10262358408874f11b41d3437b86620dea1bcc33106f10f4619983d09b87119c23f447d88ce11f2601c1cf1805366e0f68d9a9b4f0cec6d34d75898a35d26b6c1cd1ad908de26c82369afb076c6be43e58a260f921a3c32d068d19a6197866884af0c6412b425d863209721dac475076910ee238843a870b0ce41c243af88ea0eba1d6c47507590ece23a83b2856f0c5c15b42bb862e0aea15ec31705790c0618a830085f70c5417d42f9862a0be2104c1ed041108160f68204841707b410543df86760f7a101c1ed040510462398410856b0c5c15a42b9862e0ae2143c1f1050d08fe0f7823e86cb0cdc1b243e386760f8a191c31306450c861898320888711c4221443f88e210fa21ec471087911062388440891711bc2454dad866e370a1eec33b07b912862508dac9ac30c5c6b0464f83da193a6ebc1391bab1a0c2fac6ab0be909661018209098209626e9c255018a02f403a46038c0606826e8c10717860d126e7c6210cdf1a24337461f8d56187a6e6c23905f1372e0ad81869b9314941a2863f0d41301e0748946980330046034dc783aa0c9a6e2c5ed0d41094e2d882530379370e03084c506c9030606280c1004d0d161968344993b126400e82069807119c2e2847e87c30cec1f04c019802300c1fc8c9c98030fc41f68c009b83070c1818dbf82a205e26dec3f11a3536ee1fc83f11a3936e62df846b17f60f1c33986750d861ae433f866b08fe064c2034db78b7e11545bf81c50d1605e42ffc6350bfd2fee0aa8571078e10ba5fbcbfb18d62fdc1f58c6c8907119c2414db5838a11546d9c4670b7e11fc2a68b858d061aa635586a896ff119c0e2845508fd222e16982c9059e222a5bdc985131a0f1c4c94b7396fe2dec0ba817716e52dee5c2817116f536c625e84d296ff2dfc5bc8173176136be02a803b00e933b66218d2307de35224a3c32d006a04145e1834487c3144c1f0488f928e223a654c1590136061a603cc0719520fbc6514c97951e2da41f78b2e983b307467e83ef19d90f8607d83e097af30145eb8171192d231e463806710d936b624c801d04110bf618a82fc9b57068c0d6814c9b5300f402a80748c2b18ac30a4947859a0b1c4a348a3835606dc0a6488f911e0b044514da781ea0f8a6d2c015003a01d26d1cd991b35368601d81151b3f006403a4d9d88e611bc2104d9b80aa08221eec47108e60f726ccc4c3098216c2139c1e904e5365e0e8814c9b2b0cec07a83e097f736545fc83e717f536561fa83ef18fd19f619d83e08bbf19f42ef4d099a1234441ce8d189b2707b425e8204864b0c4c0ec832485ff0c5417f4d9182b606326c7c1d31b1b027c06f425b8632096a6c5c31303aa0c826c4c257178f13ac2514341865a0d025bbc0d301aa2dda1bec33109b20df411bc1e7010a08da31fc67d0c7d17b633e85ec978719042f7c62b0bdd2ee65e18bc707da2ee26c3c4970af135662628d589b0b16842d183590759360e18985cb03be0c926c0c5cb091535fe2e581df064d35f605e80de9af716ec18f4d6d88ce170c1de8480991b076c1934c59866e11d423983648c2f07746b640e38d62185a06ec0e3034e037240fc26304d6207a112cc59044a08646254c59991a083c62c43e581f60f92155c30f055535e601583429aef0cdc02d80c906c935d61578d589ae7009c0918283057135c60d481b901b535be34085fb8d7217ea6b6c0bd01c1081e0f682069ab307b46ac432986260ca26b5c1db01c50ec623a80c9076135a631886878d121a1a6b3c471062a15dc2d8419183b603620c7c18f034606426b2c3f91ac703a40834669896a013c1ab45f18cd21b0c2f8402f83c600ba0f9c1e303e535862a181310571192e32586b10c6d00be01781f2868f12ac01a83f9068d357e1f880eb020d35760e281a108fe1804361867e8c17041c30585eb8d2a17aa607c431034219d435c86028d4b046c297813d0aa619862fb86890d59187618781190a620ab42a9861d0d861a92327c4bd056201741044005983a0a5c6074003800a000c32740ef81e203bc0de43b189da0ec232fc31904b1194623a84ed0769193e27d82728c9311d41d846458cfa1922321c6b10c9517462e886428c231ac430845d78bae19822eac5d50c89176632786a30cbd0df61be85d90c25095618c82548bb317643284d5b825604bc0134123825a04a4013412182460484013432786260c9a6acc0610411355e31286c30d6935560d281ad0319354e0d381af031935462ce859502b60bf26a7c1cf063d) (ReplayFast.packedGroup 6 0x185618385268c130c7c03f854e8bdb03b428083d0816f02dc34841e5895a00dc1a1407f8c661aba024c2750c361822005c1e500fe012400541b18bd618f41a340458362088c02243158c0a19c472c41b1836239b430a8045044228e2022c045036239b450983150bda00ac0148a528bdb28740188a02862b06c473686150bda0e246b88a0b14720c545014a0b8c2a06c42f680291415284e1cb81b11cda364a505ca6101aa296218ac1b90b5a0ecc5118a2f145213c4069839d109d021606f84f101a6213a022c1b11b8a011430a8e6d141608bc5554045808a0c5418c81b1062e080c00b823f0c2a2b74736822f1425011602281b114ba39b42f6822f1446287450a8a1907120ba45178a29073a0212022c615164e01141cb8a68808b18540d885ed16760cbc52e8aef1cda28e40f38319062e080c022807b019e2a442f085cf01d22c045454dc5836239b46e24b018c2a08ac14a8b009b8b06c419e8d938c2a17b41b9461583620c5c18c8d9289b308fc124423789b2185411b4c07854a0a7c18a8317158303cc1434abd8236380455cc66102712ad61fc8c069567141c6ca4a5d862a0c5c18c8203040a006452e4a9180f6024a53ac66f0d211886706862094bb125c14340b788da02dc0d04a598b5a06e41d98a6914b229741ce84f1109d17b618b8319098a018410541b1836217b2522c0d30125283e01b84ad141d06c60d88a910c1b12b401b860c941f37fc0f9435389620d4a2f6cac106de17b2306c60d03e524fe283852a8c3303ec28982868bdb06c45488221141d06c6123893f156606c455e42c389f603a416182730c32038c2f6869d020a0b4429242c3858a0b0c0828dc50a4906c655c8a75148a06e40d481b106320c4c0b8831d030e234413080df10192ace49f8a75148a06a40d8831906260a2455e8187156a05c455988d104c623b2559cabd062a0c641218ab305d2097c467493f957a0a3c55a829515720c5418b8313063a39dc1218ab305d224fc1638145112539de1158a0e8c1b183431f83429b9f373c1564e7582e6041a739c4b1008e0d5a738c40b1b2939be27d85249cdb0c5c18c8e6b80aa080a734c30d0ada1a32733c1ef03da095a732c3d9082138462888e109cc715b42c24e2d804e03047164e61834e192272fc0a103a6063272ec1d906410d2e1a584c906e538fe0b38577087d1a8e2dc8e3e817702e405d802685df05442b682ee83bf077c35142ad8a66047c1564e5b88ae05ea72cc11b0a5e101a72bc2710a2e0a8a72ac2df0b920ca26f8c3071be1394e729822f04423172729cbab04462e2a2c7c6830d0a1aa434c85530b1e13d2311c6230d153946091802704f20ae2727c27d05f935f60518d7c92db0b2c4b64e4d8596046429882ac9c9704c4208488188922202724c56b1bcd391e0e5813c9c0314bc2a7496d823225b24f9c157030d25b62df866783963802331c56d0ad625b209bc3fb0cc6199c33985f9085e065c09b49bd93520ee442e485190a227cc43883b91379214642883bd077626e2428c86d076e2142722c4ed01920eca053c0a70226063a721c0c503f6096a5ffc46702362ffc2414e3789da38da720c255036a0af2313c62702f136460558d909c7f370c6b285829c7b188c2c94de78b72379a71dc0c104b538e619d8339087938de064825a9c6b0dfc2ca8599088238ce0d786488c4f17f43134df182a215b46f8817a9c63129c1a14e2f9bde160a716c23b0cbd38ae18686250bb60bbc08b8271057138a60d784408c2717b43094d8181923602713c343012638962f386409c4719041a14e2186b20eb2447c88f00e9387e6b28dc29bab07140808dd516fd37fe6ff83449c3b132403283729c0f382411c83270346069c7034e1b834e0c9a178c15105e138660ab8159004d0bc618382f09c2f05740c64e15890637566ea813e9c2714ec2d84e118a1a16c2707c59904b5383634384829c17115c2dc84809c1308e42ca859905fe06bc6f94e079be638162d082fe9c070544178c56d05e137762c2869f0c59066605681991bb9378e0ae8de29c03120c6ea813c9ae7170c6b98d6c9bff183c3204dfd836a05326d1c31f1b4604f26fdc123057537e62bb84429bef040409c4125824a0ae26fac0bd1be708e432f4df18b0a37be2ff86be9bdb02f46c74deb824a0aea6f4c055040d379e6b984809bcb15ac21840e186d603826f1c37f088135760eb8d5c9bc30d641d74ddf820205e26eec2f10466197a6edc0bf01bd376605e865e9b9b07742454db9857e04f26d1c5f70c6136260a9856b078e10ba6c0c4ed0cbd175e2eb863c9af715ac2174d798d3e1a4a6b9c5851acb1a7c3404d5d88c2122a30ac6150c11353e346867e97ff176c33f4bfb83aa0ca2447c05100a606f2445c1a10d21207e00b80748d9712ac6e446c988ae370a363c10117fd094e18c82528d8b0c5c6b946c388ce357212cc1ed04b11b062978db88d730c646c446b783da368a23fc5bf08fd1876165861c8d670c546e6437d88d22fea042c08506f91ac6445888e8d5709b440f46a388de360234dc30b1af51a261968d788cf300d46b2423583ce08d2240c46709010d4e197835286af0cbc1ab42ad861e0ab213ac1e904e918d61858d4e863f0c2c18f4343865a0d0a19fc32d067d0f3e19983ce86ab0cbc1aa43cd86660f321e9c33307a5)) (q (ReplayFast.packedGroup 6 0x303a1bbc4730892271a1a8c33306ed02d61a286370796086459e800b14462d94199847108ea1e845ae83510b9e01dc05a800b14462d94211807d16da0e6453643518016288c5b2847508e626841ff83c901c2046c3d081cb06662804232804b06a21254216860503421a2c33d84310846370c2dc89aa886315bc5008465169e10c445e847915be135c348442d884e10b45b644b589fe2d3a027c04f096a0d5210cc00b08de11cc07081330842157c581847504310f2e005846f08e6038409984210abe2c0c5118b65066611c423a89c9138626943e083cb06ee2cf410ccdad06d62b3c10c8a3c8bdb0a6c546437788e211d41a785cf00ee0ddc05ac385169d002e0058b2b072e002c595836f016917962388475073a108c47a40b580162cac05a8389169d02d62f2800b016a2caa2f2c00b1656179451e8a6d037606ac23a8b5d01b6034442345e596e2179454683f715562db22f2cb71037606ac52c8b6507d22db41ca836706de29b45ae80db167a28f40688103073a0e1c5a7410388e611c423a8849078e212a005cb710206002c01a8037151a2ab43058295160510b6216838d169d13fe45e8ade865b072c2df8dc3170a154a005c0e10266002c0b7c5451b39002e5b8800b09f21b2a005c16f16e212ac1a2863d0d2a18dc071864101c22804239846508e22d9419d83e515e2297427d85ef09560cb433c80e90a4e14940df815309fe09d41398451085e0c1c08c86770cf6187c31486051c9a002c701416f96e212ac1a2863d0d2a19042f7863701c60cb40708a0108e611c42f28b6506760f9457881e909f617b45b68a59151a19e40748525037e05bc139860108ae149a300c46f08e61194238847513ba26dc08f8e59016619b430045ed96e219042f7847308e20cec1f28af108de29642318a8d02d619e22f2cb7109560d1431b865d09f217b41e88af101d61794305c0e10266166c2d382bf0ace36722f2ca8d05162c0a0d8c11b039616e46eb8dc2821318dc19f410387f20fb44648a8c81c3040c536847308e203845b28a5907be288c54680e516e20e645b683f7072e277c59540e1820629b41cc8b6d020629b44598b4f084603841f38397165503864598b4f037611bc0d5847108ea27244d18b5d073a0ee459e80e110ad040e4598b4f036204245b68103165600c45118b65084617941f38a8d14462d941a086370cba0a4c2f68af0820704245b6808f11662d3c08181bb035611c423a8b5d14462d9421185e5151a05141b38a3d01b62cf42f5c0d1073a212a2f2c08f035606cc23880ff02e6062421183eb11f5042653085eb151a00b4237847108c617740b587fb021106c62f28b6d036217ae4d8810283632dc4546802d03622d9430585eb0c7a29a2305c02d0c162c4a0d8caab08e611c41ef80e5072604140d88b2a95570fe45304a69868e29861c98b2a8bcb2dc44598b4f00fa29a45558a8d02e6025c2f285eb14c129a60168031151a29a45954aab94d222cc2228a8b811e0e6a534c8b316e229645b283e9169e108c2388475134602d605a8b5c94c300b40b983f70211297652c8a8c916711cc23888b316ca11d41c2801f07bd22ce459839114d9240e23784711206273c22589d4936311bc23889b0917b11c423a808b070922ce238847507120e345ae838516562db403b803107ce0d043ffc6410bce29123fdc5eb0c7a0d022f1c0d11021040e2f181bb035611c40818b6514ba29b44598b4f0ff62cf41b58b5d01b628f406887ff078e1ff2459c38d11651fee2f1810316ca1fec455c39d16b91fee238847511560f1c45345e981a20e743fd410382062974536410388e20f7423a847307be007c1c28b4f0662125c00c8c59167a2964546850716e20f8457881e901ca11bc459846302d600b403e81030bd217ac2e7863d008e0d1c45e8a3c94bb0e6445948c994b22d9205ac39d06ce2cf2059c0b3016a173a461c567084122de2398471145122ce5b6846f11662db4237847114b9220644088b7117e115c46148b788961144464489d88e222dc44e8897060a230a52ec8bf1186114c45848b788de22ce45b88c9089a22ca45bc449088e22da4efc4ab128d22f61b78b2a8bc7178c45e49c585362ab24d8c10f08c5178e5ae846f08e611d42f189c5135e27941dd80a310c1178e239847514ba29844d889df0772218a2eec3f907de2dc45118b64812301a404885e30bb9277e0dd81ab13bd29860dd8473035611d41db83bd13be212252ec1bb08de11cc0d58475135e27941dd886113bf01cc06d49c596ba27141cc8b6c938b277c2398447138a11cc23a83b71341277e237847308e211d44ee89df076e26b245ec47508e622a423788bb117a0edc5ae4a5988e611c451c461b8c3629b2529c3ed14c5288e28383dc8c372944253822d149a186c5114a3981ea0f7a517c5ef020d186e14a8297051229045388a4b006a0fe427d80e9068a18dc320863d01c617bc30d4a2986760f92511c223148528764818893889223ea350c57702ce0bfa31fc309060e224a001c4ab0d3a1a84071863f00060d1227fc4ff0ada09d2171c1d905c60ca250cc46708a6147c23f8b850a9d220643d888110f9285608385eb0bc9182e0b88d5e83e705c430581f2942704cc2104a0b82ba110a501c4b1008e0d52357c5431c9519c611e816305f1186e34a82750cf2) (q (ReplayFast.packedGroup 6 0x11d401488bd071a0e241c280770206039456d8ad51c62025c5694103811e002c0dd846f035606cc2388031164a2c7406f80d309e2219c435818d08962062072c47108ea0e1403b8389071a002c0728b5b163a38c458580978c82179c04b40e587120e34005810301ca38c2081c08f035606cc5928b05031a05dc069808f001606ec0d580df09e2206204bc177012d039632085e7010b034c548406993e2112c4fa40298052013e111800a805300a4034804f006229641c98b210016023c0dd81ab163a037c278808481c30dbc50640b396420dbc519408581a611cc23880b2809f00a40348393001602142528a59009e2c6c5908a9d06ee0cc427c8b0504862b540f3823705d20d5a027c04f0016129452c8aa715460fb403e83450ffe2a92027c00b094a16ac2d181bb0b3606ac0d98243064e197c17f810301c2013c1a280e50c82179c04980d31615013e00584a514b2023c0dd81ab07da2d1c5198343028a0dac06f8b570c6e36a459a85d115960e7402740e58016129452c83450c8218f42f386950126039406984f916ad040e03e807b15b1039604980970c2a149c184896104ce247a042c02900d2002c08180e5010a2d52072c0e502070e4c54e829b165d039603e800b094e02145af87ff06850216253834f0109038625380cf1c4d02ce42d8867078e218a042c46f08e2118c0b5809700fa02ca041c4b309622a4c6d68a9e80d32a0c0348a85073a2a14047800b037606ac23a808480d3002c23a847301c900a6005847308ea03840348a89150600a404180e594fe36b41b58a77043a2822041ca8f151229f41f984a500620d1431b864300fa023c0d581b30312020c1bd839d1509020e03c83f3094a00c41a2863d0d2a18dc2e8833113f611cc2328471084610a4543833b07ca29e40f484fb1cde151c2a4849509aa0dd4348866f01061014203804d06a9020e237847308ea26bc22588f280f311cc23a84b3096229dc6d68a7e8053002c0148a8708462a1404781bb035611c423a836706de29fc50480db0bd500a619a807d066211cc23883e514f20f741ef81e9092e039400c836f18b2282453f8a8500520e7402385d30baa280a034c0e1011e06ec23781ab08e211d40418a8b14b201a41b3836f01b601e45ab8b3514660e740688847109a111c425407981c2020c545806900f20fa45af808f037606ac1b3836f1682036c51f839d01a2040a03cc0e101062a2c034842300f2023c0dd859b08de06ac2d3847108ea27344e489a30ace051c458836f01b6215c1dc8067146101e604180e1151601a42a28a59011e002c0dd846f08e606ac23884750842051c0a2836701b601e45b48a3f16be2d0421185ea80f311c423a854b15fa2bec57b83e908460e744d1406980162d5403480790666152c57c838f828e367203ccb5514b22d1c1f489ff011e06ec2cd846f08e606ac23285a708e211d42b3814716860d9c1b78b33145a036c06888470ffa216442b88550746046c2b7842707fe01e2199cb5514b22d1c1f4808f037611bc23981ab08ea10844e98b43028a036c4de406994b22d1c5aa84f9001612941f48333071e0f2430386450bbe2d0c4ff808f037611bc23981ab08ca11c41b78367145a036c599802901a221540238a0308020ffc1d1806910b2215c213842500f10f260f181e915460a3c574438f88e611d425984b1158e36b4599437788e611d425984b1158636b458b4357851e2b921a8c47308ea2b446d68b40810729645b08b4b011e06ec0d5847506a22c945ad836f06ce036c0414351811e0cf41cd40e181c22a2a1a7c5e71c4503860478a23037611bc23981ab08ca11d41b7836701b60d3c4ff8b4716962d0c5168b3301c20344213842506a22164423885508f211ec1d083a307fe1004445435188de11cc1e3844710c10d3e04781bb03560dbc06d8367144611d41a78b6116b6020e51b808316710d3e04781bb03560dbc06d8367144611bc23a80e108462d5c5198b3501a20e7442384471099038604781ab03660d3c0c680e0869f11bc238834f1392115c4e7434f88de11c410cc45508b227ba070c46f08e223ec05ac90908a62432017c4a9005d02ce14d8aa281030d04517864080f3072c30283508017002c03c8b2b14462d940dd81ab08ea0dbc1b38a3d16ba2cf40408b6d072a0e1c53680db169e020e068839d0206211a040c07916560e5c222807916562d74005836f147a2c4c5118b65037611cc0d581b308e229b40c680db01a205dc4098815078e204203cc0790c1a2ab203cc00b00f217742f640798016020403c8035006e27145464081801612b4556829701c206dc2cd81ab0b4e2c0c04082b906520b1c166894081030a4400540798016288c5b2807901d603b4546829315e101e61a286370796086459e800b08de11cc07081330842157c32e8a2316ca0ccc2388475016a268c3de89c107a202cc1a784fd0b9e01e41ab8081010612d21abc00b14462d94238847313820ffc070811b08ea268c0e58a0108ca18145ae8351874211e42c9407981c211c423989c10236072c500859b035611945b680790c0a1a2c6018329130101e603c808314da0e3c5a740b5868a18dc10c8b3d0016288c5b280b5085a0f2c45580e1039619742e8800b14462d941998a0108ca2d3c45e8adf03ce02cc1a883cf09220d5c1bb84fd009a) (ReplayFast.packedGroup 6 0xddc2f24033820e12a411480331446089c1b78b21160a295c07581f2844f28cc07583ce820f06ac0d980ff030e06ec54e8a9914860dbc0b88a0d01b6178c55240e1844e08c40708a9c805f13242538351005e0de411381071532290c014802d02e202cc0758dd0820f129c2648077016600d407583450c6e190407185ef07960a44571810714950f2e0758501128e0b1c1394379805e13241bc83ca879f286c0f98a06879700bc1a884a709922934014802d016603ac1a286410bde2bcc083c171020d00be1a884a7144613245318029005a02cc1a286410c1e0f2c57e802f052e2a9a1e5c4c9005200b425380b3068a19042f78227154e0a445868aed02e2358a1a8c22d06a2288c57e829704462a9a1a8c4c906a20de611b809701d6132411b8097006a129c05983450c8217bc2af846f08e6284c0824377955205d454c4351845a078e0b785af037606dc2d3822f0446285c0f18a968697269c4e883b910b5078e02a829104820dda0b7c4c9069600a403b8097148e2a4c52c8acb02de0d4456883ed07d20f2c561416f89920d2c04b8029148e01dc5498a59159612a41bc8ad103c613e4099839715860f3c0b78dc886f313241a5809700ee2a4c1a8c23706f1078e264834b012e01dc54984a903c6020c197807906a20de61138aba86a329645658ad109f2168c23981b308e211d415f8147115e367445888a70a8a0a2c16c8525157e2adc17e888d0d3a225415684950ae20ba430f837509c6136a1a5c0b307ca2b0c26483cf094e0d1432085ef07fe11bc238810702d60d2c2318acc869702cc04183e5158613241e784a7068a18dc32e864306a22b2c1ff8401158e108c1e8849306960de2200c0b307ca132456183cf094e0d1432085ef07220ffc73a8a4687cb0d4456580b3010611c423a836f15920f94563839d1346108c1c98acc87cb2b2450880ff037606ac0d9838707162b340c48a4701b605cc2f14351816603fc04181b708e6169c238847509920cec1e283e5057a1004561836f1592288c1ef8351003e0afc1c28ac7073a26844a58533023e373c203440188e60ffc059846f0992129c1e78a2307ba2b4427b8dc9128e151450943ff88e611c407580e9159628a455b43cf806a00dc03b8a9287970e54566434b873a2b22198c46f08e6157c0a584208167088c05984c906960cc407f846f08e611c41e583ff07f2325c1e78ad087ff11bc239847115862c841e7c3df07ba006424b8400879703fc0db84730b4e11c41e78ac307962c821e7c0ff036e11cc2d3847107f2325c56883cb86760f941ee83510572125c6cd4331869603fc2d581b70366169c5118aa7159607ac14b83cb007a015419843cb95fa08c4519434b816603fc04183ef07e22a745618b2f06960f260f583c50b5606dc0d985a7007a015414b833185220ae407e84a11c5a080a059c36f01660e4c1e4833107d62a9c1148a328793288c19883f7156208a451f4331955208a451b40b38662288c19e80ff035606cc14b88a30746062c0598aff046228da059c46f08e20fac44080b3026a2bf21d1c46f035606cc238839506af061c231433181fe13241ab83a307e20e4c5b08acd07ba0cc41a8c59b08de11cc2d3835087470e4c5b7435781fe166c23784730b4e0fdc1f58ad116d20f7424b840506a3228c4614331892e1012041c083045e0f2a041c36b0106088c54f8297045a0d5a041c36b06620d4425284c900ee08b41ab8289010613ec074836f160e2c5c01a83f9074618dc1a243a381c609d4174824315ad0dde15c8258810711cc23a83c880f312c425983cf06ee0dbc1e580790452020a03cc4b1096612bc1e7837706ce2b1403c840507fe0e8a202c46f08e611c41ef80190803082416b82d908410ffe1ff83c5079e0ddc0f5833500f212bc2d185a70512145425143ff879e0ddc25884b300f20dbc1e58229052e020a1e7c4b109660ffc1e783f907de0d4451183a2879f0ffc25884b300f212342398475079e0d442af84051b5a10041468ab6880b0ffc2468079096212cc1e783510abe10041468ae6880311bc23980e91426251a1e7c3ff006a123424883ce87ff12c42598079091a12442648077012e020c52c8237006e0e8c1a883ed079f132c6e443c995ce36b455b4079896612c41ab807907fd0e8e2398475159636b459a4079879e22dc25984b106ae1234248836b166a0f2403c840508020e8c1a8854b06de37241bb43a3879e12c4259835705220e8a200c3ef0801101601a840186de0dda1e7c4b309620d5c1e48079079e2b140db85a7057212bc6cd84b309620d5c1ffc23107950f3e259848d095e11cc23884751b5a31641b58ab714220d9c00c80e9026a0ddc4a383ef07be2b2a1e5c47308ea289c6d68a10879312cc2588357099203fc03b83a3844e020a1abc47308ea2bdc6d68aba866736b412d433184462a7a041c47308ea020a11bc55f071d040e30d8a56812f01dc0278a7280ef025c1cc8076812f00a45208295012d03960a28d9c812f2934116800a80d301a448b4077805201dc1238a4080ef090c03b80e5020606cc2d182ff0016166c2d3829b051e0a542b38397149229445388a4b012e2932081c39714cd03960d985a305fe002c2cd85a715aa2c94582829b051e0a54597856715ca2bd404bc57d05d2152c4ba4077848e186a014c00b08e2)))) (q (q (ReplayFast.packedGroup 6 0x29fe1f683f914fa084461e4a7d87da0fe45fc495984be09ac49844cb8a62133c265494392860b04167895894f302f406c4a7789820812517ca2f04be09ac49c44b38b8612cc2404a6d8d5e1082258c4c10961065e0808196932f102c07e4943932e0b244a147a187e60f9c5e2470f87e6283a27ac70f0f4213d2534c4ab190d298e62a83f917e52986131826b0e8529766088c1507da304a4a3c0eb07de251a4bac2a512ea0a7a52bc2a5055e0a8a103c4c1040d294e01586ca94a329441fc83ef19c1294666b83f119a529265248b8117060fb45c34a4994920fe41f78bc494932eec1f88bb6947b10442104a37807e277a518c3c7020230d2517c99504c6249a3a2ca2f0f36098c3a24a2f84d6097c3ab4a11806a0fe4365489f8a26284243ec87d113d273616588fa913f273444f4a2d98760fb4613497581e604524b8c37f075d21f64e681c9038621f246fc971060a0c2446f497192e20c0c48947fb8ada05443fd858491c7028c0f945ad81ea1452044c089060a0c24471408992320c0c4ba40878b5a16ac11f8089010e06f2514c51f08a61a8a513cbdd019e2ea250ece2b0cfd20d622c8dde8d9316d4364480b901620341838834935726ac1784a1b86b21042405c3050612202a50cc1c9037e2032474c44911d1284607d83e29407043c6cb436386c6018a500c10d030d204e2d085a510251ef622b87bc93ff09dc33844d782b6135c17e49fb83ba376a044c089047d279e475895f060e26624efc0f5022912fe25f8364855b11ac15649cf817e0eba2d1c5c10b4525061408940939b073c0e281cb10f1271e4ce88ed060e258244fc89f037e23aa4e2c0a301b9007e00f8114937b045407a844293030b2c4c048b1820211642dc88b091eb069447a49b185a218ba4d5cd571cc5268e22581530d8517ce19d8e3f0fbd119622b85f308c926062da81bf0202147c47d496d837e37da4a9c56b1af125060d281a30b42169428a829901f9135613f84d4923f0cdc19a8da506e524360f781ed03e23902484c2211899161e16b85868d370f5428a4197837e065c18f462f8202072418484590d36065e31786310bea17f40cb48fb823214c435b412d85720adc096820691eb06d406f447b839611ea464c1010d6d230e13b82fc916707b40f882b6916306fc6e186830d0217d42fd8197832e04e2457ce690ada0c1c455c6b50b05229e235842d0ad6228e33a8692896f12dc269489d89d2128a44ac27f05f922362da851f0a9d220601f811490ab07c419d85130945212e13d82b8902b116c21d458784f6049204cc1cb0d3a02643414555839604046eb8b7e8aa307bc0f684b4879f15542c3855086f30de41e747c18f8224b20fcc1f91801204e22187ff835a10423fdcdef02f11f06495851f12491ef670f8e628f43088c1068b9e8e231c443d042ad8ada0ab23d0cc7b041a3292388c223042e3132387c22f042a088462846c5878e350235bcab90a9d1a762df84828d330f14208469784ee3582342cd45044631f233dc11f080d026608c85f50d5204f411780988cef019c4b645f39ade370a2c5c5b50be617dc34f86ad0b02162c2a7464580ae0eba156c30f0a6638f415646358b72114c6e1462d88ae0c242774621876e072c30544cb8b7a132a30dc1190ccd185630a822f04462e3a155c1190555185663d8221177d183e2df81cb0c4239322a9c5310596154a305c5c30966120a303c16702be0f8a300c13d0cc2153a098c131057517be0e183090d3504fe33a862c8277155435685f7027e064c09d4197832e05e22f6cdad1aee09522f5c44308c51796116821318a117762e085dc8bc7178c5d58217172d178e11782151921177e1158213171117760e48da28ba7014c20845af80c2081a27acb89042e2e4a02ec05d09e901fe03f831e8b470c7c03f85528adf046c08c89528a9330a41bb8c448a8f14c408c888a8a032ff410b8bf089ff015402982bc89fb16fc0e5848289eb0ac410444ef980635a420044db83b60ca204cc5310aa5025604c80010129135e145818689ab056c17e44cb89ea154c3548696896b02f412a44b38d0a1a6427a44b184a213ba257c1d3030d038607480e08953399c716449383963852248c1cb17fd123624e86c488ff00c41a1447b8b6a286223cc4491c9111960e28e5a886339b435b442d889e3622214c46708fd109e29d8e6485df0c1c1774425838a382a202c45f1bc510062e2863487ff03fc03b43e5834606bc06f43d198a62fc41fc8c4a879f394c10f822d17250f2e255834487030e0406183ae879312dc25c85b0874f115c6b942ab8a620aaa1d1c45f07c50e2e02d81bc86f308ac729437787e60fe462043518e1e1c4425142e388ce11ac4f3427388b60dfc71a848b0346069c22085a10c9108de05883bb09be0e9a118c5090a55089e2e482e283e7077406f41e390920edc431416f94a6295a083c5bf1c01038627d82728067088c54e402f805e288c0b784c9006601dc14d80b301c22c841e4822f1441038614d84c900ee168c0db859b035606cc2d3836f052e0a4419488a305720bf41d1818b01c208c450d8a37113a05d416388da81c311bc2388af315fe05d404bca1d11f900ce01780e1006613240148097046e078c5264033805e288c04181ab036603fc059803304462a74553838b072a2a8c5528aa90316) (q (ReplayFast.packedGroup 6 0x16340cd81950b12160c35e85fd06fe05ec32480bf01a621821eac3ab08ce0d9423582e30f9e1f4423489dd07aa0002202c40513b90f361b283ab05c600042358467079a241c3e787d108d227741eac529113a1f3c3e8837f080a0eb41ad8352879b11ac23387cf0fa211a44ee85170b1a066c0ca85890a5227a444e83cd060e0f544b543ab86ca0eaa1eac5351acd0eae234846b083609cc4f0436587560d94209846908ce105c4f6436588ce11a41b283ab08260d6405f88650832000428b859108d206540cf858908ce22fc1ea89550596035430043d58a2e1abc44f8d61057e019c30043ab87560dfc71043ab882e16941b281b50756104449f800086cb0d941ac897087a7127c29543cd88b238bc41a43a982fe04521b2c46908ce104c1ac8e45126e098c4f540ed88d211ac58c8b1f14aa03b41e985d90cb505860b08026868b06bc1d4844284cb377418f400188da11a42358467068a0d9400089dd136e0ec449b83cd08160eb41d78599034e27ac132832713210f361a2836508da11a42338001136e11ac4ee8adf03cb0eb41d785a5005706d42084001868a00040f284a5079a00ac1d683af0b4206bc22143cd894a0d141e683d507590f361e6800103ca0da41b3836b165228ec25583f308662daa1eac4a5079a0d941a2800103ca11ac23383d513d2148c31d836906ce2ca42b983f316d518ee235846713ca0ec449a89cf04ce21821eac33b07aa105c44e87e50a3e1fa22ebc3ad075e168471445d5887610f42d08e32894b0f341b281e508da11ac23389af1376147c25245af82ce37e21e6c365068a0f34236846908ce26943e189c90f8a0d641b0881307aa22721e6c36508d6119c4e143658836104c0f2846908d60f3420981e504e611b423583648ae700040f2836906d600ac594843314750d861d6864908160d840d7835308850f0640983ac86a715cc251434588da11ac233835306fe0f044d78345083626ca1a2c35306fe11ac1e0846d03ca2684235846d06890f061e0835306fe11b42338413094b105c4dc43c186a60dfc0f2841308da119c4d2851f13750d4e1a983c087bf02fc1d943c188d611a40f283c1079b278402d846908d6147c4f143c188d2119c235841b13b90d964d089b3068b147c4da402b86ce0dac1b48a3b16522d8c01584ab06890d4e0f2846908ce104c4e4841713da147c4f740238026008c08a401f801e007a047c4b90a76128a02dc46908d62702000c63b00b600041238a6a80030e44000405b8c76016c1a9800183ca000404781e486a7295458c865b0c9a175432b85af143e0dac54d405b8c760794252846d08ce016c1a98acf067d0d4e0f2863b00b611b42358a550c8e2c541b58a1f0b5e195432e83cd163e102c34485d680b70e343258b2307d22c7c1fb8a7b01ea2954236846b08ce034c1e086550ba20d4c58a840b1ce20f7c24b837f06d621244d781dd01b6016c1b2464b894a0fcc5328031068618dc31c85d10cae0d4c32c836b166d18ee1cb83890c9619542e886430c76196c387463b86de11ac31d8a2a8c970dbc325864d0baa1c3c2d7836706a62892387c36f08d62814739836714b5192e1b7864a8cb329942d78a348c97192c2d7865b1455192e236846715ae281231dce7306ce2cc22d7c46d08ce03441e04001894a11b42338ad508da11a4233800106f629bc32643c38062196c3258342811f12940478a5f00620f0c31d8342811f091c047870f1541023e252808f048e2a8401b8229068a283c1fc8a5f16922d1451585af1501191e1a986470cb20f0e236846709e2034c1e14adf88da11a4235846713ba0d644db4add8032045254dc353162929ae1118a9a8d130dfc4d0465b88da11a432d443388da11a42198b4d0d1218dc321837b00fa0e6453545d788d211ac23389c1082627221a2c3ed068a175c1e6c46908d613e41e645af828a16ba56bc0d507810d4e236846b06a52b561a18acf8c7229be32b8ad48cb701f41bd41e583ca2cb432d8b53159e1954236846707820e5c0698a6e95ab13c41df4acf88da11a4321837b00fa0e5c5374aaf81ea009a4d6c4131359196e0f283891659079632d8aaf08da119c0f28acf0c72195c13683c0959f11b42338ace8cb7196c1238a6e8cb7034c018846d08ce0f0432d85e704862a44570462782a2189c17846a5838e019c352450b8a1e142c2d84ad387d231aa568c3ed18fd2b3e0f283bf0c77196431d4acd8a0a140c2d84acb8ad611342bf4ac9821a044c06045f1820204e42f884068a6b14dc29a84a2958f172416f8bfa958b0b740ee85cb0651136e2e484da8907170c0e683bd09052b0e1f383f31a952afe73380270182015412d4abb895e36ec2a44ab9841a087c6484ab783da0972541c10f031d12be5418d24813f069c0d7809f095e280408980ba955b0b7c1914aab8156063a017c02f00152a66472895b060e25fa4f3c305122d237e46f89e6952709445434a378b8616e44ce4a1991d6266422889909097084c1168c988d83111c3604163847a058a2d7c185146d161e0e38a188a8714f442542ab85960aaa26ac53d0b0d109e2ba84d48263150c09841e9898a16ba095c12b084d01260f480488ba7015c2e94a8f91ea0aea546c7d50fba0f1c3e44a7f94fe2a0a545cc9518c2084467a4a8780aa081a541cd4b07de31120b1c16305fd) (ReplayFast.packedGroup 6 0xf0637c81df0782089c36743c188361bd408c82c7044e17242e18dc70d9e1b442aa86e883bf0f0437d86f9099e18040ef86f48c031ba424e8335067618046a38d2107da14ac6a6460188aa111c36889070de1112e370860108951f9e3f987e70b861fb23f9c5bd0b7e1f8a352c7e70fc61c543e884cf0d49151e3f8878f0f721f7c3f987190eea137c2de830d02aa11b40588571038e151a300c0ab1b8e16640ea8321003a12646a9860104b5112e370897103be25cc455826d089525a64b487ea88971f8c22587dc91571b8445581df124a262c19a8d15048e26963068c78934309b43c5499184da1f8a4c5c9890fc60eec3d8498987720ef43da497b8d561c024bcc7210d5e1cba4b9c26d0e6d25c619c833b1c7210ec0d1896b8b2a0c9a3fec3070ff925a622587de92cb259422884570fb1259639a84490e6525664ac845908ae1f124acc72d08a61cd24aaccfb19fe0f9c67549518472092222ec45d120d1b863cd826d0dc124de1838e62926b0cd419b8373083e0f02494c45f120d24962768337067203241da490782ba38e2482c72d11e702ac45548e3866e0cec08c811b0d9119460648650919335446e348ab866a0ce41cd46c98ed21abc3dd42db85b60c8a216c56b085a16d428f86731155188e0e586c90c460aaa45ecd591c6d22ee116831d18c922e645c8c81045a316a45cc223043e337a45ac305145122b618389aa886f10dc0b445e598ca085c62443e38a160f8a2f0c457038a379a247c48f0bca178232dc8ad041a196a456cbd904462f3a454c2870539225608c82cb1c8d221632e832690c306940da8e0f064d21260088074908b09b413587f8907b118c1ea483584d620f2316c8ff130a274431689d890530a5412447fd8b72115c4d547e9938e1fa4470830912e51fa618189e68fcb069c2cc865e8f9f200413488a08f87069c32f470f8e1e09b413588428e1f21c4134899a8dbf216c13489848d6f034c0b880948d570b7472e469d92b224941318984810b00c404246898d12312c10b8c6e8d13088c1068ca08ceb12ac55a465b842e2f4a32cc6ab0cb61962335c79904da1b7a32ec1a704b5196e130825f10811966414826912511956118829c8c2300f403a45e1891e311c10b8c5c891f088c55c4343842e323a049c03100f6024c2f085e70c22190411a848f068519360f48d591b0235846d6464b817a096a324c1cd0d39191e68083f919d118ee135826d10891896055818c8c1311cc709460185aa08222ecce11050d175605e88e28b9f00ec55745cb861e046430245918a7a09ec15e458d8b922ab2291c8b50a4609b43fe4589877210922b9c5751129148e45a8d7d04c62212266c2d5064112965e583ef17b510ce5288a5c880b169454382ba87ab0e141cd43cd87a60a7a1e1c4a714d10d3e018834f01290f0624c84d286cb126c269436183de2ada1a2c53905710d0670c818683130d94554834107fe01dc0058b5b037606ac0d984f1048e037c53381891622034c0b8881886830db45928b5b06ca2aa41a2824714ce034c01883611c4a0d020f3c1e700f6173a1a2c36515520d145b7829b14462a241f78b6086cb013c306836d16490d860498a9100fa2b6c45e8b4a868b0fe41f68a8914b22d82192c325181a0fb4605432587f20fbc664419f88ae07143514195889a0df20c5c1a50651059633a866a80b70c6427585b0800311b4000805b08d2059423589ac813f027c6c7400182ca016c00085170b2211b40ca819f0b1211ac22d81df0826106c20e89a112f226cc45482d111921adc47980ff03ae05740c5416588ce11b402d832511ee0d14000416182ca05821a2c46b08ce11b44d785170b2206540cf8589082e10644d289b9115a040416986b6864b016c236846908ce26dc22f80ab0002016c236846908ce26dc1928965031e15dc0ae829305f90c96233846d00b611a44db815d031a397c0ea884d12f626ec18280d3149d03b614882fc80b703b402d80010ab614aa015c02b08410b8e0ed832081db016c2cc85970002145c284850705c60c942e385cb0056165c2c88469032a162423589e3131227841a2860908d611a44c482bf01da0b140928950868b11a42358309060a24146a88968864b0b8c000850700b616642cb846908d6119c4ee802b86b200aa171c0010a0e016c2cc859506fe02fe1d683450c9100ae01583b280b7000417183250a0e016c1ac81e480b7016c05f846908ce0dfc4e4432585c6016c05f8467064a0d943e1889d06fe0d821b2c33b06720cdc1e0432580b611a405f846713910b8e02d846b08ce02fc4e1405b882602fc139805a81db11a4235898905a222e205fc0ed1aba03b41b282e301da09cc05f80ed06ca11a423589e3064a262420e88b9130225441d5c2d51b050c964d8841d11710b8e234846b04e62412076c0bf0a8a0d9400080ed08d6119c23489dd06fe24fc2ea40ed86ca11ac23389e908d2277405f85450002145c2c8858d032a1624222852b0afe13dc28386bb0d6a1aa431282e3120e0dfc1c983990b5e25ac1838df10ff60bbc4f280ed07de15345a284cd07850b8e282846908ce11ac202419b82ce15dc17e40bf875611ac1b2846707aa241c1e688bb05c60b844f480bf06120c944c540bf86ca0eac171846708d60f54483800113d211643e885290f9e227423489dd0a2e))) (q (ReplayFast.packedGroup 6 0x11ac3ef84e10b821f5a058c07b0fe211b43ad830d00f61f2c0828791066e0cec26f85930d2217e431580b10dfe1ddc22d87df06fa1f5c35784150eea1c64165879712d902c6236875b00f61e4418684df02a20704058888b0f2e107438c410586720cec222844f08aa1f7c08287ea80f705ac19c833b00f611144ac845108b21efc082ce390876039e0d18595091501ee2fe86a50e1a01ec0e281c303821f142258ac50dd101ee35286d50dea17f43d286c9060e1d6c2da856d02a20c34349874b019a0b0c26e84e301ce18a403d81990c09039e3ad85b50d7e24da03dc30702a217fc314817b0f3e0bc403d802d01ce08d4309810485870c1c2da856d02a20c342c988af0bfe18cc314851d02f61e7c2f782c305dd1a4e2b6830d09ce1a4c34f89368dab17f449284650e961ba413387c88d4b17f436483070eb616d42b68151061a06fc47186a50e961b543d286c308ca02bc37446c3866e0ce419d86c30f8a09cc0f283ad08d6137444546d588da02da352c8e3037e1d6c49280cd0f4a0b4427787e708da1f1431881a10baa1a922fec3070eb605ac24e852b004a0cd400a833b0a3e17f408a8c1c8bfb1274295875b0bfa0cd4183851f067630722fec56d0eb616d4183851f0b061af42fe80ff1b82199a2e0c8a306f9065e2e082d1032d1b263ad833706761b2233dc3c70cf51b2629785310d9106762b88469061a1d6c19b833906761ba436084470dda067429886d50d1a19fc30083b703ca1b9236ac4df09c21b9449286d48eaf137c27387568d470cdc19d852f0a621a8a3adc9710eb6098c3f649718fda09ac06648fb873a23ea4b4c3350676344c1fc8d4092cb30e41f68c2291f70cd419b8c2f07da307a455c33706720cec6188c35073a30b2430c3f917d2061461847cd882a0452368c1bf038e1b423c8c337067614bc3c8471386720cec3468e690ad61c4a194c49d09320cdc19d852f0a620d44357870683b3127401280cd089632740ec82dd06520a842cb8deb050d120619b833b0a5e14c4240446b88d611a43e64777866a0ce43bb47f39c3a17723f3c2d10bdd1b6619c833b0db11ed616a827705411e7e1838dbe8ecf0cdc19d87670d5e1ea20cec337067625c20c8c19d015a076c0518191064201946dc479b8b5e1e3a3cbc3370676046c08c84788f2b16fc19b833b0a9e041c3c8c53108f11dde051839a8e9b0cdc19d873f0d5e1d323a9c337067614bc2988978816f139c05b4745866e0cec55e88fb0d471f34357876c833f067c35181cb0e011c9e1858311019a1d4a389c7d90b5e1e1a382c4df09c21ec449287528dc309bc13380cd08961c14113875a89670edc26f84b28d4b02c437446678d56112a32ec41d0229178627087b48b9703343a542c3805a0b0a2e1c15b05f116262dc89a289430c7472e844a8923172419144798eea1abc3eb4465866e0ce44e7444b819a1d120efc33506721184055839a819b03340ef8d7d0f3e11943bb856d0e4e112c3cd89250f2217543cb83b70bc1119606681df1afa112c3cf879b0e4e24943c8833b067216bc3ca85d50f2e07141db8478889703340ef8d7d0f3e1c9c05e83070eee37d411c82550b420bec13b84a0884b028c12442db92ca25a439d41df9bda033637081df019a109416d844b12e60b6c5638133054e249400e8499066e0cec6bf8d8b1b8e1f9c15f85970412218420886a5131209b433b87ec88970b6c4bd844b04da1c5a212c0cd0dc2077c16d8425124a0cdc19d84650d5e0b5413687370faa2b1c5fd806702361fb46c185b305a61f8c4c4866688cb09b43b944258dc2033421287210e0e112e16e8d8a884b1b8406681df05b625cc22586e0819b1b840ef82db0b1203347038925066e0cec6bf84250f721e3c3ba87eb01620c340a886af07721f5c3f885c309211096492842504da1ed2212c4251afe2644183856d07721782212ce07134103362c48e0705b607042228925003a126419c833b054e0c3c08c8d7f0e2603343bd878708da02c41dc84250cfe176c0a781530f0a110c2ca85a1064e082432e40cd82320c3c0e08445124a054418385cb0f6216e436180cd08c9172e1838151038211b405885cb0d7e398c2db85b90fc51c4e0e087b90f1e1fac23680b102a2172c3458d6d0fe1162616d89250b1202c4355870a8b13249437a8e0705b6070422285890d561c6438387090ada0c1c0a88d7f05aa0c8c38a87170b2e28746b64589924a1bd4703858902a21aac38446f588ce11ac23687b10e1610543d44589924a1bd434586ab0e161c646bf85890e291bd618782a71c0e070424e801d09320cdc19d86290c0a045c08f82090dea1aac384835105e2104411986fb8b4a095a37ac71908321f5a36cc7130b5e1c22240c76f0d5e1f4216dc2db1afe1bd216dc6f90fe61b440e289250dca111426f85c3076e1204343898b0df6172449286e508da0cdc19d8e070dba0c3445586910a5a0b6c19386d9034a14cc20886ec9317170c22287f30da2071449286e5076e120434384df08da0cdc19d8e070dba0c3445586910a6214bc4b8c6d90d5e1bb2455c56d0dfd1fce49286e508da111419c833b08961b641878ac70df616fc29886f909be0edc300867f0d1a15a450586f10ad61bfa300c5bf08f9112e0ea84cc83bf1b8422581de8783187c72641df83be0f0436c85c905b5) (q (ReplayFast.packedGroup 6 0x7943dc4199866a0cec6918d1f08461ccc22c85f2832b1274295801d0eb60cd43c787850a3e1134691417b893a14ac00e875b066a0cdc19c833b0b5e175c3c7877b0a3e3422057c49d0a5600743ad8025066a005419c833b015e347c28f878f0e7616bc231841d022a1c640808c24815f1274295801d066a0cdc19c833b015e34240bd84630b5e1dec3c3819388ca064636e83bd0f1505ee19a849d0a5602bc19c83371a1200743ad8025002a116c0bc8191078e1ccc20e811502f61b620c8c335093a009424c80150e5e107408a835102f704046154179866e0ce419d83fd03ca10543b387b90e52260438540af80fe1274295801d0eb6009400a833706720cec28f83f10f1e16bc3ef8463078e1f5c0f284150f72045447d407f893a14ac00e875b004a0cd400a8339067602bc6868d110a3e0fa41f8878f00fe30842d787df078e1f5c05887cd08c502c619b833b0d5e1dd4230810f0fd61c6408281cb0f2e0b2c6eb40af893a14ac19c833b016202bc69d83e700fe117c24e852b06760ce40578d3b07ce01fc0588461093a14ac19c80af067634ec1f383ef186633c419b8d2916a205540a384a119b10556000875b066e0ce419d84210d5e07940aa85b502f612043ec81790f6105ee3ad85b502f61c1c3b681cb15963594214417b8eb616d4000801d0a62049c38586d902f30e844a98aca824f14c409341558fd61c643ba85bf03962732057c0b1093a14ac3ad833706720cec28f852107e60fb41fc807f1a4e30c423080af021e1fac23f8719084218dc1fe86af020a17443ba86830cd20f02058c49d0a56009400a8339067602c40bc83f307da0fe403f8155186105e6058849d0a56009400a8339067634ec1f383ef00fe30cc0aac65d08c502c624e852b003a1d6c0128335002a0cdc19c833b0b5e1e3c392851f08b234f469d845b07de1e1c61981c5022a051420c83730f0213242978db2815f0ce419d83ed10c101fe19a83390676343c69c83ed1a7901ee19a83390676342c1f68d34804333a41f68cf8803b00840ef80210eb602c42da807b0e5a1d4c00e844b060a107438082d1039201fc446401d804a005432e807b0636033438e872d093a14ac00e833509320cec1d58721041607e2010c0af00f61d6c05887350e5a0664066802105ce08fc225851f093a14ac0128335002a0cec0aa8cbd19720fbc60486ab0229055603d875b01621cd439681990896147c4ac856d093a14ac1738025066a005419b833b0d560454210819f0d5e0ba41438325198502be05880af120e05543e287d9089a064a0aac0af00f62414483875b0162127429582e7004a008428f8453033205ec0668287047e332c65f82e91a01049e165847a815f11143ad80b10b6a15b4186845f02f605e405786c90f8a1da42338195039a033422587a50e96139c34886871b86072c20c8522815f111422f817902f61d6c05885b5061a0cdc19d819308ce0664066844b039e14b429886a308221cfc0aa8117024e0ca40e58dc30d0619fc2fa85db0ee602bc0c8819c839f11140e784670a3e16d42b6830d0d1a1ad42bf41cf8332033419b8339067607943ab85e10e8d06662b681cf1169065618282c509dd064e058875b02f205ec2b6830d0fb21dbc23487e3090216d4382868f0d52106444682cb0e2905e60bd80b10eb6064c0bc87d109021f643b781658cf605940ca417982f605e40c9c46b0eb602c42da856d061a1b243e287bf0f761da40e681550f4a064c318869109ce1d2c0668305046905ee3ad80b10b6a15b4186833706761abc235817b0d921f143df87bb02aa07343d281930c621a44273874b019a0c140cc41938d0e19bc3158dc308fa37940c9839d0811073649284650e961ba43e4848309c2353a0bdc33706761abc235875b016216d42b6830d02f61f4424087d9032a18ac34887050fc505ee19b833b0d5e05e60bc80b10ada1274295875b084202ac0bd8a29039a073c376844b00e635aa0bdc2e702f505e623580b1093a14ac173875b084205e40bdc305021e07620bcc6c10a5e147c2da856d1452160c0e681cf0d6a1bc40668e6908ca1d3c27387ac816301ec3ad833706761f2c39d80b10d5e1f5c0ef87eb0d8224a43ef40b18eb60c343e5807b0e7602c43ba81790fd611743ef817b05ce107423087770a8e1bfa0bdc4690f220cdc19c833b124a1d7c3f8817b0b7a1a44337867b03ca1f5a0bcc07b0e7602c43ad87910f960c3423385bf05861f7c22386c10fae041433f868d05d61ee4492817885d7137c3f842c380f624a439d4235858a10020bcc17b0ebd041621481cb08321c62058c339067615a42b88a0b0fbd01ee24e852b05ce1d6c012801d00420cd424c833b02a201ec3e5810501621fac2df81c51b8619fc340868b0bf618cc1618235019a08fc3af82ef050e1dd410582eb02f203fc0fc42eb866a0cec17682eb195a32c41f68cae85df01ec11a844b0eb602c43f581c50b7e1f2c0828dc30cfe1a2c31982c30ad20ce419d85710fbe110c0d184cc846b1d6c03d80b10fd607142df87cb020a370c345863304690b0e2df84670f220c34346817b0ebe033411ac30303330b3c200417b89c21fc2058c75b00f605ec05885bd0fe105ee19c833b0ad215c440a87de81631d6c186807b0f9604143c8833706720cec05887b9124a09cc3af87f103ca) (ReplayFast.packedGroup 6 0x11c03f807b08a6180434186a9015e14c4164888c815f0cec19c85af0eb6011c03f807b08a61804340869f009216fc565876c80f701243ad804700fe0cec19c801d0f1e16bc3ef84470c021a0c3548795093a14ac19b82c90eea1abc36287d680931d6c2df8477012211b403f8047003a0cd419b83390676147c290851b0f1e1e442d787df088e180434186870cda01ec1ba80490eea0c3c33d87d7015e0fb42158d03074a1a42057c33b067200743c785af012201fc023849d0a561d6c69f896908c602c4455404986760ce43c785af0fbe0cac19b86af04ee1f5c1e38d2b080e33141a6811d00910246048807f008e1274295801d0eb60cd419c833b015e34646a083e707de350c4b280b70b6a04143bd87b10b5e18043d686810d3e2b2a082c33706720cec1d783ad03ca06bc0da85a10842110c0a2814701a3280c23140b7866e0ce419d878f0f7216bc0f287df078e1f5a057c07f0eb6147c3dc892508ca1d7c37f82670fe1024603f875b066e0ce419d80a103ca05e40eb84610121028620e807f008e00743ad8025002a0ce419d80a10a3e1e3c3eb87190b5e077c3ef811514621cea050c07f008e12742958025066a005419d8d191a820fbc1f389651a86118408a407f803a1d6c19c833b0d921dfc3e585af0b6a1efc234856b014202bc3d281cd00fe1f12057c7cb06760ce400e877f0b5e1efc234807f0672011c19a80af1a1602bc023875b0f960cec19c801d0efe16bc3df87c50892180433f856b08d216d436480a10d1a139427186cd065602dc023849d0a560ce469b40af8f8a1d6c02387cb06760ce400e877f0b5e1efc224860108d216d433f856b0d92028434684e509c612742958337074a02bc696875b0d9a0cac05bc51d0a32125408440af866a0cdc68140a186160c442e54047803a1d6c19c833b0002011c364877f0f9616bc2da87bf0ad602843e280b7015e1e9205bc925039a0c443a540af876e1f22050c0470f96000403fc1df0e5a0cec19c801d0efe16bc3df815308a215ac3ad85b50d920cd419b841d0e1a238c0df807f0f4a02843a580cd06120b443f985a281430c4405b407f837e238c19b8339124a0ebc3a580ad06221b0a023c49d0a561d6c03f80af008e028408280d107de04cc22d8155073a05e420e815b0b7a16d43f8415b803a1d6c19b833902b61eb436c89cf0da20b4c3a2415b804a005408a849d0a5600743ad8499078e1f5c3c0872f06a226c44c0844b0f6a1daa0aac3ef004a005419b865d185d04ce05780d107de0414050804700fe1274295801d0eb6009419a8015066e0ce419d84630b5e1c943c381930ef60e746178115028a10641b98781099214bc6da40d1820a0284023807f093a14ac00e833706720cec698839d01a2118c2d787870ef6273c0c840d18eb6034419b8105093a14ac19d8d3100fe0e7402380a102f2107419d8025002a045461f875b0b6a0cdc698839d16ce111400e845b02aa15ac099842f0ce61ad456541558e66040436c41338b6a000419b833902a615ac39487010ea61cbc1d68e5909ba29d2068c337020a1274295833b1a6201fc1ce80a1008e00743ad83390f1e1cec2d784630fbe054c0684105808e1d6c28f873b06760ce400e878f0b5e1f7c0a980a108c602bc1fc83ed004a0054068865d1155034639d8001066e0ce40bc87b90fae24944e783af0ebe1bfc05683110382107438c879706290286057807f093a14ac00e875b066a0cdc19c80a1073a034428f878f0f720e6c1d783ad048a06bc70240d1808e02bc24e852b01a204cc19d81051a9104ce00e833906760b6c4ac879a820b02bc023849d0a56009419a801506760f9c6768115066a0cec67681451269034624e852b004a0cd400a833b01a204141f3865d19d904160128015067635241fa865d187d0346012801506760fcc1f683f90cba30ea050c337067602841f983ed1a5d028619b833b1a620f9c6994091803a36443bd404791e602bc00e875b088a1184023851f07da0fe43c787eb02b6024438c81d1021e061c05081c881231e4419b833b03961e5c21486830bea19b409c8407059611e2023c461015e01fc24e852b0eb60cdc19c833b020a34c41ce8155008e10841fe81e50ece1ee43d881270e15011e01a80ff067605ac19a8133008e2f140a58433094233f2023c337067634c4023809107322fb2048c07d01a202420aac0af066e1274295833b020a34c45b3816b08be1184222807f187e06145f6807d006205540998145178a03440238090820b117c230807f093a14ac3ad810503320f1c0ca410588c2111419b839d167e04143ec83b70fb904161cf800108560f1c0bd87910fd61f5c2df8d4f020905ee0008337067616d456586b50d1a14c424083b70faa1abc3b940af815e05ec22f817b015e01fc24e852b0eb60cd419b833b033a147c3ef84610fd6067c682839d0f7211940e4c6ff077a1fc20cfc51f088a0cdc19c833b07e20f1c3eb81e5016223ec3dc419d893a14ac19a833b1a3e02bc0bd8339066e34240cc83c708c206563ad81950f721d9c3d487b1024e10643854195866e0ce419d846503ca1bb40ca87d083330cdc19c833b0f5a118423281e50fb21bc40cac3bd151905ee47980af80fe1274295875b066a0cdc19c833b015e05ec0ca81990a3e1cec2f9844f1a36341c1e3839d0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x11c41c7835685b7088416d82b714410b6e17382db141d0b9e1628a07046e282401481470aca367216dc3f907de28fc5118a3285a32a742538947154e288c45b8ab10cea2a52165c94716ae288c45b8b5f0cea2baa162c04907320622161caa714b229ca11bc0d9046e2a5a15bc0490726062206cc247035606ec2cd832701b216ac0dd82430cbe196211bc221142d020601a8080816b13e427d8aa7116e2a52024c23700920adc481404988de11c402480b5088e113448940b588e211bc02480b4856f08dc2378471056e224c47e42b788de11c422b845113910aae0368026854f13dc27c84fb07ba2bb211bc445035606cc312423590ae114c43442278c7e21dc18288788433062c00a420b87720eec4e841f98a5205e20f2c5c71ab904fe228813e80bf017c1c541df89a205e20b3c1670aee230a0ecc1d11b56061a0a9c0c7004d04fe0a98d7b027e17ba0e9c49b097a12ec0318026839f071c17b8168839b16942cc856683970f3c1fd86650d4d005600a8e3a839300542e741c7802a0d4a047c015011d058600a8160838b00541a041c1802a2afa0d0c0151c31067e00a8534833b00545644199802a37ea0cac0151139064e00a84a88177005405d4191802a39420c5c015178d061600a86b8824700540914121802a04820bdc0151ab5009e00a802682f300542514165933223ac313895e82b70f940464157887e0f52099c1c5026502662df80988213127c0844155895a0f0a0a8c5c5146d00060008b588183005412580ad018104e618387fa826716e43de40998596026208fc4df0c41047616885dc821314f4246410782ae2802082cd810bd903360008b088027004c011c0230f3202b41258a6081930e64124402384be02b2009c107002607ac0f6802306ca13d200dc1d51c2d004e00d801300ea089c0644023958e008a064c1f103d60b741e6402383e207ac16f822700460a72057c5991c3502b605780c90aa202b408280cd0dee0ee43d94105815e07bc0f68255034e07ac38883651caa02bc2a881050dee09a43cc4105815e1544135866a815b02bc2a880ad0fc209b437940cd815a02bc0648105019a1bca082c0ad015e03241de83bb0f5d03361db86e2819303242768360815b02bc73385991aba02bc73381ed03de09540d38599091602bc2a88e6703da38dc0f78255015a169448681f1035e168418084dd088a116c2098109019a1bf436b86db0dde1b9c08286ea82131edc3b287a30f4e1de408287aa819b0334084871f0e461cc439581050e71042608487830ec21df43c4878d061e14cc2db88a6821304243b887db0fde04143e3410984de04246bf879c8213054418681c108da15b42db89370d7a1ad432981a10d1a100c11b41058a660592066c7d304de35fc3c940af815e1d0c1358754815f1d74084811f0e361d542db8105019a1d042b685810d761aac38181070da6071c099811d0e7a07ac56380af0eb104ce08e873d0d560b1c381411f819a1d042b68109020e35fc3698751074e1d5208ec2d503e207b415b82b50b2e062a084c10905ba1c0c16f8759019a1d040f8801b03de004c08386d300ea1d541b28067099e2e8c1748ba4821303343a081f103d60a7c3ae83070e362b1c1e9410783d607bc21241058eba145c0f881eb020a0b7c14f41058eb2147c3a440cd83e207bc05bc2f9034625ac17d40b19936319c1078bb4813f005404f40af8a6204642fa861f0d5204e4155854f01fe395a050c4bd1b35000e27d80030a49024629b84c68093113c10c404797c633cc0b98c18804b1b7c1368834803b21143e74015802a112c1358048802b0c6c0668049002a098c3a54015803a107c0238025066a005419d82df158e045421984db003a157420f891e80ff37cc0d786b280930124023801d015e1dcc03f80a108361f5438b87e3023e072c09e85f50d0602443e440af803a107c0328717003a106c3f181cb00fe01242b787c9008e0cd419b833b06e615742b28a51027217d434180918c6a1fc203dcc010d12085c53f4049803a0b6419b833b0d5e1f540508717023601ec023801d08361f243f185c504d2155437c873703a6363400e81b5017a3274024407b803a112c2e480cd193a062c0244047808e007420f807b003a151436786e10e2d011e02380910143107c00e409180f609ac38b4047857e011c225407f882e007203dc2bf00f60b34225407b89220072024c5390575011e26d801d803a011c02480a10fd5011e00e807b0e7601243f5809100fe011c24e852b004a0cd400a84150e3204540808965115501ee024801d03be1faa00ec07b00fe1d6c28f85b5009202442368047093a14ac00e833706720cec3c38727090216bc3ec8acb1a5a1ad438983a51a6d01ee20980a080930cdc19d8477015e1abc02480b105ae1082024c75b0092033403d804700fe114c30086830d520b3c44640498eb6012416780b6809302dc05782a70eb6011c03f807b08a6180434186a90092041c12f874c816f02bc3ad804700fe01ec22986010d061aa423b844b016e223416a80b0816f02bc3ad804700fe01ec22986010d061aa402485bf08ee127429582bf0162153464e821b194d02c619b833b0d5e00743ad852d0a5e1e0413b8125084102be3ad804700fe01ec22986010d061aa400e80af0ec614c4093888d0e120b1433340af8eb6) (ReplayFast.packedGroup 6 0x9ec0bc43d9899e21741dd89a8802300446cf43d7862e2a4c02743d3802608dc52b82a304ee09ec26c817909d6131a1e6c1e9098a04121e4cdaf07910f2e0af823f00f2005c42443c982be00ec03a8199051613fa0e2c1a5030d01a623b8068800f06fc003415b8172056a08dc013038902860df811a805f165c0174035806a028200ace67002906160098184870b15d41c242e98b7a0ba21e3c5bf16fd00ce0fb8032878716f42c7411b823617c21e0c44f08590efe1838626832322cc0c84103871a040c0ab43ab8ba61082187c01305ca08dc187403199d233bc6608d0117ca2c3c0188c1a861f0b940af8013007a36a41878310874f09ec14e43a585a6210a1d0cd6103fa21520afc00f103d04d60af813485e333dc67283f91831046608c8b8d045e3192091c2b91166048a15ac2f103da0ad21cfcc61044633d21cac0270176056a1c5c38b18010b161f582c51a3d0e3e62b8223199d0e2e10b8aba870f2ec41178cfe833322cc0cc4135802604d207cc0f900110e1613f82fa86fb092426c82f505390dee47782c911b10d5e667822f174d0c0e181835686eb322c10b8cce86870d0c66e4361843e22ea192c32511490c0e12f83090606248a1abc25f119e0c1446b435584fa0be2132c5bb04c90d4e02782a286a327544b383051305073e01481ce826b04d417e434d869a2ec2161cced058636f4042434d99fe08a4631434792fe25dc44d88e50b72375215bc2b7001504ce183813286830cf45c58215188d0cf61068221043e2e5a017c1ed0b3e08dc01741f191ea037c15e80b903e209e4013433b8842118c1eb86ae867309e415e42ed85da2e741068b90866f07a41b94335971a18345d643319cd60dac2634033808a00ca10ecbad043a324a197c1ad011a048a195c2e511510ca61518dcb050d0c961638948863724b446889271162220a18ac5b90c35013e027852a86230aec14482bc861f048c09082e4861b125c295430b84ee0af2180c04f00920a8a17bc36d07350bc611b82b8824b08dc09242ef836a193c12d42ed8442085462742eb842a3002174c5bf0b6a27d2034c06908ae112448542e787ee02120c4c45711d1005e00b818885b70dcc20b84be815b092c05683190016096c11b84c304110b4601982088393072451e42cb83c20b941588008858b0fd404242c3810a0fe46764189801a062215bc6090a7e05e2154c3d9084108d611a84470892217a153c10506e50a160e3869a84eb274c4ed84571201094e48c8453122108de2a0853d02f105860e381610881086e07e80c0842320cc400860f10d5079e0d781b50182265c6bb414d834e06d405a814c8287067c2b341418282050c00441bd86420c8c0d38e0e8377206441c886b026621ca0dccbe301a6033c5d741b7835e069c0ce81868367186449f82a08357105c08241a983ee01140248178831300640e0416f8b3e16542b3416d88320b9209ac28502f104a66ac83728233088c1108bb2822301443224103838e0e12077c161087d03ae0d481b901bd03a60468026812b071c21d402d81d605c40168a15012903960e3844081c7037c1f280fd017503860af802681b704a407e40d9834e37f2068c6a1113d02d60858111018102ce11082231791012e060825c806312ac01884fb065e03a41fc83470cea028431b863d037e1b2c0b680e30d2a038413a8527023215b42da858513561a7c0f3804b0c0502861fc867917860f2a042c085014230fc1f98c2481430f9c1f48c2a810b28b462140838b7e154c330889480bf094411f40038006017a040c003111d01f600183e280f3000c2ec405b8006016a03bc0030a15013e0018acc809b000c1e440498006384201bc00304a500ce0018d98805f000c2184029800603ba005c0030b61002600181bc800f04044e64003800e000c06d80288007001c019833d00060b145208a5902de29c406d800b00ee00bc1088a4280070b14003803301a206dc2d38a410012290c1ff8295149a0a6c1478a710572292c25580a1148e0aa4001854501c900265078032800f036c0248189071a00dc0198035001638c432085e7067a02140038247020601f45224007809e002c10b89fd006e00cc01a800b1c6218e432b863d0d2a18dc32185d1094e01e4041802f01660e745588355016a001c004804d00962844293837b0102133c2c483be810b00cc01a800b1c6219042f38085009e2a8a042c03700660cf412382430206021456c4037806604d42a2803716ae288c52c88b716be0364542403781a20dc4005803716be0cc4017821b15f500de09a854501a20dc401983ed09f228443658077006e2a9209ac03301a20dc400584a708de11cc0728a8514260b2a019c2b701b6002c019804903120e642d581bb0b3606ac12180df0cbe0c9c32c40db86e20346068821f036503661538a1081a3036450681b3057e01240c481bb036e06ac23a80d1046e03fc09a814d05860d9c1ca8387153e290c06d8aa30bd22a92161c545153a0b44005855d156202d4508423781a2151406c8a0d058608dc005855d06da2ac454e80b507da294a068c1b3057e01240c481b708de11c40688d9c846f036411b41b381b20b6c0d98a9d06da002c11bc22f141906ce16280d905b6290c5068237036615142b2855f00522ac405a83f914a506ce16282370092062423781ab0366)) (q (ReplayFast.packedGroup 6 0x15e000800703b635f402b836500de0f9406f8c8d017602e42ca8e4f09b1015e00082d506d600040038d7d1cd632342cb8599098e004c0ed83e501be02e402b84d8800f0dac0008007064206940d183230b2a165c6c58d8302be36840e1803d1b52090c0cc82ff036628f202bc57302f1001e00082d5000e00f46d48611052a0a241218dd3016e35fc2108d7f005e045c02b826304da207441187f7024e209a02bcd7f05d2045c02b813d04c2248449c813311a904f609e881881af045c081813d04c2034c06b8df1124104f60dd83071071015e02880571afe371c0ea8aab030e117c2cb8599088a053c33185d307660f1409e842f0ce619fc35a857f0a3e27444d3885b0416192209ec9cb12ae27ac09388c0822f045c131826d105904ee131826d1045045e43982611279040e47c88190772243a003c371000d00be017826304da20aa017c93b04c221c200bc26304da20841db8826800f00040af80110026001c01d8daf05320a2c03a8051002e00bc26c88c90229001e1b7800106d6057c16a80110026045c08184d9000e04ec38840079afe001c09e85070a0615cc3ff8420827b04f40bc4007861a001a09dc6890cb604ec0aa860d08fe17941e88641042e179c35b8bfc827b06541d984c7034e165c193413b8d12196c0aa860d067e179432085e70d6e1402081cd7f0026381c722813b000e040a09dc4eb098e165c44241039c8a004c15182870c32125c288850d084210440d681a5036a061c0ab810304b6204c2314117802239ac6cd8e07092e0a1c29582a28107133c1e1402f8316096a00bc03b005e005c26c8427022900be2d285990b4214546e389de800f05e428285070a06108420881ad034a061c0ab81030bd5000608b808313f60004017803d048607ac1b8806b07ca23d404f81f3006202e405d813b00d21ac412c837506aa1ac43f483430606098c34e84f30792246c441892b0f82001a09dc37106de165c2ca8599090a06440ab833107aa0f6c0bc4083800200bc01e824303d6045c1b585cd00ca0dc403583e511ea027c03480310d620964517837501060e1417f81790b3e168426340838d621fa41a1830304c613c4441892b0106246a034c8f5006203ac2028543056a08dc13b82790322002c1ca83830af100c625a8dd904b2150c0c54001805e090c0f5811700ca0afc1728297052a0a2403485d5046e0f9447a809f06220be41b7836b1bd204f46e685b302ce000401887e906061a74131813b0792040444141678d3a059c131826b07a623420b3c13907ae097c22c893c80d300bc1448295052e0b9415f803d048607ac08b836f06d601ac1f288f5013e0be411b85cd0622059c43e83e505f237646c084dd0b42062c28a84f7078a0aa40138395071a0e0c03440cd99ca2f8c0498cb680d301a446f87e904d62a6419d8189076e133c68a8c371422350a034c069019a09ac0188a1903130cec0c484cf133d059e6f48497006615e45368137887210d41cd402f822e04dc01781f30baa0f9402880b909b215cc009806f004e14ac13e829e805f045c09b816706e201ac47a802f1cd6123a017c2490476123c1b58013005e07240e1c6550549065e1db8cd082cf045c09b8249002608dc547805506de0dac03788f5013e0c5c15a8231054904de08b82e5026e059c0f980b90615059e09b82e5057e0924009823704660dac1b7837100d601bc19c88f5013e27fc11d808b0702164443e8a2f073605e40a88445098e370c26e868b0c66059c135833b03e213c4545416782a21fa418f88ed133a1ff44b0413780260dac17282bf00ca0abc158836f061e27ec2ea81f307ca027c6f480b9092e13640b382fd07aa15a4222852b14ae104c07f813704d604ee131892d110624ac3e085b5099e04ea09bc197038622844cd88ed132626745bd8985037e147c09b41c387ae0c2412f893c832f065c4cd88ed132626744c683c11309065e1eb81c304ca27644fc819711950c3e1248a9300aa004c11b806f013e0c5c187433980d601bc47a8339004d0f5e12f88d487a71a74131845912590f2613188d0874f34941fb8d2082732284476899d12c206fc080845902710cee30583b712fe2394099895a80d30cec0348995133a04cc4b0406980d227d409f89ea80d301a4277433b922e243c476866300d20992185c01307ca23d42c8830b09b2062c325430b84ee0bf42cf830a83e323d42c8809f02f208dc18584c703e21fa40ca81dd0e22133c46f8089076e25f218bc3170736022c0e4431786760452187c013062e295c027893f0b9a122407143018116009a09ec45b090a361c01941178cb2045c01e8243023b36a46e94117822e0dc42478daf07c60a941d3852a822f0c3c17282bf06d60dc40af801300ca0c0432c801d0e1e08dc1e4824907a608e428b828d057a045c0d681a5030e161c09e85f70d5a0f3c08e84cf0fd1047608e858b0c762672180c2e506de0dc40098daf00aa01d432c801d0e1e07f40bc8301004a092452b8239127e0f5c24280a717ee18341fd82231a2d0fee1fd863b04da13c44058954814314bc05043fb8b0e0fec0698269133a23b44b085b508b237c21fdc873103226c4420430185ca36bc18b85cd04922a4c18042599cda015473580bd04b10fe62a1817887e307f40bc43e3802236bc7358d9b053a125c4a8828687bb) (q (ReplayFast.packedGroup 6 0x99c4eb41518332317a04bc18f02a2019c5b9809683330fcc1f38c82832f0b8400041958206205c1dd88f68313167c2d285a9056d03460688618830323fc13188d282e7318c5fa817317a1026e04d81d882fb12bc6dd8c3d07da30a20b5c1c70885057e0af82a0821f0dec16782c111b9029608780a482cf18642bb889e82cb2eb40678be081ab06e406980d516f1048611582131731043e087809a814b043c0ec409b814a026c0908d96829b053412e415f87c210ca0adcbd50c1a2f9a097c12f02b501d603a883e82b7031c1b14155836a0cba0a8c23510b104ee01381ad035e018a09cc139059a0e9209cc7f9059e200a08fc29f15820a92088c89f054101ee03d832481f30d0419e85de81ef2ddc51340e1929a253c08f894a81af08dc15d40cb9472117c4ef40bd832a0eb2044c91110360ef448a40558fd202242678054817724bc13189d080ab01544b18307133d02e64ff80e105f102263f484cf011102065fb860d19d2305c1f58ce680eb21bc182883680d7237c3f483bd101501964d28d14807b00f4032886f077626ea032c3b7077a214a02bc35106960edc06b4055811223ba028c1ad038900e61d88dac80030dc40004011802e0d2a000c05700221634000803900ea01540288659048a095202ac00100720154051807480af028c000401186de004201ec87313ea0ee44df40118002028c008402d81ee03e2008c00100220c4c01680811b4100b60088001007201d402a8d7f007a0c8419181a30b2e1654247824105fe00b201ec001048e00f2029cbf102ea313a01ec011000200e403a805500a235fc09c82bf00ca09141c88255022200bc174868901761c4408b801702060c1c01e828d016e01ac22b896e807b18341a580b907a20934531402d80aa014c15d81b3075500460008011048200f2008c011005a000401c805700e900b601682e4810300e40be818101010046000803900ea014402a80530022032c05e82bb0cb209541208239054a0a74284832a8197000401c80ca827302ac00040bd800200e42d280bc810b0b0c04283f70589049e2d4859d0acd048e26c82f30491047626783c309f903b65ee8cd1012632ca04fc549013e0e9a075c8ff10220ef447e40df85060af201bc05b00ba00da043c3af075a39140d381b5010d035e1de884680d30b5403440cb80ea0154029801305ca164406f40bb8bca088c1068c98813f15241bb83f51a9902466798beb02e230da03dc2cd05822242037c13b10b6274433b894e80d7005c06b403b917a3912018ccf317d6345461b8d430062331a016c03b051600b2034c1990b2e0c8a02bc055091d00ce13680ba805b00b432c403182e200d2016c01102be01d40e085a509fd008e24b84d280030004032807b0922106c1b8836b0046049c1f2809f005a00cc2948179012216842758195091e03b401840338922008c04f83e5039a0f7c325809102f215cc018ca2f02a221f40758167109608b418e80570fd100b6093836b000201ec2488023006214a42ab855b02f213041ef806b00de01a412182330066027c1f280cb06de0dc420b841b00ca00b407f8ab30526007c0918e6b02d637d41168361043e0c94632822711be1fa408f8a98805b08cc14e83e105ea22e408e822d043e2ff45e98c6f18ca0fbc016411d917205541c78165094a237c3f4817107de09ac0cb88e48063000403d84910046049c04f88f507ca01bc035836f06e2105c0b78975048600c417f825900d214e40c88543068a09e42d9811d003e19f41c6869d02ce0b0a093c00100f61244011836b06e21964093813902b614a40fc818b0121056e0e682a5007602f209cc4910046049c6d782a50ab604e40fc406983da01a412c413982be36bc1f1803303fa0df208ec25902b6064203dc0010abe01ea06fc659031602f203dc36f00f502f60af80110382196203dc00105be0b6415f841b082e0dc42ac8563023a01ac03783e5027201ec07f828b0026092404f8233022a277c00f816b017a08fc2b982fd02f2168419840bd802602f432580df09d625040bc416b86d601947358e450d66059643e815502d6237c0c4826b133223ac22c81648313265448788c50c5e27d20b5c15102d61fa41358a99076e124c11388a482d70e7c0b5844508a611544aa84f1122d04e615f806503d60a24121809f05f2096425a80eb945e054434e81390fd20c0c13183c91baa220a03dc0eb00020b7c16c82bf0312072434e82a307c201ea09cc69d145e05440b384ef0636098c09c41c98026374c325823b09d60a8c0e1c027050205e20c4c36b00ca07b4735825905a2027c7228233047215a415183e110fa05540c487e911be09ac54c83b709be1a14305822314fa31a20c4c15505e230740c4844505cd06260aa887d02d6062413584f11b7605920c4c99504ca27d20b5c15109de0d1c1db813882ab18b413589871306239c099895c823b000416f8127023a36bc6d087110d12196c0b5815501a60d3a093c2430079047600082d905be196418c802504920a8c11c83e107962a4c03d40e388a618ea05dc26b107d015e2598a98807b00f408e8658800f07bc07d8619047a009a000c001000e0b8c1b88056817324c449c8dd5110d015e0008057000e32342cc8597051235fc14a803d03d635f416a8e6b03b623d406f80e301760dac26382a902f1) (ReplayFast.packedGroup 6 0x59607581bf00261324222838d08c602f40cd8851007a03841df8531065a259a058c05b0d56007c14580ff000a15946d884d3061a04dc21084b9004612dc1b484c9057e059417b82ed0142059c01e81b90a3e15ec058416780560dfc6d341658026132415f8445071a118c05e819b10a200f426c851f05de1a640e54137826e242410f4137842a08345c740dd89720c4c026832702ce0694208405b81ba016a047c203107d016e00285650b9a023c0a38db109a6008c32c802509720c340c2805b0472361c09b80ce811f00142b28421002636c425b865905ca023c07241519aaa0e6c6a980630601020e11d81b701050526406826d11d904fe134826b0292219c09f8872829309a413588188237095432c40e984860c440fa815481cb095c1778243057a0a2c13c80430029015e28f805681b705d40bb8bcc8107044c0bd81b2800b00146bf8082815b0f641a54083938a020c1b98247000a0b540564083800a0b7404140cf85d6292201cc039100e098c40c409f81922162044cbd5019e2e52041c005057e163416a80db052e0a2414a81f50106046c55580e50112027a072cb73020a231c116845700ce21d204fc8dd103621fc48c891100ce0c52041c1f50b1a04a408d808306e500e6136803881072aac0098421081607ac1ac838b0106148c07580970209020e04f8b73020a0854041409f801203a404f80e5042e08bc5d0411b8b1a0dcc0a481d508420d7c08d414986e6004c0f8408382922dcc117809f0a46019c041414980ca020613688ff0102243a082c38716e608bc0b840e98a4623f433b88da81cb147c136891680cb019440840db81b613d2071c3590841036e00282d502510326437844d10c9031611a8453088e09b44f840a184ea094c22a845913ed020e417860f10b10206324845508a6020c48b40658422020c032884d09be083a032c4fd078e1fd201acc9f195632246028bd7006901565f580cf177900e613088d4805b09b413089388053209c43584e1041d002640b87f501322022002c005083a0022010c06b06e5002e12c898f014223c2004c00b01460022005c0dd00131964004800509ea090c0fa80df08360b92004c33700120a5c00480050abe0b9414c81fd0072002c0fd8013000a091411c83f100620084283802504be0202004c00508360014004824305ca07f4005402183ba29e2005c413054d0026002841b000a00241248391082600b2004c2e514ae07ec0048005047200c4209861706e636b413980251472002c01081510669002e02a81ed03b500260028485090e106c17282b30562295c06481f7008a08e411d8251049e002c0d98009005210da01cc1f7008a12140278251019100c61228251006100b601c8372800b271432c802d000a090c12884f4805b19641b98005048a090c032838d005a0b64056cd5909e900b627a83190b9a013c11d823903de0184262824f1ab200c4056802d14ae07840e782ca80cb0c64032855f0b9a013a032c005048a0e6c1d8824309ea08ec18c8373048a090c0f78d591aea13141278dad00ba07ac41e81b314ad00c6018818e807f0cd40b280cf0c1a2f42016c2d705c2051c0a485cd005a0d4a018c10d0226064a002c0050146001401880a90cb20dcc6c0825504ae037c03580c505b605b2018c0050026091c0188373098a07a46c0826502f20e640558385004a2fdc040860d0fd2237c032826b040500c60028013007e051c14c80ab03c2277c04e8373098a01840f480db004e173407881e9098a0414002801302f214ec1cc81f7008a091c6ac80310049001606e825b0009031e1d783ad018e081a06dc1ab06e501de6ca8a39092e0392018c03103b500de20583e0806313d401b81fd0b4205e403b81ed03b208a40cc400580260afc1248289052a07d401286591b0200c41b98005071a01ac20b841906be102c1ae82e503e2068406d81e701d101ae1e6825c800b0dcc01e818f047a021404f806b04ca071c002821c8063092432c8d81004a004c178803101c6061c12a865f0b4a16840c5851506e609962058dac81c7118c350825e8063063c018823d01c6027a12fc7e90c7609b440540e384be1fa407188de84bf00141178bac800b0fd41f9800484bb061424b810484b70a5c124421b84aa06bc0da821a830f06bc0d3818681bf1bec06f4259900a229413788ca849b095c0c282550b4a168406080f30b590906060865e81bf061412a81b501be030211fc1770afa056a101c3b7077a20ea02cc1e9040629dc02c83b4847b1a8433883d4845b233422b887e82a7041c19440c38186054a03ccdb1066d00b601680788393072409b857880cb344c03283eb1845089e1db880e8367060c0bf8008817706cc0708531065a02ea10fcb9b0c1a2e22109c17f0226082c004420f9062132c436420b811a05ea0f9cc7507da31da0f8c42103d6118a0b8cc4102e22fba073c2fb01ce0be20f5c40d06ba0a140bc419983d606640f841db977207ac11481da83db2b0c0f641f195a631c20f6cd1d07d234920a8c955045205420f5cc8515a231b20edcd4d1a420fb46a34021804234020ecc7a1176e0fa45dd41c98d42227c17d82f90a1e181a0e3c647183507160ae843c801b003456e41c198e22eec1078ca28373214401e82e90a3e056c1e786a70d3e16042bf817708a606520d9c93310ba)))) (q (q (ReplayFast.packedGroup 6 0xe641c982430026001419183210b2e16542cc81a3034a069c17f808d00a6197c08b802f005a004409e82d3023a00a2034c03b0046004c015c1f500560d9c1c48421017a0ebc09580c280570014015405986460c842cc8e60805b0984136802d123a0264443405383ea01a40c88543040205e201dc02300960b5401d8001003600141c9836d0c2a0144428803d09ea0ba40fb806f0061012e00080a28077008c015801305aa00ec0008005072e0d9c1a4838900b2108412480bd1b0a021c24b805280570c8c1908599034e038c1d9402380460da41b5801300161734015824303ea012c32c806b0bc60d7420783f91ab1012e00986b10cb2037c32684c504f209ec025403f80d61962015c02306d60da400583788047008c123801b0026002c12181f50b9a00ac1c48421031201dc20889df054200fc32c4077835a06d4105402b80460004121802a80c308dc05d403f81f6144c04d402380460e5c1228001005700fc1b940238036004c00585cd054a0a7c0798421022a007c6d08189069201841b98023096e301c08f8d6700fa00ac41e40618d2e04c435783a109b1015e000837280a3040c0ca83bd0206089c0ca403180c2214200dc421002602ac01881d500a2001416a839306de0d9c1b6834907122aac6a98d55003602446f0829500c607dc6e385b300ae1854428803d0a3e018629180ad0c3a038202bc0610166022402d40519b1600c605584210026002c2e6818900a22aac0538d531aaa04340418243051e00046b085c30d620304018802706be018c03b8659013607fc14280f700b6336c6668ce310a2015c01e40c18712196412680b10251020e21080130b9a06240288aab021a02ac6aa8d53014e002c14f80010492196411d802706be018c20881ff10a9014600580ab00260e3422f8083048607d402881830cb20c640ce821280a302ac0c38051054200c444f841106be0d740e14083801602ac00982a50492196418c8082812306840c64047808e024205dc155057102e624b853d0259026e060818b0cbd01c60e8809b195227cc03882aa816336c40118184815f00041bc40a99b6212dc0a640a386f236c407c404b831606a4025409f83b22ee204ec35b09d20eb2018c1590119002e0058005072600c4555839705b2196401d8565032e004c04e825f01aa01cc20d80328017002c0a58031000a0e4c1cb800b06da0b5c55580130cb200ec04b809d84720e14124818b051201fa04bc25f01aa01cc20e803384be06ec1358203006501de6ac865100b101be22c851f00c1002e002801305ca08dc1c9803100020e5c1c482bf069201bc121828901d236c40054067876207a4063400b9556004c32c870f004a07ec0fe8161017205e412f80d5070e016c0338413078a04fc0a48459001501ce67a822f175d01be172801314ae0a8c13d827904321962033c06f0a2a16542d0806680df165c2d280678f86122a023c0db008d018664282231a9900c60a3800506da00141c98295072e0e2404b803103ca000407f8013057e0d9c20b80611472057403b40619aa60ebc0e282490cb201bc012801d04721854030807300ce034c5be4073807a016c039807480c308bc1118b751722034c06280c8806300141c98295072e0e2404b801310520b9414582371aa6355415e8061075e12c432c8e43006101860f480610061025e000808f8492196411c825f023101ce0d881e280df03541a6805b846a027a021c6ab00010016002814b000100d60478840802b01cc0004005938a00142b280150086090c25b8db11afe00d2021c005002a010c6bf8565083a092405482e51b62037c32c40538ae6058c09a813a808700546bf8659000a005420e82451afe004c2b282e51b6212dc11b80e4802b005405180150156010c16e8043002a091400282e1007d013612a80af04ad010e00a8013048a091c00280430b1a0b542698023013a02a425d84b9084205ec208852b01a2277c1514043800a159400a8245000a00fe6d884b7006b095c32c4015938a001a008c80104c61fda003c0070486001414a856509a60da402d82bf0d560b5414481f5002207540838187195201440e94011816e36c4011818509a60c341898015007e148c0c08011002602f41bf838d012e2dcc10a8034807f061418684c9019e0f140e4804d0b6600fc01781170a3e0f3c35686a70d0e1a7c56580431c6a005c081813d16fe00b2021c04300a6242c4c0895680a7098c1368824808721ec45f8133112d00fe00984c9088a0e3405e8851007a147c1e781cb0d4e1a7c2bf856d002e23840808898802b00bc08b80150a3e01bc2914015978208546534007800a1594269830d004612dc6d8836900b6004c16a8249000e371c0ea810702a6044c2ca801502a2135c1c683a3010e04dc428803d0022147c0ad81c1002e034c30681f3109e0e74639400780b6092411980050aca1aac21082d509a60c346d88369057e04dc01f82a304e203742d980070a4603ac0218b73044208540298172808703ac0118013099211141c680bd10a200f405d80e1115a381c3118966800f010c0678619000e381c0978851007a147c0ad81c1002e034c30688190d8e200201fc00500b615946d884d3061a04dc124823305aa1aac25c8023096e0da415f80ff051602c429180eb02ca0bdc1768167007a115c11f803f10b1) (q (ReplayFast.packedGroup 5 0x12440098247083e106c0128085071200040c7816f0876050c32c8e09005d003600980030922105c20f841b002e13441b6856106d205e400c80410486091c1478385004a1964722824d03ee007400f800d0212082200ec4910cb2092c00e8001021a3554120834509ba008406a80cd006a00f413582cd0b7620e443182ad1065008632c824b003a0004010803d004603dc01b845300e900de65a8cd501262f7a011c31d058e00d4136894480430004010802301ee03b2011c07b045615f45e0402180aa34545f58093197500661b68001053e008407983e1009209fc011824905ee00940458199013e017c3068224802f004c001841f0002106c248816f039a005c0208243048e0a3c17d86590482006408680f501de00be12f80d500b60e1a015c03f06e5005e20f80ae80070e4c00184d1002e0a8442a8491082e0dc4012815f0456292200bc0130006077c0cf838d073200ac0208243051e004c268841b0922105c20f80170196145400d85a1021a090432c402b8026077c12484910ac20dc41b4829f04fe021c0108049096203e2010c3190cb1000e1c98491082e107c001800106e600841524003883e105c0e6816f08360e4c1c6839900020dcc001801f08c600ac0208017137900ae14f8037088602fc0d7833302450086121803e800705fc0938393083e00041b98183000607342488113021a064c32c401b871a05ac231401781e20ea200ac0151389001e00080071afe104c009800b0042005c121824703ea006c1b6802b005e00e412f80d502720d5a01cc38501ce00c613e809a805f075c6ae81070b320902015cd7f0cb1006e000801a804702ac44040218002001c6bf84130726005c121801b8cb202c40104017800e35fc005804a801336c41b984c507ba3562003c03b0036008c00482470002090c0098053005e00ac0288851007a0ba400b82d5052a001c5b9836d042a041422c8030802f004c011803b0486006c004824700a600bc01581f506460c8401685970b2a068c0d2801706ce0e2421084410822277c0884017807a21440288001002d00be000838d07260014191832100b200b42cb81a500a2214401e801780f20aec01480f7002e04f2014c12105a60b241838888801300ec1238001005201a412180230036002402681f7005a0afc16a8295008e00bc02a8081014100be032881a805b0c8c3f283208013008c01d824300a607d412380290036004416a8295008e00bc016800880230c8c1908597034a00441b384210822277c02380388023000403c82bb022e00bc0168011027a0b4c13180ec80a702dc1448323064216540d182fe805300ec011801b071a) (ReplayFast.packedGroup 4 0x9c1b380628003090c001852b061a24fc14d81f50522001c004800100da1354104821b0cb10026003824300060c34269893f053607d414880050cb2086c3268372800f000c2958503061a134c49f82470522090c00280131b16360c72e8321005a10840d181a50172081450d801b07360004002801306460c840de8595034606940ab80d7001e058c045801110a2014401e80290bc50016001800507120db41b78367072e0e4c14c8aab052e001c6bf808e800f0a5c12484f50abe14ac281893f061a07dc02e8067008a10442588421009e1aac2e640038006001c004836f001a090c355800b01450036004836706de0db4001800706920e241cb80130d56002c052800d01b20a841d780970cb20e14018400d8026092405286ab083a03fc147810b024a009432c870f063202d404d8141070a053c12f800d06ad0026002800904860a9400482430006001c0028145014500260018007083a10640028e5d0026005c0048371054a0a8412383e100e20064042802480330a841f084630d420094387825f02fa057c2a58c1c8013005c0018007000a397400980d90542002408d40178006001c0a28419000a397401580a90cb100364a18db7021d000e001858d0015000e00682a10006124420b83e1004a02141b6800d054a000c150841707c2))) (q (ReplayFast.packedGroup 3 0x4c001800500120004057400b8026000c0048001000a14ac186800b09aa123c6cd812880170014000804a800f004c00180070013002429481de80130c342694007800e000400280030a560c3411880b9040a123a000c00300260a44123829b000214a42c681f903be106c0048389072602740c78659031601fc12f836f01aa00cc0394009800a000c00085290026077c148824300120614326841f00ad002600080078b1a1962000c003053607d4123829104860014009852b061a24fc269838500020e241c98061031e001c32c825f043636046cd80970d620d5a003c013064200b402181a3034a069c10280fd011a) (q (ReplayFast.packedGroup 1 0x400280030026001c18c800b07120e4c1cb8249047208ec0048a83001a05e42838509012a0a7408580b502d20502006c41f0619002e005841f0013) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20832 : (runProg 6 (evenMask 217) (s20832,get4 s20832 0) p20832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4748 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z5942,Z963,Z963⟩,⟨Z2204,Z7058,Z2204,Z2204⟩,Z3460⟩,⟨⟨(R u1 Z211 1),(R Z4920 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1271 90),Z6139,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2478,Z7280,Z2478,Z2478⟩,Z3759⟩,⟨⟨Z472,(R Z5176 u106 106),Z472,Z472⟩,⟨Z1499,Z6482,Z1499,Z1499⟩,⟨(R u49 Z2932 49),(R Z7729 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4052⟩,⟨⟨Z708,(R Z5733 u106 106),Z708,Z708⟩,⟨(R u102 Z1901 102),Z6738,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z3199 u54 54),Z4492⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z982 20) 24),Z5992,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7129,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3578⟩,⟨⟨(R u102 Z288 102),(R Z5009 u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6203,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2539 113),Z7359,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3848⟩,⟨⟨(R u79 Z539 79),(R Z5451 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6548,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2979,Z7763,Z2979,Z2979⟩,Z4140⟩,⟨⟨(R u15 Z741 15),(R Z5817 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1983,Z6778,Z1983,Z1983⟩,(R u127 Z3254 127),(R Z4621 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4856 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1108 86),Z6032,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2345,Z7167,Z2345,Z2345⟩,Z3641⟩,⟨⟨(R u79 Z340 79),(R Z5048 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1399 20),Z6254,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2633 113),(R Z7584 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3880⟩,⟨⟨(R u108 Z595 108),(R Z5601 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6600,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R Z7822 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4322⟩,⟨⟨(R u15 Z760 15),(R Z5838 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6868 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3271 63),(R Z4657 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4890,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z6074 u104 104),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u102 Z2389 102),(R (R Z7241 u94 94) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3703⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5135 u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1436 90),Z6347,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 Z2815 63),Z7677,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4008⟩,⟨⟨(R u79 Z657 79),(R Z5660 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z6660,Z1808,Z1808⟩,(R u108 Z3114 108),Z4422⟩,⟨⟨Z810,Z5855,Z810,Z810⟩,⟨(R Z2133 u106 106),(R Z6982 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3372,(R Z4710 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4755,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z5960,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2214 u44 44),Z7081,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3467⟩,⟨⟨(R u65 Z237 65),Z4979,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1316 90),Z6156,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2499 108),Z7328,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3763⟩,⟨⟨(R Z485 u26 26),Z5183,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1516,(R (R Z6507 u94 94) u104 104),Z1516,Z1516⟩,⟨(R u113 Z2947 113),Z7740,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4076⟩,⟨⟨Z719,Z5738,Z719,Z719⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6748,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R u63 Z3235 63),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4810 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z986 20),Z5998,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2303,Z7134,Z2303,Z2303⟩,Z3596⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5030,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1343,Z6220,Z1343,Z1343⟩,⟨(R u49 Z2545 49),Z7387,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3860⟩,⟨⟨(R u79 Z550 79),(R Z5461 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),Z6559,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u90 Z2995 90),Z7775,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4160⟩,⟨⟨(R u79 Z745 79),(R Z5821 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R Z6822 u104 104),Z2016,Z2016⟩,(R u127 Z3259 127),Z4628⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),Z6044,(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨Z2351,(R Z7177 u94 94),Z2351,Z2351⟩,Z3649⟩,⟨⟨(R u79 Z346 79),(R Z5053 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1403 20),(R Z6268 u104 104),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2647,Z7622,Z2647,Z2647⟩,Z3885⟩,⟨⟨(R u108 Z610 108),(R Z5607 u126 126),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6615,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z3082,Z7839,Z3082,Z3082⟩,(R Z4342 u106 106)⟩,⟨⟨(R u15 Z764 15),(R Z5843 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2095,Z6882,Z2095,Z2095⟩,(R u127 Z3297 127),(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4897 u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z6090,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7250 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3716⟩,⟨⟨(R u1 Z414 1),Z5143,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z6420,Z1452,Z1452⟩,⟨(R u127 Z2849 127),(R Z7693 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4024 u106 106)⟩,⟨⟨Z669,Z5693,Z669,Z669⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6672,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z3124,(R Z4444 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5859 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2142,Z7010,Z2142,Z2142⟩,Z3412,(R Z4718 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4761 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),Z5968,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2241,Z7108,Z2241,Z2241⟩,Z3517⟩,⟨⟨(R Z269 u38 38),(R Z4990 u126 126),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1323 90),Z6170,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2515 49),Z7340,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3774⟩,⟨⟨(R u90 Z499 90),Z5188,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6520 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2956 113),Z7747,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4100⟩,⟨⟨(R Z723 u94 94),Z5743,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6760,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u63 Z3242 63),Z4524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4834,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),(R Z6004 u104 104),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2319,Z7146,Z2319,Z2319⟩,Z3618⟩,⟨⟨(R u15 Z309 15),(R Z5037 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨(R u49 Z2597 49),Z7422,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3866⟩,⟨⟨(R u79 Z557 79),(R (R Z5491 u106 106) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3025 63),Z7786,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4170⟩,⟨⟨(R u79 Z749 79),(R Z5825 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2027 u104 104),(R Z6835 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3263 127),Z4636⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z6060 u94 94),Z1168,Z1168⟩,⟨Z2358,Z7185,Z2358,Z2358⟩,Z3668⟩,⟨⟨Z366,Z5091,Z366,Z366⟩,⟨Z1413,Z6292,Z1413,Z1413⟩,⟨(R u100 Z2681 100),(R Z7645 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3980⟩,⟨⟨(R u15 Z621 15),Z5638,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,Z6625,Z1785,Z1785⟩,(R Z3095 u44 44),Z4354⟩,⟨⟨(R u79 Z785 79),(R (R Z5847 u106 106) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2108,(R Z6906 u94 94),Z2108,Z2108⟩,Z3318,Z4680⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4901 u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1235,Z6100,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3724⟩,⟨⟨(R u65 Z437 65),(R Z5147 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6440,Z1471,Z1471⟩,⟨(R u24 Z2878 24),(R Z7711 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z4032⟩,⟨⟨Z688,(R Z5704 u126 126),Z688,Z688⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6708,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u63 Z3140 63),(R Z4458 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5867 u120 120) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,Z7037,Z2146,Z2146⟩,Z3432,(R (R Z4728 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4765 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),(R Z5986 u94 94),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7121 u94 94) u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3560⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4999 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1330 90),(R Z6192 u94 94),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2532 113),(R Z7350 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3829⟩,⟨⟨(R u15 Z518 15),(R Z5192 u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6539,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2966,(R Z7753 u104 104),Z2966,Z2966⟩,(R Z4120 u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z5749 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z6768 u94 94),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u127 Z3250 127),(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4846 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),Z6018,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2338,(R Z7157 u104 104),Z2338,Z2338⟩,Z3633⟩,⟨⟨(R u79 Z328 79),Z5042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,Z6246,Z1390,Z1390⟩,⟨(R u113 Z2622 113),Z7452,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3875⟩,⟨⟨(R Z588 u44 44),(R Z5503 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3051 127),Z7804,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4186 u126 126)⟩,⟨⟨(R u79 Z754 79),Z5833,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2039,Z6844,Z2039,Z2039⟩,(R u63 Z3267 63),(R Z4648 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4885 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z6066,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,Z7228,Z2367,Z2367⟩,Z3691⟩,⟨⟨(R Z400 u88 88),Z5116,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1424 90),Z6320,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2719 49),Z7666,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4000⟩,⟨⟨(R u79 Z646 79),Z5648,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),(R Z6639 u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u108 Z3107 108),Z4362⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5851 u106 106) u120 120) u126 126),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2125,Z6929,Z2125,Z2125⟩,Z3326,Z4696⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4910,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1264 90),Z6120,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2468,(R Z7274 u104 104),Z2468,Z2468⟩,Z3739⟩,⟨⟨(R u65 Z449 65),(R Z5169 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),Z6464,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2920 49),(R Z7719 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4040 u120 120)⟩,⟨⟨Z694,Z5726,Z694,Z694⟩,⟨(R Z1892 u38 38),(R Z6720 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z3175 u117 117) u126 126),Z4482⟩,⟨⟨(R u20 Z922 20),(R (R Z5872 u120 120) u126 126),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2156,Z7047,Z2156,Z2156⟩,Z3439,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4749,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5954,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2209,Z7062,Z2209,Z2209⟩,Z3462⟩,⟨⟨(R u1 Z212 1),Z4955,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1277,Z6140,Z1277,Z1277⟩,⟨(R Z2479 u44 44),Z7282,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3760⟩,⟨⟨(R Z480 u26 26),(R (R Z5177 u106 106) u126 126),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1503,Z6484,Z1503,Z1503⟩,⟨(R u113 Z2940 113),(R Z7734 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4062⟩,⟨⟨Z710,(R Z5734 u106 106),Z710,Z710⟩,⟨(R u102 Z1906 102),Z6742,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3200,Z4494⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4806 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z983 20) 24),Z5994,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2300,(R Z7130 u104 104),Z2300,Z2300⟩,Z3579⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5010,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u90 Z1339 90) u94 94),Z6204,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z7361,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,Z3854⟩,⟨⟨(R u79 Z543 79),(R Z5453 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6555,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2982,Z7765,Z2982,Z2982⟩,Z4142⟩,⟨⟨(R u79 Z742 79),(R Z5818 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1984,Z6790,Z1984,Z1984⟩,(R u127 Z3255 127),(R Z4622 u106 106)⟩⟩,⟨⟨⟨Z87,Z4857,Z87,Z87⟩,⟨(R u118 (R u86 Z1109 86) 118),Z6036,(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2347,Z7169,Z2347,Z2347⟩,Z3642⟩,⟨⟨(R u79 Z341 79),(R Z5050 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,Z6256,Z1400,Z1400⟩,⟨(R u113 Z2635 113),Z7596,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3881⟩,⟨⟨(R u108 Z604 108),Z5604,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6604 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),(R Z7829 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4326⟩,⟨⟨(R u15 Z761 15),(R Z5839 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2055 u36 36),Z6870,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u63 Z3272 63),(R Z4658 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4891 u120 120),Z139,Z139⟩,⟨(R u24 (R u20 Z1189 20) 24),Z6080,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z7244 u94 94),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3707⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5136,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1439,(R Z6408 u94 94),Z1439,Z1439⟩,⟨(R u63 Z2820 63),Z7684,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z4018⟩,⟨⟨(R u79 Z658 79),Z5661,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z6663,Z1809,Z1809⟩,(R u108 Z3116 108),Z4424⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5856 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z6985 u94 94) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3375,(R Z4712 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5962,Z969,Z969⟩,⟨(R u108 Z2217 108),Z7101,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3493⟩,⟨⟨(R u65 Z239 65),Z4980,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1317 90),Z6158,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2504 u104 104),(R Z7332 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3764⟩,⟨⟨(R u90 Z488 90),(R Z5184 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6508 u94 94) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2952 113),(R Z7741 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4092⟩,⟨⟨(R Z720 u94 94),Z5739,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1957 102),Z6752,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z3237 63),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z987 20) 24),Z5999,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z2312,Z7136,Z2312,Z2312⟩,Z3613⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5031,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1364,Z6222,Z1364,Z1364⟩,⟨(R u49 Z2549 49),Z7394,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3861⟩,⟨⟨(R u79 Z551 79),Z5462,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,Z6560,Z1659,Z1659⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),(R Z7776 u104 104),(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩,(R Z4162 u106 106)⟩,⟨⟨(R u79 Z746 79),(R (R Z5822 u106 106) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2022,Z6826,Z2022,Z2022⟩,(R u127 Z3260 127),Z4630⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,Z6052,Z1129,Z1129⟩,⟨Z2352,Z7178,Z2352,Z2352⟩,Z3661⟩,⟨⟨Z353,(R (R Z5055 u120 120) u126 126),Z353,Z353⟩,⟨Z1404,Z6272,Z1404,Z1404⟩,⟨(R u20 Z2656 20),Z7629,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3886⟩,⟨⟨(R u108 Z611 108),(R Z5625 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨Z3086,Z7841,Z3086,Z3086⟩,(R Z4344 u106 106)⟩,⟨⟨(R u15 Z765 15),(R (R Z5844 u106 106) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,Z6889,Z2096,Z2096⟩,(R u127 Z3300 127),(R (R Z4672 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4898 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z6091,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7251,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3718⟩,⟨⟨(R u1 Z415 1),Z5144,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1454,(R Z6424 u104 104),Z1454,Z1454⟩,⟨(R u127 Z2850 127),(R Z7694 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4026⟩,⟨⟨Z671,Z5694,Z671,Z671⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6691,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z3127 63),Z4448⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5863 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2143,(R Z7018 u104 104),Z2143,Z2143⟩,Z3417,(R Z4720 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z975 20) 24),Z5970,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7112,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3524⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4991,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),Z6172,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2518 49),(R Z7343 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3805⟩,⟨⟨(R u90 Z502 90),(R Z5189 u126 126),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6524 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2958 113),(R Z7748 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4104⟩,⟨⟨(R u15 Z727 15),(R Z5744 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6761,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u63 Z3247 63),Z4530⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4835 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z6008,Z1023,Z1023⟩,⟨Z2326,Z7151,Z2326,Z2326⟩,Z3619⟩,⟨⟨(R u15 Z315 15),(R Z5038 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1376,Z6234,Z1376,Z1376⟩,⟨(R u49 Z2598 49),(R Z7427 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3868⟩,⟨⟨Z565,(R Z5492 u106 106),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z3037 63),Z7793,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4172⟩,⟨⟨(R u79 Z750 79),Z5826,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),(R Z6836 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3264,(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4882 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,Z6062,Z1174,Z1174⟩,⟨Z2360,Z7187,Z2360,Z2360⟩,Z3686⟩,⟨⟨(R u24 Z369 24),(R Z5095 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u20 Z1414 20),(R Z6308 u94 94),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u120 120),Z7646,(R (R (R Z2695 u84 84) u114 114) u120 120),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,Z3990⟩,⟨⟨(R u15 Z622 15),(R Z5640 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),Z6627,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3096 u44 44),Z4356⟩,⟨⟨(R u79 Z786 79),(R Z5848 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2109,Z6914,Z2109,Z2109⟩,Z3319,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4902 u120 120) u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1259 u26 26),Z6104,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3733⟩,⟨⟨(R u65 Z440 65),Z5166,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z6452 u94 94),Z1490,Z1490⟩,⟨(R u24 Z2879 24),(R (R Z7714 u94 94) u104 104),(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z4034⟩,⟨⟨Z689,(R (R Z5706 u120 120) u126 126),Z689,Z689⟩,⟨(R (R u100 Z1867 100) u104 104),Z6713,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u127 Z3162 127),(R Z4460 u120 120)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5869 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2153,Z7038,Z2153,Z2153⟩,Z3433,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),(R Z5988 u94 94),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7124 u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3561⟩,⟨⟨(R u86 Z281 86),Z5004,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1334 90),Z6195,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2533 113),(R Z7352 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3830⟩,⟨⟨(R u15 Z519 15),Z5432,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,Z6540,Z1606,Z1606⟩,⟨Z2968,Z7755,Z2968,Z2968⟩,Z4130⟩,⟨⟨(R u15 Z734 15),(R Z5750 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6769,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u127 Z3251 127),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4851,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1052 86),Z6019,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2342,Z7159,Z2342,Z2342⟩,Z3635⟩,⟨⟨(R u79 Z331 79),Z5043,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,Z6248,Z1392,Z1392⟩,⟨(R u113 Z2623 113),(R Z7470 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3876⟩,⟨⟨(R Z589 u44 44),(R Z5506 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6590,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3056 127),Z7807,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4188 u126 126)⟩,⟨⟨(R u79 Z755 79),(R Z5834 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,Z6847,Z2040,Z2040⟩,(R u63 Z3268 63),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4886 u106 106) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z6067,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2376 102),Z7232,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3696⟩,⟨⟨(R Z401 u104 104),(R Z5120 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1427,Z6336,Z1427,Z1427⟩,⟨(R Z2724 u54 54),(R Z7669 u104 104),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z4002⟩,⟨⟨(R u79 Z647 79),Z5655,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1797 100),(R Z6640 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u108 Z3109 108),Z4364⟩,⟨⟨(R u79 Z792 79),(R (R Z5852 u106 106) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2128,Z6972,Z2128,Z2128⟩,Z3327,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4916,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1265 90),Z6131,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2469,(R Z7275 u104 104),Z2469,Z2469⟩,Z3741⟩,⟨⟨(R u65 Z452 65),(R Z5173 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1495 u94 94),(R Z6468 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2921 49),(R Z7720 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4044⟩,⟨⟨Z695,Z5728,Z695,Z695⟩,⟨(R Z1893 u38 38),Z6727,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3187,Z4484⟩,⟨⟨Z960,Z5882,Z960,Z960⟩,⟨(R Z2159 u44 44),Z7049,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3452,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4750 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),Z5955,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2210 u44 44),Z7064,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3463⟩,⟨⟨(R u1 Z213 1),(R Z4959 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R Z6144 u104 104),Z1280,Z1280⟩,⟨(R u108 Z2492 108),Z7289,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3761⟩,⟨⟨(R Z483 u26 26),Z5178,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1504,(R Z6496 u94 94),Z1504,Z1504⟩,⟨(R u113 Z2943 113),Z7735,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4064⟩,⟨⟨Z715,(R (R Z5735 u106 106) u120 120),Z715,Z715⟩,⟨(R Z1923 u117 117),Z6744,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z3201 u54 54),Z4496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z984 20),Z5995,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2301,Z7131,Z2301,Z2301⟩,Z3589⟩,⟨⟨(R u86 Z290 86),(R Z5011 u126 126),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z6208 u104 104),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u49 Z2543 49),(R Z7380 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3858⟩,⟨⟨(R u79 Z544 79),(R Z5457 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1655 u94 94),Z6556,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2989 u26 26),Z7767,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4144⟩,⟨⟨(R u79 Z743 79),(R Z5819 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,Z6815,Z1989,Z1989⟩,(R u127 Z3257 127),(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4858 u126 126),Z88,Z88⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6038,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2348,Z7171,Z2348,Z2348⟩,Z3644⟩,⟨⟨(R u79 Z343 79),(R Z5051 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,Z6260,Z1401,Z1401⟩,⟨(R u113 Z2636 113),(R Z7612 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3882⟩,⟨⟨(R u108 Z606 108),(R Z5605 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1736 u36 36),Z6607,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z3071,(R Z7831 u104 104),Z3071,Z3071⟩,Z4328⟩,⟨⟨(R u15 Z762 15),(R (R Z5840 u106 106) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z6873,Z2083,Z2083⟩,(R u63 Z3274 63),(R Z4660 u106 106)⟩⟩,⟨⟨⟨Z141,Z4894,Z141,Z141⟩,⟨(R u24 Z1191 24),Z6087,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2401,(R Z7245 u94 94),Z2401,Z2401⟩,Z3708⟩,⟨⟨Z406,Z5140,Z406,Z406⟩,⟨(R Z1445 u84 84),Z6412,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 Z2823 63),(R (R Z7690 u94 94) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z4020⟩,⟨⟨(R u79 Z659 79),Z5683,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z6664,Z1817,Z1817⟩,(R u108 Z3117 108),Z4438⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R Z6988 u94 94),Z2135,Z2135⟩,Z3376,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z971 20) 24),Z5964,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u108 Z2223 108),Z7106,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3495⟩,⟨⟨Z244,(R Z4984 u106 106),Z244,Z244⟩,⟨(R u90 Z1318 90),Z6160,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2509 49),Z7333,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3765⟩,⟨⟨(R u90 Z491 90),(R Z5186 u126 126),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2953 113),Z7742,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4096 u106 106)⟩,⟨⟨(R Z721 u94 94),(R Z5740 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6753 u94 94),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R u63 Z3239 63),(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4812 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z988 20) 24),Z6000,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z2313,Z7139,Z2313,Z2313⟩,Z3615⟩,⟨⟨Z300,Z5032,Z300,Z300⟩,⟨Z1366,Z6224,Z1366,Z1366⟩,⟨(R u49 Z2551 49),Z7413,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3863⟩,⟨⟨(R u79 Z555 79),(R Z5463 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6567,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3018,(R Z7781 u104 104),Z3018,Z3018⟩,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z747 79),Z5823,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2024 u104 104),(R Z6829 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3261 127),Z4632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1130 24),Z6056,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2354,(R Z7181 u104 104),Z2354,Z2354⟩,Z3663⟩,⟨⟨(R u24 Z356 24),(R Z5056 u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u20 Z1411 20),Z6280,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2658,(R Z7639 u94 94),Z2658,Z2658⟩,(R Z3946 u106 106)⟩,⟨⟨Z612,(R Z5634 u106 106),Z612,Z612⟩,⟨Z1782,Z6619,Z1782,Z1782⟩,⟨(R Z3092 u44 44),Z7850,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4348⟩,⟨⟨(R u15 Z767 15),(R Z5845 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2104,(R Z6894 u104 104),Z2104,Z2104⟩,(R (R Z3316 u120 120) u126 126),Z4676⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4899,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z6092,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7253,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3719⟩,⟨⟨(R u1 Z426 1),(R Z5145 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,Z6428,Z1456,Z1456⟩,⟨(R u127 Z2852 127),(R Z7696 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4028⟩,⟨⟨Z676,(R Z5699 u120 120),Z676,Z676⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6692,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u63 Z3128 63),Z4452⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5864,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,Z7026,Z2144,Z2144⟩,Z3418,(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z976 20) 24),Z5978,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u108 Z2275 108),Z7117,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3525⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4995 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1328 90),Z6184,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2524 49),(R (R Z7346 u94 94) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3823⟩,⟨⟨(R Z507 u106 106),(R Z5190 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6535,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2961,(R Z7750 u104 104),Z2961,Z2961⟩,Z4108⟩,⟨⟨(R u15 Z730 15),(R Z5747 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1968 102),Z6763,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3248 127),Z4536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4838,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),Z6015,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,(R Z7152 u104 104),Z2327,Z2327⟩,Z3620⟩,⟨⟨(R u15 Z318 15),(R (R Z5039 u106 106) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1388,Z6242,Z1388,Z1388⟩,⟨(R u49 Z2610 49),Z7430,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3873⟩,⟨⟨Z579,Z5495,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3045 127),(R Z7797 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4176⟩,⟨⟨(R u79 Z751 79),(R Z5827 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R Z6838 u94 94),Z2029,Z2029⟩,(R u63 Z3265 63),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4883 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),Z6063,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2361,Z7201,Z2361,Z2361⟩,Z3689⟩,⟨⟨(R u24 Z372 24),(R Z5099 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1421 90),Z6312,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2712 49),Z7648,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3992⟩,⟨⟨(R u15 Z634 15),Z5643,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),Z6628,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3097 u44 44),(R Z4358 u120 120)⟩,⟨⟨(R u79 Z787 79),(R (R Z5849 u106 106) u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,Z6916,Z2121,Z2121⟩,Z3320,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4903 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1260 u26 26),Z6106,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7266,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3735⟩,⟨⟨(R u65 Z441 65),Z5167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,Z6456,Z1491,Z1491⟩,⟨(R Z2880 u54 54),(R (R Z7715 u94 94) u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z4036⟩,⟨⟨Z690,(R Z5707 u126 126),Z690,Z690⟩,⟨Z1885,Z6714,Z1885,Z1885⟩,(R u127 Z3163 127),(R Z4468 u126 126)⟩,⟨⟨(R u90 (R u86 Z907 86) 90),(R (R Z5870 u120 120) u126 126),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2154,(R Z7042 u94 94),Z2154,Z2154⟩,Z3434,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z5990,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7127 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3572⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5007,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R u90 Z1335 90) u94 94),Z6196,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u113 Z2537 113),Z7356,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3842⟩,⟨⟨(R u15 Z525 15),(R Z5440 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u24 Z1617 24),(R Z6544 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2976,Z7756,Z2976,Z2976⟩,Z4132⟩,⟨⟨(R u15 Z735 15),(R (R Z5751 u120 120) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1978,Z6775,Z1978,Z1978⟩,(R u127 Z3252 127),(R Z4550 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4852 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1057 86),Z6020,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2343,Z7160,Z2343,Z2343⟩,Z3637⟩,⟨⟨(R u79 Z334 79),(R Z5044 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R Z6250 u94 94),Z1393,Z1393⟩,⟨(R u113 Z2624 113),Z7478,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3878⟩,⟨⟨(R Z590 u44 44),(R (R Z5507 u120 120) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,⟨(R u127 Z3057 127),Z7814,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4318⟩,⟨⟨(R u79 Z757 79),(R Z5835 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,(R Z6865 u104 104),Z2050,Z2050⟩,(R u63 Z3269 63),(R Z4653 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4887 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z6070,Z1181,Z1181⟩,⟨Z2378,Z7235,Z2378,Z2378⟩,Z3697⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5125,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1432 90),Z6338,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2806,(R Z7670 u104 104),Z2806,Z2806⟩,Z4004⟩,⟨⟨(R u79 Z648 79),(R Z5656 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1799 100),(R Z6644 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u108 Z3111 108),(R Z4366 u126 126)⟩,⟨⟨(R u79 Z793 79),Z5853,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2130 u106 106),(R Z6975 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3353,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4917,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1267 90),Z6132,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2475 u44 44),(R Z7277 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3756⟩,⟨⟨Z455,(R Z5174 u106 106),Z455,Z455⟩,⟨(R Z1496 u94 94),Z6472,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2929 49),(R Z7722 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4046 u126 126)⟩,⟨⟨Z702,Z5730,Z702,Z702⟩,⟨(R Z1894 u38 38),Z6728,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3196,(R Z4486 u106 106)⟩,⟨⟨Z961,Z5886,Z961,Z961⟩,⟨Z2189,Z7050,Z2189,Z2189⟩,Z3456,(R Z4744 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4753,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z5956,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2212 u44 44),Z7067,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3465⟩,⟨⟨(R u65 Z232 65),(R Z4963 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z6148,Z1287,Z1287⟩,⟨(R u108 Z2493 108),Z7291,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3762⟩,⟨⟨(R Z484 u26 26),Z5179,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1510,(R Z6500 u94 94),Z1510,Z1510⟩,⟨(R u113 Z2946 113),Z7737,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4072⟩,⟨⟨(R Z718 u94 94),(R (R Z5737 u106 106) u126 126),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1955 102),Z6747,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3233 63),Z4500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z985 20),Z5996,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2302,Z7133,Z2302,Z2302⟩,Z3595⟩,⟨⟨(R u102 Z291 102),(R Z5029 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,Z6212,Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R Z7382 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3859⟩,⟨⟨(R u79 Z545 79),Z5460,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6558,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2990 u26 26),Z7770,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4148⟩,⟨⟨(R u79 Z744 79),(R (R Z5820 u106 106) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2002,(R Z6818 u94 94),Z2002,Z2002⟩,(R u127 Z3258 127),Z4626⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4876 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z6040,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2349,Z7176,Z2349,Z2349⟩,Z3645⟩,⟨⟨(R u79 Z344 79),Z5052,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1402 20),Z6264,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2645,(R Z7614 u104 104),Z2645,Z2645⟩,Z3883⟩,⟨⟨(R u108 Z607 108),Z5606,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1737 u38 38),Z6608,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3073,Z7837,Z3073,Z3073⟩,Z4340⟩,⟨⟨(R u15 Z763 15),(R (R Z5842 u106 106) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,Z6880,Z2084,Z2084⟩,(R u127 Z3296 127),(R (R Z4662 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4895 u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 Z1192 24),Z6088,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7247 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3715⟩,⟨⟨(R u1 Z408 1),(R Z5141 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,Z6416,Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R Z7691 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4022 u106 106)⟩,⟨⟨(R u79 Z660 79),(R Z5689 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6669,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z3119,Z4440⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5858,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,Z7000,Z2141,Z2141⟩,Z3380,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),Z5966,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z2224 108),(R Z7107 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3496⟩,⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R u90 Z1322 90),Z6168,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2510 49),(R Z7336 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3773⟩,⟨⟨(R u90 Z497 90),(R Z5187 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6517 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2955 113),Z7744,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4098⟩,⟨⟨(R Z722 u94 94),(R Z5742 u126 126),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1959 102),(R Z6757 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3241 63),(R Z4512 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4831 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z6002 u104 104),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2318,Z7144,Z2318,Z2318⟩,Z3616⟩,⟨⟨(R u15 Z308 15),(R Z5036 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,Z6231,Z1369,Z1369⟩,⟨Z2594,Z7417,Z2594,Z2594⟩,Z3864⟩,⟨⟨(R u79 Z556 79),(R Z5490 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6568,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3024 63),Z7783,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4168⟩,⟨⟨(R u79 Z748 79),Z5824,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2025 u104 104),(R (R Z6832 u94 94) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3262 127),Z4634⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4880 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z6059 u94 94),Z1167,Z1167⟩,⟨Z2355,Z7184,Z2355,Z2355⟩,Z3665⟩,⟨⟨(R u24 Z365 24),Z5090,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u20 Z1412 20),Z6284,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u20 Z2665 20),(R Z7640 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3976⟩,⟨⟨Z618,(R (R Z5635 u106 106) u120 120),Z618,Z618⟩,⟨Z1783,Z6620,Z1783,Z1783⟩,(R Z3094 u44 44),Z4352⟩,⟨⟨(R u15 Z768 15),(R (R Z5846 u106 106) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,Z6901,Z2107,Z2107⟩,Z3317,Z4678⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4900 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1202 24),Z6099,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7254,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3722⟩,⟨⟨(R u65 Z434 65),Z5146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6438,Z1470,Z1470⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7701 u94 94),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z4030⟩,⟨⟨Z678,(R Z5702 u120 120),Z678,Z678⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6700,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z3138 63),Z4456⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5865 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2145,Z7031,Z2145,Z2145⟩,Z3420,(R (R Z4726 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z977 20) 24),Z5984,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7118 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3553⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4997,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1329 90),Z6188,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2531 113),(R Z7349 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3828⟩,⟨⟨Z512,(R (R Z5191 u120 120) u126 126),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6536,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2965,(R Z7751 u104 104),Z2965,Z2965⟩,(R Z4112 u120 120)⟩,⟨⟨(R u15 Z731 15),Z5748,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6767,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,(R u127 Z3249 127),Z4540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4845,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),Z6016,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2331,(R Z7154 u104 104),Z2331,Z2331⟩,Z3632⟩,⟨⟨(R u15 Z320 15),(R (R Z5041 u106 106) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6244,Z1389,Z1389⟩,⟨(R u113 Z2621 113),(R (R Z7437 u94 94) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3874⟩,⟨⟨(R Z587 u44 44),Z5499,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3049 127),(R Z7802 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u79 Z753 79),Z5828,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2038,Z6842,Z2038,Z2038⟩,(R u63 Z3266 63),(R Z4646 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4884 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),Z6064,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z7227 u94 94),Z2364,Z2364⟩,Z3690⟩,⟨⟨(R u24 Z373 24),(R Z5101 u126 126),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u90 Z1423 90),Z6316,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2713 49),Z7651,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3998⟩,⟨⟨(R u79 Z645 79),(R Z5644 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R Z6632 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u108 Z3100 108),(R Z4360 u120 120)⟩,⟨⟨(R u79 Z788 79),(R (R Z5850 u106 106) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,Z6928,Z2122,Z2122⟩,Z3324,(R Z4692 u126 126)⟩⟩,⟨⟨⟨Z194,Z4909,Z194,Z194⟩,⟨(R u90 Z1262 90),Z6108,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2454,Z7271,Z2454,Z2454⟩,Z3737⟩,⟨⟨(R u65 Z446 65),Z5168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,Z6460,Z1493,Z1493⟩,⟨Z2912,(R (R Z7717 u94 94) u104 104),Z2912,Z2912⟩,(R Z4038 u120 120)⟩,⟨⟨Z691,(R Z5725 u106 106),Z691,Z691⟩,⟨Z1886,Z6719,Z1886,Z1886⟩,(R u127 Z3166 127),Z4472⟩,⟨⟨Z917,(R Z5871 u126 126),Z917,Z917⟩,⟨Z2155,Z7043,Z2155,Z2155⟩,Z3437,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4802,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z981 20) 24),Z5991,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7128,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3575⟩,⟨⟨(R u86 Z287 86),Z5008,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u90 Z1336 90) u94 94),Z6200,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u113 Z2538 113),Z7358,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3847⟩,⟨⟨(R u15 Z531 15),Z5443,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,Z6547,Z1629,Z1629⟩,⟨Z2977,Z7758,Z2977,Z2977⟩,Z4138⟩,⟨⟨(R u15 Z737 15),(R Z5752 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1980,Z6776,Z1980,Z1980⟩,(R u127 Z3253 127),(R Z4552 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z6028,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2344,Z7162,Z2344,Z2344⟩,Z3639⟩,⟨⟨(R u79 Z335 79),Z5047,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R Z6252 u94 94),Z1394,Z1394⟩,⟨(R u113 Z2632 113),Z7485,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3879⟩,⟨⟨(R Z591 u44 44),Z5587,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6597,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z3061 127),(R Z7819 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4320⟩,⟨⟨(R u15 Z759 15),(R (R Z5836 u120 120) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6866 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z3270 63),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4888 u106 106) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z6071,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u102 Z2383 102),(R Z7238 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3701⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5134,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1433 90),Z6340,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2814 63),Z7675,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4006⟩,⟨⟨(R u79 Z656 79),Z5659,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1800 100),(R Z6652 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u108 Z3113 108),(R Z4368 u126 126)⟩,⟨⟨(R u79 Z794 79),(R Z5854 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2131 u106 106),Z6978,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3357,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4919,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1268 90),Z6136,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2477 u44 44),Z7279,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3758⟩,⟨⟨Z459,(R (R Z5175 u106 106) u120 120),Z459,Z459⟩,⟨(R Z1497 u94 94),Z6480,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2930 49),(R Z7727 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4048 u126 126)⟩,⟨⟨Z704,(R Z5731 u126 126),Z704,Z704⟩,⟨(R u102 Z1899 102),(R Z6737 u94 94),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3198 u54 54),(R Z4488 u106 106)⟩,⟨⟨Z962,Z5922,Z962,Z962⟩,⟨Z2203,Z7052,Z2203,Z2203⟩,Z3458,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20832 ok20832)
