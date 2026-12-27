import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 115461874925636) (lf 57349)) (node (lf 1269911) (lf 918844288233209928) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 9150512887853136592924) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 778332) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778631) (lf 3441009) (lf 909830484996472892) (lf 10268778631)) (node (lf 92487031301390908245950482) (lf 837755296490422288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 123152819290158) (lf 16443400389) (lf 16443400389)) (node (lf 2039929) (lf 8559919828922833928200) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 136347495456784) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 981902372551442448) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441861148) (lf 8265123232001670463546) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 93467883945996) (lf 1056879) (lf 1056879))) (node (node (lf 10805780629) (lf 109964249595950) (lf 10805780629) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 8265060162915189489688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1008926170815397978) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 846758097833099284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3293515) (lf 14093615186) (lf 1335431)) (node (lf 1843361) (lf 1135019269370642508) (lf 1843361) (lf 1843361)) (node (lf 112713566560397) (lf 837768490630152238) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 1099000915765919782) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3473785) (lf 9003056050843736145988) (lf 13624270987)) (node (lf 31339638579221) (lf 123151745138704) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134423) (lf 9150422829054728552500) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 108860778528776) (lf 16712114409) (lf 16712114409))) (node (node (lf 29138736029701) (lf 918823944382414872) (lf 29138736029701) (lf 29138736029701)) (node (lf 1126002723126591642) (lf 6641530511643681980440) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695200) (lf 9150512912042392404040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 6567806579146423091212) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 136352529055790) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 9298275989428408090648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 14966390792) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 8707908119275567382548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 801731996895559718) (lf 10000343173)) (node (lf 1908903) (lf 1117012567442522202) (lf 1908903) (lf 1908903)) (node (lf 16040714439) (lf 900822184887795758) (lf 16040714439) (lf 16040714439)) (node (lf 13724918087124272316468) (lf 1062957271447494724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134153036538034) (lf 963870381587218448) (lf 134153036538034) (lf 134153036538034)) (node (lf 2039961) (lf 981883682330198068) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 891787497708126216) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147990677) (lf 810737553593761820) (lf 12147990677) (lf 12147990677)) (node (lf 103916399665309) (lf 963853888912736280) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876131) (lf 8265069198701746569292) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 98963563118627) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512009) (lf 8043591149838238384156) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603)) (node (lf 3506477) (lf 127554758180906) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 891820483057057848) (lf 11208351879)) (node (lf 164930771042316) (lf 83565970915344) (lf 164930771042316) (lf 164930771042316)) (node (lf 50033618214931) (lf 1008918473160097838) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 1044950569250971730) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 107214866432016) (lf 13892706439) (lf 13892706439)) (node (lf 100617260679318) (lf 963880277192015888) (lf 100617260679318) (lf 100617260679318)) (node (lf 999919527894007962) (lf 9298140897932261146678) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672121417788) (lf 7748542312855034740744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 819738702581776408) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 963883577471844430) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 97866467393556) (lf 3260681) (lf 3260681))) (node (node (lf 270359) (lf 1135007172595253302) (lf 270359) (lf 270359)) (node (lf 99740291233316286277107722) (lf 7527172387765978988572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 11140849702) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522871) (lf 13556596792) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 134153572876356) (lf 548869)) (node (lf 999887088542466190) (lf 109962102440008) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625468997) (lf 9298122869240100470812) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 15838576735) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13490135177) (lf 3539313) (lf 8707908141265799938108) (lf 13490135177)) (node (lf 133602945179827) (lf 1008892084880637968) (lf 133602945179827) (lf 133602945179827)) (node (lf 1613973) (lf 138546787516462) (lf 1613973) (lf 1613973)) (node (lf 70926621122665) (lf 6936642379230459625480) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 138546787147792) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 1135024762163740688) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 107761535320076) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 113262784528430) (lf 1269787) (lf 1269787)) (node (lf 47833655336967) (lf 8043708241229526974488) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 1135026961187209306) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 846758099980615700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3359055) (lf 15570108508) (lf 1597579)) (node (lf 417827) (lf 113262784806990) (lf 417827) (lf 417827)) (node (lf 15906480269) (lf 963869282075574318) (lf 15906480269) (lf 15906480269)) (node (lf 16577880275) (lf 122608700391480) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1044943972181180486) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 819754091852234768) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 8265042163909842763828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 127552476479496) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931262867980292) (lf 963877532842246168) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 7895909108658213191704) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 9298122893429356281928) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 6936777489418304241676) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 138551552344110) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 900805692213280796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 945830694914506760) (lf 16712016073) (lf 16712016073)) (node (lf 3211559) (lf 107763280150566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7305712387385840779306) (lf 13221666949)) (node (lf 1400875) (lf 123158389456992) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 1008908577555300398) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114419) (lf 1004418178912763974) (lf 16712114419) (lf 16712114419))) (node (node (lf 112160656171140) (lf 138551552344099) (lf 112160656171140) (lf 112160656171140)) (node (lf 134153036538004) (lf 1116992771199516688) (lf 134153036538004) (lf 134153036538004)) (node (lf 1117015867253129368) (lf 9298167918430513791028) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 8560136001704948105224) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 3691192343) (lf 3691192343)) (node (lf 16980091061) (lf 1116976278525034520) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 9298122895628379537484) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 8707745985290935238668) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 1135006073083625524) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012101) (lf 9297969746852769595420) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 1044912086343999500) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 103366038880306) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 1062957271447273528) (lf 13356032135)) (node (lf 164933992415244) (lf 900803493189845008) (lf 164933992415244) (lf 164933992415244)) (node (lf 12470512451469747699730) (lf 981897974504865838) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 129749620613212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 112163272884240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986125593821334) (lf 1117002666804314128) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 7527172404258653405242) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180221) (lf 1044909887320719368) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759301653) (lf 107212853608476) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630403) (lf 7896044216647034552344) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1008919573745631310) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 108861583835156) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 918836589504331834) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 900805694897848348) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554371817700) (lf 14966734898) (lf 138554371817700) (lf 138554371817700)) (node (lf 3309881) (lf 15838576696) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 963882483530252364) (lf 6509830173) (lf 6509830173)) (node (lf 12249052438445024641036) (lf 9298140883638609985564) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200723048) (lf 122606687027238) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 3277173) (lf 8707755023276515573828) (lf 5033271307)) (node (lf 133603213631667) (lf 98959536537616) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 8559955857719852957704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 89620398587928) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393243) (lf 1135026961187029008) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 8043699260418551283784) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 9395994636) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 119859854393390) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 8265123213309972791320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 9298276029010826690656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8560172037099036901396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3539279) (lf 134155988795496) (lf 1089541)) (node (lf 1368103) (lf 117658683834454) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 1116991671687872558) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 14966030392) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 3441021) (lf 9003056051943247773766) (lf 1946296333)) (node (lf 64325524299797) (lf 927840484519739408) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761433) (lf 8265060178308352278580) (lf 1761433) (lf 1761433)) (node (lf 8255266907) (lf 6567806576947399835656) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 89620399128600) (lf 10537312403) (lf 10537312403)) (node (lf 4094074909) (lf 9150287705672744402968) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 9298140907827865796680) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 882782497342423052) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 878304193998700596) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281687560) (lf 1008892084880785436) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742763) (lf 1044909887320743944) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 97867943788586) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3342685) (lf 8560172049193664806954) (lf 1543577607)) (node (lf 128655344099490) (lf 1135030264486920288) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101190345) (lf 918844280247222318) (lf 15101190345) (lf 15101190345)) (node (lf 139104933028069) (lf 1062958370959122502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 107212852920336) (lf 3154255887) (lf 3154255887)) (node (lf 31339772698647) (lf 963872580610506768) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626206978123) (lf 7379535399074901999670) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 8560172030501967134728) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893331) (lf 900827138327379996) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 7527082313574408159256) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 9298140910026889052236) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 9002902897670079692812) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 900819991971561526) (lf 103914386137229) (lf 103914386137229)) (node (lf 1908937) (lf 9150404801462079504412) (lf 1908937) (lf 1908937)) (node (lf 9224444023324234301610) (lf 747678908379611156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 115460666966066) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 129749620588600) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 981868287690473488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 1135020364117164078) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 76974940848136) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784712) (lf 119857706909712) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279119897) (lf 1008918473160097808) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 900822187572265018) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527037) (lf 9003056017858387312648) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338296188937) (lf 1135014318951071772) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953940561512800755778) (lf 9150422813661565763608) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1099008067021611204) (lf 1135020364117442638) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 127553281785876) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 981891933633462330) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 8043699236229295472668) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 138554371768524) (lf 14966882372) (lf 138554371768524) (lf 138554371768524)) (node (lf 3473723) (lf 111063291478076) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 13556744266) (lf 1335429)) (node (lf 10805813401) (lf 112161125695564) (lf 10805813401) (lf 10805813401)) (node (lf 13758980293) (lf 1116978477548830748) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 91265841201190) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 3375481) (lf 1044942872669552708) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 112155286683664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672278) (lf 7600896326860307644468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 97865662087176) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 819744752580083736) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 136347495825424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 9298077857433082495048) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 6272640659568023879692) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 13087146030) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 9150593950447406153752) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 122609640030271) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 909808494763917332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 6936741474914936373286) (lf 1409392645)) (node (lf 12282290311) (lf 1008926176385433690) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339913230) (lf 1008906378532012078) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 1004418178778546244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702859460787) (lf 98963563118608) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040033) (lf 927840486801653812) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 8560054936911655288840) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516071190661) (lf 1134996726496591896) (lf 99516071190661) (lf 99516071190661)) (node (lf 11658900734477227950108) (lf 837753097467314200) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 1117002666804641864) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 1044912086343680012) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 963877534721294388) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 6862999529118679597084) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255266859) (lf 14966423564) (lf 8255266859) (lf 8255266859)) (node (lf 3326251) (lf 108863060230186) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 882803388063350834) (lf 9597689991)) (node (lf 4093992973) (lf 138551552344176) (lf 4093992973) (lf 4093992973)) (node (lf 15034073292) (lf 1008916274136809518) (lf 15034073292) (lf 15034073292)) (node (lf 16712114357) (lf 111057050501194) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239495) (lf 107214463729680) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 1116994970222805008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 7896134305132256542774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 7748524298456525225992) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 12282159251) (lf 12282159251)) (node (lf 2105505) (lf 8264952076524132401176) (lf 2105505) (lf 2105505)) (node (lf 7315726437) (lf 1117004865827897420) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 8707908114877520871436) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 1008913531129298998) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979623499) (lf 7896044218846057807900) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389533805) (lf 909808494965243924) (lf 8389533805) (lf 8389533805)) (node (lf 3424565) (lf 134152364916786) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 882808887232200764) (lf 9739988966106397196292)) (node (lf 63225610018867) (lf 1134990677302771728) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 1135024762163740718) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 6936606350433440595976) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 10939662352) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262892568) (lf 1008919572671741968) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 68725987057693) (lf 927843785336537146) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910140) (lf 7453151215494289850380) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84122774184073) (lf 107214597963822) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940561512599404548) (lf 8265042148516679974936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1008923971792142422) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 6936741465019331723284) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 107214866874426) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 9298077833243826683932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 14966931530) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 129754989428796) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 13154091076) (lf 90117)) (node (lf 1269903) (lf 963880284506996808) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 9298086840443081441308) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 1826908) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004103) (lf 3457393) (lf 945859282015502396) (lf 13490004103)) (node (lf 92487031319405306755432466) (lf 900805692213133328) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14161584277) (lf 1117015860944044078) (lf 14161584277) (lf 14161584277)) (node (lf 66528440393833) (lf 8707493781512778776584) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82814444134824463330082835) (lf 136352529055760) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 1008923970718318608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788972978204) (lf 981886980865081402) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056863) (lf 97865930522636) (lf 1056863) (lf 1056863))) (node (node (lf 10268876937) (lf 112161125400622) (lf 10268876937) (lf 10268876937)) (node (lf 1630279) (lf 918817894384107544) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9150593986731289870426) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 7305757411287486660628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3342667) (lf 127557442535506) (lf 1597575)) (node (lf 1335331) (lf 963883583041880142) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 900818886352863278) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 93464864161834) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3506553) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 64325255864371) (lf 7516569616) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 9297996781644673400884) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 111059801817096) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182728842672787832836) (lf 918841536568459288) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 6862891440528599253016) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922144) (lf 8043744296414825070664) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 765688906225369100) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 138546786975779) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 810733698323693596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 1004400582565707784) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 93469628776486) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 801734195918815274) (lf 13221568645)) (node (lf 15637733513) (lf 1135026963804553306) (lf 15637733513) (lf 15637733513)) (node (lf 13893165199) (lf 918836583665713198) (lf 13893165199) (lf 13893165199)) (node (lf 13724936101522781798452) (lf 1099000917779185732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112159649513604) (lf 3506559) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319574676) (lf 981884780365135888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950537) (lf 9298140896832749518900) (lf 16711950537) (lf 16711950537)) (node (lf 16846250171) (lf 1044909887320424456) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925125) (lf 878300893853155356) (lf 12147925125) (lf 12147925125)) (node (lf 139100906021045) (lf 981868287690653720) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 8043744298613848326220) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 7453367388276404027404) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 98966986162228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012103) (lf 8264952078723155656732) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 909804096918732812) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 129753781469226) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 909834881834975288) (lf 13355835527)) (node (lf 164933992415274) (lf 810731499300257808) (lf 164933992415274) (lf 164933992415274)) (node (lf 63228026183699) (lf 112157702848558) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298276040563618513076) (lf 1062964968028889170) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113259295359110) (lf 109962102112272) (lf 113259295359110) (lf 113259295359110)) (node (lf 135252212596902) (lf 981894675969933328) (lf 135252212596902) (lf 135252212596902)) (node (lf 1126021967331868826) (lf 1008906379606097974) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792886373586534460) (lf 8560199052099731406856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 7379535382582227583000) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9298122896727891165262) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9932570644) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 1135014320695902262) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 7896107269240841109532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 14966636582) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178809) (lf 14093533240) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 111063962566726) (lf 90119)) (node (lf 1318945) (lf 109964249923656) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 8265123215508996046876) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323242088) (lf 15839518828) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900803497552822404) (lf 3424627) (lf 9003056046445689634876) (lf 900803497552822404)) (node (lf 102816485367955) (lf 85769423388688) (lf 102816485367955) (lf 102816485367955)) (node (lf 2007189) (lf 1135043453861691438) (lf 2007189) (lf 2007189)) (node (lf 70926621122617) (lf 7231790284410349322248) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 138551552344080) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 1008926169741606928) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1116994970223247418) (lf 778331) (lf 778331)) (node (lf 974959) (lf 108861046964236) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 117658683621422) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 927825093638864920) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 9298276025712291807322) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 7305793440084505690132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3440975) (lf 15838576732) (lf 1335443)) (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 130305886822541) (lf 981883680853491758) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 122608834625592) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 3375485) (lf 1062958370959097926) (lf 1155085)) (node (lf 33538930286613) (lf 837768490630152208) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843415) (lf 900818889037381684) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 129751499767816) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331460) (lf 981891931351760920) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094124061) (lf 8043483061248158040088) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 8265123239698251857992) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 8707664920497642422284) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 819754099167117364) (lf 51129237069845) (lf 51129237069845)) (node (lf 40136939708425) (lf 918820090991198236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1004418174752014344) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260711) (lf 115459861659686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 882786900221427845) (lf 3178845) (lf 801734198334734378) (lf 882786900221427845)) (node (lf 3959808043) (lf 1117015863829921888) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 102262098051118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 108858027245638) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 89620398407696) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1135007169977434128) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1116991671688364084) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 8707709954294892953608) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 1134990677302951960) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 8265123241897275113548) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 9002893890470824935436) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1135014320561684532) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495625) (lf 7527091322972686172188) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 1062926485121916940) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 107764085456946) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1044943972181000248) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 918817891967762448) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1008919572671741998) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 134155384815708) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 113260637044752) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 1135017065582231568) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 7896107285733515526202) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 1062924286098636808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301641) (lf 1116982328255512604) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 8043618169236979400728) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9150593980134220103758) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 111060607123476) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 918841538850160698) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 9150485866255372320796) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307833233612) (lf 516152) (lf 130307833233612) (lf 130307833233612)) (node (lf 3326265) (lf 16375513144) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 129755660517446) (lf 1106053)) (node (lf 2214797329) (lf 981896874993221667) (lf 2214797329) (lf 2214797329)) (node (lf 12249124496039062568972) (lf 1008892085954936860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657395039200706664) (lf 1004413778718703654) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033385995) (lf 3309941) (lf 9002902928456405270596) (lf 5033385995)) (node (lf 6863008549520194945170) (lf 100059182383120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 819754095744565300) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 8707529810309797806088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 83567380381720) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 123152819290128) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 8265060189303468556360) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 127552744914956) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957988797898440714) (lf 123156241842222) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821732469624815622) (lf 981868289167409176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1135043453861691504) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 8707745989688981749780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3162451) (lf 134156257230956) (lf 872488965)) (node (lf 10846928735012479320070) (lf 117660831318102) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 1135006070465789998) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 3473789) (lf 1062960569982353482) (lf 42333143965709)) (node (lf 11363716797751741530132) (lf 963869282075574288) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101255881) (lf 918833287546896436) (lf 15101255881) (lf 15101255881)) (node (lf 8255135803) (lf 7231889363602151653384) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 83570400452632) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 9297861658262689251352) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 1008916275210747976) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 891789696731381772) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 900827139937992756) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281671176) (lf 85769423536156) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960523) (lf 666609717040283660) (lf 7449960523) (lf 7449960523)) (node (lf 3195179) (lf 11408965674) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 891806190882308138) (lf 2617319431)) (node (lf 128654337392778) (lf 136350381572208) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101173961) (lf 927851479636181038) (lf 15101173961) (lf 15101173961)) (node (lf 16980582645) (lf 1099000917913403462) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 10939121680) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 981886979388424208) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 837769593765707830) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 8707745983091911983112) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893319) (lf 918823944650850332) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 7600869289869380583448) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1008918474234003532) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 909804096717406220) (lf 3326211) (lf 3326211))) (node (node (lf 6936696433977169445004) (lf 900827140072210486) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646729) (lf 7379535384781250838556) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 846758098034458644) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 11946131506) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 1062977062656868408) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 1008889885857349648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 1008923970718318638) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971768328) (lf 119859854393360) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405154423445291032) (lf 112157702848528) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725718605853) (lf 9150485882748046737466) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 9003074032256896827400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 98966985670702) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953832472922519257092) (lf 9297996766251510611992) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 9298276019115222040654) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 129752305074196) (lf 3490065) (lf 3490065))) (node (node (lf 516111) (lf 1008908582051905594) (lf 516111) (lf 516111)) (node (lf 8043708269824413548682) (lf 8265060165114212745244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 13288333382) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 115461338054716) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 127556905664586) (lf 1597573)) (node (lf 1319069) (lf 112163273179212) (lf 1319069) (lf 1319069)) (node (lf 15906480331) (lf 1134992876326748188) (lf 15906480331) (lf 15906480331)) (node (lf 8255332403) (lf 122606687322150) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 3408249) (lf 1062957271447470148) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 113254932529168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 8043618184630142189620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 9127264264) (lf 16712130793) (lf 16712130793))) (node (node (lf 15944596496403) (lf 837759151089598488) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126003273486450858) (lf 138546787516432) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585337444088922204) (lf 7896134315027861192776) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 6936723446222775697420) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 136347495284771) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 9298167903037351002136) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 630578720997998600) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 8707773011286746021908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 7231889380094826070054) (lf 4630618117)) (node (lf 15503646887) (lf 119857707090010) (lf 15503646887) (lf 15503646887)) (node (lf 13893198023) (lf 100063074762798) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 107758515617860) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 1116991671687872528) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843353) (lf 9298086853637220974644) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 8707628889501600137224) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876933) (lf 1135014318682636312) (lf 10268876933) (lf 10268876933)) (node (lf 12685107381) (lf 900803493190025240) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 1135017065582559304) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 1062926485121597452) (lf 2105593) (lf 2105593))) (node (node (lf 85837127537679366701088780) (lf 981891933230809140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514274869385) (lf 7379508363183486566428) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 765688908842614796) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 111062083518506) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 1044932977064607794) (lf 10134560903)) (node (lf 7315365931) (lf 1135043456478969976) (lf 7315365931) (lf 7315365931)) (node (lf 15034073288) (lf 109958679560238) (lf 15034073288) (lf 15034073288)) (node (lf 16980549861) (lf 122609103241290) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 100066497314832) (lf 5301723143) (lf 5301723143)) (node (lf 100617327796375) (lf 1135009369000722448) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 8265105215404137693238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658419804) (lf 891787499184635912) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 14429642899) (lf 14429642899)) (node (lf 17181409440) (lf 810731503327019032) (lf 17181409440) (lf 17181409440)) (node (lf 7852597349) (lf 1135019264605814860) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 9003074034455920082956) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 100066497790006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291233317385855918146) (lf 8264979100320919928860) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584194637) (lf 81370236551188) (lf 7584194637) (lf 7584194637)) (node (lf 3359031) (lf 12616958008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 8560172059089269456956) (lf 9740205138888510980100)) (node (lf 63225878454323) (lf 85764994203664) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728709) (lf 1008926169741606958) (lf 1728709) (lf 1728709)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 13087146000) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 113257214492688) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 9150512904345811009594) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703804) (lf 666609716838957068) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 102265520603182) (lf 10268893333) (lf 10268893333)) (node (lf 13758963909) (lf 900803495874592792) (lf 13758963909) (lf 13758963909)) (node (lf 7986798631) (lf 9298167937122211463254) (lf 7986798631) (lf 7986798631)) (node (lf 3195157) (lf 765693306687799316) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 8043708243428550230044) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 14093533247) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 134153036005436) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 127556503011396) (lf 155653)) (node (lf 1237135) (lf 981894683016511560) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 963856089681149980) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407344877774) (lf 15570108511) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268778629) (lf 3482023) (lf 8560235109484052758588) (lf 10268778629)) (node (lf 102816619602099) (lf 918820090991050768) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400341) (lf 1135030259721961518) (lf 16443400341) (lf 16443400341)) (node (lf 66528440393785) (lf 9002641686692668473352) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10134659219) (lf 138546786885648) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 117655261069328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441746460) (lf 1008908578629353530) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007735) (lf 9395699724) (lf 1007735) (lf 1007735))) (node (node (lf 10805780617) (lf 112163272884270) (lf 10805780617) (lf 10805780617)) (node (lf 47834058006599) (lf 9150503878454858579992) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 9298167939321234718810) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 7453331363877431509012) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3391821) (lf 129756465823826) (lf 1204363)) (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 15906480325) (lf 918833285130780718) (lf 15906480325) (lf 15906480325)) (node (lf 16443662547) (lf 1004410480989077554) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3539321) (lf 8560199086184591867974) (lf 13624369291)) (node (lf 33538661834773) (lf 136347495284752) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430036119) (lf 7600959377255090946100) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284712) (lf 115457848393736) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836931263069331474) (lf 927848735823216664) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094124085) (lf 7379400274593406222360) (lf 4094124085) (lf 4094124085)) (node (lf 2105569) (lf 8265105225299742343240) (lf 2105569) (lf 2105569)) (node (lf 1153058960071049438) (lf 6936741460621285212172) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698373275) (lf 138549404860462) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 819740897712652316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 882780300131205128) (lf 15638257865) (lf 15638257865)) (node (lf 3522847) (lf 97867675353126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 6936777505910978658346) (lf 10000375941)) (node (lf 1908873) (lf 1135026965952036954) (lf 1908873) (lf 1908873)) (node (lf 16040714383) (lf 927843783054671918) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250566708) (lf 1004413780866187334) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112160656171146) (lf 3539327) (lf 112160656171146) (lf 112160656171146)) (node (lf 134152566751380) (lf 1008906378532012048) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101141145) (lf 1008905280094470196) (lf 15101141145) (lf 15101141145)) (node (lf 16846119099) (lf 7748479262460251439112) (lf 16846119099) (lf 16846119099))) (node (node (lf 6641530511650192507012) (lf 819744752848519196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100906021021) (lf 1008889885857529880) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 8265105227498765598796) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 882782498953134092) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 98963563241524) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 810733702350274588) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 945832893937762316) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 134151828045866) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 107758314094648) (lf 11208417415)) (node (lf 164933992267788) (lf 819738698689216528) (lf 164933992267788) (lf 164933992267788)) (node (lf 12470512453668972421186) (lf 1117004865827602478) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 1099000918718709842) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 109964249595920) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252212596886) (lf 1008916274136809488) (lf 135252212596886) (lf 135252212596886)) (node (lf 1126021967331803290) (lf 9298167919530025418806) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067245805) (lf 945830694713180168) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 7527109335172172431384) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8265123242996786741326) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 103364025614356) (lf 3326217) (lf 3326217))) (node (node (lf 516129) (lf 900822190994817082) (lf 516129) (lf 516129)) (node (lf 120410416455883) (lf 8043681221830785957916) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 14966669354) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211577) (lf 753720) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 115462009143366) (lf 155655)) (node (lf 2214830105) (lf 1117002671837872200) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 981870488190664732) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 16375513183) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1138699) (lf 3178869) (lf 7453376426261984362564) (lf 1138699)) (node (lf 133603213615283) (lf 1116978477548142608) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443285653) (lf 6863008549512073887796) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 7305577260705321746440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 119854284357648) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 1135009369001164858) (lf 778327) (lf 778327)) (node (lf 974943) (lf 111060070252556) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 117660831105070) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 963853890657894424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 1117015860944175200) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 7453367392674450538516) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3457359) (lf 16375513180) (lf 1597587)) (node (lf 1400995) (lf 981902379597906006) (lf 1400995) (lf 1400995)) (node (lf 1062962225558880396) (lf 1008905279020367918) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315731) (lf 122609640030264) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 3391869) (lf 1098987168514932806) (lf 1140957195)) (node (lf 64325524332597) (lf 900818886352863248) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 9298059832039456702516) (lf 1761481) (lf 1761481)) (node (lf 8389615675) (lf 134149546344456) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107771) (lf 8264843990133075312664) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 981894677446475848) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9002812825677532119052) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129505521685) (lf 878301994975412276) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259986953) (lf 927827290380156956) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 74773166784520) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 11140825126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3244381) (lf 7305793452179133595690) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1117015865977405536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893214409) (lf 1116994970222805038) (lf 13893214409) (lf 13893214409)) (node (lf 16980549875) (lf 122608834805830) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 107212584452112) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796967) (lf 900822184887795728) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1135006070466281524) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 9002857859474782650376) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659603) (lf 900805692213190684) (lf 5838659603) (lf 5838659603)) (node (lf 1135011022429913244) (lf 6862999526919656341528) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925315) (lf 981896876469731404) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8560181039900245147660) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 837769597188259894) (lf 103914654638229) (lf 103914654638229)) (node (lf 15638012101) (lf 8264961085922410414108) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 9932890132) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 108863597101106) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3342691) (lf 111056849027128) (lf 1122313)) (node (lf 11142112669538808283150) (lf 927825091356721168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698602707) (lf 113257214492718) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 1062977062656868447) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224988445433233416) (lf 113262784528400) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 963882476215304208) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 8043681238323460374586) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 1098953083654471688) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 8264979098121896673304) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 9298167932724164952142) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 115458653700116) (lf 3408145) (lf 3408145))) (node (node (lf 778267) (lf 927843788759089210) (lf 778267) (lf 778267)) (node (lf 120410282221707) (lf 9298059818845317169180) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554371817676) (lf 1826872) (lf 138554371817676) (lf 138554371817676)) (node (lf 3359035) (lf 107764756545596) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 134153707094086) (lf 1138821)) (node (lf 6509830169) (lf 981896879892283468) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601153036) (lf 9150593952646429409308) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 945847187588923430) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 3342709) (lf 909834883042984004) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 102258474074128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 47834326425623) (lf 7379535397975390371892) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 91268592222216) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 107212584632344) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 1117015860944044048) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 918844282663174216) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 129751768203276) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 123158389325870) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 9298140881439586730008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 1826879) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473693) (lf 8560181044298291658772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 6567806593440074252326) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1117010368419266646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197523471) (lf 900819985864507438) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 909834883244310596) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 3506557) (lf 5167521805) (lf 5167521805)) (node (lf 11363716799950966136852) (lf 981883680853491728) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 15101255833) (lf 9298077846437966217268) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 7305676339897124077576) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339658901) (lf 107212585173016) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570810909) (lf 810731499300438040) (lf 68723570810909) (lf 68723570810909)) (node (lf 876579) (lf 9150593976835685220424) (lf 876579) (lf 876579)) (node (lf 17249050873) (lf 909804095509299212) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 918833290969448500) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 1116978477548290076) (lf 13490512069) (lf 13490512069)) (node (lf 7449960491) (lf 9395757068) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 103365502009386) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8560181056392919564330) (lf 4764803079)) (node (lf 1053944578863022218) (lf 136352529055856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159128408264) (lf 963880277192015918) (lf 123159128408264) (lf 123159128408264)) (node (lf 139104933028021) (lf 945866978798223434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154239499) (lf 13086605328) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258023) (lf 1008908577555300368) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 8265042165009354391606) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 9002893888271801679880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282175639) (lf 918841536836894748) (lf 12282175639) (lf 12282175639)) (node (lf 1548449) (lf 7896017195049270280216) (lf 1548449) (lf 1548449)) (node (lf 8929278100447367282850) (lf 9150593979034708475980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 8707773006888699510796) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 963877534855512118) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 7527109337371195686940) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 882786897200971796) (lf 7584194667) (lf 7584194667)) (node (lf 3309875) (lf 127555295051826) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 1099008059235991608) (lf 40133315338245)) (node (lf 1466419) (lf 83570400100368) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 117655261069358) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 6272523563778688778248) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 123156241842192) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908980) (lf 1117004865827602448) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057741) (lf 9298059835337991585850) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345131196) (lf 81373255860236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598996) (lf 107214463729710) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 7527172385566955733016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 8265123247394833252438) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 134150351650836) (lf 3522833) (lf 3522833))) (node (node (lf 778255) (lf 1008913531397734458) (lf 778255) (lf 778255)) (node (lf 8634004080183119200394) (lf 918820093407363100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 14966898758) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 12617220156) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 129755928952906) (lf 1138823)) (node (lf 15100813469) (lf 1117004868713644108) (lf 15100813469) (lf 15100813469)) (node (lf 13758980237) (lf 9298275991627431346204) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 1044926379995160614) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3424633) (lf 1098986069003305028) (lf 13624254603)) (node (lf 1482805) (lf 117653515911184) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 8264979113515059462196) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 103363220307976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 878304192119652376) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126003273486450842) (lf 1135043453861691408) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585320401457348640) (lf 8043708267617806041160) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 8707610877302113878028) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 136350381572142) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 1116976278525575192) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 666607518017028104) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 945837291782946836) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 7305676356389798494246) (lf 4630683653)) (node (lf 1035927981061849222) (lf 119859854573658) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1116992771199516718) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389300) (lf 122608700588100) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460757) (lf 1135006070465789968) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040009) (lf 963869283820683316) (lf 2040009) (lf 2040009)) (node (lf 16846315739) (lf 801715504221143048) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147957909) (lf 89620667023388) (lf 12147957909) (lf 12147957909)) (node (lf 12685107357) (lf 918817891967942680) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 9298276015816687157320) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 846753701934104588) (lf 2105569) (lf 2105569))) (node (node (lf 85837127663781805736280084) (lf 1008905283517022260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646791) (lf 7527082315773431414812) (lf 1646791) (lf 1646791)) (node (lf 109412288176133265261412394) (lf 76972189745164) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391789) (lf 115460130095146) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 882808885621522488) (lf 11208302727)) (node (lf 7315218445) (lf 1135043458626453624) (lf 7315218445) (lf 7315218445)) (node (lf 15034056904) (lf 1117002666804314158) (lf 15034056904) (lf 15034056904)) (node (lf 139104664461493) (lf 1099000918181838922) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301985295) (lf 107214597963792) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 918844280247222288) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 963870383332311094) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 8707754990291166740488) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 9297969744653746339864) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 9298276018015710412876) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 91269397528596) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413179532) (lf 107214598438966) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99739700883462732043010058) (lf 837755300114546716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 1044916484390510612) (lf 7315693645) (lf 7315693645)) (node (lf 3424567) (lf 13153894456) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3375473) (lf 8707746011679214305340) (lf 9740205143286557491204)) (node (lf 63225878437907) (lf 810733698323546128) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007251) (lf 119854284357678) (lf 2007251) (lf 2007251)) (node (lf 16577650871) (lf 7305541231908302716936) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 136347495194640) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 1117005965339246608) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861196) (lf 8265105217603160948794) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609204256956) (lf 8707529812508821061644) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268893321) (lf 107214866432046) (lf 10268893321) (lf 10268893321)) (node (lf 15369609413) (lf 9298059816646293913624) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 1117010363386036310) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 801722101290909716) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 8265069172313467502620) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960527) (lf 14093639762) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 129755526299716) (lf 286725)) (node (lf 1826967) (lf 1008916280780783688) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 9150548916650155622428) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 15571083368) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13490004101) (lf 3506545) (lf 1044938474623041596) (lf 13490004101)) (node (lf 100617462112403) (lf 981870486713761808) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007237) (lf 136347495825454) (lf 2007237) (lf 2007237)) (node (lf 66528440295481) (lf 81372987424776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094675) (lf 138549404860432) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 1117010363385823248) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 9150593969139103825978) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 103363488743436) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 113260637044782) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630687899719) (lf 9298077831044803428376) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 1117012562409291866) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 7748479269057321205780) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3457357) (lf 134154512400466) (lf 1335435)) (node (lf 352291) (lf 113260637323342) (lf 352291) (lf 352291)) (node (lf 13758931085) (lf 927840484519739438) (lf 13758931085) (lf 13758931085)) (node (lf 16443662515) (lf 107758515421240) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 3187075) (lf 8560235114981610897478) (lf 13624500363)) (node (lf 64325524299827) (lf 138546786975760) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 8043681235024925491252) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 9127559176) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 963859940656201752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 7526974227183351070744) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843361) (lf 963880278936961096) (lf 1843361) (lf 1843361)) (node (lf 2105473) (lf 8707628891700623392780) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 138546787147822) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 837755296490569756) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1004413776705437704) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 11140530214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 7231925411090868355114) (lf 13221601413)) (node (lf 15570616456) (lf 123156241973344) (lf 15570616456) (lf 15570616456)) (node (lf 131405532717255) (lf 981886979388424238) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 945864779774967878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095354028164) (lf 10939662403) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675319574676) (lf 100063074762768) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950489) (lf 9150593965840568942644) (lf 16711950489) (lf 16711950489)) (node (lf 9298289549712696230074) (lf 846751502910849032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 83570400280600) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 963882477960216652) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 8560172032700990390284) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 107214464221236) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646789) (lf 9150395794262824747036) (lf 1646789) (lf 1646789)) (node (lf 16040943819) (lf 76972190040076) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 11945836594) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 1044942872669356088) (lf 13355901063)) (node (lf 1351139265865924620) (lf 837753097467133968) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470404365078690807826) (lf 1135019264605519918) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 127550328922204) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 112161125400592) (lf 18143082815497) (lf 18143082815497)) (node (lf 135252212498582) (lf 109958679560208) (lf 135252212498582) (lf 135252212498582)) (node (lf 9224371956382669815962) (lf 1116992771199991862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 8560235080896750436360) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 89620667564060) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 7600896311467144855576) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 9298140911126400680014) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 107762072190996) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 900827140340645946) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 8265042150715703230492) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 11945893938) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3277113) (lf 15570108472) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 13288308806) (lf 155659)) (node (lf 2214830097) (lf 1135017070347386952) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 9150566931048665137180) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723052) (lf 16376389748) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 3195253) (lf 891820484533469252) (lf 2885787659)) (node (lf 102816619585683) (lf 1134992876326060048) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154513055892) (lf 7896026217641687826484) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259515496) (lf 666607517815701512) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161207443) (lf 83565971005464) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 1117012562409111568) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 9298276008120105762874) (lf 778319) (lf 778319)) (node (lf 909407) (lf 115458116829196) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 119857706909742) (lf 3959644179) (lf 3959644179)) (node (lf 98530627489893313900199942) (lf 9298122867041077215256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1135030259722092640) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 882786896999645204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 98963563118638) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 6376095800) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957189) (lf 3416479) (lf 8707908146763358076998) (lf 1140957189)) (node (lf 64325255864341) (lf 918833285130780688) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 8043699249423435006004) (lf 2040023) (lf 2040023)) (node (lf 8255332411) (lf 6272640657369000624136) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876947) (lf 83570400190488) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 702645112269930520) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 9150566955237920948296) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 846753699786588172) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 837768497676632116) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259970569) (lf 981870486713909276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 122604674056200) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 129753513033766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3277149) (lf 882798991627550762) (lf 1006706695)) (node (lf 102266058326154) (lf 1135030262339436640) (lf 102266058326154) (lf 102266058326154)) (node (lf 15101190349) (lf 1135009369000722478) (lf 15101190349) (lf 15101190349)) (node (lf 16443662517) (lf 1044943972181205062) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973575) (lf 89620666875920) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796951) (lf 927843783054671888) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278171) (lf 9298276004821570879540) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558125) (lf 882780299929878536) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 900809546141335580) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 7379508360984463310872) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 9150566957436944203852) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 8707754992490189996044) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 878304194132918326) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495625) (lf 819740901605031964) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 14966489108) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 111062620389426) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 1062960569982206008) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 963853888912556048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 1117005965339246638) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 117660831105040) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 981896874993221648) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 8265042167208377647162) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653501) (lf 8707908112678497615880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 837753101091291160) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1117005965339525198) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 9932865556) (lf 3440913) (lf 3440913))) (node (node (lf 188431) (lf 963872585778118714) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 7896125283639350624284) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930598604) (lf 13154115652) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391803) (lf 108864268189756) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 115462277578826) (lf 1204357)) (node (lf 6509830161) (lf 1008918477656555596) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601103884) (lf 9298167905236374257692) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679251) (lf 1004418176765280294) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 3252619) (lf 8707773037675025088580) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 109955994992656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 7527109350565335220276) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 93467615510536) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 878300893584719896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 1135030259721961488) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 9150503904843137646664) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 10939662382) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 1008889886931681304) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 122609103093823) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 8707754996888236507156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 765703199876530214) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1135024766928781398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 981884780365135918) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 945863680263340100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167620109) (lf 3539325) (lf 5167620109) (lf 5167620109)) (node (lf 103915996995733) (lf 1008905279020367888) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843401) (lf 8043708256622689763380) (lf 1843401) (lf 1843401)) (node (lf 16980599019) (lf 765686709618032648) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 10537345173) (lf 10537345173)) (node (lf 8389107741) (lf 819738698689396760) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 9298167929425630068808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 76971988418572) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 918841538447507508) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512069) (lf 1134992876326207516) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 9396019212) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 107763548586026) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 945849386410852394) (lf 4765048839)) (node (lf 1053944578863022218) (lf 138549404860528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13826097352) (lf 981894675969933358) (lf 13826097352) (lf 13826097352)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 98966985670672) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 102262098051088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 9298059833138968330294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 7453376393276635529224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429659287) (lf 927831143905607708) (lf 14429659287) (lf 14429659287)) (node (lf 2105533) (lf 8043591147639215128600) (lf 2105533) (lf 2105533)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1062926485121892364) (lf 3416479) (lf 3416479))) (node (node (lf 846764701413228692) (lf 981891933365026870) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 58829174317131) (lf 7600896313666168111132) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 891794096455729172) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391797) (lf 129754318340146) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3506539) (lf 7748515319844572790844) (lf 40133852274697)) (node (lf 32439284441139) (lf 1116976278524854288) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1117010363385823278) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 6567671468958578475016) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 123158389325840) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262908952) (lf 1135019264605519888) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555702301) (lf 9150503897146556252218) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975676) (lf 7231790286609372577804) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330428900450345598984) (lf 100066497314862) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940559313576148996) (lf 7600959361861928157208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 981902374027870294) (lf 7047274535) (lf 7047274535)) (node (lf 3522835) (lf 6567806583544469602324) (lf 3522835) (lf 3522835))) (node (node (lf 86441664369572614215221262) (lf 102265521045562) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 9150503880653881835548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211047) (lf 13556768842) (lf 7584211047) (lf 7584211047)) (node (lf 3178813) (lf 127555966140476) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 134153975529546) (lf 1204359)) (node (lf 1319065) (lf 1117004870861127756) (lf 1319065) (lf 1319065)) (node (lf 130305886871749) (lf 819754091852234798) (lf 130305886871749) (lf 130305886871749)) (node (lf 111830139851395719213236274) (lf 1062940778773078054) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476787339) (lf 3449251) (lf 8707908145663846449220) (lf 11476787339)) (node (lf 33538930286643) (lf 119852807602192) (lf 33538930286643) (lf 33538930286643)) (node (lf 16577650899) (lf 837768494254080052) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 107761266884616) (lf 17249018101) (lf 17249018101))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126003273486385306) (lf 702645107840745496) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450695200) (lf 927851481917931592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 9002758782482003574796) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 136347495456814) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1134990677303492632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 9127583752) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 1062930883168403476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 765703202292449318) (lf 9463472261)) (node (lf 1368201) (lf 1117012565295038554) (lf 1368201) (lf 1368201)) (node (lf 13893197967) (lf 1135007169977434158) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681396) (lf 1044942872669577284) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 85771370446980) (lf 3441023) (lf 85771370446980) (lf 85771370446980)) (node (lf 103366241173652) (lf 900819985864507408) (lf 103366241173652) (lf 103366241173652)) (node (lf 1646745) (lf 8265123228703135580212) (lf 1646745) (lf 1646745)) (node (lf 16846315707) (lf 882780298319167496) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 107212853067804) (lf 10537312389) (lf 10537312389)) (node (lf 16980091067) (lf 927825091356901400) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 7896134317226884448332) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707709956493916209164) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1008913530995081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012103) (lf 7600869292068403839004) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 882782499154460684) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 11409260586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 1062952873400696888) (lf 13355786375)) (node (lf 7315365901) (lf 702645106632753168) (lf 7315365901) (lf 7315365901)) (node (lf 1728595) (lf 1135017065582231598) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 115455097012306) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 102265520603152) (lf 13892706443) (lf 13892706443)) (node (lf 135801968320663) (lf 927851479636181008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868874) (lf 8265123229802647207990) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672658288700) (lf 9002902895471056437256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 981874339434151964) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 8264961083723387158552) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8265105228598277226574) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 93468420816916) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 1116992774085738550) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 9150422815860589019164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 1062930883168428052) (lf 8389501005) (lf 8389501005)) (node (lf 3506487) (lf 13288128568) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143287027277828) (lf 3408241) (lf 9002893916859104002108) (lf 9740205143287027277828)) (node (lf 92487031319406406334308386) (lf 819740897712504848) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728661) (lf 1117012562409111598) (lf 1728661) (lf 1728661)) (node (lf 9150697582724241866934) (lf 630578720796672008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 136350381572112) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949035) (lf 1135020364117164048) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839366271999406604316) (lf 963872582355566650) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056891) (lf 91268860657676) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 109962102112302) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931077) (lf 8043699234030272217112) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 1135024762163953750) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 801722103706828820) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 1826977) (lf 1826977)) (node (lf 59928551710789) (lf 927827292662120476) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 14966997074) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 111063828348996) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438c1fd841d082216d440d87450f5200d47b38df10062001c00090df04663ff416583bf21ca092404d82550af606640e5820921ae041403385f102c5439601b80351ece3edc12d8fed03a22ea2871c037006a3d9c01880c90186074404d90e19fda096c7db45b58012000c2da47a78ab2002400185770fb21e9c3d487410e8a21bc40d859d0bb60f7a3d7c5f104111d563aa87aea1bf002400380010afa08d41c88fbb8f5a203e429880e90731c4430888b9104f22ec43e4821914e20623f5c74110111f6600380010aee08d23e9c809114e21ba3a4c885104d07ce0f985b9084e1f4a2d8c5b10b5e3eea26dc8a70f6107ce2dc81a9006e00c40f99007085203220f9c03703e63ea42dc84db035201d406980cb0062002400187d307f6107420890030b5e0f7c40c881b0e821d14437888d10161d6c7fe836900d2163c86685798e9240242bc8037006a3d9c6f880311fda02fc15e8025013205140ab835504111d262ac86d30e921a347ee47d3835216e401880c88af3096c2bc47b78bba206a3dac3c707011ece018842701911e4e3aa87ea8ebb1d3441c475b801200043abc57507211d463a288708e93167c298863a89b707cc06984da8d9f15a413c44db89b606a401b80310192109c7d4824120091b2e3a687d28bbb1d1440541f3835200dc01881f30af216e601b8033006a1b2a2dac5af07bd15ee01b803109b615e606480bf0136109c7db44db806e00cc01a803100120014001857b1dea3c24789836707920e04241848d07f610642128f0f1e223c5c7868f150c2e13342d783df08d6207444b8836882722a43d4427986ce0f24213838083e7034403a81f503e607ac0f18037006600d4003800104f215e42bb82350f4e1ea43a08745109621bc3d9883510ca177429585330b6216d42dc85bb0b3a167c397860f10fa21fc441875d0eae1d6c42388b90f22209442d8711037206ec2098667066e1b3c29184db09f9177606881f303d6078c01980350012001c001824d065606e43c787950eba1d6c3f687bf060609a435785590a6d15e60d480d100ea034c01b80310012001c00180010af208d43d487ad0e8a1d4440d880f0722177406480bf07f6027420885bb07bd177601b803300620024001857b1e123c4c785874906ce0efc2d8838107f610641ef8f0c8af306a406880d3006e00cc0188009000e000c297857d0af20cac12d824d0f6e1d4441085dd0e9315ec7848f131e163c541b383bf084a0e022bcc5790a5e14a413c81a903d6078c019803503721e3c3c887950eba1d5c3ad87ed10fe1efc3a482688eb31d44410474981a2034c0f981eb006e00cc01a80310012001c00186cb019202fc1fd809d08220f7c40c88210e821d4443c87b7049a0c0c37f86ad0c22178213cc27901a2001c0008759046a1ea43a2879305fa1d223c9c7d10f66001c0028003050614cc12647498eb20024069800101a2001c11a87a90e8a206c0d481eb03c600dc01980350062000c0dc87950eb61efc13485b10e911d6606881a901a600dc01980350062001c000875910361d143d48233059a1b2c06484271fb91d662978037006600d4018800900061d262ee86cb9dea1224784457b9e1215a478942d5914e1e9a13cc0d103d6078c0198035000e000c000833103721e543ad87bf04d216c413c82330f521d143d9824d05fe09ec16a42f78aee167a16ac00101a2001c11987a70e8221e43d48745103620d443287ad0ea2203c16a87e300660cc401a81eb03c606e43ca875b0f7e09a43c987590fb201cc004857b0a6e157c17b82b48af7034c0d486cb00660cc401a81eb03c606e43c7875d107e07d40f78009000a15ec2be90de8d9700dc01980350062002400190e30bbb03241fd83df0d950b560198331006a07ac0f181b90f2a1d6c3df82690f1e1d7445c883f035201d406981f503de00dc0188009000e000c00082d50a6e0e442ee83df0d96438c367866709351b3e004800508d11b2e06480bf013a10462138ffe85ab06a40fa81f303de00cc01a80310012001429485790af615f4388849b0e521cbc2f083fb019211a4871427980660cc401a81eb03c606e43ca875b0f7e09a42d888270f261d643ec87910eae226c43f878f0eba22e4423883f01a2001c001800105aa0b3413c8277056a09342af87b10f661ed43db87410e8a1d243a88879111a1ea441b8821046a15dc2bc857d21c2104436585e10c221cbc31d46cb83ea07cc36786cb0e2110460d48037006600d40188009000a0fec20880c909e211ac871cef508fe3c3a870c55f01a607d40f5800900060f7c1f185df0806438426b86ff0d2a18ea870c1f503de002400290df893611a286ec0f321b7216c3b8c8850ee117c60ad815f005d17b62f8853b0bd943660ae8159005d435e0a98151005d435606880f0a1a707cc0f586ad060a1b84868c7ed117622aa074c0b101d1433e115824ea19b0e8c22683a4a19704243138296a19307ec10081d8a18f065c0cd83f6a18b1c6438b836906d6112a861d0c320de103483150c3880e100483450bf8ab61a3431d50bd83fa080c0ec429184561514148823ca17742ec85e90bf1ff542ee85d82ad053e3f62860c71303320c7285fc2a31f9142f67ed90bb9fd60a9c7e350b980c20194104437386be0dca85bd0b5216e00cc77a50b79d0e42d601a80391ce1) (ReplayFast.packedGroup 6 0x8b4128438186ce0e0226fc51309bd0fe61b583f887e70dac1f943f186d60fc211ec22b0479433e04f90ce852708bc1494297845e0a5a23cc36d08f10e8e1b483a289531454254429b845e0a6a14ac22f05290a66117829884af08b412b43a586d20e921d0c36907410e761b4839c873f0da41cf43f586d60fd21fbc36b07ed139e28984e689c7144c27144e18a261382272c51309c9431e1b590c6a2ab0da48aa4255845a09520eec22f03b91b3e02386cea2e3159c331516f82ea45b642c8787913e1e1a3cec79d03ed45ae01e8376a2d3445c1bb477f90a61dfc09351678a8a198a8b2c88d0c81211642f88448fbb227c3ee516380c208228b0c64106ee457e4028892a2bb027c129515ba236224a8acc58d0b0a1a928abc1a30af14556034858f07490dde1af8376a2a705541725151831606f28a7c21110c206f43ccc7fb0f3145360de825f0375452e35d831a8a4714242914e8f82aa0b82744c68f1cf3216444ec89f113939be73c8e89036a06dc7374e899d1e06c473f4e799d1239e40d98ec6a2931c5438d86f2a28f0d7c01e8127222e0dda8a2c36b0b9e15528a1c0450a6145060fc8201030d1ee63fc87b8a27f44ec10c820103ad44f62c685890e490a061148280a27708640c351398d760c7289bc73906b544d62ba80550b3e01f4439876390a61d8a899c25b04be3f1404d8f16a2630da41e18583074144be10f882786920d6a3e1c8270f8544b60688272a2571aec18f51298332076212ac5cf014e0952893c7290c721b7a892c55d0b3d3d5656e80b117c13d1658a80b118293d0e7a18f551e8a0ffc7ab4f559e863d541fe8f48a2470ebc2ae83769eab100c7a14f53887a0fe27a1cf551ea610247a14d4d9a9a356c2758d52a2431cac36f511f880a100484d511d80760de62b08378900b214c402511b90a61dfa88cc56b0de2198a454c35f081606cc3da88a9222f201c3c0c7f90f013a0e204840b1d0544562a185450d8d444e39e822106b544462868829105a22ec442876b108603bc0f0849aa21f1ce437c510d8bf60d4c0688270a2171cac35585d709de1b843079109915a22bc43f51078bf6176430745218a121ccc2905105a1e21cd439247cf914e1f3a881c5d90bb6355a880d0070abe402287fc11508f10b5e1a882d6a1fb1d7c3ff50fb806e0dd287cc8bb0f8543de2848521037643d642b8791915e1e42879c827105143c635b86b50aa903262e38604818b031400a80c8a1df02741fa50ed83d603ba875c6b90df113660c684d8a1d317ec30850e78d7a11cc27150e58aca170c2f5485d90be2172871c6b303220c0a86fc0490701432e32986f683bb18c408a829683b7076c0fc81dc91530aa407c812890e315f402b83928ebf22a43af47458ffa0dda119c7ff0e8a21c41194fa9907e22ec3c14f5d8fd61ff21b8c35f06e12e2601f80c2911f0d7c1bc481b83a202fa40cc0bf038a072c104480b861a0822404c1cf017d1f6621080c28dab1b5432147b18fb21ec23a6c74d1122190a3fbc67d02c20b920bfc09902fd1f9640c87d9914e1ff20bfc01d002a025c045817f02f208223dac563007a0de23d9c62f0d8a0a623d7c0fb02511ea610881f70a3e1e6c45d88548f4f0d9430b80fb08d51df643d877c8eb71a5c34e87248e83011c1c046fb8d2a16e63c4885f114516d61a881490cd20b6434a87db117622622bcc6b909c514c604d80be86730f442d582798d361a8c39242338a62167a0f9c09b04a501d60a28025017d002608381050411001e06580d300e601d406881f3001216e4003842706ce00d401880c90186026404e82330f6a00d42ab856d0ade3dcc81981d11ff240ac36b85b51fd108ce2138233067215e413c8f708af3120c09b8367070209e41da8e07203640a481185eb09c213342df844b17110ce61198279205d08ce2b4856d205d001e2dc8037006a00c400380031be23d9c80384290192030c2f681c50396074404d809d0d9208247f68fb71ffe16ec2bc90050df617ac2e085bf04661bac39286fd05be432c7e58fdd053e0bf412687b10e821fdc19c46fd80da091a37dc0370aae15ac8048fdd0b6b1a341568645111e1d143f282f88af317b401b8df10aca17ac2a185c10b7e15e437587250d2e16ac12083bf1f52437c7fe45798aca08ce2f685eb0b821ce437b400983e6034403a807301a6032c2dc8233001215e43d984270ab200d401880c3013602742d88f6b0f4e3d7437d8f690aea1d6c404880b0e821d14437881b0b3a176c2da46fb81363d7c00e842706ce0ed42c783a30df6096c7b246fb813a3dac04c8dcf039e3dbc104840302ae2dd22bcc23309120022208c25b1f7d002601b8035006200240018df11ece438c1fd841d0822400c2d783df1032206c3a0874510de22343d4880b0fb21d6c7d48ffd04560da4034858f219a15e40e281cb01761eba119c035006208cc37d86cf1ee11bee1198031084e032406181d101361b3c31ecff704b63f022bdc6fb0e261bf22b9c067005d08ce01b900521d2439c87183fb006e107420885b510361d143d488190e8222348019005006a3d9c003800121be08d41198ffd0a5214c42b982cb077e16ac3408fdd059a3f2c865900921ca1b4c31e8249055a15ec0e88feca19708bc15d90caa1cf00dc80290e721d309047d450e7806e40142a0853f0a76)) (q (ReplayFast.packedGroup 6 0x46b2928c0530aee43da927c045017d49360c78302a4970bac8f652498b3e491e3a887fea48b010487d802ea487458428f52418b160e8a8dbc6b9236d48fe3c881bea393094c12785cf239148f68bc889e892f052c29184972477210442c52398d7648de124831ea46b436c902523381a603ba918c5f901a63d4a917c5d7240d48b641f88550a4547ee0c591faa4571f0c3075229832a065c01751fb865e47ea913c14902ed48960cd81d8a4470b6c14b52218ee21e6a5e3c87d0c1d2aee5e38aba998f47940784abb9576331a665c1950262075a618c7e506ed2aee6658abb1862487e3998217243b148c906c5fb01a2215442d90f90ee2220c886920d01dd486e38a871b0df1486633a8724a42f17fc21b52158d7e0c74909c62b0e4948462ff8270a41f086c894520d84ba183a905c85d0a454826361831e978f2f1c889520781a217ec7a9520581a203ba901c72d0a3d4806124910ca3ff1aec88751fd831647ee3568304a3f317148b951f78d7246ea8fac24b060947ce420849a994301dc0784bc7978e0d2c65051f18d7246460cd91b6999f46443074ca1999e328466551ef8ba610b2650cbc706460cf4650918d186147b610b807723d7148c8b68176a3d302f409f81d4978f2f1c66551d588fa1bca5e3cabb178e083c8ea8bc7067e30c465091e78162477a8f2c7870edd478e03b80f323c3436c29151df81a2092c077910d23bb43e43b551db840a061a8ecd0d905cd475e06e8438a3ab2f1c6678abb1862332c8e9c20f016203442fd872b23a317647a951cf89f2469a8e6c6c509cd469e10880b122ea469c42d81eb0ee203ba8d2c5f92349472e0ee8320a393069427251c78f221e728e2c6e1116f1e6445b51c383221acc182517f837e45fc07751c182aa0b9a8dfc3e509c146f639684f50bbe45da8ddc19b09c946e62c783a2902f205c45a51b787ca13928d3c211234d46d610c813703a946ce1f480a8a35b1cac8d69174a31b1ab444f85fb049621f487c87ed231a09c2869c6ad0dc2434c45590f904e146c61f28613834a1b14272460d8c261c0430651af8422147a8d6c85710b621ec44191ab8dc21c1c30751a98bca196c37951a7a2ea43d40df51a581a610da8d1c77101e146860c581bea33f0274063519d837e466e87a851ea3331ae427251978bf20e1421c5195816e176c13451938f221e128c8d1890a45463e1c283b0a31b07ac182518b8a3e462642e8886918b2314078518790521daa8c2c5ff04e5460e0df918181e645fe3b88794a2fb1d744015165906645928bdc6ab09ad45e688486e0a2ef147c370916190f6215a89ad175225b436c078512390ba147a88fc8050f3d44764328854a20f1d4c42a50dd842e02d486e851ea1f7016402d8208a1ef1d3c3cf50eda1da06fa866d0dd22e9432e0fb88689ea703bc30788c58eea2222461c56322c1230606980f0917f1cb445ec4f90a3d22ee3fa8860917304543188298915f1ef413147458ac61d1240cc045103122b61b58f528f5314243d448a9875a44d2453c21121ed227e39591068b6b0bbc2da40e9841e03a244bc407223d2246206911c911700dc891425184560942442c35322590de61af837890bf0d7c87d4853807a22a226cc50b09b11d5e1b08756901300fc40448498e6a432a0f9c22d03e509c61a98270849b089c12643e386c60f8a1c6c36107190e4e1b0839285b30d4416c4237844a08da11ac225046909ce1a9827284db0d4c13643df86c60f7a137c35304dd0a0e114828284ff08a413f47fb86d243321bac35f06e911a61b28468871f0d841c7439186c20e421cac361072911961b2846488cf0d9423344378a1e10da3c6c7fb0f19040e3fd81028feb1fec3fa47e18ff61f823e6c7fb0f991e2e3fd878a8eeb1fec3ba41f790be07da3cbc85f0f2d20be42f882e902f217c424477390be1dca3fcc85f102d1e2642f878880231fe400847698ff21da23b2c7f90ec91d3e429874e9077214c41d4883910a220a416c88510591f2644287c88f7f22143df461f913e187a420c89f1081205644f881490f722bc4564825915e20923f7c8af0fdd1f5e45787d68f7b22bc3de4865917621923a9c8bb0ea5211e45d8846907f22ec41f4829917620a23f6c8bb0fd91f6e45d87da90ef21ec448484f90f6213a3f3c87b0fcd064e44b8192909b225c426481d912e20723d1c8a70f451cfe453873e9067229c419471191821c42436c8c50e2121ae45e871090d3230c3884867917e1c42432c8b90e21187e445861e8b7b21dc2de453790d214da431c8670a6d1e9643285368f47218c29b47a190da14da3cfc86b0a6d07de3d181f68f371e840fb478d8f4a07da3bbc79f03ed1d4e3cd81f683271e340c941038eee040a008c75300211d3e3a780108e971d2c00847478e8e00423a1c74300211cfe39f801086030d3c1804303869e0c0a182c34f0609135e28584d68933143424c44978a1a125a24dc50d093510e6287843887bb0d8c1ee43e186c60f821edc36307b511ae1b2846a8a3f142428f451b8a12146a28ec5090a394576116915ca2af144c8ab45798a2615e28a2c22d228945d610b8520a1ff18c487f47b586be1ed23d9c22f0f65438e1a790e2a1df0dac877487186c221c286fc36721bd1d061b38740a1cf144c873444b8a2e112a127c22d049d094e1168252a2e7) (ReplayFast.packedGroup 6 0x4f5e32f86f6a2b7456c32153d585ca0b9c144823b0aa94f4e1a381d696572cac9e98b9109f22e529e9c4ed09e62e6a908c0dd24214f4621290ff091d4f3e288851708b54f361e293bea79708449e3851ea793445c09150f781f6185c87b53c7a31218429e2c6b325da4a029e1c3a708b5042e0858478a1ff0db487f53c18a26145c1f8c5c307e14efe02f839ea77b1cb437153b98d8a069418f461b8c361ab414151b980d246e29dace790d254b6e1a1913896572cac96d8b2ca767491c2ce53b1808601249d993b91d0e4ed402180491d0e03ec30b837f006200549d88ea307ee132c235883d0f024ef29d8c04300923a1c01893b0a77b1ebc0d98ea6a777015c11a53b9808601249dc80fb1d0d4ee69d98043277216b430b8ea3277620dc40e8ea726e302442029370a777010c23584cd1d4d4ec69d88ea6a773010c2e785c3275a3aaa9dbce9905523a1a9dac2af1d354ece0218eaca763024407d81b3080a13340948779104220cc1f093af8a6611aa9b4d36905314eb612e8e9690774e243eac83b0fa94eae234800d07254ea615881b10f5d4e9e35c84dea74b17142f543f58b860fd29d1c5cf07ed4e862bb805304694e5604885af27294e7e2ba83ad00aa0e4236ac2b10daa06c4449911b0f5d4e7635d86f4a73715dc95047558eaa1e829ccc575075a167a9cbc4130e854e5620383dea72720f49c8c781024d4e3e2068374a5bb19f496e538d8a7614e421d83a1271700741fa538982021874235533da67a21a29c3c40906f14e16266846aa7071d5440353818e7e1de28a3c16f075e451a9bfc017004a030a9bec01d01854dee2c185aaa6f315942d546d58c2e1b529bbc68d0c814dd600b801f01154dce00b802501814dc626683e0a6df0eb49a7536d8aea167202ec05d26a91ede3db83dea6d703ec09353698a96095a9b3c6a10b554d9601b837721fa01ea9b1c7fd06ed4d863a6880ca6bf00dc40387ff0eca1d4403e82ef22494cde8b99337049d4d763ee8776a6b7150c2f3482d905a210a9acc5390a8617aa9abc10905354d56020818307a6022a9a9c14b25aa4d462dc8174910b4c5c3e18884a69f015403e534d8d1a2aea9a5c54b0cc54d263a89320a68f01540b7807ca68b0a541498545003e08f29a1c84510d14d060098380a67f16ec1ef520b8a860fd23efd20b0fbd4cf628780dd03ed4cee23d84e2a673163c034823ca66f150c00e823c871b15d41c6533580be0e8a999c0950b760f82998c1150c620a6a997c5c30bcd4cb60218380879b15a41e68740885710ac1c0532b824e456c32053298c4e0a52993c09b049d4c961d6857500aa0e4a991c4870d494c861d4857522494c7e2c183a2a63b18740808468a6372d645abcb5709d62d7298cd0db25ed4c5e2fd860ea62b0d3c3568864a62715141d0847788ee12a2909c62f24254c4635686e0a61f02cc10781bea61b199c347521781ba485a93cd2430db522fe27586ab0e5a084445f833524f14a1e10b80d3250e148a985c053006e01f487e83728ae708240878572a613052c3989307842a4c160ba878710b2148a981c1a50d8a138a93dc72d24f54c060c592ff8d5a0c0a97ec67b05d14bee39684eb0a3d48ce10b9232a5f30dec24752f7842e148a8fec337049647f297ac4f9037d4bce0a5866709314bc627d91c4a5df10a42f652ed8fde21aa975c2750c6a0b1a8e2c32f23894ba642c885b113a220c34a870b0c114b9e3f08860a5cb4364017828705c94b8e2fc860e99a708440c684ed23393346668859919a54b4e17792d285b30bbc0a4866905b14b868818d8f0bbe354a96fc5d90dc54b760b084a8a5b713ac59952d98d5645da96bc21502ed4b563338692a5a7052496850959e86225c84a840d2165043e089810f0411304627a84f709d23042968c73123d708548f552cf8d5a1aac68152cd83d205ca965c199063d489e0cd83eb09c9488e03b922685230a4491152c9a3d24a0c01752c78e66176435584eb0dc14b1610d9136a587065c8d9c0df23654b0612591c2a57f16ac12352bd81364aea924d24906e94aee2e28252a5731fb418252b7833244e295ad265034a472418f52b38d664952917c20f0e5602cc9174bc790ca2f1a876c20f0ee61e5c87652af81664aba958c0d3255f083c956c8bf2557436c07752a98746112a918c733042e48c2953c12f027600ba952d22101dd478610b91e101e14a8e01f80bea30346040dc51078a12052c8838522a5234a440cf8292a543014c11b529f80ee05da948c1dd25220a5294ec5cd04ad4a6e08f820d03794a6610888bea52f1aac370529582ee1e243ef529385321ecc31884e2a52318bc271528f8e361ecc172528d8082022a945c15905c14a2606888c5113d4a1e21b882d10b54a16170867705314a0e0ca813103a94a0613b90e2a4ff0424149527d90f61f1293dc51f24f3458436f527781a60344637527586fe012a939c479091d49c612590d2a2ef1cb48bb526f86da0dac270526d833604c423a81d5083a138292ac24b221a4954182526b84964432934c19903ad499e0f780f0a4cb0fb4931c1a309c94986045925f803e05128c9d19303714976395820f0bb247ce0588f52905747cc41548318f1a20c292dc14f0cd6432a92cc8b7037d495e3cb87f2a4ab1fbc3e251c583161ab48e281bea4a71e1c3bb51ad8bb2))) (q (q (ReplayFast.packedGroup 6 0x5056304869528272274440541190b6503e4418608a81b50347ff84071e11503620683ff1e194e069c08128a81700740455409887a43baa03c14b23d5501602f83a0a7f74ecc1ba53e58146094a3a2c35f0e8938f61148e3ca28f15748a35107842a441a8f1c21323c522b62e388aca6ef156c9bb46838abe1a0a36ac55f0da94b6627592d8910b17ec442429180ca0a4296fc72b25bd4bd610892f4a447084c91152b58d8a4ad28c6c32d23194d1e2bf93469253084449450cd842e433272bc4ed1cad4f7e01d93e49c27157470953a980724ea29ecc03b27b1473e19b91cea643057499044778cea11da980c32f26014b161a392c491230d7c448488b86be222a897c739225d16762ae859ca33f011c210919ea79f15fc2c08724a79b15a43a042d78cd20b5a9d7c46d2757066c27153858a8e14fc2d55365840207ec0ea5313803e056c989535f8b8e0fe29a3c5bf0aca15529a1c5870741018e0318208a64308e4173522da4260a62494c4ed0a3d249e49389290aa948861fe84cd27f6140c4268836a23318042aa50cd81a24aac8ba4e6b8bb21cac3074e658136095a72ec7170e3a1bca72dc21b06b5395e0c68e4c9ca708440de4e4d842206fa724c73125a9391630c82809c571cc410a922d25e5385e1548de89c270ea48b54e1189d62e1a6fcc0fb270936662438d991be1379631386629bc707448a14dafa5aa20fc44c4dab8ad64464378854b0bd1369e3988cd29b33118c1d4855d0a22145c2458dcf007a0ddc40387651bda116c1e993471b41365e183834c9b1313349d793709aab009400b80be9a4b00d49a34d138562344a231c5150a2e118a68ec1d1249d344e0da86d722b51dee3af877a9063145428b8e2b22aa3842269c5150a2e134a3d1c5150a2e4efa215c56d008e10aa368c6c90bd91ac604d80c28b6f085c86644958b6e306a06bc0d7092a382c06b93df04ba3792344d24722491a0e369863a8b7b00940a245b79b1213b46c745b382120512141c101050516761d7885e8a670ebc9af45078b8a095a269c5770aea118e6f191551be90e4e91080f0829b1cfc23187a281af035c6e740e797ee13b46aa40d7891236bc9ff8df101ae37e4205803b1c0e15741af847f0a2a141c28b80910b6636647328533075e222c0a687fd100e1ffc3f582d510421d943b4875107c20f7c07384d1072639248aa8e170aee014c9cd82352616167c2ce86690bf6052434484d2872715d402a8431072516ce205803b26e214d63f2888e8a67381c2ae847f0a2214546d581831b2a223c72487ff0ea20f4c26486812641035e6d793ff1be2381c23f852f01ae395c73285b30b6e14cc3688daa8a67102c01d855d111e1ffc3a888070eca1ff43f5847f1b3214442838517075e116c1de8e4900aa0e4e1c9859f00fa1a0c344934325e505361d7855d009e16f206bc5331b5e4ffc6f8840b0076381c2ae8507111e1ff440387eb10661da40a68d971cba39ac6d383af01ae11ac007800d01fa03fc29a85fd01ce06bc2dec0e526c906be418843681cf102c01d81af01ce02e229ac5130a2e4e7c7268d1c81af0ebc6cb840b0076157444787ff0ea21ff416a87eb0a5e145428385170d62133c06b939f1c8a45547098053273608d4985859f26ca167433485fb02921a2407280e72195035e35883af1b2e102c01d855d111e1ff441987eb100e14d41af8507275634942308d1301ae023c2de4d258a2214547298d251c9b0ef47224d138a2a145c2308e4d0022391402991551c2516f62fe8d970156144428385bd1a2612f46aa86830d12396c43453ab8bfa1ac4205803b0aba223c40188770a6613ac31d86830d12219443488551cb6078c2914e6ba7fe1b422dec5fd085a174c2de4e5b905e10da729c5330a5e4eaa726c46107161cfa368c3d303061c6428885150e421b426cac5150a2e4f320a6d3ff029a383a368c6a5099105362998daf1be2102c01d8e070aba223c3fe8833099a11ac07f8465029a03d4410809107ba200c4278877100e1da42838e4d0082060c729863b0c821b4414e8145035202e427f80d3042e148c42a8d950ea5394e0c185110a2a1a04a024e4d9b5e37c4205803b1c0e157444787ff0ea236841d78e4d0d1a37b2726c52f0b3d38f61b193fb02021d2a269c4d309a2432a710c5150a2e38848aa8e529c63042414c4daf9b5e12f49e74dafa7fe396c7038e6b1c9a122471e84010ab6223c3ff87511b5e1a347184e1b8a22145c22c4daf9c0e38f46d78e1b0ab6167aa02c3d3099136be2888515074e0ebc26481831b5d393601d84891c79386e28a85170aee15d470d91551c99500e3998ccea803462430745bd886e20bc2de53ff8916373a9fec4bd08b54fee2669388a7f317149fbc56b0de217a29fac03f01154fce347889d10cd0e4602b857d0721456e30b915b0f5d4fc621385110a2e0f1c22a474b8eba1d2a9f7c747103a4e529f6c2150e62147c9f5ce790d2945be0a582150e5a45bc28f400387fe16bc41b875d103a200c1f0800306f14fa62d78403099a0f6a3a6c74d10054f9e6588bbd09da32ba9f2c401111d4f8e1e5932ca7c3152c23c5391a722201a9efc5130a2e029c2e783f8a783189c14c449588364f02249c495092610cc21890ca81b7007405f40d781ae036c39f53dd8b8a17a29edc5150a2643fa9ecc40b111d) (ReplayFast.packedGroup 6 0x5436a319189a3121832a85c24b04dd3d361d58f4caa130b34180550782820b22a82c6550d494f56a5493d4a96f452ca5b9138aa0711c42645491a9221b8245dd299117647eaa80c56b1bc9064e3988192a33b11140715097869e19a4176827710da1f843fa909585ae07a41814f43842e467244bcf43212a225c207840b212d449e8b09126a33b02cc27b919c81270bc4333814b012553fe45c92dc80af015c11b45b9829616e496a54fd8282076a45ec729117950b603b85990cce052ca1654fb8a1a199c86548758f0221d2060c03f0181458e43d86da8e471c8ca74916304794fae398866727d5532e14294cb0639515e02b9456a9f30e6c0354ac18cce2b02a7bc1fb05cd53d6144863285071864141524389f2490a861c723021a430aa79c5490a9e181288ec34f223953c62008f92a9df175c8bb54ed9ee60aa47eb54eb8c4e0a5aa74c065299d539e27b84e918193376333866919b953966568ca909d6329aa71c5870739537629c94dca9c3008400e80130472436403554df8e3a1c5c32686f4a48f084492354dd8a761812a6dc4fb09e6352a647c667191d533e38e87230e2e533a854c5991dd2426685483ab2131536604c80970411535e02380be90171c8ca60915d10155356088830905255186333838528c2126aa69c5c904a553460518208a99f44f411e4195843204d489f81d7010a02040ca8197005e08bc15f54cd84ea438aa65c20105c95326979845f2605531e27a851ea23b142488e8928916f1aac279818d116d32be27a84eb195d393631c87311c991ea6276818d0f5153161b693031489472e98191c92395530e1778c1ea33713e48cd92f4a98317248b954bf8bb2176c65a54bd8422062ca3288bb060150be2c3942ea97715142a58604916f06f445b9126a97305243349350a7cb0c6c9f2831ca96f068412954a38e52528aa0fc72f0c72175ca0f8690a9470844a5154b584020c82a59c45f25e552c623983e509bd52be0228144a95b16fc2f454ab83320d04142831ca95308ac11782e2a94f17240f954a58e3a1c5c37b54a3866a13e431c8e4d9c9a147aa50c57f0b55527e2df85eaa233180c88c4177842605da8b6d16d02e5031e00d8029018d51c623993aaa11b4234a385427829208541759426a93b08bc1b686310aa9429680883ab20094236333883f11321a5276bced7214a0ebc84654978e5a525aa4dc0e304115266334941b04ee4fac44c81e10fb60b5aa4bc4f50a35393642c8857113a21ec3498705224d1476726851ca92b0804254482b81ba053e0a7882aa9271aac0c686df292322dc0de548f8fde1e72921d243262120ae1c2866b1055522ea4584c8a91b11ec254548b88da4b720bbc07702ed4d469a886928dc702dc08f86e2a9130c1c8b953c58a164f12a43c0b501622eaa371c5df09f6070445b86e2a90b1dcc3f954838e62148a174c025003e038a0b0c16105d15206106872909f24ef692193bca8e751cca2083ad0f1151fe0a78498a8fb114c2f6547b82de3ab29e2c3512789453e8a7851ea8e73dc4a3990309c9b43d4726547986760a6c1625477998a4b4c6495475823e05d2a39c2a91fa94eee38b871f0d49463e19f834905313ea643893ba905720ac21c4177829651c47d481768ff31cbc2cc86090ff2463aa0ac72f282951c60a5946aa8df0a1496d546d816e13dc8d0475f82920b5a3a1c07b0ebe1d0a8d0c211065646823efc7310fbd464e08f9192a8d70e14a34c6670935519e43d889a8fbf08543ef54658e66148aa31c7330a35464e106919302e951860f784388fbf1f7c16c545f875e0eb47fe40098012058aa08c7332822148a929d25302e95176330945b86fa15c2861c111041116e62dc81769e6b430c79d8f3107fe3cd2a2cc46d0991515e2be8394a8ab0ffc1bc5409883a5022a29c16105cd1fe63fc8886a8a31cc4a2850af8756415284fceef213e0eac8575451842e148c86d80eaa77715f49dd543b822250ea92cc18d24b24a5aa27d43f09c9070e18382c4838307040ef81c2a48f13e494c90f503854496892924706e12996a27945114c60bb4532545185de0bc4554544f95922aec1758a76a89b0f4422d544ba8962aec64982ef16b5512ea2582f105da2d82a25cce705d62e72a24ca6905e22ba2a23d02f1d560ebc8035445971a0e145c5544385523d7aa20d0151ed20aa47e65431813250c29dbc04301154ed602d84a8a1fb1cc49f54d198bb2176c68c4ef1834a0c8203fd0fd00fd3b7e2048f088df719a437d92229dab18e469c4789a76e3ab23a3c14b029233720c9c639276a148a090c63925a903de76f8ef107523b52049c6390e52034c28782130d26228c44c8789105e07dc98a886502ea05dc21b80f701261aac08f812100de064c3a3543f834a066c1a6543d80ce12941d1543b86120a62925c149249550e639486390d2550de3348149219550d63989433842a148a06dc01301b550ae7ee942b1d354e0e9c18e12a863072405f4075808a01d2438c7ad101e21c2a17c44100d20e82a05c015281550b61c2918f0936204e41f8812a8570eac7ef5429806a3a7aa13c11f260950961c2849aa847042414b542180120512a0fd40f114142461d683af21214ff625c93fca23b1acc88e407583a201d2a0ec10f08f14fae9f58522a83719a434a5419806e01eca0bd0fd10bd)) (q (ReplayFast.packedGroup 6 0x57065d084fb166111d60cf847509c103ce184829a81db03b40f180f2a9331ccca4c478d86a205243c655bf8f7a1f12adec3bd089556ee2ec9096ab730ccc8d6557fa31245d293ec5d90d5a092c36e927d221942561949094a3ef1cec72d50eb833647dc87581d703b2108cabf54d1849e027ca6853c78bf6487639993c72abd479e399921c9247083c8f3492192462484017428182020a02adbc5c307ed053e2fc814eab6b168c2d385548013002410455b384be3c12a93c55d2a4d56c62ed85df1b2556be2a785410bcd56b62a1853b0b5556ae33982e4aa730a1c1705397aa72401a11ad397046920ae2ff882aa6ef0dc48af9376ab5315942f453bd8e5a4ef2a1cc61708d5425617682770cd21ab484a8899287142563ed87ed2129569e27c821124f5569636e87070c15568e06892a4a2730cfc89c55a18cae19242aa559f8b060e72accc1a32b31567635e958d09c9566e10f835aab1b0dac2b5958cab33067c0175201a1f2480237dc2ef0df5565e10184e6a39b06948e646bd8d7a1b042aa559588da352aac9c56327b15646abb81b3103e213c27f558f8b82170c26f558d8b861552ac5c03b2aee1f941ba55898a1e142c04a85bb07c5561e286850919fa0cb46bd5585855e4ddaab6d5792ada55ea5c4c09d1711560e1e295818082060c0454e37aafa38daabfc09d008a030a3a2c38d0fd61d12691c50b0a1a142469184b71ae9346e287850d0a12346c25b8d5eaaef143c2859576aafb185c285850d08c955ee28585090da613f2abcc50f0a1616bc1ed438d8a1e14341c6557781220f72abad17d2ae155ce0d984feaae3142c28680fb08cd55be1ee956d9042212a950c56d084a0e02140c61d05010f862d783e08a6715dc02987fd0a660b54950523ba8ca48ec24d521781ba485aa2fc6730e494e8e05393a2a61f01a4ab650b98032009c06150afa17208f2828c48903a941361d790ae9d67413482883ad1d654296987945f214955b62c783a0a61f3aa474f83a91d414a76187929ca4af3d9c1548fcaa3f7484c14a462d831647ec92b930e8c5318b43148724aad708341078a6aa1a3434436f46218c46188439241bf841e0cdc05881bea9631af4a5855698c32040472287d508d147ce10791f2a30b03748c255678e161a52ab2c66f0cda1552ab1c73b2ac121d643a8128a8d3052ca345561868e396a94fc213253d541639c9504aabf1ccc97b555d8e5e4bdc42c885b113a220c347870b0c21556e77a82a91e05510ea218fb0aab30d0496554e3873a538caabc58b0e4955569e785aaaaa717e42fd8c52aaa317eca87551d8b3217eca8e930caa9f17ec13987c32a1d55362fd860f0f8609caa87c72f2a1d552e1259470a42f17fc90b8d9904e5551e2fc872f0b32184444088871082551aa33c59928114216a3386dca0ef05540c34ec5a0ee42141d78ec4aa9309140c352bf845615242a092beaa8f20bca3055458bf62192aa1c5990d291fe62fc87f8aa8304dc0eb553f8a72150c2f45409a8121842a8ed4130c21425e107833701624962711c5c10bd1197635c865d161e23c447987130e365474580c6530d492b4e329857a953f0d24a99465d8d7219745868e2314e21cbc54f85fb0d762b4c1a786a7212e5504580866710ca54fc42a859915c6550c25b8b0aaa870854a3255418d72388c5388a9f0bf612ac58582152a2212b457155118e5e5442a9fc72f1071425e284850d161612ac5804e238d7244bc55a821f0e5e2a7c2fd86bb15a61adc353871b226e0c8c1a59173150e092c0c583051c461fc484b87c9158609bc11891c08cbb1ae435d86b50e361974538912f043e2ad41768ac322a647040aa8e31047e061a32ec6b90cba0bc455a83490af5197635c88f30d6e1c4c38d86e706b607ec10f8a7105e20bbc55a8ac30cba4f52a99c65f0af554762d385a321e151c690892171b3320bc3e5412b9b32381a092c12b000a04929e5c7332795514e6c08d8f09e6304aa04d4130d1d1b5601c86d48523043414853138b9254ca95bc5d32a390d0e35d83428ebf0bbc3af51d78bfe475a33ac6752625489e35e94709e7319f4a2944778b8e50220adc15b08ed3cce3609226868b0d1495b414d86ca0532249c50f092515ce1b48572835f143c0d74f319e723ccc1d48f30a76b017c9da551baa3651929a1c441268554f66998d2d09da2fa28b6c7310a3d353e10a916c81cf039c6a7553b9f6a3fe2a9ccf0904ba3eda7dacfb504be096c7804fb59f6a3c1aa9bc71d0e3e12a410084e2aa6b13f4400c84d100154c605284dd034d518ea988fe8a8031ccca00946299b705240a58cdaa3171ccc8c5860eaa67162430255319f6609747824fb584ba097c7da53ada75a39c2740c5870882181273ece7d07523a02a96d52d1d4d42c61d783ab21614cfe04a933eaa5f3edc12c8f08a2af455c1fa552d9d5a3a7c7388e8710a63a62a95c2591d2d54a62b6949eaa4f158c81855258ac2157481753d786924f5aa91c7fd10420f82a90c6170c8514763f283de888f084428e40c9888e032203fc85f006e01faa8fcf0907563c2aa8ec5612201546e39993c6aa330f441235517827a45021a1c343063d5236a4684c899db06340c58ceca9730bbca5c4ccf8e66085466755158fe21f24908551384964842a88d4650b324f1aa87c5990c21394e0c684ed1ca5) (q (ReplayFast.packedGroup 6 0x582c486435d842a000c1ae88d1127e479c4b4435d86ce0db4b0541bb927627fc52e8731042a232400185190a120d741b3836906da123c08c814112e250d442c88570f0e21043c8861b086a06ec354817502e60bbc01989e313524b741a98a3709921ea497983a701aa034406c84610e8527fe1b4836d02960524b2146a98c360da41b5836d148a531493784df13fe0804101871b0d4e1c741a784a9089628dc51586a9135110d64b8861b286a216442088550e621464284836906d60db42769617298a49bc26f89ff0402080c38d86a70e3a0d3c254844b146e28ac3339469220e10d4432461b831206349378a448007000c49d8a5d0c360504a1a885b0ee20d1c9e9956103b6080c86280ab145648cc485461b8006297449d863512e21cc410a850906d20db44d483531ba6228c30d82ef13c64b7451b814b286a21547c287a901a2242a7c2c353148a49bc0c4890b01a21d4a6e9c85d2869186e398836906da1a4c72486692c85000e30d8dd300053e0e1b4836d12f24b744c64f7f92da24fc4b089691efe0d4c35595449eff0da41b686670cd25862354c14b0cce1aa236dc32306b5000e31a86db00053de618c967306351b6e39685190a120da41b5836d09f25844486896d239a49bc26f82151296062410082030e361a9c38e834f089612a44ac895d0296199c49f86a98bfe4cf2001c72d005215341b5836d04a6000c19b84112ce224342e991cd042a258428f86ab0db5000e1b3836b06da3e0c35386ad0d561aa426f89f114822584495833b2902046c83c90812106000c2354dd38c3618d408c8dd32bf213ac396899127a606644f89625065a49f451e4dd382321cb428d95f90e5a215c43d93d3033259ac2ec96690dbe0cb44fc483b83324f4a30dc61b028220ecafc80290a9a374c2758991068e4f4c0cc89f10496094c7bc4f7b945a4b744eb4dd3868e3e2241dd5f90e5a18d4014854d065a094c9e9819913e2247435584eb042a3dec28f825b0db7458c42b461b8c6a146414e836d09161b6c19182b91ba6585c7ce8f7f02023e0c355883b0c353e0ead3927b042a24326e9c72d06d20dac1b6926f09be080438d86a709520b94ad3895d128e24344b6814b0cce0bbc10a93508db71cb428c836906d60db436d8f851f06374c7c38f8909f25844486926f09be08540c4820104061c6c353871d0952112c4ae849312b11b6e39686350a320d9c00d836b2cea585c7c78f99066e24344b082150d56147c42b887b0db6174c1ff895504b610b42988f7aaceb0dac1b6926f09be59ce0fc871306b559c619b832d129559be8c79136acdb4334477566b8db659a635686ab13e1599e1a98994accb0e148eb56638bf62652b30c13d057d597e1a98974acbb19cc17147d1859a0a043e8841300ad4f7e41087fd27bd596e0cc8318ac1b5834aaf56598022208c1f1473f8e7e25d2b2bc53f0a9a17a2b2ac7b309bd594e39687a88e7f034446c438b82020dcc3fe882110661cfc1ef838b2639466e396919aaca301dc47445338a661672b27c36706d610b2b26c5fb1309505ea0b807cac97030c44b5649899a4cca02bc57d00ad548e04a85bb2a45591e35296458e361bd2b21c9e325ba28dab12c4f909d65892b20c35106a625e2b1fc53f0a9a17aab1ec21701dd58ee10b92aba556147a938c32d24e158e62f4842cac2f5844b0b8970ac6f085c8c556359256473448e5259939626ec39585d9066e4962addca4914a228e439595baac670da41b68149029658c64ec962fa5ba28bab16c5d9262158ae46e92dd11dd58a60fc835aac4f586c05f562591a257e44795623ac4629343998a54ac471cbc3988a48ac43085c96c561f94b228ac52e893b146e50b4507561d8bb23fa2b0dc21b069644dab0bd61714a158664a392dd12b9585e2768a44ac2b40b47e982a31fc9584e2fc9402ac23584427984f9147158464b284eb12c1583e0e8848eac1b216c3b89232ac1705042475609850a0b02b03c8872c0b1dcc0765603865e4c42773c4cd1dcd58061b5836d274d57fe10081fb03ad57f67fa8411882240aaafdc24b2bed57e60cd926ea11f0eb484755f7a46657d68ee9210abe74b6c35d82bb0ded57c614295aaabdf4f0445c81110af14b560c582110e6224a442c885510ae22743f6879121c606f415082a925a94f4e10d93d2a5cf175c8c548bd842a22f4973875e8387070c16455ed8ad617aa153d5ed1eea0a9c7b055ed854a0ac47ec43f588760fd2af5c15505ce162c33e9334a2ef13e4108917696031cd458055e98b1619c499a55cf8832573a92bd2572011579e2df85c10e494b5e0a482ef25ad526ea6c949aa69714ec9a55525aa4a401c2ac90048ca3191c3288554987b0bac61e539d8e724e72af2c253049e578e2e6831ca7670dc42bb93b2abc30744a5755df807a0dd2aeec55d0aee4feaaedc5db09ee462aa41c21729055766884860aa2d345a409241618cfa0582344c3af0d121672aebc21f20ed52662cc9498abab163c3fb823caba710ec98745cf814e173c12943f3814210fc1f955d18a8a14f42d555cfa71a10ec1c08013002a482c1d055cda2360492ae5c7eb273d550e3339542a6bb05249ae875eab93083c0599206a4b313cc92c559b8e76566aa7fd4ff0fed571e2b285e6a433145490c55c589ea45daae1d21305354cae30b80fb2655) (ReplayFast.packedGroup 6 0x22c0bb807712b24eb4755844f0bd5133e715811f127e03441a9814b05e214341b3836d091e580431a89611c92228c42e81f7099e45b2393c20d04262342063c33d2cb5000e393800311d22942001c01b00061c9c4e58a5d018e24ec1788023121612dc507808b00ee3a6a474ca591352487c48547278006031c2a8853f0cc600b41b3801b06da1c9c0a2848e90db18e47f548678e5a334a393c0290a9a094c00188670a7e1544331802d2bf2086c436835b22261c9c38992cb053242ec4ba89bb136226fc4e3824b09d617ec2ec90d290db14fc00180c70aa2198c43696572c9e23a44ae8955143d25761b3836b112d255601680230052006c4db82f1124123a61b3836b1e6a3fac4db8639143d21b61b3836d2c1d219e014854d0646094c199832d066e26c44a18843a5961c4c72d483bac2e23dcadd8964818f031c29f84bb003600a42a6836706d612fc2f480bf0c3710b422e44d5847a091a063c5510a7e000c33181370375000e00184bb018d0d7650295f912a1031e1ae8003097e031c014854d043e186c421835b09aa1c4c129883b2bf25564b34872d25ee215442d87ed1106219c4cc89f9147a064419691f490cf479c2ec89a11456183241dc0290a9a094c396850906d60db441d92f7239a0c7c42a88572c2e3dfc0c488458f2206fa421c61b068e0cec41dc83b12d226644fc824b117520eea32885710b621ec441872d0bb2227c49f897d09f2580a30dc21709ab240c472962511f616642ec950c86bb031c1ae821712150d7600184bf141e297406389a914b217eca8840c7800612fc06389650c3611720dec635091d031e5288a4d0e52000c09e836706da57e451c850b0d56123c25f8635140e292406396672cc616649f940c786d20db433386692c61000e00181bd018e25940a0835d1492598c5288a4d0e52599c496836706da57e424784ad147218d451789eb0d56199c433886d113a1f3434982ef13b226549e995610402080c38a90c505ce2894118918486bb2924b318a51149a1ca4b33836706d20db450385992bf2123c2648a390c6a4b7428586ab27e619a44ec41bd896e031c011836700360dac9c2808b095628840de890d12a223444b4895d1086166403b89591dd23b44771844f07fa25520deca210046006c04584ab037a4e144c4836706d20db4afc814106ba27ac26a848f107625c431a88451452084c47d88e511da23cc22790a909de23a2514c36706d2247c49a892512561664854844f27e613bcb264a21895606f4063898906ce0db449b896d120605041098845091d2626395872914a92116afc84d506d20dac9e98203108a17cc2258a290bf62622422d5f906ba20ec4f58635108a28844b893f3146e23ec2cc88e4946f0344515c9990b322602510c90301a22682422d5f906ba4f4c0c4883b13d6211451081db015625c449b8a0d146a240c0a580770ea603ae3b580ea92e3008c00d808b270a154429f854d0a8e0dac333892711de28cc501898512e1288629f854d06ce0dac0e485e9112e10b450f86671421286e1a0926890770d3c1a9883b12f927ae286850b14590d7635386ad0d5659a4a55835d140a23cc51e8a4113ae1bee2cc86fa908b57e426a93d30312080c8658845218a5582422c9250296288a26ac0230036022c9c2850f117a247c5068a0b14062394502814b0e52199c2fc80d304261aac4f588692196211441792f309aa10da4f5c353130122f61b3836906da22f44c2838513d6286c515807711f628844814a2b86ce0da41b68937126a28862cc90a9099a429a50dc36906da3b6c2668ed893d723cc51e892b285a29024c2c5510a7e15341b3854706d20db44938a3511de28cc51680770b323b9c85448bd8aa214fc2a6854706d622f41c28927146a23bc519897180ee166477148bd86ce0da41b58ed6908701dc0698213029651ac8d18842837b031c1b3836d14ba25c40a0848f0c6a12dc2558a0f146e2964333872f0b321a3c450888321d226a2063c003035206f452888bd018e288245ec90b08a6113c255961e837b000c0de892d149a23dc36d88bd2cc6292245ec729041a58ccb33836906d60db445e8a3924de137c0c482010e361a9c25494fb145d22f6394820d2c66599c1b4836d0a161aac0c681f7286e21a44ec86672c5d1b6e06889948c3706a429f80290a9a0d9c00d836b017e58e221ac0230036022a0dec1a90052006c05f81bd0a7e15342f484ab06ce0dac2168a1f14221ca42868667130a0d4c889833b13d61ab48fe87ef10d6593450d435d86d60db4b1a41bd8352031e1fd853f0a9a0d9c1b585ef018e225a0ddc36706da123a001c43503760d74001861b09f21cb4108851f10aa1fb40de8a4113221b6c08c88bd23fa27c2464c0d111e522f619d88c913ae22f413a82c291930cec14282c28db713e439682110a3e215c3c888590f0e0da41b686a913e21b6c0ba916f02923dea36dc33b05de58244eb46a9865e45420dec4f90e5a084428f88570f220d9c1b5836d091e49bc26f8119031207e438986db0379186e0c684f90e5a084428f885710f61e4419b92c7037e23ea230c36906da58aa21ac1bb06ba13e439682110a3e215c3c8800308c224ac21a88cc88c30d9c1b5836d239a2474247832f031604640de443589f21cb4108851f10ae1e440c681be86bb000c1b3836d06ba))))) (q (q (q (ReplayFast.packedGroup 6 0xb343abd03b075640f2393c36706d241241d590468a7f0bec1a182eb0006008c2a3823d005a154414d801b02ca022c014872712ea2604ab18077127e02fc29f472785f60d0c17580030046151c11e802d0aa20a6c014854d04ae006c0b2808b0e4e01dc4f389b32ac6254405f824b01623c841668f188e4f000c39d80290a9a095c21a87272ac2092c4d847278052006c05f824b129614fe0588e73059a39da21aceb1059a3aba1a1c0230052153412b801b02ca022c4e7843511ba25e41a18947017e092c0588e74868714fc2a6961b13c617a44ee824b0bb23aea17dc36d06d6473417d80030e761f6c45e834322260d6cb0b820b0eae1c9c3d488c912161e0c47b920310ae23ec43d8337258d232688980d10db626a48e789988e4f000c39d835b03f622f40b2802d0a7e00a42a6836700360dacaf888ef028a08fc05f85e9097a1c9c2168e6f2ca228023d4c7db00061cec45e834306da0dac8e691132c2e1d5cb2088c902921ea4add88f68f530db41b591cd05f623cc4818a450f521ccc52c4903aca6473c51e48f39216594c3c148c991922762477c67305cd232600189e313ae594c257814b13a91d5e46891130ead0d0e001873b117a0d0c00188d109721d5e3ab896486870db41b591cd06d21f6c001873b117a0cec46492dd13d6006c0148165005a0514191820d11de047c05f88f3031a0d0c4ff89a912160d4c06880b10ea61e3c0dc48f391e602c477a4343841a000c0c684f325361e3c3c8885724060d0c25c96328687000c25c834291df08341b6836b239a0da496e89eb06761f6c4e589bb12ea597c4dc84f3031a052c46c88ed81a2471c0df48e98e5a03443d448c986462324474820d2c82000c4f189d7135a25e427984af0a1606344ea929b02961e3c3a980d111b923a610682eb11b2271c05892589193250c1758946917b0cf472d47db80061cec014854d0d760cfc1ad81f904a60c7a3cdc037282d1e0e1b5836d11e64734470472787f614fc014854d06ce006c1b585ef2c951bee38d86f689ab1cbc37d4345842e520c05a9234856b17ec46a41bb8fa64e620bbcecf1db60ea47744003800658040bb8a410a160ad449b8903042626841a980d10376293425b84ab141a28d403b814b01e21dac3a9818d2c3625b20ddc177134206ec4814327823e394a15ac177120605dc4d084bb149a06ee90f8a5482ef0c9c25f8177056a06ec19384b1140626345198599068910d64e9807711b90c9e21a938506d20db419392dd0046006c04580230a8e135221ac4ad064f0ad40dd81770006154429f854d0a8e249c19384c8868b4f1c477432794660854b008a2d0e6250d442d877111060c9c5198731068a174c98b898c868b28442748a3306ce0dac44b80ab2cda2632193c36706d611344778a2301a603bc97180ab23dd0b5e2ae8e130aea447a15ac54d0a8e05dc25d853f0aa212ac49384b7140628cc2cc8435000612ec25b84ab14064e14b00836b11de261403b8ee2837705dc0018a2f096224b41b4836d25ba276417781492c0228e447b821303761e0c91184ad140d06ee47b86db0a16599c3ed875306860b5c0c88275068a27d20bbc177097606ec15a84bf140d0ad60018177097606ec52496632c46599cb008a390cce14341b3836d0b322654a8e88390c6a1acc24789f503020aca0ddc731000605dcb008327042e4bdc42d877103760ad43ab80b1240a1c9c4ba475792d2487c49f4727842e02c419892051b4e2642193c0032c0223cc0bb81bb11b20ad4468832711c2124e10f82b2864f0c9c27692d485670cfc89b41bb86ce0db432f813d091d05de00182b502ee0acc496890d119a02c44669601125624340dd885b0ee208449028914856712440bb82b283771cc44944177800658040bb81bb092621544798349222628f4aaf8a388927000cb0082b5037625841068177029614343ed849313220d4c3a98189031627c4a3792db13ae09d417782d68927000cb0081bb119226421a1c9652cce23dc0c686db0ea506ee0dd8177056a000c0a5850d0692444c1a48727005215344b2966711ee26540c686db0f361f2489b825303f229241a1910d049627d20ddc177056a000c10a87310cbe052c286836906d606ec08c94351c56216442a87570f0e2104423818d09da229c8a7817328d20c8c39c913703f207f437b95f30d4e1c7426c844b0fae1ea424980e511d91f5e1a7835312f906ee32f81ba8eaf21643ee885511a21d5c3eb875301a224fa3ebc1890322252c96d946f04ea1d7c4a3475786a624fa39fc55b26c21d5a0bbc14b056a05dc0019601005a006cb2f8145128626ec3eb89bf0e621cfc3d447d786ce0db424784b70c6a26cc4ba81bd138d0ad6b0d800282ef05dc15a8785925a133e48a88cd243e24d215ac17709220ace00184b70566008c00d802d005224841b3836b2c7e592a159c91f2c02008c00d808b270a22f4227892482ef000cb0d8176837b1cbca8e417782960bc414e8667000600b400d8145099e06f4159820d02ee2592159c2f102960a7400d802d028a1b241b3836d02ea1e0c3c2883f0fae4bcc24786351ede0d9c1b582b3056a3dac7b38331244106f61b3836d0e6208540de9350899f006c14e802d028a0bc4001811f02ee259410a811f099e23420bbc4b712a200a42a68253004614fc00d80bf11a2) (ReplayFast.packedGroup 6 0x2fc0588f1b1e5e0b3479440c791a608ac4cb816112ee04d4488822f0a82009c2a78019018e0bac4b983492ac626942f4893d017e17640588f1d059a3caa063c16112ee031c4bd822f0a7e1aa44b9453f932e15042a78349134a17a4b0e436b826a24442be8349068e269429f893c82c304d4488822f045605844c5802b0032597417182e1133a199438a81fb06b60dac4d2961b069224f40a28973023e0bc47b1436b933a15f41b580c712f61ab439489970f0a04d4488850d06d6031c4bd834f116222d4455889d10ba219434785f90b32261c4bf943508a2264a09ac22f045604d47478976826b15f41b580c712f617f43938973225e04d44d2893d0d5a062c46987830f2e22d44cb87858e56176436e478381624bd426389928e4f17f4acd86db818e25ec13b836b045e009c2a7822d0032265c7ec8fb127ee3f5c2ec825d134a589c78145fd818e25ec117899d0bfa1b6c4b945fd826a24f4063897b225e2694356899d132e1cbc2be836b0a82153c11585e90bb21b7445587ed26023ebc1668fe8826b08bc09a8347057d15f619180c712f608bc2be897305820afc32f89a5065e1c9a1b5c36b064618d4063897b045e17f44b982c706561c9e0a0893c8bfb0dac2bec0c7064a25ea1b5c57d12e60dac4d28639133a031c4bd822f0a82153c115965d12ee09dc4cb85e90bb23f5a1b5c36b2c3624f22bec36b127a18d4117834702820b1a1b5c635045e15f44d285fd06d625ca2fec727122217f44ce81a90056006414e82f10eaf047c0a28f628e4f17f44ce857d134a031c4bd822f045644bc4b98e8f12ee1b6e17686a984ee3f1a2fec6350afa26942fe80c712f606a40158019098224440a286da8bfb08bc1b5457d818e25ec2fe857d1222083439381190eae1aa43cb88b50d96265a3abc4f90972264a393c635018e25ec36dc22f04565974162897712e60bac13b811f1ef915f62fe86c90c6a15f2365c72b2c5915f6acd80c703520d34117857c8bfb18d4117899d0c7225cc29f89110afb04f4162453f933a14fc27c84fb1326260c229844f0956234c4bf8997130e50b44c5453f841a267439480c712f61ab40c5822f058a0464a4885d9132d031e117822d018e0cec7bc40c7845e08b47bc8973045e08b4063893d0036263c0c68323067e2694279857d1222083494d811f116e1e644ce84b90a7e264a2bec9730afa12ec4c9457d867e26942be8639098226722bec33f134a08bc11680c7127a006c45f898e8a7f006c4c7872d09da0844430851e8037069400d4413843a075218ec71b0e2a0cecb14831c87af0e14414883f08721c2ca12435f867a4ee213fc731283506be33481490f0e1f7444e81750ebe1a4c08c92ea831f0644359830504ce05c63df87f082d718641d5857d0ac600dc1af8053044a0a8c16680570f5a1eac209880f0ec6201436587a507224d3c03d83751c8a09fc2fe83d701a605c40b5818f035d133e24e91b888c30c7418c83938b9a07ca1a1cb5b0bb22d7217dc6990d3e1c920bfd35502fe016c02c8818856b34dc5f384f31a5500a601e802884db19bc2c8402d807a03ec014d3c906ed006e117822d0d8a0c82001c003097a006c001802d005223944c0921f0a7d00b6136802d05f6133a136c4610036000c2639113122e233448a956306762434491891c805309b4001873b08c2006c014802d0e660854a32885b0ee2220c1c982b511b20d0ca0186111216174c2c983490caa5914a8246418ac60dda230c003098211822a6c24b04ee410a230c26d0f0a006c2a687330c8205240a58f83243e1182320c01b042a51940148003260a47ac08f84bd0c820d0c468961b1215190600d8077241a26022a6c26d000612f42a64551842e481a2a6d633140e00a447b86db00ee084c663929e8727085c03b926723d90db61d6906086d70d2416043699d820ea4761402387560ebc835401b8036000c17d8029126a23ec74d8077097a282a00dc00305f6008c00d84bd01150d9e216845686bb112c22d4343856a58942ec940080530bec014402d80061cec1b5836d005a47343ed88bd107500a60148935119a24541a1891d12464634486961b12750d0e01489350006233448a80d10bf61cec3ed88bd1276497448642fb8982000a014c029097a000a016c9f511ee26545248923231a2594b0d8a5080530bec1b4836d0fae0d0c96e8029005a279c472898114060d7410980d10a1a052c1c9426d8972000a016c02906860b2c011801b02ca022c001836704da1a84120965d1d3e3ab42a882fb005a0a6414e80030d020da41b685630a9a190430b8ea48a9b223416a8e9500ae3a82136c02300360594045826c886b4eb4755426d86d20d9c85240298052235403b8980805310d4011801b02ca022c136807700520bec2a6825711c2092c120836706d241347594547875e4152136c435046205ac0b8836906da0d0c96e82fb0fae279c4728a0301a214341ae81f70f96092c136435d8322062c1ae44358006008c00d8165011610d403b8981048e164c50593c70a7f12e4503443585f6000c1a1965d059600a42a6825711c2239446a8551005a0a641b4824b086a3ee414e80030d02015c3d587e705e910d61b383690ead0d0e01482fb0a9a095c011801b02ca022c2a8802d06ce151c1b4829b047a0d0c29f88e111ca235412584350e4e)) (q (ReplayFast.packedGroup 6 0xc143f7836b818e0dac467929910b6220c44f47ef860a085c04980c70bb214fe2fd9402860b14fc18280930fde24e60d780c7149e258c19e897e8fdf058401080190976114c04584b9257d14fe063853f01a2024c18294f3035e0c8c1a5833f0e72258c4ab89490a220c94125895f28e2443435c83d50f961c9426f882f093e256c25b9197129d14fe1828093035e233c1b5834b120d0dae0d780c7067a25f2182c09306d614fc47588f511be062c06385fb035e0c8c8c6824b120e51c4908873707aa1f1487c87ef10fa0c1437f86a70d66183c47885d323aa137a29fc09306d624e410780c701a202c4491920513e627b43b58829232e14fa49cc20f018e034405880ef0ed61db487c87bd221a24e40d78323232924e6063824b13e627a422989e4918f05240a5887086d70dac463820f018e006c0d78323016248143b687911306293c521833b031a27240dc811f097624e24c1c33f035d231e0d7833f120d0dae049801b018e17ec1b580d124b90dae39581af0646031c47886ab09e6176491e4223849654548fe4093812623e41118967018e289c52381af06d6295c396833d13ee092c90887cb10ba4bda1b5c34b035d088e47c8093148e289c1118a57035e031c19f89f7016257ea111c0b12561024e1b58a271306295c47c8967041e031c0d783230126088c51d801b13ee1ab40c580b123ea5214902422391f2259c0c686ab09e606bc19180c7067627dc05891f521da1fca049c8f91386295c06385ff118e0d4c11184b9097612ac5298931012628c24c1c8f906d6259c1078a27035e031c05892050ed643e4908824b067e27da1b5c36b217206bc19e834b2b5e23e44c0c0c7045a28644fb8a570bbe02d41258f2686d706bc01085410a9e006425d893111f226041a585e908a6022c504807706d5260605581af018e25ec47c8a27067a27dc12595f72422291c3e584bb0ee624c4109920492f702ac0d780c7067a0d2c4bd890712fb463446f497b835e0d2c19e80c712f6085c109897d0976293c4bfd18d13e525f60638939231a246a4bdc0c7240a477c3b989fd110e227a031c06700c525e6279909692ef1ccc8d74975816643b24b9c73927ad25c649a81d492db3fec1548fc892d3086c39c834b21d525960a6936292c30384017478383361e0a4aec21722692566b0d85ec8fb3027402387d880030004006812692ab15242c2858300d600ba4a8c72b0bae4a5a4a5c2112bb503ae069814b00ee0f5c075494789ea4b9a4a1c21300ee2316462950e90e321c402b46518b0e555a001c0030ca124fe00195b4927b000cad0493b8006567235ec0030d7924de0019598926b000c914492d80065592495c00323b1249e00193d4924b000ca70419580060652490c0032231247e0019346923b000c972491780064a9a48ac003259124460019244921b000c882490b800643c2481c00321b123ee00190d68be3000c2f8402f800600ba2aac0030aa923de2cc930c91e71824385868e86530ca494048e5aab63c5a470ceff04ba3e8a46ec22d28c5236601d8372916f084445b48d58422466a365c32d0d95234e03495d491a31cbcaa148cd8802562a464c6b90de503ce08880f2904f1cec413415982b254e245fc09b25390ed61da95ce916f1cb492148ab89e6524a371c3330dc5202e2e4880a8e471624391483b85de488a407c0c7049626ba192c191256506be192961b035d1f7605a85db1ea5154639985508a7f12ac4f74325a2260c9226cc4ed09b10c963ee822f045a06bc8a580c7049627cc19280c70496009c00c80bf045e08b40d7914b0f4a3c1a192c22f045a06bc8a580c704962524108832504b2096c29f89fb0e62237c90389f68fbb08bc11681af22961f744f9822f045a06bc8a580c7004e006405f88df1f6a1fc44fb47dd845a031c0138019017e3ed43ee8963119e259c3f8c5fb0e6648ac88647dd845e08ac116832b2072411479280b10fba236c1668fda8fcf13cc94d47d7939a0c6c4fd47838432550236dc72b0fad0c6e117822b2cb906be11781af06330b0424582be835f06bc18c831b13850c662a9822f0a82009c2a7822d003242ec331873b1cb60d6c0fc83190bd202fc36d953a8637031c117822d11ae1e0c389831b0fb746344d74783a22626f472d91cf128106be48387dd13c21f6c2a9822f0a82295c0d787830cc642ec4e447dd845e08ac17182e10e2a1f1e0fd835a835f24e410987db14b6031c06887c7035e27f23e3c72f018e17ec1a9822f045a006c18d831914861a9c0c4850b286d06be49c87db14b60bbc109872f018e092c88687c70fba1d7c13b81af13911f6e117802b045608b400c873b2b3614fc72d835b2cba24e44e4896f028a07e44f0811f06320bac36d8f808faf576494b47ab843648923d4c22f04563a3a3d2c9490162237a3ccc21f226d1e0e11796608a7f08bc29f4727885253f2192c727064a0cc44a44727935e0cac4a046db8db626bc19689c88db70ccc19289fc8d533dcc1508fd68bfb0dec216457d80da164c123453f8cb20b021b5c22d0869058625b8456826b16a412340c782c225dc09a89110a9e031c4ce82ef0a7e15f44b9834906d626949fb961d132d15f629f81610db625da29fc16112ee04d448880c7133a0bbc2be8fda818f05844bb857d045e009c11580190e76234c0638e5b127a) (q (ReplayFast.packedGroup 6 0x183a46ec0d30bf2474246dd48f23e9235e0a093d2919f2bdc2758aee88c7014c23148cb82964c1a457ce1116fd203e3f78bf909d62fc23f7c4ed09f235423f3c09319691f6e6e78e171c1d1f5e2a5853d0bd51f2e0108cc88f8f004c9be47a98ab6383a3d2c653229103ae10980ea8eaf1cb48f6474d8cd651fa2f3c31d29960b9438987c68a831cb489088b510ba146a263c5e30bca24b21b5c0df01c2245a182c1092bc106ee0dd932486030abc0b7932a85a70a8c8b2931c859f158c20486d30e9a0de2063c29b052e0ae49dc4093995e32c42778cbe80432f0c2798cbe803700840d7801b0126241c1a488d68127006c01080c706a606bc1178027045608b400c80d10126272419f834b101e26bc4a080bf0316083c05883011e4236ec0fb8f23028e0b3c17089aa812706bc1a4801b035e024c10782d28127006c0d78093067627f2049c01b035e024c0c582d3868e25ba049c0c7049603440d783230602024c384925514ad024e0638353045e08ac0fb814701260b844f04093845608b404982cf05a640da180c0c7049606bc19187cb0fe60b46138870723e9024e0d78323018e0d4c117822b045a0c0481a87f303ee0b44821401b81260c14226845100361b2401081af018e15042fd84c71306085c4a38953068e26d2182c30506d6006a2bec5df042e57121b5c6c906d6150601089c30a82153c2f381af21720cec4c0436b804206bc063898306d615f41a387da8afb0cf40d7436b804206bc4a0833b018e46344a4401b835e0c8c06388e711f217ec88588f1003625f2182c093089e0c1447c836b11e90c163648305042e083c4bf4305818e034401081af060a270c523831b068e259a18dc0b125590c162a0854f0d9217a439580c7045e46342ec889f240e2214443877321aa01b47f492bf1fae0b34340831b0eae1f5a015c77301dd00860108305035e00ac1a58feb004208bc2be87a905533d8c1548fc68afb15042a785e90af900ae0d78021004e006405f87e7067e00ac3d28f048fcf15042a785e9004e006405f857d80422372015c02b0496031a263c95b142d00862be8021012606bc19180c7045e009c115822d0032131c165965d05c60b84529871b04020c843eb8325115e28fc85c9191017d131e2be81af0a82009c2a78019098e0bac3f387d7067a0cfc05f85e90fdd1f9e26382eb13b60594182829d035e031c117822d049622bc3f3807505460abc7bb44c78afa131c46784c1018e08bc11688cb1231233e063822f045a277c465c27704963ec2457c021035e0c8c063824b0fde44342e988af0f89131e0d785410a9e0d5c26388bd069627dc2f4897b0fdd131e063857d004206bc2a080270a9e006405f87ef0ba617a419f89fb13ee246c3d28949098e083c4f98733240d1fbe117822d0fde0a8c781886d9f6209747eb47ef860a1f9c3f7881b84ba40ca3f7c305045e1fbc7964757835e02c419e89448afb00840d780c7045e08b43ab82ed05e20d5c40d863905460abc7d88f6104961ea4436857d1e0602c44a2481b8eae0bb41788305018e1f9c125886d13b6206c17682f1123208ac1239031011216644e8486d845e08ac11682e31d1e0b8438d94b51235206e34085490a820f442d547ef860a0a847ba87a91e2d1f9e1168fc48f5306bc013801910351d5e1828feb018e06bc015824b06ae1504013854f003218e42be80bf1e0a23743d2833f0bd115f60d788bd069627f2015c22d1f6500860d78323018e0d4c117822b045a23e42fd802111fe1cbc01588f10a1615f446d82e305c2199438d82010642237c359819125da47d22bec02b11e223e401088ff0e5e031c2fd8305035e0c8c1768669278a237c19f886d120d00ae01088ff018e08bc115822d0036237c0158e8f11b60bb42a6402b804223fc00d88df11f2024c117822b119615f417888db00560b8c38d919111ce25642ed8fe88cc70f9422e457d84ee031c117822d11960bac3314021898212f4465857d0636236c010822b0032022c12386a3117a237c17580c7045e08b42a646638496410a2bec57d098200ae467829d005600643ab88ca8afb0c6c46d82eb0982232a2a9c18d0fcd0c1614e81af0aa61504182866306960c1404980c70f52114447185fb12be15f447388cf129623d22bec7ef12d6292c50e84f70af91fbe39787ef018e03442fd89310fba254a498c72f0fde031c06885fb12621f7450b4931818e15f427b84ed142a006c49189e88afb031c06885fb045625742be93ca91c7024c47c8a5312ce083c06380d1148e1cc4471851f10b61dc4058963c91c7291c4b384f7089a28623d4c29d0a82154c1828663018e06bc0108019067e4afc036808b0f5212ec47188f914a6259c52380d101625142471c0c71262238c4f28923129d24c649888ff11be236c47a893985da5262498c0c70bf603443f788c513f6248c4b547ef842e083c4b143058ca612f4182831b12721fbc47c8a5713b62824396924b098224c23f7c3051272255c3f74983a3a6031a49cc0c711ea291c52780d10bf6497449c497f9272291a4afc44d0125256e0638a4f245e24e23f7c8f906d6241a182c0210456006426184c70d42022c1234093860a1fbc0498957a43e031a475c85d2abd1fbe3f78093060a06bc06388eb120e0d2c19f88cf11be084412592110f962174a3247ef8126) (ReplayFast.packedGroup 6 0x283e5078f911d220eac7ca4a0f941e0ebc1d48e8c941f3a2c1d68f8a8cf719ec33b8554941b24dc2724a0b84ae28262a5829a8b97172c38c4a079a9e50ca502cfdd1fce0ea47ef42d38c320b4a501c67f0e310026104800902c6043e087848e94032d6c65e8e2b198927fe38c83210f6219fa186c30d041127f637486ef0e31129e166956880cf019c25349fb813e038a4fcc68d20fd27de84f90911da60ea476e45479d6627dc2a38eb493ef0ea41d58eb893eb24b435249f3816e02d454149f182f6060410449ef95162b5c58988b7163527b604d8461049d27ae3d882dd122215524f4c16f1655279e10489031031279625791b893c7080c0fe81d693c31c6c38986a493bf12b493949cf8aea273a4eec56d084a4cb24edc92d0e4927662b684250bd5275e214845693ab2a0c19b8aea93a700d468949d1894a0e7a4e7c55d27f527367fb83af1d39272e2138740939352ec48f49c782fa061410449c3855e3fea4dfc873018526f63ad823c93773c4c3468f16937324d410449b7821200ba4dacf150ab23c4a4d9cabb29862cd24d8d5f521a926be49b84e2935b1af426f49ab91de0b9c2c085aa9353184c14d49a58f620a5a4d0c5cb07f1267635e84e490c703ec0d98039129e1de409445379172184c87f400f8abe16bc1b184cd0c2e218c29b881d0eba003a4ccc93707da02a24cbcf051fca06cc7b1499587da13824c9cf0b202609747dc49919f7e3c4412e902a931f13e42758be4833b06840ce802e894f129c920498d83fa476a4c5c155041126262fd950a930f037c22d496d92da3d924c2c6590591260e1f786c12b2e112a2f3c2850676179a40bc18d0e560cdc2799297102e45ea4c0c33b222525fe1de84ce92fb0194030820892f701541d6897a8f5f00e40d987ae85ef156c17b497b82de00d403e496f8ac645aa4b5c1c50411259e1fe964892c733541778b7892bf1aec19f86f692bb028c104495b8ce61a920e9c21b03320cf40e949539a3234542ef8d3a928f082449a894681af0cfc64e406381ae018a328c0d70ca105fe06b817e85f7035c17d494981ae47ea4a3c0d72841245e06b949a9223035caf3400981ae002213cc0d704f1243606b94d0920f035cae148f181ae48b2449c0d72aa921ce06b94d88c53035c314462181ae1882418c0d729c5206606b90ae901f035ca2f47db81ae4f3a3d8c0d7242515ce06b8572821f035c08747a981ae24423d1c0d724291df606b90fa8ec3035c40c475b81ae44f2392c0d712191c8606b875a8673035c19c471981ae1c92104c0d7041114ce06b86292839145e06b80630741145606b822b0dca1bac2f1913d0aa9144e608880e8a2300e47b144d3a706015a231d34b27ed0c163d88376840f009412b412b8026497a06bce030256122c09582070a2e035c0b28e071c360fec28885150f52122423f84c9074e0c146f68df11bfe383c30b9376860b37b406b81650a2204ac103851509920e9c24485171c0e1ea42698e1b07f60bc42cf8873100a0dc46f8412b81ae0594095895327b6117c28b87210e321a946f68e070fb60b14231412b81ae373c6f6816f090e04ac1778da11b2a37c428b8e071c360fec47a87ff269237d2095c4871bda145c703812b01ae373c0b78e1b07f637c447a87fd05aa015c6fa8d951b4107fe15b830481af07fc28b8e071bda37c42438e0f27e2241c6dc80d70366561415795cd112507fe0ff85171c0e386c1fd855d0a6600f46d093ff0ec21e8c6fa83a906e2457c28947618a2e381c2ae8e1b07f60e9c3b083708a67145c703855d03fe386c1fd888f100621dc2998da10f4637d41d485130256122c3be45139bda145c70387190a221c8428986a51c1e1a344838d2f1a6a13ac85f4533874e145c703855d1c360fec447836f0ec204643be812b0a66245a3becded03fe368428b8e070aba386c1fd888f0ffe1d4440387810ffa0b54269859f0d1a36547078df508fa015c17689468ec337b41d387ff0ea2145c703855d09a6373c2cf868d129114ce6f6880310ee145c7038e1b0256383c34689070d0610a470541ff8a2e07fc6e78e071c360fec24487611c520ebc44580372616201c29988308ec3145c0ff8dcf0912381c2698e1b07f61d8434686891be11d8628b81ff1b9e12242458e071c360fec72183af111600dc98588071c4214ce3b2934e88c72aec3468e0e840f145c38c872109161a920ffc5170e321c8408c895b0a66081c0ff847d0d49081e6f68e1b06f60e9c08c895b0a664f6c01a806d0a2e381c1fd82070ec21d943be880711e203e41508126840f00d403e8d2508c507fe08c81ff040e01b40c385110a2a1322299c1ff040e01b40c385171c360fec4a98e2d0a66121c71c495b823207fc103806d030e117c4a985170256255e118824692a7145c70d87190a22145439086a525f213224a7c82110663622010c02109f213ac5e049498916383a28bc5110a2e51324a3cdff26d6373a4a2c041028925069f083f892631574892491b807a45a248cc03d0252445c1b947db8a2614543ed90ff1bfd003e1f0800f2871241e30b8619120e37fa48bce0f1be236e406b811910a6123c483d3db1bd123fe012847891f32a3c54384eb151123d62ae803d111d23c66d1859d1c49239e3da803d2721238e1e884c88a67381c299812a91bf17e439991a521e6)))) (q (q (ReplayFast.packedGroup 6 0x263281ec8fb2275257604f895ca07702f405d88faa07305ec7aac873249d290608488f093e727cc7aa43018d1a156c180436d87460db4520418f8496063a1b6c01d034d0da61ce839f0a864e2a011c36d00460da281bc01f01c63b5a39fc6170e7d1e963d286a4a06b01dc10b912d28653e1e18a8f869c17382c7554fb983e63afa7c5c15f1f153e2610b92029bd337a47c44fb5895e288c9394fa39a422ddc1788ca49823025c6084f9b8cd24fb27c5c0e129f13afe2e7842c86db419c1b68ebe9c2f081470b4f3b9e76102c20690709e773cec2048f3692ab3e6c7c5840912a93e7609881c500c600ba7cdd06920e20ff48374f99841e29ca7cbc2170422297a7cac32b1a1d3e4619b832d17bd3e3e2798d829e9b3fa47a68fda9f1b193432d85549f17419420190629f130b049ab82c89eef007c7bb47a3a28a1e8c12a4f878b9a1b1a033c06708953e162c1844a9f070d5c18787189f03160c5204f7f9f7a3c3c12e90249efb03448964f7b8cf60b9a316c24b0c593de620e80c29eef00740d3897c9ea319ec171481b9e2e206c7e24f4d84b63eca7a5c55d0ac241ca7a3c42708b93d062f3823c8c8b19147f44f3586ae0d5418793372982433c38c82df06193cbe21480c49e5b09647d94f2b9dae0a6a794c4250bd91916ad98fda8c7f1914296863e8ef71dec0924f258bb21cac4bc4aef82862bba51bc1d1146d3c8e22685ec8a4346242904f2181ea00a278dc4f316153c2e1998f0b1cd53c662ec860c9e171c1c3c24eff866617643c291090c190446088831e9dfb3b5c14c4ef9a3ee03124f7c54b13dd3bde77b83a288433ed4210496d8bf617e45d642a7854e25b277bd1150ca13bc637586e514713bb605b82669dd3073c0e4820894a71c7c5294ee78a72459a771c299297623c2748ce910bd91b660da86d89dbb510c7e24a198e5e423250aca151432101c2068f8c9db715ac48886e50bd13b6630988b89daf044408682089da3172c1fb46d98db2140a767c7350d4938b639c8e2c9d9752ec31045cb8b8e172a761d33b07ed3b0649e93ba8e4b1c944fe81ae9d7314e49ad4eb58e6a27d2759c43b24165012758c7350ded282e39795c886270c4c5054e1180763842757c6550af53a4e38f871d0c662482239c473135938f60478e3c999f17ec66749ef8a7a17a2197ca8b13de0cbc56b4e918ad61bac48885ea9c7338e47489003080a3c22748c3fd08023c4271ccf0d1ffe102c80c4b798a322de2543c183150d14562f285149a9f0f4c0bf47ef89ee1fba4a8c4ef12a1031e31380c691ef1cbc47b462d89f618b24eec62f1c7126563978d4e930718044c141a3834626524afc73912bd0c5e3178316810f0f2c4ee4083810e020c746c01b005d23b610788ec9d17143492d4e8986c6596211ac22504693a1639792e89cfb0d449ae4843867a210a316c32f0c592476a54891c9cef0b1407982c88fab4e243ea828092070b94a5489029b43368411582e09ceb1324a8192dc925752a44954e73a13a42b41d58eec92ab0ffc83644718b02160c26485f1095211c44aa4675852619d414a4e6f8e5218e43484e4d8c5226b2722c72d24f128be517871887c30f8424748b7865e22da721d0c3052538e618582949c5b1ae438c4e298e3a1be2096c139025a00ba712c98b28763a3a710d365027e385a4c7c65114810ad615a898f17da13b46984937926e138270dcf1104b23efa70bc2010152240a18bc31702220a6a708c03d1de919e633c85909c1f15b49964e0b9d2e096c74e4e0785723792210d53b1e2a09647e14301806a0c021f0c4212799025604a83e09c07201c3da4dff8b9a45ca6fac4b1266937c6789825d1f81274603189d1041127de83e8ecb075e42222a3ca330a8e09744fb4ded873a0e7c29c934082af055c33f4de98c5e0b026e9c6e90b8217ba338c67102c5373e1098a889b7321cc68e4da39ed63d847b68f671ebe0d8c04a82270715368633d82e4987b17043634a558e623a2497b4a238c42288a4d9c9b314aa0bc461e4a5594aa2d226cac025049d36262b28a589aa315942f546958e5e1a526a7c7310e52363a692cc2f192632e44158cbc99af2d845cf8b9d212a2dba663c563256e40ca657c5670dce224a608c09d08951e26a20925707561e225f8c56526f254fc37786e91125205e2ec881696ff176496c4b79892a13e42758c0c8d873e5c1d58e928d7f1afc361893e95df04cc017428385061f5498e4a538e36294a186c30d12192a1e095935494bb271ca054a5b8de215ac52cc9110bd1295e8ac86a50ce608f252ac2ed166d0c3e2e6830e94a7174433d4a51a662123a527c6c51de129363468fc4949715ac9a585e8949317942f1867a861f0c3c8b94a47842a3932522c0b11789256e39d895a94871cec8ac4a4180c60e8a500ca01157528fe3ad8818947b07f48ae8543103128ee7158ab6947319ec38c42a985523faa519ca331cfa0ebc7a64a37a6e652ba51ac15300d528965128f0894673d047a383ad1cf528c62e086bf0aa928be90c86790aa928b627c8bbc94572d641778c9085d732b45be82eb19ad28a633482ed0325289e3948978944b3c2c1d48f128013149c2558008944718a42474a2180064eea0ddc68d0375287e7a88f4b07563a1250ecf4b0d1a3d1a50cd4f11f35285677b8efd07fe3be2508c6510741) (ReplayFast.packedGroup 6 0x386e28c9086947b0cfc9ce43f588360fd24dbc20314790e2e11789b686c30d841c544718a9211c2657c2051c413236107917e91db0d4c4764c1f8dda32ba607c73b13e9279e11589e693d708bc4f54a4d86a23a2a16bc36105ad24ee2b5893a8a0f12fc01041d9a41e07640cb85069477534c60f4a3190ee18fa505ca3b182a30742758c0e94033a1415849a99c2e3dea4abca312595008625b8020924f17e46354925982e304c5d886fba31a2f6a33dc7df0a450dc623f93028043008416482c10212249407383a7078e0f4420d84290b7a0dc42f185e512be1ce489b94a50df607ec493890686e354fc4f7867b20f60b04164880521e6042400d847f149a282c51d83711351201670d8ff486e30a741fd82cb04720bd457787e90346201451d83712a5e3fd233dc5c52576094400e8f4085cb19ec1724935aa563a72492d507004312dc010473f926a0762010ca0101ce174c00d80210bca249428f94a5249e1ce44af86f70a0e290448585a52176255c7828fe51fb606dc39f4957949a2aea4a3c0b117852496b0d80208b7b0f4ca8c451f802a16f209fd4d30e3104c609f8131005d0086500851f0042210e6aa94ae8043147c4218abb01ce0f4c1e882470ba6255c39f83371fb63fd452680210b8a42c4128451f81ce10a44218a010ba60f441e982470462432485e8abb132a04fc492909d12ae147c9078fdb065a3232492c3d3077a006c492821b128d210e4f78a01023242ec718884308fe12b49818f8f21020cc47fa8fdb05e22caa840d0810c720ccc7fd508196660bc48404f8f94160cc47fa8a3b9f1e13e42768d8a9417306460a8a8d243e2ed2421ca01217627bc7188843257a483a088c29702220a52500c4ad01ce4be4158845f1576280451d872f0ba6113421481db14161cfc10680b1240e30b484ad613184d3e5e2e2915c94172d6c5318b59243e2cd24abcc33199a2af490f8cc88e7f2f0c5e289571745147ea25888513650b9670b82e481cf12dc2f6913703fa425428f85ed226e082c22c8f9700364d6450587390cfa0a7436485d321ca10f421d85cf213e116421780c5074e0f4c23f90af0e7e039c526907b9e0a3cb67968fda93f327e483d4a4d9376293412c91211ff529365268fc0a15f449439f90af226a430e4dd80b7016a2a2239fcea7201e4084814902d00aa1cfa853c5c5296e47e27cbca0b0282147a60fc2070e31282e164851f983e147c08c89590bda174c25b8abb226e082c5058731214e456429f8ba3152213dc05b88a69d0b508c85d4c1f8a3e1f5c2f6895f1c6242ea4abc5fb0fbe500a28fc4bf0a3d229e45381eb2c7519f62b690788a3f174c2f689590562147c33e47df842a3e5a33ecabb226e444c1058a0b0e62429c89e852322b2307c1778e8525a61f7c2c9806d12ad147e15885ed12b244dc889820b03fa147c2b6911e8a3f2aec2e98a0b0e6217b439c85eb293e170c488909f0cfa441c28f885910b6210444190c2a23f17b48ab895f23f1430e55d8731223e430c8af913ca2af17b489b81fb03f244ac8549156a2bf51a41c191592c26500c29f85f30896309a8accab9068a30ba8abc6fb05c9454605a8a7c85ef1a3417b514f89d22e528a5d5cb0ff90ac615889c3a296270c7b2514b855a0aac7ba42b19fb63fac1588f62a27b2d6c29f8b34a15f539c27b90aea26b30542788d82a25b0efc22551259e0a3f742058fe4a2431a347fb511f984a4c5c6594e7d94620c7a649c0d11cf9307e60f853f192544661208f38a22b3b5c1494d57a9b6355a726c5451c99441e9f384e909ee2f02882ca7d09ee2ada6d7d43b03a9126e333814b1b5e126a87dc1cd038e1df27d4d00f1f523eb2879d5272012156c802482b97662f3c602882b17fd43c680583ab1d45323e3348c8ea1d72a945648afd10562c1a86cc48f095614da86bc7810249434e35c87daa19f12ac93950cb8426481a7cec1cb1f39355e6ab84f11b0943163339414a18730a498b8cbca17f1b94375889280d701ac017477b8ef601f285cc707231528ee5598a3b14c542c620d86129f1f3e3c6c84c8d991a2d343ef8c9ca14f429c50550af89d214fc5d750ad84262cb2854c8b9091d429e659853f18494286397860e94172aec6168bc3198a32c45058ab68d271cc4349509f8df638b284ecaa914c61f7c55b4e87806e00f4743509781c208f284ad4a5212756f422c50918b321834a098694a11b132423f839b095142265d084f9166142068408b32a10f265439687331b25420e58584f3151141f683e8718a10330746049309182d258606f89609c872444740871899cf11bc3194cdd9dae241a37dc7150df519e666e8ce70cd635f21f8d15707e119d61cc86788893252433a84491c8541f63ad8604a0f3242c37b5073a92a1382837c29312920a5476b844529753b1e7639079075e421a3d9c7b32755418e38a9062a0db024c664506b842a584a834c19b09c10d7620d835ca0cf044ca98506586a6568a7ddcfbb00ad3c0678693331e01418e38d871f145d3b4e32885549d073fd47b281b31e0d39ee7418ed3081e39ea830c32b066e33d207bc0f72162424c1d690a0840f173418a8207120d415657880b117e54136068831b842e0c6a824c7310d1d145e2218516a08f242c37a504580c6082428b80df005d01ae47d806aa08719ec8e0436b86d6)) (q (ReplayFast.packedGroup 6 0x2b2c2758ac4859f382c88982c1053a006c79c82850512090492f82cf041610447c88b2b132a01dc68e8a89066e2c5a68ec52316f2216c2cc88830c7a18324fbc28d01761d86889845c851b0a34292924f1a3a396a146c0451a9e058c082924f026e006c09881c5039625f42de84c91f16116a0b1c09d1ef1041625784b9097a13046a7848b08fe27dc351869b1d8a11749fe8ecd020a007406d8d1d23ed041600d8045126e4c7c225871d0c020a340828163005e02ec0a294f5127d0a36a538e5d0e3a17cc2c9801b008a1d8401280bb10e60514105893f0c6607fc14690611c1657f424acb2b00ee125478d8a7b150246345454495892a546c58b4f1b89f23c6a766c01b03fa081404b80e102623d52762c42913f324446a849f7898227e403a88430396332c245801b008a3b144fb896127f93b1e749844a9d8b130442181cb038a12e425e801b008a3e740319343012e02ec84949f9895e12f42458141249e036c04b89e113ee1cec8b349f7a776112c9fe44dd8d46168c83c926886c3089c01b8360859f27dc7638ec51d9a1b4c5058617092a27e4167859909b9362e30b8d8a9f0b31046778cf1243e2b32670d4a11f0a16aa5cacce1172905760ae82e0a29f1c4c50648af915e13d48a7526f87a2115a6c5c037059d33866c582ef19c1493659784bb18251abe357827d2499445e01e8129222e223a85fc56b217d49a62b2953f0b563626351869b1b11499e6f8899307524e5a836c2010619041e083906ca0bb13343ea49f993f2417292fced71e5648b416d88728c87158c321525b88fe3f8a20fc5c3083d365e14e8d97056149669e082b0a2c71cec9dd895b22c528c61258a30a1a317ec2ec927094631ab439684eb21a2470a3dac7b5055e28c44014e179c2e294c173524b91a646e2922c56726cd239e15788e68777017c1dd808a883f15b420f85eaa0733cbcb0d92ee8303060481c5243877a574a920c14b254948f616582f2824b06cc0925235814a297228bc1cf0a2e3ba2917c41d0189424e849845ca08f06bc39a85a30b4e411a916c02f04720a6a915c7152c8948a600d8017003e4dfc4b852259b5e4dfc14c4daf9b5e076a6a1c50d0a16350a5a0cb4916822d1caa38b3ea447149c3be921989764fd23d2c6f30f4a1adc35a893ea42b384444748019002223a909d0031ffe13348004067840a019a905c4b908b5418683082b51fe9460610780b1230147ee19d81a6a3c317e42fd8c6e9c93364492e8c149c570bbc5e648cb83ba4c0c9484671901e19c23abc72d23c21d5a43ac30b0699064e39682150a4621644209469113a1e1c715866723f6501c9f588cb1c92064c039855b26da03ec43a51a390b607bc8d151e183de47828fdc14b253d47be06885fb128520b6a35882d2cc9230606988c107ae1daa8f6d63d0ee2216ca4151eb8b8657b28f3c577001d476e1a382c8827f4a7409f4e298e2e38a28ecd31f19c9474e309834c91b70d3c06888daa3a3436c07649db8aca276c9bc51cd95d202c45f5477b806a1dea08bc203022d422e59284fb16f93b9677293b11cfd012602492a0926b24d4738507f84aa10b2252c4a509913b36766907f075e422a6ccd1d71b3248428e3ca3b2bc946be244842ca33717341295129831633ea864d0c92252243287ec70b21f946562b483809cfb54fc9ee8e7c874b0e8425983a490171bbc37485e3145d161e187880b0e3103262c380c89bdb12ac6f65189ab6235742ec8d58a2ff4664a9f899ca2f7123c24e85369f0f1ec47c3871893432684216516f8dde17b24d0c8c913421bca8b6d13d048d45ae3828690a2d34574af1890ca2cf19441d151658a8a50ec97e4e799cf21a528afc5fb22bd458e66e82c4a2bf0844a885101a8f20b22663ccc7220145669c987a6a2af19542f28cb09cfb06bc73e47258c0a1c92872c6ef21c9452e12f8e9ca27b41dc8a08818a1cb24447a0c6ef0dd241f2712c435272e0ebc6f84cb1835e242c75844a9a0c612a2315ce8f23821c543158e2506b528b65168f4121c928b665a8a2d196141868308bed065a2f4a161ca5105850fb61f6842ca26b10d49cb83ab13254486157934c9db7137c374943e9d934e5c6f884351326452c44544dd806e3b22089c11309b9250638d87131db5137605284dd1281447e6f88435075a264a672d1b9048d2f366728bcd09e6337a504c30714125222883c559205e157c81845598ab6156481950e5979213dc66444f1a20e13c49f346c1a606095412b86c109bd42f65f484fb1a7542c62b685eb293e4d6495085c300264aa2857c5991a49427e2f6935920f13e6612f8f129be337c481747e784120c4e76b831289e31f9c2788cbe958319a45604117840a045c4b04f95841a3e62299c53305d211e27c8cf911f2a307284ec72d0a45421e1099064a10313ac6c348ff91fe0fda83dc9111da541b60e381449f1f025c0714eb3816230726afc5e308b1233e38d89028127024c83647ef8a1214342878d5e8fcf441c5e140938fce024c2748cc28a271fbc2898bf3182e13bc6054749919e2c2c3a48af0919f3acc467474989de2c5a370c4170dc21d244594f4189ea13ec5e14eb389ea13a45884d579c2e23ba007c403001d237639588dc948f0bc452347ef8fde355a189c0a306253a2e1e08eb29d0b02ec9614e21867a483a33ac6030ce9) (q (ReplayFast.packedGroup 6 0x25267718025206d19768898349067e12e411084530e7a57445f88241183e1bcc72e9149061e1974b378949021a0b9a32ecd6d08a65744b0d865d0f1241b44724789955a32ac5dd8c951246308a32ed14904820b8c3538d6d048a114cae88593089e586c3c4906d28c641fc32e8c2b19362f044918cc0a0ff142c55d84bb0956512c4d98c8f0bf61cbc1a98838a0db1b3c6aa90ce8f13239436780db22621e22833c0b117a53996732907ea0c302c45f4505d952e02c45d44ca18426328282bc0df0261414ea88859921f9413e0b08458937308644dc504ba2c21b7273ec0f90542445a34ec56b1cf90da621d83688d2f15ac11586272a02155437286eb0eb5000e2b2869d0d2e168c488800314b140fe9f183bb079614e46fa44dd8aca13724c5c355061e0d5c3ad8ded10323cd418387f7061a262c16f8f8326263efe226844f09913eee78b8ffb04be40ca14fc29f05563d827d5c081030d38ae71586dc82430bc40904495892a45f46fc4fa98c6219247ec4f9d8d1a3dd2092c16f02493e6e1b1809127dd1a4e3348692805f0204042802e9f2b15749244f9187a64dd2649c68d273124c67b9825b1ebd0b56870900680f7167440387650ffa0b541d7857700a64e849cd89312616324c03d4f8b81f645627c2c55d27653de62e1841b0bd5190e43b864296ef2cec5bb8b7d164a088c5b14f43842a546a778d4c11f053b7673585d90e5645e2472cedd1036239412e94ec9d9b39c48a58eaa9d8f4844adf82669d8b062489540678b9e24346ff94c100ce1c6275bc56d083e11ec4d64eaf8bf609ca739d1571d5d34262ec8d089c571bfc8b546f98aaa242c48886f89bf7173c6f8499985724f02013c027133137b6101906c9b730edc6f64d8b84024592315c21f0c5511ce2a28472840f1c4c1034d73a33647226b6c73711910eee02183ba80cf1c7c0334d67867e47fa4fdc2111f2925ae03089fa8397072c4b5432f8d920cba0ecc21b03b1266600e899888e714f423942078e3a081a6a7c56b1de10e467dd8390892f066c00d91f123220f942278d3b0e3a41a423a8d330e5a117c2368d2315ce349c22582170706353c10c849716f5353e00d91e90ae602ec23f81d49a4707f48f489609a3b07ac7a14ce98d562b8a663c95d04a5329e8d192d08e7f06bc10c873e97f7419c2164a27995a2ab45dd8a27194d2f361e8937896f31cbc3958d3c95bb12ac87f4ac3a3620ad2501d063125a1322259c7370966280a517c7610bda2b741a5833f17c233a462889231a2927de39590d091573c4c7e082591fed1a262f2890b145d181e2df8604894f0d1c8fd44a580860f3c045449587fa23d2018c031017e42da1b0d3192c790d4655680b1177504b6164812d25190ce62b585e885ff014c01b85610b3a0ebc2bb87fd2bba50643cd868905aa181c10994b927350b3e4858338851b17b4141d61b13e507fe25d845c83830bbc7cd416b941638ac5954105840607f40ea408d8e3a4eac9af4009801212b40228163003611fc146801d126e0e9c69183d1096e026404b89f1004a04140558119011a03147978145089a05ac1918349067607fc0a38fe5205207046098d8f1b1a36047ca89950d1a22aa0e0c7df1c3619ec42b87910382306c60c92cf0d1a49ea0ffc1ff0fbe519470d885710b621ec3b88283248e1764963961317f50a0e14185f924662c745848adb151e2c44333911c8507359c6018da71ae507fe0ff8b17173635b46848d7b1b0a084c069834f032249020ffc5d903fe420c81541ff83fe237410790ac83ff2ff47928d6482d700240228163051a023479784b7003611fc00e893701360414245857b07a23d34afe8a0b02d640cc346902e82d718f434691331ff5051e5bc9452811b12dc04b81d10176396c38b909280130a3404c809713e20b3c03a8349059e074406283fb051a026404b89f100ea0a7479781ff008a058c00d847f003a24dc04d808d1a9e122c244833b028e12ac29280091dee0b2c0b582832006403c1d58ea685a7426c77583ab21550a0e8159003204240648078fbf1d4e3f4c2d8836082d705ac14182ff0da60b4c7ec42ff97da317c69d8aeb124633d2169d02720ba407a0b5d42b214a0904141816b1fb23f2c74c8d8b1fa105ae16990271bf640048068ea502d63eaa169c7d5099a43c490942839fae407482e9024828f0b3c1468099012e27c403a833b03a23cbc0ff804502c6006c23f801d126e04146a7848b09120464264845b0fee27dc1418b2b141626541aa8db9028e12942258ec70be615c42c982d31d364c1c03b84951f2a2a22169ca0b16562b0c1778a0717990a0e4fb828d0132025c4f882cf03fe01140b1810509921fdc248845b091612240e88f2f198e01d414e809b003a353c23f801b1fca0d546dc84a5089639cc76385f3299e15c42c98d1d20423f4cab482d30506129c1a8866905de265412582ff1c3220e45a34d1da0a63adc1d5904e93ef0a3404c809713e20b3c0ff804502c6041426487f70922116c03a833b03a20a7400d847f003a24dc04d82b51fca0d546dc84a50896533c7c28fa90496414c81f904b0fa2415a167c28d0132025c4f8804502c6006c23f801d126e026c01281051a9e122c24489f71e5e05142bd911309920b3c15a95fc859f3cbc7a68e0b22260b3cafe8ac39656282c03b82ef1586) (ReplayFast.packedGroup 6 0x37bc23d8561022638340dd8e552afa20dc426838d1cb106ee6f7811303763834286850908320ed43a285b5101a12946a2840f1c011296252957d106e2134461c38d1c01129625884af1c8e0fd470a84a51cc215a42c285aa894b143c2868575264a0e546d4804d0949203625580491ada10640898e0d0a1e14344068d3f1ac6175c6b0480d88320ed4055850d130620344618aed1612175c58248c38a1a230c6a486d31c01230e0598c090bae3012406c419218e087482845b58832142c28685b51a86176c6bb45b588320ed425592dd0a1614246a58cdf081e12bc6c184b11722392c2da8745901a1d74abe8dfc8b6b0bbc0f381f10e0614341fa85b505b24c9494a45619c1a158408946418a16143428495951a891586203850f272a207c427957b1c010fd6287850d28ad0e7e048850f0a161014ab7907e822701247044063893a10ec1cf87ef0226149c031438d881e55ea0ddc1bb078e37ba0ddc1bb077a0e9c706803b00920e343a28e50871b00ec20685610ffa200c3f5884f071a55ec72541bb877a00ec1d3804907a20f4c7278e6d1b6215847ae838e8093383481c8049118619041fa85630a1a36f41e883bd07a637246e081bb1b350fd67068049118619041fa8563119a17b43648f6d0b860f4c1de8d510a1a399c7258dad037638ba466ce0d118619042b18049074e233483683f58ba61c3c287850b03ea1c0c284841b08a611346b28d690fde2be48f983f517f9230e1e380488c830124706850d07a20ef41e98e3f1c6636942ad81bb1c4d012602486411c1a230c81c8dbf206e375471d84052aee207c3ae847f1c6d19064618e0d0ac6190481c8db6918740dc02488c3207238346e18e351bb2420c72c50918aca17b49ac949f059d420eac987fd106655f423f8e54a0ff142c28484052ae541b62f686c91eda3962024c0491b9a40de81c88c30a1614246db8df71c021014ac848c38b8640e4706841b1aa23de42b685ed0d92230c6e48e3f1cce3db628585092b26102ca9a48c39c1a40e47bc841b271a15b46f78db700761d146f9464188024f7cabb42338ac6190411988c28e8b0ea43a24f419eba0e321fec50b0a120ff427e49d187520e321fac46d20d1029620d83f50876028405289d108a93a2e20e8e8a8ac315849c7438f8a1e143402a83ab071d0ffe1ff95789dc7028491a4ecf807e058a764c077194247940b94ebf8b9a09e20abd1731de224342a1854b02aa055a707c4c72a09362e2f68e911d9d1f9ea5f8cb30bbe3332032c06504721f9a0ecc5650836170c997926f08ba10fc21e8737246a276c86995b6828b17141298f97002a009405189f103b20512692c199067a075a4dcc01b010a02044dc4d1b8036110c02f89b899db176460fc0ed0eda04d63de82688113022409a4b69842602c40c5832b01da05bc0dc4b67831a32325a0c72b25e12ca62ec918a93a3149c4e84591a436164437c4b079dea09747af49a19fc23f8c2668fe491d33c5c0d9902c906340840d98f6c8cbb062c1814547847e470404543d78662047c7b243cf879e383a0deccc5198232f45e28c2f157233345ad814b06a623a2087c10f0912586c8898349021e2a1c25c844f08a61cf425d848b0012147c4d08bf10256006c12386e90bc63d0452489bc82d32fac6798d3915d2248c62e410f837a05a439e8221089e444c32e8c1f0a8e495c879810f0d920fec28c848f07ae433c2658d6d08525854a9a92148a8f12e48898349037a05a4087865d067e586c229873d0f1212ac2278abb0976006cb0d848f07ae433c6b686b90ba6106c2f185e5106242942728555047e362c6928c8f21221cbc4d98a6501a217ec8f791f316410f5ea5d862885cb1bcc6b686b5219d06f60b4873d0442109437986b7084e1064889834908a6586c22784b90cba307c19f801b09560dfc1be81bd061e23946f882e5215e2aea0dec30f1dc505a624391130e7a0884229961b089e12e432e8c1f0a3212ec25586e710621bc41a4833f02d21e241eb81bd01b64fd485241bd8a8e06f46f889af8752264a1ebd3271d7d06f6a05824f25464e5a0b4c6e70de20d2419f8323106218d40b48a05037a0f5c4d78a6d14ea29bcaa38a76935f047c1788b0715fa0e147b443d787ae26bc08f82f100ee44a48c049af96822e2c4918b6687af02c410780d301de1dbc3b5876d0f0e20a43de826107ae2d04b32824b16d10f5e107811f00ee4b348c041bd837a0bc454683d7180106f658f924d166206f459443d781a60bc46508c070ed6052c1eb4169906211f468d89af1f4651240b48b2505e22faa0b4c0d3041e02c4077876d0f2233b476481b902d22dec5b18923167533b60c4857919d93b2610780d320ca4a941a78c40935f26bca05824f2546518a4d7cf6300363f9c7f18fc71fba3f7c123861d04521d6c16b85ad1f19043e39e822108a6586c22784b92226197460f8349067e0fec6aa810f206e1b9c243842d04aa0f5400b84872a4a1cf400f8a112c363554012801b097612ac326847d011626bc018935f07f21c642a1867f251608c46f88e2528c610d49cb89931d9215d402a92171f2a1e6c1788c22a06f1cf411084532c36113c889865d183e043c0128349067e1bcc94e8d55003e005c25d808b0956091c8dc911f1dc723943c4410f803e0094378842501c6043a60fc33f0692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79e01f81e68a53085c7be94828a2f158c447450fa982365447843f981364a8a1f9c6f107f20fca286c9f1138e012a1f9c627231e007c012801705720cfcaf7850d0a1e08bc1aa8ed707e6093c28b82dd233a090a28bc6f10cb6385a1fcc65b07f1142ea05824687f3189c2868487085a08bc37386ed0a1e142c1fc810f08b5143e15c833f26510fe62868487085a189c15c943b0dda1b9c226850f26520a5c4658307004a22b41fc82fb0a8612b44ff450f890e14341e983d1085a143c123450d867e1432287c6ed0dce08bc3ad82dd0b963e32286c6270572586c6aa82988a1724841f38a388a1303b426dd0db2abd12966118ca9155a487c655407ba27e57fc4f189b8800b001403d4467800a421a200c00511b50ffe002906487fb00145e343f5800a23b21f7c00524a50f6e0028838878300143c643bf800a4c521cfc00525490e560028776871f00143ce41f7800a07da1c6c0050ea50dde002871085ff001443542ab800a21a2139c00510c9090e37686e70e3107d610c81d526ca080c4dc914083e31cd43d241d980b64a320ddc5e30b06276a094c9e11d6101262b386210aa9002e0e48516800b002c00283c3009203062b3858326cd00160028df2801700146f980c10da2002c0248e051bfa04a42458dcc8183002c036897f048d002e6cf80050da237cc00583d300c6017c0ec80c126aa10a46e6803d1bee06ec70441ed875e15740b782ab036a246a0f3c063018504a6aba888a8183006c09483c1007e03020ecc09d1d15030647d80c10976346c22a41298782017c9fa405d923e159c9bc805d0aa9044e2b3949f26b225043909378814b25647974005800a02946fe40f18692443a052c47d0091018e04b809914b900161c68def000a1ff43f588332ae203c2002c50b0a1a0294ab8846708ca00142968377074e0ea41fe8ddd00c6377c9c38dda814b20d42ee80a501e327441fa804901e2044c121848b1ba1044e11f8e1c81e30e3c1fe8d9c814b20d42ee838f1b3e00f408988350bba38141e983f50486018c70f93870bdd018e02486a100162f3421490bf1d71002e1cf83db0da200ec024850b0a120764205800b01e206cc27f884b109e20cc4019571112223d41b983a700c6106c0528e4f0d420ffa031c39f1ca2018c73140f187de0e7c1fe86d1009218d46eb843b077a574c05286251ba2377c6ce82ff1bba12acacf400b87b61b44205839f07fa0124200800b1bba0f4435080f11bbe224425287fc81e3106c1ff400b87b61b44205803b0e1e1c24287850b03da079c0f881f50a1a14240d984ff1096214442784db0fd61e043b48803071e0fd444893d906e614ac29483950016003405c8129024603c43b7876b0eda1e1c87c87ed0f7a4a7c13982a105560c0c126826283b30e7c1fe86d107b6376c1df83d30c4a392c0898e670bde006c3f581d90ffa2244734462587a60fbc1cf843b09564efa1dfc3fd1bb60e7c36883db009236b423e8e5f2ae220d43ae85dd10060e3c44588911c96399c73483bf014917be1c783f51b5a090c70c44a58fd60e3c1fa8d9d04863742200c6d10aba0f6c01d83a91e820dd21cfc3db07fa0e7c6e643ef8a1614241f784a518160f6c0588b0a87df1b441b7804907de10048d883e5085a006c2b5894122fe137c10186251242112c280846d0e1207b4286850919fa561c5818d7924aa31ca280c56b0dd6178c7694401894a0f6c287850917fa02c457c43ef8a1e14242008d410a1210046a984a517e601241f7864109be4e9c4a091030a010fbe2848401094a2fcc02483ef087647ac28092e10a1a14246a28a170092190432d8579040212a2200c049080247ac3a2450187fa0f6c6ef81b31cd112961fe80490a0212940ed85ef1e664fda2f7c049094a0ff40ed86f10646174c31a870f0e12142c38185091b02361436e88b3110639aa252c5010da20dbc216850b094a140428483e51b02113469583fb0fca012431a870f0e1a1c0c25794671b0514061fe850b0a1217bc3a285011a9517be1fe81db0092142c284856b0de217bc6e985c323761fba252c50b0a12143c6b2819b07fa12923f7cd4b08031b441ed8401081639623f2c50b0a1a14243f78d4507ca35d23a2c6d107b610342058e68873f38041cf8df68da30e346f745b5a7ee153c00195ac8ac3066c20945018336129610d81d487fb122c02443db80920f6c2458db287b70124287850b071a36fc01e83fd07f612946e5841b1b8611f46e29571106e1d7440e880307b614ac44744a5871a36fc01e83fd07f60124252837887fb01241fe84a58ffa20ccab8847d1b890ff61c68dbf007a371c9c38dcb07fa370c024856b1ef10ffe2e190bf2b8d0ff66e38049071a36fc01e81bb1b9615ac9d28dbb2b12207c42786d107f90e36243804882270ea47a08e1280bb17043904049822636dc02e847b0092383428585091bfa3824700957d0da60ffc41b8df7109a467c0d4850080bb37bc02e8037009238341c68e0080bb044c0248e0d00ba36fc7208e3b1b4a0ffc7678e3487ff100cab641cb80b601640e5405d9c0201740248e0d007a0e361c68e0880bb01247068e091b9a367c1ff935500ba212c02f8de10fd60fd46f9438d8ac60e321ffc4092af50e3620488012af506ee1ff87e528a9044e0dd8e0d022600ec2af840d111e200c42788c28377) (ReplayFast.packedGroup 6 0x6d453a8b8316de2cbc3168b9e87432e7469c8077163106d61a984350bf606d436a836582de08965838f72836b1cbc1ed86110d0a199c43f8f7510f605bc3c28b8e80330f242b485ab0b0a1604a5095ad02da0e0400c8017002a437c3678593090e117412984bb22261cf43ed80df0d4e3d4447284ab1576323ca31944b13661cbc1a985fb07b506c62d585430ac2104c1fb820319c105b61e485690702006484840fd92ba28ea023c3c703ce011a06fc719061623c2023c489018a037caff804700e21c244df80c3043a0864320948c81bf1d04038848709120314b0d80fd0a7a0f3402381cf01be08141a387e710723bf4a39895281fb10ac75583cd085640bc215847b204a10ac2439033091210ac7b983011fd1037e0e789be80e30edc2438071091203f4023842b0e8214e42ab943d02da037c81f90331ff23dcc81589d31d5505b61db80fd085611ec038902481fb0edc07e856d0702004c00c816d1ba645bc8b384a30fae41ea0b6c16d076e03f424483cf118211ec24381b103b608940da8f071d061d4c20283b51fe108967ba88e91e2e1d4c20283b5203d06d685b81b51dea06dc3a98405076a3daa0dacd13036a156c3a98f13080a0ed480d41b183b60d942b68381002a42dc7728f111fea3dbc8169029275206c407d86170ab61de43a988330f4e11a426584912b6e46e480c8fad01220f64466416d88f640840b6847b1e1d05b623d816d080a232a0b6c48901fa08943a981b3036e05b47b242258912076c07e816d876e115422190b113b217b425186ef122103f623d8071204a03f403883b7090e12240b691b9118642dc78a8f731d5640cc7d78617044a014c1ee80fb06ca02443a58df882db121c03880fd09122304248903f216e441c78a902f1ee63aac81981b301f6185c234883d106a20dc3c087690ea2207442687af024605b41d083dd876a40721d0c091080a13349b880b907ba140c27f852f00ee18e4b09859a81fb40ac038d03f076e121c23d848900e2011c3a08539287a101c07e8f75205a0ed422a901f085e100c26693e9103e213c06f86d91ff503f603883b70e8214e4a1e80470ba603f406f8ff50d62104207ec3b5076e01c43a08539287a011c06f847b00e2101c1db87410aae12241c18455085e03f47518f6b13a63fc206fc7c70742030c06280df1dd1101e1db87410a7250f402386b11f7a096c062800b1fe503f620180fc87bf029c36093a280e30f7c20383b7091242dc460847b090e0ed422a842f11a211942358f7501f606cc3a99069203e0244266894f142634443b38f9b1d5a01c405c446b8706157c07e8ea31ed6406c1808fe088cb174c1c189b51e1a3c5c07ec6d30c2e16bc26693e9103e208443b875d109e21e4341846b08ca13f428185e10cce03f4108923a91a342dc78883650ba6441c8148f6f1d4e40b480c80fb0c2e16bc0489395103e1d74234849123723eb4466c22524a10f7e23d902108f60f7c465c3b5202d0f7e1db848708f612242038f0f012216bc81388310da6115421783df103e213c282851908b911561db8db908a9101e2038403081e0ed478644079e22101c1da901891874cb429c933491830edc2b48583232a16ac00984af263d22b670d8522912307f489b486b94a60b8a434c19911ad219623d8e928d7f1afc13c46d597422d248c68b70862b0d34a1f86c524ca472a007c00f1e0a109c432400f88f6021c0078fe9081e3f92007c487062a08fc1228feb001e10647f18fe51fce3e9c7f0822523cd003e18a8feb0abe3d8c01c80ab079608fc12293e30a7614f47f186d51fca265c7f38fa71fb61b4c3a982250aee456c007829d05523f84a1d83b51dc63b0c1fb91b508262784a4589dc862b021c7f44257862a095a3dbc7b7273d21961e581e690a352746d0484b860e0aa241cc21b1a49203601d80371ce120261e19244900350f400547efa13a1cb482541298ca604a2168c18b04960b423f2c14b042601dc46047a5841a0bc4a3a479d816258ea1c7d23f071d1d4e3d286810ea62c9c542879d17ea2eac8f784b717c11e763ce8bf28f4b1e745fb84b917e51d4e3ce875317e51e765fa8a85243e2eaa3a9cbf7098a1d4a348c72b0f3a2274715869111661c2ca07479d8e56220445895a48f1b39ac1998777a2124b7a3a9c75317c22fd42cc872f150a2eac06895512a9e2204118889d11a22fbc79c941b17951d4e5fa8be1150a2eac06895512a9e220443e8231113a43e4886875304962f523a9c75322261664397833b067e2ef45fc82ed0c722f2c9868f3917dd1d4e5f98a850e624bdc42d888317ea16648748baa8e8b4bdc42d87219106166478c4697842e584a116c34f03160e7a0a2d2bb014600942e291730e42051435d8739045a44e20a2c7212576028c00e85cf0b8a45cc95e89d91f2e174c2f4953f2b5215ac34b8e210c2608fc11e85e712b6051428382b1091e2aec4bf90a5144d1c8695d80a3003a17148b98f97067e4fe41ab85ed2b521a5c52b898a8d2f091c2de8a5c845b1714116835b03f61bdc32f856b0ca653ac34b8f7a8e233afc49f470f8e2e1c7c4fc470da3a2520a384c3c70e0712e422e46ed87a6079a368c0611f1d190638f8c1101761152312c059089517be47c8f1b162213b458b45dda81600fc9fa852da86220243be452b85be0822032c06100c9)) (q (ReplayFast.packedGroup 6 0x3d7a2d2cf050b4a3c5a3bfc0b115e6176457b476981622bd23aec0b1155d1d2e05b83b68e8302d405b8a8c86370c6c94c81eb108a215a39fc0b1234a461c9194709a8da43d44bb46eb8d7225ca36cc4f529dd1b0639694c68d471cb497b4683967a1a8c5c08683170e2e0c53591cf0ea617642fd87f1231a58dc1248b6506be22ba358c337042213e42ec8b290e0e45da351c6a3096e2dd2351ca6b17061a0c5c3872b0d461d4cab585d90162481c59e46a38e7a1a0c5c38b83097222f4ab08b8516ca2d442cc86ad0c723bfa34fd4cd058d1a0e5358b830d3e2e143978b3d2c3617ec068875323e6248c341469f970612f4535961b0ea62cf44918b65067e1d82341c5d31ace2d9233bce3124491906068836086cb10d41b294628703256c88040878ada0f1c22e84bb09720e0400b8487091201c400c80870c820b1416487d7231e17b2320d113145e17b43eb918f28e62abc55d8cb316a247bc612462d8bae2d02312c2af1ee5188615882c907f3566c55d41cb807e0fe46f181cb0389185e2fd826e8c133a3c33b8e308bc3138426f8201251d17361f3845c8b4b0a8c781459b901a3a7c0198f0883b31cd4263871882f305e40ec4587897a11722abc245277500e678480391ecd14e62ba8f9485a343e43f682d08a5f1a6434f8a588a5b19cc4954517803a004c296410b9e0a042c79643f1803624fa085cf051f66518c085841b1fc23f9428884891fba496c205803b12ce20843fe88d9111e145c1d3855d0aae3faa085cfe51e0a518c28884891fba102c7d985ed0de23facac987fd0fd6208408585651fce0fc42978fe1266611fc4d0452fa8c615947828489271a281414643f19fca0f4c1de8e9b1fbe4e7c217847f1fc60fc44b38fe0821717b43eb8f79293e3f844fe93330996268424f810a8a23518c7828511084a107c2f68fe5132e3f84202852e8a23518c7828511128215ac9fb86f10b7e14e49fb85bf1282265c7f28fdd1ec63f1c07c8587053a0bec6d545878816445c48c855d074e155e2da8fe68a730bec70345119fba3c147f2840b1f66265c2888f6328c63fac28b88530ffa3f1c410853908363f84999933f099626842178add21fe12b422d45398bda14be1a5875289ff0d5c52d44fd817a012a12bc5cd04ad130e32981f08967175c39586390986507c30487050965130e31c870b0e0e421473744b3a2121b72239d5d122e10f2e207875286fb444c1be83cb08b50df61e5808706fa4cb42b7857b09123fe415882c90fcd0df61be82451fed0df620c844f06fa11a4021808b084e1cfc7fa81af0f32087cacd835b229e0e2a1bec087035e0df449094df087a4f8c239844f1396122438b871f03b609149918ff71fea0e2e0a382b50b32282a1bec37d0ec107168a1809b038a0e2c4f644919eca3f6c1508fc888d73fdc7cc902e88d3017c312446588b611741f4844a88ab34f469a8beb239e34e2215c5fb01a243548ee8270882311d4b2a440789e61f52155c82f055507362c181cc80a31a34119404f809e01441cf41bb8bca006c37586f108361934490844b03fa0d6a024c40703761e648898739003616a42d289c90042357c0244407837644dc0fe87990e72006c2d485a50042101c2df8f8c880f44b42e18048837744dc0fe91130e72006c0dd8003217d06ee2b2801b213e52940dd835c845708ac201c5890c0d08ae201822b0a7214f42f2845708b2130c88986e9096508ae11584072226116a203c22b08064ce439c86e906aa28fc1018457021e0d72115c4032c3608ac39c8407067e1ba44fe83550eb626f47bb84bd0822178c2aa8f791c9910463eb84ad0cfd101e39c91130f3212f401086210a2a1162201c2410476100c2f1904e8807181c1158d4f12b6100c374890b0f3217940108456880708ac39c87191492413a1eec2dd13790ede8a88752876b168c739436f8e720cfc0334343884a0062105c419003107361e1943c838f071c0e68208837b00f4a14407986de1a8c350869b0912006421286cf0b2601e40ed9365043609140fa858703aa50fc25c83d9044a10d4a31816f16b22d6c1a18b572a1901e600d836f0d461a8434d84890032106421283c90d9e15a42c9807922260ac4acd835b0482116c10581f903f607f42d18421133a26ac8e3801d095e4c7c0de844b0be60edca8d8ab680f3006c1b786a10912006436785690b260d3412286bf27fa17cc20c834d0c26006c3408425089e11041da807907b30894a3182af103501e685b8225132610d4a31805502de0be43f4876300f20edc6668cc5079b30bc8268bc4876f487465f8bc31e4a33221dac601291221921b7c6a109120b2419d82450d42122416282c90d461a6c00c8419084a1b3c1bf847b06de0ed409f81a31f0d0ed612086a1058a08bc14e86a30d02355c48380f5216e10d4a31822502de0be4093911b0fd10dbe25c84c108f612243678245216e0a7434080190832109438e94c109be558c21a9463044a05bc59582f920421fa407d877e836b4d9489d416d84f2224a00cc019097205b20d8c735119105b61e4845c80330f2422e85690d9e0f2486f8381002a115c0d884bb00324cb42d595ad02da0dbc2c9911306761cf4129832306921f6c35384ab090e518c21a822502de06d458f8b4916962cf45a38a61290e1cbc2ef84fb0dc106d621a822502de) (q (ReplayFast.packedGroup 6 0x586c1418753075e107c0db8e9900be3f649aa882a9063029478185ed08163f1cb0d8753036e3f6434684bd0ed106de3788fd3036e3f22415c68d0f6a3d82205c3fb20723c0c20587011f95102e2058fd2898f131c5804055890e0152083d0b91c89004e00981068f971f2c24747258aca168c34d8724901319344f746178462185a290c5db0a411f5645b929910ae1e4427c91a104ba22ea3e5c4af21fd1d8686b8e028153261c054440da0563c44206900283870b140e18d9514111cd62fc85fb18e11c46341811f0ea51c0624380468d5340ac78a840b200d19c600e80250ce11a864708fae8d1710ec8d7467d83a2444a33cc07713b516ae2b485aa8aff16042bf89fd2a7d169e342868b0d1a0f6a2c2c24105c5137681890090752405220fcfd507523f32202c14502150f3e3548fe880ab1094023c055079e011c1e392a108f6219495080870ada3de4738840527623b8202ac019079e12240438071008e15b423d83c72542005402a841f1fc9015685b858500aa40b481884dd1e2d161677a8f711ede13762028f7909b901560b782af0b0a3c3c811900d10620eb402a4585855e05bc1808f8b2052132c26695b72035137680f901706023daa20fc3fb008e3c1420784051fd2107c7f0427985920b1419d9330835f16142d480030b4e137416482b1222619e439a85a30e760d6c0fe81f923ee164c22d845d04f2152c33e8fb9035e108420e89832bfa26742f985ef028e48743e5467d8b0a137439d82790a963a0451142798b0a16a4889845b0b4e000c26e86790b461cec8fb81af124209e438886bd084235547da46798b52188e02492688c230f9c22544dda226000c0d783d108ba137400491af0b9e10822c2c0030b4619f403c45498a96188c31393e489531ae49324467a31a299a21cc87f10f61e1215dc2bb1bc90e162768c6a837b2cb45b68b9b04462d120a7c0c51d99000e1e88002818324c47b24003837a49142c2801b0d4256b42438809000603042b386350b261cf4087844f112611cc25d86a72226558425582450646230c19d8f511cca053c1c284390e5e119c347889b114221ec441878513c631c2233c6690cce336221cccf915f631b46b08bff1716062c0a580b108cd0e1621c8385095220ac5f444a98e5e11c4440887f113a21ec34787850cce302221ccac113da25ca1c2c0d30162083c077876f0ed61dcc44e8829110e11c433c868f0e021ca421c8d3b070a35fa238c5f90c21053e0b4913521d602ac93b8471029e083c2548d0f1b26477c645414f98322f440a78c068953083c07788dd0ed6342c1688c8688e330046b78c6f124633ea1efc205131a12a426441bd837a11f440486a10916006c2b394a12b5a116c22581fd040a12a4aa488e2837b030422d83e9083a10fc92286a10916121c00d8245009611c447d821f2a91044e0de8f6681830f443b088f1068e1a841e8876111e21174922857f018216049378567048612ec122811308fa230c15e8549090e03143ea844b07be27c44c88365226a422a4f8c3d101821a84922857f0ec223c4937856708ba15241228487057a11f446180c50faa112c1ef84bb02260d94341476187a21d824f6c5f90e5e50224f1c5fb0c231cbc30849dd805e061a4edc2172866468c50349d989ea43724e9c72d09ea4aaa0b8c32d049647f40b88eec81e31ae4078442388460312070c0e120ae04124e8c19d063d272e1c588aa8aef15dc7ca49c9a19e15848e945c58b8a331a4dfc05f22cd153e6a8854f212126e64fd87df1b9d0ee62b483b926f51cd639a90472c8d26d604f80a7089526ae058802a932f24841ae495d9e4a360a325c18512ba00ba2dacbb116d2312202ed18d16d9000e1e88003135616d4a9f93790c9601722dac5b5035d000e4cb85b5132e26ac0018472935742fc3788003835e000a4cbc5a91b560124525498b8f8e48624c1c41d0895210e4218f6492ff13ac7c4431b89f20c6a4bbc349222518ce336863292eb17e43999286831f02c40c7497396362bec5518a8b04462b5a4acd581030604aa234d375251a43ec4a2408b811611a422d4957835e41e24a7d30f048e160c9bc493fa80a4c3c123492b868e444a406cad3009204a23a5c4fb12e90ede1db874b0eb91f56025811685530aa440687d4923f28ac55d467d835e1ce433e857a9237246c3468eef02de3e8248dcf7502de3bca48cc67f14b1242e53a8a7914ce27dc530438f831a0e3a47cc20f016618b247ac72d1a3a4aba478c6a1248a3b9c2c0857f048523b648f827891d307e41008f5522812396b0287f291b70ae452841f5826e07d23f8c25904be1fc246cc71b09bd21b62d2881b054621b23bdd2852381182630482e685ff21ec17f4553887610b202ac0550ef50cd619a855291a3109c023415382a63eaa466c55b1925009e00a80268073384401c41b18ca606c2465c09f049d230e1f98e069013160c40448c183f237b2189c203062518a676585548a6718a429946898bc61a22117c22f245919c6338871890f30f4c911486580863b92426cedb09c1212e8b48208901717944054845835e255a41ec29d14010c4e0fc8312906f212c1584835934a0b7406f481d86ae0d2cab088bd11e20a6429e94ac901b0a8c1578f608fb707541a647d59eea3f6415082a888ab115457447afa1122e623d3cef504b2) (ReplayFast.packedGroup 6 0x2cec1258b628243449c90140b3816a274a015c19302422fa40598d33005634b40df8ae720c207dca998195009233c4094832b1b4e34e20fbc121032606fc57390610f322dec01580b32a7a2fa46558331023e210c79e41bf82422fa469d8337016634cc396802b1a5a334c8308ae6832b197c4af419395ce0c8c0158d2d02422fa40c680b32a7a34cc830844682cf3bec79b816f1cfd0486090961b1a7504860598d3315ce085c0908137107233c4196816719560d1c0ca4167816634cc0158d2d09d61aac2608ed524f504860598d3316f608540158d2d09d61aac10d8ae7024232ac0a08347143633c44bf832d10aa49ec3f686350d3d04865bd80b31a6600ac69684eb0666291c69c873b024222f46784121816634cc0158d2d06662b9c3558191024247d462d41218fe621744bf40b3897234e40158d2d016612ec2558b7b1a4e2b9c0a5821302ce113c68f80d302421dbc07780ab1c4233c41a7819107290486b0d8d3b0e5212ec5bd889d024224ac655416795ce12ec5bd961b1a7634542f6895309de02d47ab898b0cfa3bac7cf816f20e102ce01582211a5a2fa40c681bf1a7612ac25d82b31a4e2dec678814b15ce084c19586b30802316a015c02b1a2a2b9c0c981671a76586c5f480b30956349c10e8b7b0296084c24284b90dd607dc1918d39195607ac178919282cf08745bd802b032612ac69386c902ce12e469c872922260cf41a3832319e232ac4a986ad0c724214090421d8976064a015c1930056043c69d402b8056059e0c984bb045a2dea015cae70326113c68f80d30956349cb0d84bb043a066c25c8d3b16f634e410987292226235c19e8cab19e218e409082f1069e4d4c2dc88a302ce00aa0c9c4231a660f2c69d872d0b5e2b9c10b8d150d8213d447a885717d221ec0c9833d19e2254c988442388b60f2c69d8ae71a66125c2aa43cb88ba1ce435c91a90846080c10081f912d22b9c00d845b079652c41f28b7b12424e9c225846d137e11fc0c344238af2121419f86eb11724664573896920c232ac39c86b923aa1bc421185a4890b1bac655896917d21ce435c88490dee34e489b879903f22dec2bc811f05e212147b145af8b5e34ec4b486eb17d20cc465545af86462b9c69981930aab0c6c5f4419395ce34cc0d4819b0f06396c46b8b7b23ee1c4c6558d39275e0bc40c98d26879734cc5f4820d20c20f2c18d963d1a761db43b886eb0d721e4442d8cab286a0cc408f8d39037221240c5833f19e10f2e0688c5a845b2fa410686c9037e34b42558d2702962b9c83081f701a6347c2278d15018a17b44a990bd1ead07de077876f108215541168cf082cf04640b381f686fb000c1234285897a2792091c84b050a243205cc3911325024603192a2806700cc4688f06806712241e584251ff210647f885af01220d8c7fa83c707f60df474e803301563d940ed8e8308f61d447f987670ef203ec9b880b90246208c03b806f129a00421e5c4890e023fe40558ff503b63a0c1e547518b5e20849b8847b1fe51b5e74183fb084a3fb47b28fdb02de1b5c0018ffb05621d8236bcfdb02de01b47fb89cd0aba00a4006879a8d0f184c6b98dff24c5071602281c48a63006c01f853113a1194692c82828683050416482c50682236a31dc4cb1e011856243926682af087c0ab450f860e143a0e1c1c30591162e00d8a0d2376036a0e5c1cb048d15de10a821714d106fe57384f3031a06a410781bf20c21e543b8920518b5155625584bb1a4e12e49818b7b296634e229acb791a761ca469c41f7815603940ea818903ed01ee09b807a8a0b46e41d1858b238113462278d20892313ec7ab41b5826e06d2218cce915d505de0bb9099075e423a20fc5450476508a1e2c3c50e32128c4df440b885228ca152ca4515710a7e55e8ab709d62ad20dbc489055206dc24886f11e510a0e24881b7853e3d8c1528fc6807706dc01d83d11fa906de01d8fd524d2021e01d8fd500063f64364801b00763f541a18fcb0ac63f4c04385e308523c0cac9880310ee06dc34083d117e23f2412c90a71f6106de2b2863b0c7e185485d857f0aa9021e01d854f1fa900ee043803b084a3f2a01dc08708521574043803b1fa617942f186c91f8e3c0c0db86ef0de21ba47ec868d2b26200c3ff88770ea218ec30a828305ef006c2aa42838b2619443ad841f05ee3e920dbcf031f9209640db403b881600ec7ec855b010e109420d8429028a3f2c7e98fcf1e063ec49ec85bb0ffa20849b88282881727bc01d8fd90ab63f1c34680870816164c7b082c5055244844f08425083610a47e58fd31f9e3c0c3da886303661b5c7e891171f9203d4a2784af08f10a0e23f8fd0836f05147d8403b8ad6021c2058fc7084a106c2148fcb1fa63f3c781855d007606dc1d3837527ba1ff44038fb110421d944b38fd1090a3d841de8fcd12f60f4c74c41b7836e116c2178087084a3f2c2148f030076157420d8fcf0ad6102c9ee8fb10a6a4cfa0dbc087084a3f2c2148f030076157420d8fcf1fa615ac20585931bce3f1c2e9851928fa113c9ee8fb12a7e06dc1ba87fd100e200c4108765109e4cfc999896709a23f442428f610366141449f8fcd12f610c474c8283047e3e92141cf850aee1cac34383fc836f164c1d7841f280a3a62043c5ed081620c481c8f03010e3f2c2c98fc70d92)))) (q (q (ReplayFast.packedGroup 6 0x4fe49fb83472b1e0d5c52c8665010a282c0df816b02150216043856b295a25046d5823f06ae0f1414e88c308fa3f94810900f1f5a1f447e94039810e08fc01c856b2a7e27bc26084b1010a230c1ab8e8f123102160438039098215ac2f4847d2b1e4f74042824500f602fc040c9cb100900e60c18039058a02040738115130e00ba040c03903060b2419d82c5010e27bc0c28085010208fc0528f2b2bd6151c0fbc71f06b903d662f8c59152e473c5d440e7830601542474039810e27bca9f8183047e0154052803905620aa41ab943b138e123c0c28085022a22e40ee802f0ef20c2c79c92650c0e14ca01cc4a5007240e40fa4039810e54fc6fa8085017e05f40c285c50306021c122805508b600e41a686211156042c34684dc80730214040819d138e1de407a824500aa05f40c285c50306059405283fb0072039c2608aba81cf091402a82cf021500e601c90f3111e201c5028a2509ba1e4c15288e705f216647b84087847e091402a80a507f61b242f285e32072051439c961b01ce02040c181850dee1e64897803905661bc4374906f106207dc1548abb0f12042c1678251010e186426e42cf943a0a942cc900484a343cc44788030c861372073c0a508b608fc39c85e30bca091402a884301ce1b9472181ba81cf210c41884c901ce19d423782f681cf123c9da9580814b11741e985ed26b209440528565059d02962f680a50de22244052825123d6424a052c45d097a17b4b0d85ed014a257c8fc810b0bda1174073834909e20294128843d048e0d544af86870b4a195a343c71505ba41ba278c45d01ce17b4324834908ba0edc2f6895f23f202942e9810b05e213c43a9905501620844579853f153113c605a80b7097e297a21ecd8b1d2227f407342518bda117438785bf0e3e3a449ac86bd01ce586ca9480a50fae091c872895f06aa0d24128843d088a3bf427893a708fe0aa41db810b0caf26ec55d44f18e3e3ddca6791530cae0edc55d84f113763f9232bc5a50c9238e408582f10d0519263a087690ea5191e27591ac8c230d7413f856b2775028e0518a5c8be3425c1ae418f8ba636046098c811626063c68245b5821617c42da8b448be349ac0688ca116d916465508b0b25822b52297cae518b234ac1928cee8a03191c372850103750cbe2e9832f1635121633c8b56878f12f481c814516262c5439783c70ba616f41188aa12a9a037457c844d15e212147bc8e38890b15ac2f68af1097a2c5407384850216586c861448586963cba019c0331fd9104652583c18ad614ba175c5cf0d0d0b8676c841085b33e747b1427f85ee11243084175956e4b4c5544105a8ee2d6a06acee901b502362e980d5067a086c1a5832303ea4a0c1e9899908d2502c0ea9365020a093ca1f946306ae08fc00182e11be205d432b84b9011a116c00d83e7032a4c8c216408d8c92195c24286c7264611f438c842d003602320bac9b3289629942ec8b9505d60c942cc8d0e81ab174c19e821b06961f9c06a81d5245223044cc9463044a0a847d8814984ba3c0a06ac04121f6086c24585f080a72b2c06a80530b222c7458d8669114a1a542cc84b715d5035602988a510c22b2c2c88b1d162e052453c827f01aa166458d4149a86a2c5a029c7cd162e2b2c2c88b1d00a629e40a48abd06ae035458d90531272084456d88bd151d05263e68b17068e2a3c5658591163a08440298a791636414c06ac4bf15d5014e58e87cd162e1e2c3f08acb0b224b5c0a482d90ebe08540ba8053105a00d407c8a8f0f4a2af419d8adb03160f044848905154e2c6c06a90530e851f365658591163a12ec53c81490f9a2a9a416c347067a2af413b8ada8f9b2c6c2fd84b709562bac5848599105a431457f85db0f991fd657f87cd889e2bda2c8cb1d05de0bb453c8abd0b222c6c1a38a8f10c21f3425d8b168f9b0844a32459185da2af419d8adb068e2a3c0c58b1b06462a9c3fa87cd049654244c4421d9c521642089ce870225006e00d821c81c3006c070436b80360daa263c01b098d0f7e00d83de8c97006c32548bb80362772017c01b005d22de00d899690e3006c4764629803618a2035c01b00d5076600d81d88987006c26146bf80361afa435c01b10d5164600d85908a03006c28048658036383a0f8c01b03e1218e00d903c8d13006c344484b8036348a37cc01b0df1212600d8eb69087006c501419d80360672096c01b02590b3e00d82ce907f006c70b483180363ad2405c01b101520ae00d8e928fff006c8bf41178036045a098c01b02611ed600d89a88f5b006c7a847a9803624da3bcc01b12c11d9e00d90628ec3006c5774751803640ea3a7c01b1f191c0600d90448def006c82146bd8036288234fc01b195d19f600d899c8be3006c4b845eb8036303a2e6c01b13e916e600d89ac8b5f006c49e4573803624ea2aac01b0d79125e00d958c890b006c496444980362482223c01b0ae5108e00d89148803006c3d443cb803623ea1d2c01b0be101d614e811f00ea3d8a1cbc33d218222f21cad155261e0e5c1d2422dab1e15ac4a085eb0836137a10ec6010c063b020fbc185003657ac1e29167142212742248e92817f018c05f41bf871629542f74195803624b4af485cd089503fe2ec802a80af0d4c87c883f230a21c402b88c725e61eb41c680ff0e9d064e65394348253) (ReplayFast.packedGroup 6 0x400c7b38fdd0d1a05bc3d74087814a021c2b280a90afe15545f88d890bc621c4a58872483ef2f740588ad6838f174c015860d038e2204420874d18aa33ac5f1892315c1071e66a8abf278e30d2054c623010f00e40528087256a02a437589ef2a7e071c2649517109215cc09e95d70585071e39d835b03f215cc4ad89e110920b0c23f84e2815302940118799098e1322043c039014a02a437885e30bca0d24418801309920f94a5882e106d6021c45b40a9814a02a42e185c109ca080c2df8039036f091c8dc835c8153008ca9f8355007202949fb824708b602a4264813d227906d61628110825b26542e9812d16162c5c5898b0315424a5c355866706a617ec17f412d93f602c40968c851af636145cd835301a2065e0a5838e825b02c44ca89fb025a174c4bc91c51aea32fc5c88c7b1b0234040a591ef06760fd469581890d3a0082096c29d022104566c88d8d12ba2c52088c0131e46008a082c20123660e9207bc21f2282061c8d983ca8047104401184b924d2008c2f6953f002602a601c93bb12b612bc12391b90be1008e01180130bda113c054808180562de4a9f85d301ea01542fd82310c1e5534442888703c62b9442e88ac8047004c2f6844f0072109493490a5002617b4227953f004646e402a4023804611fc00984410bda113c0a280a908364bbc934953f0946015499c88d30212178404080df86ae037a011c5ed24d2008c009844f0072109420d917b010d008e05480130bda113c01c842525de49a407b8023146605dc50782af036603865e28a7d1746487c5e140a9802617b42278039084a106c977926913de06d426480e101520d7438b821b1c42091c72d8efd29fe53a40e382a9214a1292054c013093a0e6c2478131032e051405440e78de204b2009c0e7002604143788114820b039c082835700260444084845b0b7a100c41a4111820a029420d845b00264be42568536820b12dc073810524162fc2082c01301ce275c0828457021e0d341858110820b207408481048223004c22b841b01ce043c4f7943b09ca2b7429384250a4a06dc0fb8111048d07de16e8a3e836f115c087852514b2537438c4111950e123a073d1130026039c09689ef08b6051428383d113c2256c08840e7a226029422d85e50bc60f442de80e71062141a096c9410ad652b417d9500822b4ff4a8041058a4e586c4f78dae8027041400981152225004e0098457084a0414096845709763e4420d89d72226043c23489ef139104b60828013025a115c9fe8425036e2fc488941b7a7fa2aec2e981b700562ab4652872f01a64b8c43e824721f208c47578c22836f4ff44a790a4825b04140098457021e004c082812d2c2a0aa485d84570836275c0db85d309564ff425d847f08d249a4a9f884d073a42940158b79028a042c7d194490076091c06982a30462553480f9027099a315a096c48b0506045637893fd08c5041622d80138b7a08aca9f84b7014a039c25e8507095a12fc11883d10852106c1aa860706ae0514082847f109a004c085812d132a06fc2f781470ba6221408a41bfa05a1a34814412d9576282cb0a40138b7a039c25b84bd0a0e029420d84ad045610a41aa953f0c0e0d5c082847f109a12fc0098145064608c42e988bd0d3e071c065812d157658540df91e103ee3644683918d190507de39994032a9a085c55241bf9b2642046c6412d896e05140528429097e174c4ca812d021606fc0fb8b97172658845cf41f78ba60bc41098cc519824b6466641bf95720bc453a412d896e05141e884bf0ba6553408a83c7153641ac5304115814a10a42e98115037e085c09641bf968a0bc4085412d8ba6584c08582f1167d04566168697184d041697c85330c2650fc3ed40e781ce12f440485151495039e25b80a4818f1cbc30540bf956e2f0c64880b1059a3c7a009c23d00262062043d24b048d021699c824680ab00e49bc82468073021401c9375010e091402a80a5017e031c2ab80e70bba11a41aa835712b63ed418a943f03a9039e1228085018e27842ab80a5095e1cec4df835b03fa0d72063c085010e0f0205fc0850cb2021401c9375010e091405f928d13de0e0205fc0850aae029402c805f06b9021601c940b014a132404280e7018e0b2405f812c818f039c01c8085047e132479c9375010e15ac245864f27ba0afc14d953f108a021c122823f0072502c264808501ce15ac9ee93751e72122c15f80c725460202073c087020a292c0734105807213240529581017f11fc05f40e780aa091401c8085010e02942479459085205140ed8080810b021404389ef047e00e42648f3926ea015403685d301ce04541a08469052e0aa455d8fe5020a129448f81858b32543208ac185010a021c4f7823f0072132479c937500aa029408a8945052e0c5424782a9197e117c5e18cc9102e33120c2c0e7010a021c4f7823f0072132479c937500da174c3ef8115128a0a5c1548abb1fca041429f89b2822b021404389ef047e00e42648f3928164dd4052835522021004ac0847f0406129c02f953706b9039e042808713de00e42ee823f09923ce4a05937500da039ca2c847f2576440414b82a9094a0a7c55d8105021616644d993c7123d039e042803909920154052848f2b0202fe02c805f03ee4ed2042c0870072177411f84c91e7218d42b5847d1b56)) (q (ReplayFast.packedGroup 6 0xa741a641ed8c0217420ecd46910260ec20e3d21d28ca1c2c73c41bf8b321cbc0df8889114a559ca8741bf8eea1e2c65081ef253d06f6333923b03de06da0ddd137221a07e491b41b581621ccc45341a182aa1dea0cfc5632a41063e0be864a82e3177c0b841818e5a27620bbc04124c105b6122932282cf04dc89f406980d20e520afc137030100ee01d8fd681cf0ae4073405f80be560a0adc1651371050ea3e802082670ccc676403784263b22002c037000904166cb82a881ef0cac16840a5816e1dfa041c599143102068338acc80ab01dc3ab404d826e218a024c203109500e64c384648043012401c802124d100e6041802100aa013405280490072116c04084af096203dc595838b056a17bc03b8ea881ef109420d846d025a068c116839b0ec2123a040c04908b600e40a280a50852109420d8055009a201407b808109461274220839b020a13fc2474105809a127425180212a7e27bc02a814302661d841aa87a90e0206840824081809a12bc0248039014a1094041802102ee0202096c8d920e5041661e83570e3103de0af8201236604143b092748107015405283470e4d0126256804c804301541a4913703fa02940248865225e1ce42f2804d0106255ca52802106ba0e6422d40838cbe015602680a50026020c39c812d03760134052801301061ce409685e502ce11240ad871d095a178c3b3895f01ee01520b3c0a5009a004c0418739025a12b4405889106b904b61cc84410d1103de79c87f729fe163ca1789ea80ab0a4c673404d814a01540268082817f2e7c1968b6e809b0294096844d017e05ac09680f7001202941bd84bd097e0f4c2cd80552a7e2f3402683a7053a174c123823102da282c0a38b2b0bde059c0e3416d9fca06fc0b6416b868e541a096c039017e063c02a80f70266050c09e84c90e7649a467280a50d4a116c33787790c2103de05f8055009a02949e881b4817f0154052856b0cb2122c24393dd017e00e4264951727a63cbc09c80f708b502fe1e98055067215aca9f84bf27ba19640c780a506fa08c405f8239089a19fc214891106ae53f4085880500aa01342e98147165605ac0e389b92c2502fe1be823100aa54fc25f848b0cb2000c31a804d0ba608f42f3819f06320c8c1a380bf025a282c0a38b2b0bde059e4ca85f91372034c442940323e62ec2096c0550ba604b470d87df2c264ef41978c1b01a61e72096c0a5085201541e381bd02ce02c449240bf8462015402680bf038e07645fe812d1ad507662e987df277a300c57f91a71ae1071e02a804d0ba6282c0a385ef132a221463483851759067e243848b014a067c27e8f2f009506de26d963c833f0154a9f856b295a0df411e89eb06b20b6c16e82b9090e122c9ee8003014a2474439819f2a5e042c4558805126a07b43d3419f8dae3a720c7c05513dd04e609c804a82db400c8148233205902fe22680a480ab02940cf844d04561ba40cf80a500aa02fc264844503b102fe0cf805500720daa02ac19f02da029411586f112be586c1aa836f0bca11242f9825100721ba419185e3009a015400a8017034e1094214850d0096132408c847f106218cc2c98275017e06dc0c785d304c61e3c3ca87910fda1efc42b82690cf6071c0fb42638546098c3e087bb10ba1fb433d81c78dfe071a131c5d304d2098c152824b18fa2ecc1938b4685472f747298d02838f438c32e8c0c836f174c306888710fa21743cb877321f21fb40db87df28c906de05284290b6a164205fc5d3005614bc3ef941080ab067c0b68603036e0e8c052822b0de2257cb0d85f300720c8c02685d3084a02fc5f8805504624294015852f0e66500c0f182170422553453d40bf8072029421484250836067c0b68603036e0e8c11586f112be586c1aa836f0bca11242f982510bc61b2434088310b2609043da91151056117c23f81c709820aa405f41b7814a067c0b6822b0de2257cb0d835506de179422486030be61c7c12880390d92013400f8f772642036c149836d048e0154212882b146a164c340845f08fe0aa40e380bf821606dc7d48a1f017e0a943ef951a836f0aa431f88952a5a1e4ca8f82f9054a3d0c03b8ab682db00e411586e90dde02942f2816d036d09461a4822b833e08ac05288910bca178c2808831196252942c185a106b908ae1158799099108ae052844d033f067c25f845a833f02942f185e50026067c11582510042116a128c65f002508ae32a83b51061067e1a48012810f13b48d34083833e008a026c087009a020c25f84bd0041020e043804d014a020ca9f89ef0ad6125c23e85b88107020c0cfc44d0025020e32f86b91d62141a026c087014a11340098349010e02942268013068e021c1e88087014a106c22680130c260d5c214842501060f4c2cd85bd0ad60514a9f89ef053a0e9c26583fb08ea067c880829b047a11fc0268405045600ec784900120063edc71e8ffe84570dcc01d822b0ffa208441993332712405a0cfc087014a113400984bf097a106c1ab8429084a020c1e9859b0b7a15ac0a2829d074e132c1fd8239033e144405483730ffa201c41087811e0208ac9998f6b1d46049480c422b9f8201447e2419f88fe068c3b04083aa7e113430389ef0026106c71187ff0b722964932819f097a020c33f8247047227ac3b0847d058902a68028e9f2012) (q (ReplayFast.packedGroup 6 0x2c405b875d15622aac1e085f915762a44a88954b155a0f542fe4261867e035c191832515622aac54880dd01ee092c3dd8260864b01f4070873301ae0844192885b241a1dc49198c26864b01f4aaf80e0854b32644918c2681c3035c03e8c2f157203440d482a504220c6c9028ccd0ed60cfc07b8c9e81af038455c807d178a586c6668323067a327c356857d19661cb41d180d706aa30bc1e38cc109d64b0489187f28093464438e819b237e0f948f4847500910386070832514fa586c55e432581c201f439983a301ae0d541918021074a586c19e8ca3186617ec068832523be1f7466180ab196a066c1f283b1878a07521d2c3b1064603845e4833f07490ec60708bc9067e2ee403e873307460ec41db91df17450ec635c833f01ae0d5c1aa807d004246dc1f284a91192080426f848117f602ac92792a3089a061c5dd91e3164103861d180d7064601f436485d925b203848d683b117820d348d88a2c876301f419180e1235a13d41d185d925b2035c1aa83b1026e07d40558551184a30ac1f28751017611d445d43b1867a01f419180e1235a13d41d185d925b2035c1aa83b1231a309461583c7a3220f940cd82eb0e3a138423a91e91d0a0126024844708950ec63998c97169a30840689035089a3252070ca7d067a03821d1c07d042e2ae453e81dfac360cf455e80e185ca2a4206bc32300fa038455c8ab114fa1ccc2fc961b067a2af45558e6b069e1ab4443887d04e621743f6866528ca077c10a92ff14c6035c13a91530cd62aa2070c3a3076203821e0c65311910ec6b0d833d07620f0465d8c99231a309a1e0c3b1078202ac22c807d03360d5401081d5078a0f544ba43c589c2120c21643c187620cf4b0d807d042e237465191df18650ec619e807d193e32e406983b1015648cc3b590f92a2630ba1d8c32300fa586c666833d193e1ab410b91bd1966066c8738f330e5a0d5401091b503aa2d6c718903500560dec25e8e6507da042c211944b12fa05721d1c07d042e0c8c1d183b12c360ed464f8cb919823334356819101a61cb497d84eb25b22154b1d825d25710ed603e83b51976191c65b43b58bf20f0444383b51cd6330a1e0c8eb00f90ed62fc807d0e661fcc4438e6b25c6328c8e1825d06710ec603e821707460c8c5e283a597822ee41928ba287470c8c19e833f178a2f045bf8bc881af298c2588ab280fb30b403e80d71992331455b85fb01a2227c8c6925d10fa32745e190f91cb606648868713246d0e7619692fe80fb331406b8cc90bb21cac55b839d193a0cf45e1807d041e481c616439d998a035c664918d1859035e6168ab72c362f0c107807d198a48148ef876b193a035c0ddd0f90d7606ea1cdd0ed110d0e6622e8395802603442fd87e709721cf455d872f214247cc43e90f924d60e3c45e83b721962c821c7cb4d23de3252172d18d15550a36222860484c7166c89a89931be214e49cb42519bd21bd2094ce8f23820fcc8a44013896e004a087c40d081e3b7a009c10f002604a437891128253149cb0d80c508ae004c00186530cbe12ec39b8d6700ce04a43a986832ad6042c12886491ab2319467b91df15e909461788789196630948f78aae82531cdc6b384570a4e019c25d80132c36197c2558487018a194c44b912506d20944131802b13e61e242ed82f102523c9a131c0c50c2909460628649144a05a2023d40b06f9004e009857b0692043c25d80132c361cdc46486f30d6e1ad425c84b709561aec8b98251018a011c44b8683021639742bd8263148204ac234886d23b244d43c442638026043cb0d80c509760b947c88364808f0064244804684a3031447f83f70a3e123c00c804784c60942009c977002612ec087961b018a011c2a784ab097211443eb873712be444c374828d048e0e3c4df83b7144a1e221c7c2471f222a1c14c82a8851b0514023854f018a08fc8dc90a5051a05a44dd810a85cb1cdc172438b85520a7441b9368833b06741904385983202c458c438194e6242c53c84eb14e10dce0b28f2086730ce466643718bb22cbc2ec8b9710ce2e4a19ccabd1992583465d407fabbe201c19c807e86db2a2c2ec8a8e86bb12f407f43398162435a052c0a50ea506b659985d9165d06ae53c85d914e903fe07f823880fb251c55b404f90be201c3b2811f035a06ac03f804f00f908e611c8b7d05fe12ec69b423985fe34dc19c823922260cec1ae423986da0bfc69b911304720d321b6c33905fe34dc39e956106bb32b417884b91a790d66055810a86730bfc69b8aeb0056317c19c8d3106b233d4889832306490d6619c8d3118be08e465682ff1a6e1cf457580d106a6084c45e8bed023e063425583ef029634a219cc239195a0bfc69b873d067233d445e8bed023e0dc47b1433998be2bac1098aeb00560bac08580ab23bd08e617f8d3715d600ac889833b068e08e2197c32303710c9e216831987ca116a18ac55308b90bfe62f802b243e2baa17bc0030551071e7598b1c83271a0c6ad8af71a9208540c9814b038e199c9cf923a85c318948194001800201f2168c4ab14dd0b3e062849085873894038911e8567107430942a392d625f429589bc84d31564a31881b086a264c34688a884c7518c40d912104490946235830f1be108e61098bed19ea02c48ef8c5e801f3f7474d8489001d08b625b80208457) (ReplayFast.packedGroup 6 0xcf48894093868e444c962821b0282235c50d819b070101f62fd8a6080e70bb4349405780ae12ec0398b5b00ae444c03e807300ae035c65c8451005601dc0498cb300260c8c3f380b5183d035e0498057085e0582049c07300ae01f42278453097632e40158b5b09561f9465e407380ae12dc02b8073095612ec227809309722aec03e85d901ae2d3c6118ca50426463446e838f015638841a840d780ae12e455d80d716a6551c5aa40d780ae12e455d807d23de01dc61387f9185101ce03e805701ae3094039839481af01f4039839901ae024c02b84b9157601f4611859900ee3c6405a960681af01f41cc8b348127015c0098ccd09722aec03e84bb096e2d7411c91ef186501f602b84b901262aec02b8013157a2ae406b8aad00fa036453e84fb155e12ac2278ab32a8e2ac206cc1df1571035e25b805681272aec0498ab900ae004c55e8a910bf601cc1728edd1cd6298c3558881156a210425594c91565024e191807da226015a039c4bb00ad01be138826f01b208da02bc093157201f4617814d1576015c1a28cb280af01f40498ab901ae015c5ad8799199a01ec1e64057829a2aec03e873101262ae461780d1042e27044e280d7004240d4a1a802b10aa216c87c88290ee24354077807300de02b42268cb923ae484402b825d04b20bbc82f414d81262ae403e80d7101a1cec6668e5b0799024e0ba8a9101ae024c4068abb00fa06040ba8a63286a216c4418855105243e410a814d0bb62abc1a985fb2a1e061455891d72422461406e95130492231c1c68ec5155505d60c0807d243e2cd403e921f02ea05342ed8077184a076c0c28c2683b7035c049880d157601f490f814d0bb63094aaf885b11061dc40108975246611c41ea80ab0bfa09820c2c44d094905d60c280d70126203455d807d0302298ca1a885521f22164420873902ea053401081d71d3a096c0ed8ab328d215ec326921b0cb60e0c001821d04761be20edca910c2e3ce20ebc3d3047e067e79c84c8830b035c049880d1576053403e80210e1a02ac12f8e9d07a60914130846a8303035c3cc80938126060403e414d80fa024c0a68181957a487c619414d81ae0534010921b1c5201f40c087991522333c5314181a43e586c7168ba309da30aa0a6c09300fa1ccc06b8181042e45d4906814d101a30ca0a6c14d00fa060410b873322ea483455d81851845053603e818122ea085c399920d029a309403e818122ea085c399920d2c6e17e42268c26830301f406b8093157a203455d8185155a053455794010bf21134558414d812601f40ed81038e66085c8ba96372afe02d486e885910aa215c430920d0e161c1c2fc85f70bea58ec3f688470f7a20940f581ef019a033c0038415082e0d8c1d7855d029a060426b83e31d12208c3ac80e10f3e09f435781030c3d06064b28c3107c505361138264820715741d7836303020384132822705fa00440a683e3103e208443b87fd033e25bc081414d89ae0534446819e8303208c44a83e3033e135a070c7b9049a0992049c07d0e6617640708219042e024c8ba91ad2c6e55fc0838857241a0cb42fa855b0f7a209461280b5030202cc20b80cd000e0ebc13283050499024e36480d7145a024c10d819b0f56075c1ad80450e26058c2c5421980fa038455784f50bb2076ea0085fb15210386070807d0d621b2406b81db14fa2ab410c8a63053e086453185d92a1a16641fc429f8f060a7a10cc5d9042a14fc54840e18bb201f422680e1156241ac1d140e1889a176436480d700fa085c0708339043204dc0eb819903360ed4196961319310e8e03e86b10d92035c5588a7d14c617e410c81371cd6075c43f8199033621ec555829f0d950ce60ed80e1089a176406b807d074646b41d2833923ee2aea19cc33900f90e9603e821701ae2d4c98d88dd01561eaa1d1c5d900fa085c06b91f715760ce45a98b350fe2237219cc733042e50d4906909484c301f455d8599243e308a0edc2610bb2038403e873301ae008419c81db023204dc815807d090a539219cc26108b610bc2ec807d07f600840558f47083a154419284eb18550c962ec8733042e2ca4abf90b32c7616dc84d85f5019a14742ce426188b6038406b802107ca098405d82a584360122130c19b078a076a070c07d042e00840708bc90bb209845df88dd11be02ac1ea85fd08b509860708bc904c246c45dc918d174509860708bc900fa1ccc10b8bc125f648345d140e180fa02c48e780e1198613b48668c3281c3038403e91cf07ca09843098ca284c301f48e789231865038603e91cf01620ce206bc07d0646035c0d480e10d62098455e834d234e28b42768cc32362184c65d83d50e7d098603e80e101ae08441ab802104c20a9419283a3155e0f941e088c9274e2aec31a946510b222742268aad11ee11b455943a3867e0c9455580e101ae06a403e91050e110c96152807d01ae0c8c07091a709ee00840d88abb0d720d5c379863504c20cfc0d4921f2aba30942cc844d0f110a9619f807d01c21ccc06b8323054a469c2768c9b124630aa152c32315562ad40c586b3125221543f691f51521098619f80e101ae0c8c03e8261064a0a9455843258e660c9405891a701a648cc276876b193603dc615432595562ad4548892901ba03dc42a4261867e038403e80d704220d5c01082610156))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0108d66817f01f400881210156583405f412182061a0c28c80212c36086c008807d1c4205345a581210bb2066c0ea83c507aa0f9446f8b3e829b004490f807c817f040c341961b00fa086c00880ab0176107421380bf243e2d2a05fc5190042040c341801100fa17641928551017e012459f40f181e201f2090c07d042e2ce45a58b43065a2dfa080c3af0a1103c65a591df16e502fe03e855109d62d0a008c103020e03c45c98011165e01f45cb821702022e7c39686ab09d64bec42a88570fda21ec0a680bf0dbe18d48fb8b9d024205ac02b40bf973e0ccc05f886900ad05363558323067a0d1c36f8b6f00ae18d431c8191073a0ca45ce827516c219cc2c2895a8203041c08180f117260044b0d8b2e80232e5c010807d0162063427680111716034c9588c8d03c22e7a008cb97004210bc03e80b109da063410b892f12660c6c5cf81e11ace395c64690ed23062dbc3c780cd019e001c3f986b321c6470c42384d9267e135c4118101002103c6081868300fa041c5cb8217004205340d181b106f611342fe83ed17160f54069815d165e02c418d80ef173e1dac3b680f103c2359c3f688290f22015c5b78255086e062c085870706060a840dc415d833638844b4821b11ae108c9368057252625f40ae8cd68363041c5cb8103029a068c5ce87310d06008403e845b25ee46c41f2885516de11d4216837f0ef22d1c17580d101ee009c1528b2e83471a0c5cb802100fa06c45cf831b165e066c10d81d5097a0c641e2414d82061a0c0838b97004201f40a681b1173e0c6c59780bb043612f4024920a829b02ac03e8107172e085c5ce948310b61dc49028b46820f040c341807d020e113c2558b8b171a034c25c84b7173a00ac333944501ae02ac0a640d7889e12ac25b802b288a2e3425c8b9d0cce01f45c580d301ae2cbc058814da22259945a340d7844212e4009819b01ae49b42b088d723d211fc02b92930346138c4678cd6820f040c3418013173e12e45ce872908a600ac5c986ab089e12ac5c58b8d288a199c5a383530bfe0aac8eb41038206076c5cf8107172e053427b84e9165e25a45c9414d8206076c5cf961b0206076c5cf807d020e008405a83fb165e03140f08f3d020601f40ed8b9f016a0cfc5b7818b029a32320f0c3310656015c5b781df8cbe28f20edc07d0206041c5cb8217016a274c0a6c0d1168d041e03e8103016a0fec00985ed173e177c08382cf165d041e08184b9173a004c5cf85df00fa02d41fd814d172613bc39e80130bda413c22884ab1eae00ac46886ed00121f1c16988391ded040e059810707f6040c2c38b9883031cac27d833702c31d2c44388b52355040e08385db07f6040c062807d016a004c25c85ed2b823d5a083c5db0e5e01f408180b3020e2cb4ae48b44820f01f408180b507f6031400985ed096e3d5c255908b0b323d6400c82451e92225c73d83ab06d23d3a081c1030e5e176c03e810702c2004c0c08b73169606ae98b81858f8649aa0c0c0d702c3041c059961b1735041e08185db00fa02d40598107029a2d1403e918d113e2db443e920106bd05361fd86c90bda086c88980d7068e015c31c92270cee05347ad90751fb228dc1508f74829b015c24583ce820f041c1fd904e820f02cc0838b910e7a2d0c8c688bd16d5041e081872f0bb601f405a80b309de1aac083814112a2442c37088b5116617ec3b9888301da18341d78451167505061919112820f1aac39785db168a0d4c2fd918d22160ff45b683330cd2015c2f38b5e820702cc081805d86960cf436a84b9173601745a24103816647dc08186c90daa035c5cc41039742004c5cc40e1868e015a059c07d016a01f42ed8551020602ccb0d8b4a816701f42ed85511226243c10b86c109ea56e40598b29020e215c29091ad00ae03342fb85f50ab61ef4196956301c22d2431b87a08207176c03e80b500fa050427b91cf234e0cc4081414180fa154458f407d8126297c03e8a71031a29d406c802114e61ccc49486b110aa29e43f68d6714ce1acc19591f514c103660098a79035629d4395809314be0cdc03e8a7109e64a5c4598883028101f653a807d01b2113c53684b914ee114c534954705a1036603e8013035629e40498a5f0d0603142f680b7092101f653a8a730e66024c52f89fb0042036453c807d14da148c42a90f91ace299ca898a6080fb036453c814d004206c453b809314be27ec5398a75089a29a403e9510829b29cc010809314be29d434180c5016e176c27b8f5681b3024c52f8a730d6229d2049c0930e76586c53c8a7514c222f4233409381b229ccb0d8a79029a1a0c27a8a750126015c53b863900fa1e320a6d61b14f203645398a77029a29d4399816114de199c0c08a710336113453681ab0bf2584c73581e103ca220443e827310821a9c24c845f09c5060653b80d90126015cb0d8a790c7229cc53a86ab09d60ccc2a04161895a05360a6961b14f105360a680d914d229cc049805714ea220444e816114ee18e42cc904902eb1c1477f4161910e20bc42e816103c6086c06c8a6914ea29cc3998021292e146c34184eb14e2066c2578a6f232e29b402483e501760ec20b0c0d914e6427442d8883029b29d40a0c89f14c103660498057002629e425c8a770c72036453a84b714d2166477f40d9802629e43568a6701af) (ReplayFast.packedGroup 6 0x18421f80e280e301140618ee90f8e0d5c038871b05be26f2038c04506ae02742e58ed121de132c2178045009a4dfc01a899903a204341a38057079e586c0e787d90f8e06a411f80030c6a173c03880171dce462474d8fdd1fca3f9c89e823d08120ebc44581b10fee254c3fe880308a21fac4278995273e140c24d85d91a8d030e11f804d021a173c0fa81b109160d92022c23f021a173c70584211e9a027406180c5008a03040b7807b036101c60388653000604345c4937f018a1f6400480351332558c02b8017079e3a6c7ee8fe7075e0d72038c10d1df21082026c04d021a173c1208df100e2518c40d842106ae08fc21a811700ae21b40848835083e171c30280c9085e264c9cf815d8fa6233208bc5cf0482043440d94631be21a3421083470692045c4ad815c822f173c086842106920d1c120881b28c637c4346811702bb19248c48f14822f173c120810d1be208fc21a93391326206ca3188cd10de1fac9cf842f09721162042d4630842015c41a886c80e3090411f810d0b9e37c440d822528c60abc85b8365010a01c4134410d8042004c2f64085a16e173c6fd881b058601449cb404d813a4dfc061922f08ee01340228357068e015c41a82a8809b0274061804503450096331845a802f0534001863501be0724191961b04362344004803508fa02144cc9329002e007c914810d004a12e439d8699098212f44778547050a252400d91bf05f61a9c85280ff047200ac29785770fdd0096042821b029a037c01a89991dae0024914801f004a11347c740258436053406f8035010a2664004922924da586c7738ed7265218d4191805701562004012873d089e2522012c0cb003e009400b8e75009a01b42a38665022e05740b18e1b06c22c6458e8aa515b22c3c27589f682c7341c0b18c83231a36420aec99502ba058c2cc868f114622643b987ed01da16420b1cd8119022c4c68288e525810576386815d161a2a8c56b8a31163505762cc90491136228443d88831e16278c5534117847200ac29781b7152e46345664085829a000c06f961b00ae234400480851b563b9c1e78117097612dc0ae8801032d045e02b800901be05340428dab079e586c773847d0006086c08b83d3097e058c05e918905e206c6081868282c7015c004819b2c36058c83481b10176462497082f1115d06c60e4821b018611340ccc2470da2279a08bc1c908ba116c05e80bb022e08244f387510331021623e8003001212e434c84c1097a057422e80bd0176240c20e93fd022e006c042844a833b018411e419b9ede0a847e9414d80ae2344004803521520aa2090c5fb23be34247a940df8436002401a80571996194204dcc130df6305a048cc391902135462c407587a6024201ac121067a0cec6aa80df295e00d439d805701b6057403a820106220c24ad589bd05ee091a03ac12106760cf46aa8035067e015c06f94af013605740a6819b0b5201d20cdc73b12b627849dd89a506410536001812111a20cf419d8d5501be52bc01a84b90042015c19f837d029a0c2c1e784bd050a065e85280fe829b0484001835506fa0cf419f833b00ae00d46aa80df295e026c06d832105f60a4400d8916813722fc04d810529a60bea06fc4c1006b002401a81210676015c19e80db018a037c154830b061211342de835506ae26f416d8916822b3e4c15790a281bf00d403ac1210676015c154830b067a0cfc08288d100463554062841d0566123c86c863108f2127c0ee845b09420b9c11d81ed10a209042b8403582420cf406d8d55067600d418488c329d6159c03a824705b60b741aa80df122e1114104407582420cf419d803502ba3554a75821f097e024483b403582420cec19f8ee7067a00d410f84bf08e612fc048916c806b048419f833b26960cf406d819b0fee07cc52781150006067412380571b560f3c74d80031fce3d8c01a85d90362053403a818d06d900d601a8635018a0fec008807506da306c60c8c0500ee1ca424d88d1139e3f7208ac121067e0cec9a581f3149e1fdc02b8dab079e0cf419180ab022a176400882f118322c646438d871afa08341a980d109e6065a08ac121067e0cec9a581f300ae36ac1e7833d01b60714527805701560454001819d0362091a0e2c01105e2364a0d8c003096e234492590a5047104560a682f11416307408a8c8b219a2c720a6c14d0359067611f803f05c61c6c0ce419b82420cec19f8ee7067a036c11e81998006091c0aec3d30bb90536595819a824305340cc88bd0e260c7c0f98715072e47dc090815d0136179c990828f00ae4d2c0e289c3071505760a68199117a1c4c18f81f30a9614ec2a1839723ee048410d881902ba072c15d94230d9e0d020aec839029b00246aa81a3029a1cec1ad81f903f611840ae94eb11de08ec0d894a707260bea0d8c1a3241216ba0aec985029b068c001814d0e260d6c10f81b102ba091c1e9940a82bb068c0a687130d8a0e4c1ad821f047e05720d8c1a3029a1c4c1ad821f07261b14951815d8242444c0ae41a385620b2402b419b80fa0cc48d38b9b1e4a2e420c6cbb702d7305c90f8c1a829b444c06d8121000614c40b581f3029a091c9a5871507ba0c720b5c0db0a62031495a8121063e07e410088e91eaa057601080c12bfa3d344f48e0a829b036c0f982470a864d2ca65823c8243)) (q (ReplayFast.packedGroup 6 0x46ba00dc35506ae0c3c3ad88c11032090400e880f00364c4a00ecf35060e0cec11f835506ae0c3c3ad88c11032575c02280150fee0cfc9a58cc705be41f422684c8802b00541de845c802b0084016800d08b210bc120823f007a00c4032801506ae0c3c460833b067e0c1c3ad8057003a0414038851f04a614ec33e85132c2901c625f845c803b00b40108459085e0034120823f007a00c422e8015060e0d541ab88c1061e28fc19d8057067e019400e871f29a6454c0d8851f079e12f402b800d2312139417885131fc90076225880f2696457200ac00d002a007422589b5040607f4102915d136e579489b835b0a76048c39d8de4803b003401880150a9200b4322823f00ca053c38b94d308920d6c00e856f043e533c0d885e702de015c2458a1507ae1d4a00ac02d001a1914120846b00ca00c40d18fbb0d1a01c422587170e3a1724a69835b27ca005400e821f0b665824a674071840607f410289b70246256c02b8649055a3c1a032c031005a086c0e98397117a019438b89b5026100f621a8993021637c42108071273e057440d4031801a5304465844a805b003405580310006234404b8009006a40e4016937f018a2664b0d83470052015c7b18fe71fba3f944aa83cf007a0de43fe847d0fd641a404e92e10e9235340db81011a32176406984bf097a12b40c98d5c813b0314b0d8009006a4dfc4cc9039068e015c1e781c9000612e425b88791dce20048528952805b00c404b8357006a002419188d1000618d4006823f013a00b42a185450b1216342c7823b0eb6090c85286a70d8e11f401a80ab09c204b40c482032282260c04a8453014202a439a80c1190a31c4b068aa68183030403e925516e503060ad80c1162e2bfc5658b090e66037452640c187fe487c66d40a9802225cc3a38c8902b60ffa050c0a1002225cc3a3815b07fe2ecc46a8c80814317643958785116a22cc42e88830cf6227c493860e812b00ac11c9553087239aa016c097006200d404e8d551332036c4688009047e0d541918003015608f489e87f70ff6429406080c3005a004c229802b047203fcaa98e6b009f04d443f402d813a355401880db047a11f4006802d0bc202a42dc402d812e0d5411f8009227a003401888d1006a3cd481c83fb013a35544cc80db047a1fdc23e87fb00064294055804f012a0a740169010812b000c8148ea91fce4294089805706920324595902f0b6205bc6d1404f812e0d5411f8009227a003401888d1006a3cd41ab903907f6044c04e8d551332036c11e87f708fa1fec00190a50182030c19180ab01c600b41a480a90c5216b46d1804f01aa02544d080a0812b05bc04a82291d31035600881ad06e227ec0784095812a05bc16b8ea50c3a3a62027d02b204a00ec80e80d5200d00b6001952500ae0d34364874f0b5a044c6d1802d1d363f747f28fe11f8e37ac7f1804f244100b6089819b05423a646f38fcb1fa205bc027802c81c73f7c75080c900ae066c8068ffd1f9a3da480580d58c3a1252064cfdf0692403c595816f1ed1030e2268983089e18042d784c881831fdc10286d12b563efa04ec23f07f600c404b835511a2000c0e480bb005202f474d8fe71fba16743fe87eb013a06644f3842f08864e7c7ef409d812e0d1cb0d8031207208ec77384bd013902a63308030813b025c1ab80350012015c11f88d10062000c9949339079e429407f961b0dce036c4de4097806a4c9c01880090132189c11f800311a2444c0109525006a0b547a680c1012e0fec705806902de217c4038793013a0a7486b81a91aaa48f414d409d806a4f0406f8d5481330afc1418056812f08fc0629113004200240608f4d1c1605bc0b381b080d3382c16a83af0c7a511a018c0310012068a028c0bd01763a32018c0310da21114028834702990146004804506ae0d54018820300a20b7438c87b104761b441208097047e03146aa94d72cde113c01085710aaa01a204ac16f1d3d01a601089df0886429407f82b52055014601a93450e460d1c6aa890680630024022835506ae00d4018820905b61c8c66e4031839203141fd8009008a0d5476b80350132069c265824106ae080406a8a5729ae08fc0189141264e003404e871d299e137c16588b90c620d242148571089201442298069214a05a45bb80ff12360282028c0c5001a10a40048045006a22e414e83fb264e08fc120845b074e028404a9007205e014481940a19d363f747f3859d1fc2548c7d94095a1e602a41ba87fd100e20843c982f305ea028480d80951f810286028947b05b1027600480451dae00d43d88cdd2cde08ec16e87190aaa4bbc2b84045858a0aa402b400d808a106c022841d00190186163805680530d1c00b400d80c2173c0228419272e2644a31823f06ca42dc21a822507f609046f88e252a4a1e6c0069147005206cc6da804e80c308fc0308057008a106c2e7841d0482518c20c83fb248602169cb8df1086a167440387650b36264c13182f126dd0186022841b0b9e10741208df128c6108420c829d057a206c346823f1be24e5c712859b04650136004842106ae518c02b8085021221b2022d04f009a043411f85cf00c20314a318045085e01c421d899280e3000c08682c3086a37c42ba939f10221fac3b2886f12f6089424682bd2a4a166c02b859f05e24d3a030c0710142) (q (ReplayFast.packedGroup 6 0x544c57f4081802a006c397803d0bf6174c016804d00fe1664305887d0fda02c40109113002608b4011833b23fa2b3caa384ab15a101fe0588021002608b4011873d2ac2444c19d82390102088c56f404d8042004c22785ec807b00b40588021002608b4011873d2ac217b482e803b089e2a6a01dc0212226004c116802306762a541a78aa70d5a006c00a85990e5e00042fc954707b62a743348f39152500b6055801500361cbc0109113002608b4011833b23f20c8c39e95610bda174c0168bb7174e4174356834f0b323c6443f844f021621ec4b685a70db900b601080130bda113c00d8021002608b4011873d2ac2444c19d8015005a2f4c5408bd723de551c59184b517b100b600a801b0e5e0084009822d00461cf4ab085d3005a06ac547402da31a006e0109113002608b4011833b23f20c8c39e9561002a17b42e9801b015607dc1a7802d1766306c39486ad089e2ffca8985ff0f8a1f24085887b06ee1a1436e402d8042004c11680230e7a5584889833b003617b4058803a803700848898013045a008c39e9561067617b4016801b0077113c4b9402d8042444c1918013045a008c39e9561067617b42e98bb317ba092c7638027889e2ffa00dc021002617b400d80d101a6113c636401b841e08b401580212226004c011833b002a17b400d8c4b089e33e42ff80ef0ede1dac420882928c212ac67f401b845a00ac01091130646004c011873d2ac200542f685d300363224394897918fa113c6368f2f097612ac06b80eb18e9006e125801a802b0084009822d0046174c00a84b90e7a444c19d8b19190e55841918d0b049603441c28c190037099c07b87ba802b0084009822d004617b42e984b922260d1c19d844f23c200343958e6b10fa43e400a8afd154a544c56c4015a3c249dc8f98bdf03562ed2006cc8b183a343c4918b1c80030004009800d0bda00542298022802b005431a803b008a09040008013001a54fc11f911304421cf425c801b13de17b42e9802d04620cec1a3803d05ba0a1c52c84b7095615b48dc810b0096433c852822f004e00ac29a8169019602744dd403d9cee206201dc0012226003400e82b7068e0004006801d0002444c19d82410026003411f84b9003617b42e980150c6a00b40858143084a113c92590a5005608e429a81692aa61a1485089bb10fa0efc040401d8026044200dc145001b005431a8001005a003411f801b003a00ec02291131e6a090403f833d249612248d790a513e5006e04b8015005a518c1208df10d1a08fc2108001002612e400d803d00ae0d1c15b924b223e03fc8e68f14807b006c120802d28c608fc00a8635001a0a74026848906ce110444b8084803700540169463048237c431a823f086a0d9411290b7060209a42678f7e802b006c0168f17002a0004009953f003617b421285d322260c8c11f82410972003411880e71b5608b42b5833b2496113c23e840b0b72025401582390a6a1aac3568431110a311a00ac0012226006c01d802d1036122c01e82b9002a00ec016823f04820004009924b223e03fc78a403d805a006c01d881b09160894a318057054200f4781403b8002004c016801d09721cf41109113048208fc18788c100761d6c51f80570b4a4fe4245934b227a0f3c66382df20fa113c0d8918905e212dc243943d1e6203fa00dc02d0036023c050848b1035028600d848b000208fc120801d012e492c04780131d5a40cc07f9031075a4052047c0970002004c011808f0076444a047c01b012e00040098023011e0af4889408f800202840479112814312e4000408f812e0004009823f0bda023c227894e811f0004009800d012e3ca41209031047e008c2f683fb0ba608c4852802b16f23f1480f8ead202a0d1c04785bb0f6e10cc04ed54d20b9025e25b800080ff000439e822122263cd418788c100760cf4262851f027e1144151401b8002006c00e807f012e00562298001005a08fc2628014812f08b403fc07f003600f600e803d012d0076000801d2225025e3138001002612e425584bb047e025c2b5953f0a4a52b452c89eb0cfd025e016800d085a005203fc01b007a0004009802d03463dd400e881b1fd640242f692692a4e0fec90a88070f020004009802d1036008c14e823f205a0494756403d8002004c016848703463ca440d801d860e3cd200dc0010026011400d829d0222121c11f802d001a006c1e7940d0132000400984bb003a0d9479a833d085a029200ec02d001a10b40d8401b8132015c01d801b008a08fc0018001002600742f689ef0ad654fc292822d14b21964255844f22aa19fc85285e72ac200ac11c8081231a417200ec02d001a225c00e403b86763cd200ed525005a0894712843506ca01fc9cb401b890e011200ac3650361000612080010036008401694631be21a3401e881a800308fc01d802d0036008400e822528c6005414e843506ca42dc17c87e922361d8c0008241074e006c010802d099e447a01dc02d0036008400e822528c6005414e803b05f21fa488d8097047e42d204bc12701f63dfa01dc01d00360084016823f06c900c67d881490075005602b801d00360054010802d001a518c11282af0062206a032c0bf1731006e00d801d034600f6010802d002a0034018c487085900760168021002a00348d7401b802a00b4006801b0042) (ReplayFast.packedGroup 6 0x8140e68f2b19ba18bca608245226a0f8427387ca80cf00dc022800d00aa017434d873b06aa03f403082092ac6006c00a824500ce44041748d55088644d2033c055006e0d5400685a300c20824022873b0a960a343d84061801a0174000820111de09e4247405d806e003400080570552017410088ef29a9017602b82a900ba18c4247405d806e0d54006873b00aa015c154850f0036005400082450b46017477e8209006a50f489a405d87e208144778297052a0ba430086be80ab00dc006873b097200549dd89e112b615c402285cd08b611741f385d10386143a020c65900ad00ee1538060806f003400a805500ba108403294d30076010401b8702807702640d1825705f500de02a801500ba10840328001001a00ec2968067006e122c04c4067802a1084a6982450002081c18982fb034615c402f826d085a1cec3d14065813e028a01dc4870075017602a800d23ee01d202ac00d035e008a024c00106f900ee24481a2806f0b0485d8056805b0c5422d400d80360004006802d006e00ec58a8aa5120223f454686b1163a012406581eb01ba2bf402a913706460d2419f805715b2092c02e807d0c562b2413b94bc80bb092c10885fb0e6650cc7a188550a7e509ca5e85950b2e43e42ea806f04f61d5202ac5fb12962bd43588b1d04221ccc00a81f9043e46dc03e8b0f286613b442b853f0f22453408f8a9f00ad01263588b1d0bf61ccc02481f9043e0d5403e943310aa43e407b827124722b62024c6b1163a084489b833f15b203dc42a9464807700dc00d800d005a00ec2fd80d10092487c72440498036003401b803b005a01247a28c15041e248c9028d070ed60cfc0dd40498036003401b803b243e00b201dc02d002a320c5da87330d6202c48f18c8b16921ce43cc8323234e13dc2768c6518fe1ae4464847d06c2137c1f29276806f006c006802d2c3600dc01d804900ba322c6418b490e56478a024c02d2c3600ec10d8137107201546268c8b19060cb435685d9042e48c436c92d918de319463f81f50176012202ac0d1036e36448c68d0680772a9458e803b231a04dc41c8ad8806f02acb0d81a9003600340168037007602bc056805d1916320c4cd899f16921cac2ec82170d4619e402a903510aa500c08c81eb019e1fb438381d3189a0cb418180f905424e0202ec01b00760344032807704264a246c88733206900ee58a8aa5163a024c2ec8cce805b363458c8c8701a200b4b0d8e1b206a00441b08037815607d2016cb1901a200541c28c192c7a0c6c3b58d9301ee359c685400d803600b40068c87070a306458c820f01a2444c19192050ed603dc685898100ae00dc25d8010801b006c016800d0bb212ec01d805d16922ed410681810162319446e844f18dd00de0588077023e46040f5803680bb17ec44f80d1110e49743b98ca1166100ee25d801b005a00342ec82210e7a005455280d9151a00ec44f8981006a221c02b8797023e0cd458786c5034a12ac271898f05d611f423f847b021601fc3618114809b260402b400d802630746c981c7001a004c6458b1d01a2260402b9113064600dc25d8ba0806f083c077876d0f22047c0dc81e9006d00b639e8013003612ec45e802d009a2e846458b1d1a1e092c03b8213085500b639e88bd09762c640088c870742342c109824b005a26c46b7402d8e7a22f46858c87049612ec1d08221002600542278067231200b475d404da2260d1c02b873d117a12ec28c801b002a00042ec802d00ba00ec55280771d3604cc4d980b51e72319463b844f0fca31ba01dd18d15b201dc1099288803700ac00d8013047212e439e803b117a33cc8c68c5c8077006c25c8ae9002608e407f802b17d647340c0820f11ba134468b402da2261cf425d8347117a009200dc02d00361cec45e956300ae47dc10d961b01fe005400084c1004a0df401d81d1009a00f4a608dff049e19c4486404da3ee0054ab180572c3603fc000873b117a1304012837d0076074410d927f0212143c45c87b312920b2c79c867326421a8477b842f0171009602b846926ea00ec9e083ce803700b402686530c6a0094036802b010a03d422e845b047200ac00d889f15861dda042c23900560cdc4ea8be71752085c944404d804a00b412293bb002a256c39d86a50cda01340429581091201642b8819508b5021600a80ff00fe4404040c4c126e901fe02b89590075013600a84c2807b21b4a31403b85c23fa2012c02d0002091c00a8593000607c40d7823900560c8c07a85fb0076009400d403b847203fc01582b50db634ac5f291cf15c500960128612805b00b4b0d802d002a359c0b4402d80562ba469a8217047203fc22a802d004601b49448c5c805b2ba401585932afe13ac6978c5d05d646341af8cf280470004123401b8056463467786b117a5005601080130bda113c0108013045a008c39e956122260cec01d8239002a2a0c56f8a9704462b3200ac01b045a00ecaa980150e5e174c307822d005a0084009953f002a1a049bc8001007900ee016801b004208b4009953f002a1a049bc85d30002166401d860d007b221c3b986fd01d900ee01e803b153500f600d80150b3200b4397802122260c8c2e985fb009e182a016c01500361cbc0109113002608b4011833b0ba600b4058803d0bf6013403f85990c1621f487c808115b6)))) (q (q (ReplayFast.packedGroup 6 0x2a540a0845300ba310a037c06f00ca313403580051892313c6258a950b320504058839b1e3101be0328c4d00d600146248c4f18962a5427d8c43089e31142fc80d324b901ae0328c4d00260014624406981120032033c1ef01ca05ca032c68100c1018e0228c8a80c30124006405980c6016402b961b000a321c5a48bb5023e003405881b509ee31940db844d24ed01660098058800f015c08f82f1009500160318045000a1cc40058bb70162001c5a591e30087012411c4007800a0114031800b176e02c464489a3134e085caaf81b70e1a216442b885b03d607bc06680cf00da001c420889d0f22220c2588c790cce06f424c84bf05fe1664a8888f700720e1c30685f50abe43dc1974005800a018402b400580c60a7400282f12c36010c08f804b802e3d8a021c2f1176606fc025400580c6001402180bf163d010e39c961b0f32124c5d98323174e0004aaf885910aa22743f68043175e146401088c9025218d40398ba48087064435992810606010c5d24005853a018c00280650f320c8c39880b100ce334c63e406789261e6419180670002146401091a709da04a461b8939097e315a033cc4b010e311a032c7390352146401088c900e212a400b84bf08fa121c2bc805f25464502002c1a9053a1ce403182170a3200845a381b1016600041988d67234e2ce4276818b16861ae417588c92bde12a48d4800300ca26cc59b810b04ee4a8ca6b905b20b23af4002904080cb1eb41f5886a80c700045528045154e018c28c8021001629ec10880571546012454b905305e20bb403e8a9302521e62031c045154e018628c805980422a7a022c04500162a8c3588a7a808b002c18d8bb517660114025c0491751011639687448077113c62940258e5e1ca464440198792006401295ad077212242b482450416116c670847b07bd006600184890346009402280192ba250ec00988d1091215a4292841310ea224a00cc013004a16ac2c080030912068c5f88569294256b4ae8804511a2090410580190a4a224c18586c71f0600ec1bf883e8077011418b827909c10096001834303e201e200bc04b004a005c0af8183091212ec09d8061004246bc22d83e9087e000401d404b804a07fc00b4025897e005e0248016803b1a040064017802e002c0bb8022802f015c12284890006012c00980090972088439e835b003a0f44ad6800d002e147c09584ab04a6476440d91350049012e02b804b035e01641e895d080b306bc001883d2232238a025c00300ae0f4400680170d02147cad695d10992094c88c9423007900ee097806a807300ec09e803b074e444c22d821f131a061c1ad871722260e9c025844b08ba00e420c841d02720f2a025c21f02a60e9c25891d88077087c1ad8717074e444c3cc8059030e41dc0a893c3009650f42a28ee7052e00ea025c98d074e112c22e80390832107402583ca80b30e9c889845b074e016410f835b0e2e444c09d812f06d600e4000806a80b30e9c004911300420162030c0210059017e010832680bb1cac2eb84fb02c1016e00a83d8807b00540228009007901560c68a8e807f2a0490f8ba6805f083c106807c80532cbc03e921f1659002e0058017002a108410d90c8802f000419e8017009200343409173049e055cad6850a802f005c1a38057067a0d5c005821b002a0004a3186a1007a206c4a482af085e089409b8a4124fe38c4165853d00520e9c1e98391048e0f0c4c940298002003423486812942091a012c6390471005e001833d068e002c00a8001048e0f4c04681f50049002e01a88d1002a4c9c014801700160d1c02d803f00d1005e1228054801700a41d3800d0d022344b0d805501be005c0a685dd1fba3f9c773817d0752002c7ef40298052000402a85bd03cd00a601a932711a2005401782d500523f72017c0bd00b600240d480150002015406f80170b7a091401785dd1ec63d2c1b9405b80020d1c72d911300aa1c5c76785bd00f6022a02ac00900020df48ed814c80930f4c1e88022808709d474740378692015a00dcb170bb22c4a006c055006e01240218009001a12e400d8015048a44d402cc45b0d16117202ac01b00860024024803700aa00549cb800d0e761a947128df12bd226ba02ac0150006389402f8614806f010c245800d097200dc39d80150d4a19b433780490ae245140218009235e117201bc0490086002401b800d0e7612e400a869b027e029c30d40518676015a024c4890087014401b8355001a1cec02a8043008a143c1838827119601e48b140438086012202ac04300a200dc1aa800d00020df446884c10972005421a946306ca089440d810303620abc20c805705f2209cab187e30fd22644410911b1656049431d4043806e0d54006805109821cec00d801500020914021816d276e0eec2ee940b0a5a19b402d80590efa0c34079861500890146028805d00aa00dc006873b0d32019409f405180c201740068055010200dc00684b9002a0144016802f8bba018c0174051801a194c00184b9006e006c00a861508ba145c01a805106990186006865900a901760248055801a0174ab1803706760d5402a801b002a0004022806100ce3ce44778673051209147c0820500de3bc489a406f801a12e4062845b130618041f8406780c200dc022800d00ba0cec02a83550e76006c00a827900ce) (ReplayFast.packedGroup 6 0x3434095ad004a006c01c807d001201440208ad716361f545454009843e01ac004817b198e1082020c681006e01440378053231a1ac401f403980920034340800b0b2600140b284c9223200e458d8a8b158e13e40e04039842a059400680210bf6544402080ff1fd1006e0108b13162e006c5448337231a3fe40288ad4804b00344ca8681000a00440308029008a4f1c1a2802500561d4c05592f70072215419180510fda2f74960805f18190116006868100ca00e45f34037806e1ce40228a3d00e5019601b80e100a2026a030c0d100220034030921f0e6240d4015406197ce47bc609401f8042007c0b2821f00920004005802300ea05f4030890d0842518c03386a100ba00c416682f30fc61f3c140847d1efd01860c1800b00ea014404c842100c2063a00fc0050042007c00080490016091c006940b00ea075c021802905de01045638011179d00a603e8011005101062fd800d02b60bbc020951123de2b12021c64528c601441274041801a0bbc4b1921f157d007e0218247003e122c39d802112b6290c3529339033a19b425e807a803f010439d8a57003e0192021c3d300fe1224021407f87a64dd402080658e76256c352866d00c9010e021845c806700cc7fb83a91fdd01ee22e845b28b609fa035c0030345001e14e800680af0a740354017853a005a025c29d0095010e0218056803b0a7400e4079853a01fa039c25100ad01a614e850e80cb440402b4063853a4452030c28b00ad017615c805680b7043c35440599d5a1b4c753404f80ee2c6a022d137245653da021c45b00424a340bf8179048a10b41f3802128ba122c42185eb211900f639785fb28cd00460248010807703dc3b540118162008410781a9001a001434080d1007648143b7876b0f0e43e407b803d00861e64022842104924434015801123da20ec03b8ce303ae3b32022c799000206a406d93f506f9010e001800107e6091c03a834900ae00041238355067e0034340802108b60dbc0858df105da334474781d6807b02c401d81a9004228f439c857b0692015c02185a50a1e00f2021ca3d264e00f639c857b0de60d2435a8057007a38c402d8298807700344ca800501a202c41079205008601143b5877301ee221c01d955108b611748d88d8f066e02c40d4814716ce3602022c005005603fc90340438162001406891ed001900ee06881211a0900963208004803b087c00b9076800b007425b8004803b0074002800b007600140098042803b0034002801d1302015c0098045004a18e402c4025803a00140098045009e009402c404f800a0074022844f001612ac0278aa3152e2a740418a9a809f001400e80451302015c027811f176606fc5d4402582ca001400e898100ae00d471080250e22013c54c4025800a00744c080570666011400980250dc62ecc5d48599096501666448239037e2a9a027c213003a00140098001001a0094a5c804526a6013c62a8f391869013e002801d008a00040df8c3b1e7231d2022c2f1009900160328061003a2a84640800506460cf419f8bb1190a083c0588f2511ba017463d8c6b23623182002c04f003a00d45508021008a2ec40588f3f06620cdc02b806503be0012027c01d190200842ec80651ace0012022c01d006a483a002cc85000a018a00ec01d009e586c022912f0f3201640ab806b009201a2035c05700023a3c0aa81a10c120fcc02dcd5500b501a6027801300d60074022805900c2320462c8c830b32586c3cc8157225e015c61c82ed04ee042c6aa80db052612c482d8019048a4c7ca154061800a018202cc0010d0201a2022c013002a2d142618044809f002c02c801d009e01f45a38b451696473c58f404f80b20004027800d0112018c641404f80b201ac3408005190a2a846408bb1065a02c42ec84bf18b216640278f1880df087c00a80011d1e05548e0890d0e2a0d6c1a682b902b20adc45d954910e60124a318067903637c4346800c80b3002c00e803b008712ec5a5403b897601f45a381b1163e00bc05888dd089e2cfa00ec03b00ca01646458aa71912007461f84d50085007602c803b00d600740328c8b190a2a9c39e80672ac22edc058818b22260c8c00a80010426269c644834f1e7231e40a5804918be166403b942d03b20e7c8c08c7107120e1c066811d0236113c11a8c67018a176c78e406780b200ec00e8c852226002c1a64059803a01940098c83154205940008049033e024200ec04902ca0074022c00500b2018a01dc04500ca00ec550821300d60cb403785d90e561ab4641800b176202c402e88dd18c231ac2268c5900ce01c43c2406f990201160328044807701ac25c803b1546321c109872900de318c05a85df25e2002c5d9406f889e31b48278aa308a600ac3f284ab18e900ee03085d900d605040b284b70956002c03780730426019c5d4905d11f2237401d406784261cac356859900ee1834440888710fa21fc3c388150ee61fb443d83b3194203b498881eb00ce214c1814073953a29ec54b9547005e2a6c2278a99016e18b2037c4ab096e1cac0a086ad0dba01bc458889d00e62a7447b8a9680e71cac0a086ad0dba22cc441807111f24b8c01dc03b18a101c64598883116222742cc88f280df05043c2804911661c845d4406b80d6002c5d3406b80de31040328c4d00d600146248c4f1896)) (q (ReplayFast.packedGroup 5 0x1f41788007151e0db454186390b321a42007c00b0006005c0068681000a002400780110032006c03e821f0f32124c0ab8057003e00844c6806300460094566915f15a900962a6800280472b148af8abe8043002c00a807528c5007e005800d00062a0c544803f127229fa00dc00b0012003c0088019001a000c0ad80071506414c5444019801a1a04002800900060bc4176807d0f32124c0ab8057158a2afc8af8a7e8023002c006800504722c5c8af8054801f00542ec8fe90bb2002c006800900060bc4176807d001e007456286b114fd003e006800305da002c00b80150002091403a80791f5e3dcc8178487200e00b426990128013012400484bb001e0024009800b001a000c0088c1b000e2e7a008c239000a034400695510036221c01789aa801f002425d80090026002c0019113045600d40068015002200ac08382f100ee001c025800f003e3cec388401180060024009800b222608ac01a80150bb2004400c8b2501623c5200cc003001a18e4002859902ea00f2008c5d90006003400a82f11fd10026005800d0d020014068800300220184014800902d61e64249815700ae00646098bcf23da0bb41ac40198022002c0068005243e2f9c5ed81852aa10026005800500c200a4008800d0006002460982170a5228a4036801d179d0026001800d0c721ca419980110016001490f85d917ce01c401e87050f09000e00484bb009200140048013000608e40108019009e041a00cc013009a08e4013800d2226038400d806d002608e425c8023003256b48b98024804f2dcc03b8ada804b0054009824b1f863edc2ed83ab1b32248c3fa40218012004c0248003000a444c070804d0972008458d8d0d1836034401d80e8804308e40068001000a17ec2cc801b005e008412295ad1d2a45cc74b824b04d6231456d4021802a000412385dd2816093c6f8401b8bf62a3c59980d11285000e00080050012444c070804d000601b41be806d009212e400980232b5a45cc00d80210056041c03b897315ae05c42278af2804301240118593001a1ca400a83530bf617647f49033018e1a1443e82730d9a40aa00dc0150036092c7e180ff06da01dc0d6401b95022c8c03b8bd28007000c024801500020024889804d003601741be80470bba093c02180310d420b3400a847d1322101c7bf401f951612ac60287e5004d000e024801500020024889804d0036000c245805d090e0df402395250bba093c021805b272e089473e80308037005400f82450035007e024801500020024889804d048e1774a05824f00ce010a00dc0591d550026010801f0006090401b82450032164c002800b0092) (q (ReplayFast.packedGroup 2 0x6006800f0d0200140048003002e002c545800700fa087c00094a316361e64249815715ae008402b898d158e018c0124001843e000c00b8153001e00240058a8b066200ac006801500020bb45638f39003a3a3c8e08505048a01d438a803300d21854033400f801a0024001800b001e004c88983230976) (ReplayFast.packedGroup 0 0x1240048003001a003c0008b13001612ec545800700f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34329 : (runProg 6 (evenMask 217) (s34329,get4 s34329 0) p34329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 17] [30] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h18 h22 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R (R Z7251 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4556,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,Z5170,Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3828,(R Z7708 u110 110),(R u84 Z175 84)⟩,⟨Z1259,(R Z4756 u72 72),Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R (R Z5503 u87 87) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3071,Z6728,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4043 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R Z4889 u72 72),Z1468,Z1468⟩,⟨(R Z2371 u42 42),Z5698,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4332 u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1761,Z5025,Z1761,Z1761⟩,⟨(R u113 Z2622 113),(R Z5863 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z7107 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R (R (R Z7279 u18 18) u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4620,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1957,(R Z5419 u87 87),Z1957,Z1957⟩,⟨(R u113 Z2940 113),Z6292,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,Z7767,(R u65 Z233 65)⟩,⟨Z1291,(R (R Z4809 u72 72) u87 87),Z1291,Z1291⟩,⟨(R u108 Z2219 108),Z5530,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),(R (R Z6755 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,⟨(R Z1499 u95 95),Z4907,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2478 u40 40),Z5766,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),Z6933,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4364 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,Z5056,Z1814,Z1814⟩,⟨Z2681,(R (R Z5964 u18 18) u82 82),Z2681,Z2681⟩,⟨Z3464,Z7170,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7320 u92 92),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4704,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5444 u87 87),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2989 u42 42),Z6563,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4832 u72 72),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5578 u120 120),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6820 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4134,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1532,(R Z4960 u87 87),Z1532,Z1532⟩,⟨(R u113 Z2529 113),Z5792,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6992,Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z4409 u120 120),Z696,Z696⟩,⟨(R u104 Z1851 104),Z5110,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3533,(R (R Z7199 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7643 u92 92),(R u65 Z126 65)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R Z4736 u72 72) u87 87),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2096,(R Z5477 u87 87),Z2096,Z2096⟩,⟨(R u106 Z3011 106),Z6663,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4004 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4862 u72 72),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2343 u110 110),Z5646,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3201,Z6857,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4988 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z5825 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R (R Z7040 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1896,Z5148,Z1896,Z1896⟩,⟨Z2774,(R (R Z6171 u18 18) u82 82),Z2774,Z2774⟩,⟨Z3579,(R (R (R Z7230 u18 18) u82 82) u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R (R Z7256 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4578 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1941,Z5182,Z1941,Z1941⟩,⟨(R Z2880 u40 40),(R (R Z6227 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u84 Z187 84),Z3832,Z7730,(R u84 Z187 84)⟩,⟨Z1265,(R Z4764 u72 72),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5507 u87 87) u120 120),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3082,Z6737,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),(R Z4047 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R Z4893 u72 72),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4340 u87 87),Z618,Z618⟩,⟨Z1774,Z5031,Z1774,Z1774⟩,⟨(R u113 Z2633 113),(R Z5867 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z7124 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4640 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1966 104),(R Z5425 u87 87),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2952 113),(R Z6456 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z3868,(R Z7791 u110 110),Z244⟩,⟨Z1298,(R Z4813 u72 72),Z1298,Z1298⟩,⟨Z2241,Z5547,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4100,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,Z4915,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z5778,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z6960,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R Z4368 u87 87),Z671,Z671⟩,⟨Z1821,(R Z5092 u87 87),Z1821,Z1821⟩,⟨(R u84 Z2693 84),Z6007,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3500,(R (R Z7178 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7414,(R u65 Z70 65)⟩,⟨Z1023,(R Z4712 u120 120),Z1023,Z1023⟩,⟨Z2022,(R Z5450 u87 87),Z2022,Z2022⟩,⟨(R u106 Z2994 106),Z6580,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3970,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4836 u72 72),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u108 Z2293 108),Z5583,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3177,Z6836,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1539 96),(R Z4964 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2533 113),Z5806,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,Z6999,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4418,Z705,Z705⟩,⟨(R u104 Z1856 104),Z5114,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),Z6091,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R (R Z7216 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7650 u92 92),(R u65 Z130 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4741 u72 72),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R Z2107 u42 42),(R Z5483 u87 87),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6695 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4016 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1393 u95 95),(R Z4866 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,Z5663,Z2350,Z2350⟩,⟨Z3212,(R Z6878 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z568,(R Z4180 u120 120),Z568,Z568⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5832 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R (R Z7044 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),Z4478,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,(R Z5154 u120 120),Z1901,Z1901⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6184 u18 18) u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3586,(R (R (R Z7236 u18 18) u82 82) u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R Z7262 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4600,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1946 u40 40),Z5186,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6248 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,Z7739,(R u1 Z201 1)⟩,⟨Z1274,(R (R Z4799 u72 72) u87 87),Z1274,Z1274⟩,⟨Z2189,Z5517,Z2189,Z2189⟩,⟨Z3093,Z6745,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R Z4062 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1483,(R Z4897 u72 72),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5756,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4352 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,Z5047,Z1788,Z1788⟩,⟨Z2645,Z5871,Z2645,Z2645⟩,⟨Z3452,Z7134,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R (R Z7291 u18 18) u82 82),Z35⟩,⟨Z917,(R Z4682 u120 120),Z917,Z917⟩,⟨Z1989,(R Z5429 u87 87),Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z6480 u92 92) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,Z7795,(R u22 Z261 22)⟩,⟨Z1307,(R Z4818 u72 72),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5555,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3138 63),Z6780,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4110 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u22 Z1517 22),Z4919,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2515 49),Z5782,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z6972 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,Z4376,Z688,Z688⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5098 u87 87),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6019,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7189 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,Z7450,(R u1 Z90 1)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4720,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u104 Z2061 104),(R Z5464 u87 87),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3002,Z6595,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z3980 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1349,(R Z4843 u72 72),Z1349,Z1349⟩,⟨Z2303,Z5588,Z2303,Z2303⟩,⟨Z3189,Z6845,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z539 79),Z4152,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4970,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5810,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z7008,Z3326,Z3326⟩⟩,⟨⟨Z714,Z4430,Z714,Z714⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5125,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2750,Z6107,Z2750,Z2750⟩,⟨Z3555,(R (R Z7221 u18 18) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z148,Z3794,(R (R Z7683 u92 92) u110 110),Z148⟩,⟨(R Z1153 u24 24),(R Z4746 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2113 106),(R Z5487 u87 87),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R (R Z6714 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4030 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1410,(R Z4872 u72 72),Z1410,Z1410⟩,⟨Z2357,(R Z5669 u120 120),Z2357,Z2357⟩,⟨Z3221,Z6882,Z3221,Z3221⟩⟩,⟨⟨Z582,Z4188,Z582,Z582⟩,⟨(R Z1733 u42 42),Z5000,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2593 u82 82),(R Z5836 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,(R (R Z7050 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,Z5160,Z1918,Z1918⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6196 u18 18) u82 82),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3594,(R (R Z7240 u18 18) u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4610 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1951 104),(R Z5190 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2921 49),(R Z6279 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R Z7763 u110 110),(R u65 Z225 65)⟩,⟨Z1286,(R (R Z4804 u72 72) u87 87),Z1286,Z1286⟩,⟨(R Z2212 u44 44),Z5524,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R (R Z6751 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,⟨(R Z1494 u95 95),(R (R Z4901 u72 72) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2454,Z5760,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6917,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4360 u87 87) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5052,Z1808,Z1808⟩,⟨Z2664,Z5930,Z2664,Z2664⟩,⟨Z3458,(R Z7148 u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7296,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),Z4696,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2002 u40 40),(R Z5439 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,Z6548,Z2978,Z2978⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1321,(R (R Z4823 u72 72) u120 120),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5563 u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3153 127),Z6790,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,⟨(R Z1523 u32 32),(R Z4954 u87 87),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2525 113),(R Z5786 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6979 u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z692,Z4400,Z692,Z692⟩,⟨Z1847,Z5103,Z1847,Z1847⟩,⟨(R u49 Z2718 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3525,(R (R Z7193 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7568 u92 92),(R u65 Z115 65)⟩,⟨(R u22 Z1084 22),(R Z4728 u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5469 u87 87),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u106 Z3007 106),(R Z6615 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3996 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1366,(R Z4847 u72 72),Z1366,Z1366⟩,⟨Z2319,Z5626,Z2319,Z2319⟩,⟨Z3197,Z6850,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z4975,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2542 49),(R Z5814 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3333,Z7034,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u110 110),Z4456,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1879,Z5132,Z1879,Z1879⟩,⟨(R u22 Z2768 22),Z6139,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3566,(R (R Z7226 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3810,(R Z7693 u110 110),(R Z162 u20 20)⟩,⟨Z1239,(R Z4750 u72 72),Z1239,Z1239⟩,⟨Z2135,(R Z5498 u87 87),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6720,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4038 u72 72) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z4879 u72 72),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2364,(R Z5684 u120 120),Z2364,Z2364⟩,⟨(R Z3227 u110 110),Z6893,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z593,(R Z4320 u87 87),Z593,Z593⟩,⟨(R Z1737 u42 42),Z5017,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2607 49),(R Z5857 u120 120),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R Z4504 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5164,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z6204 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R (R Z7246 u18 18) u82 82),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4568,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,Z5171,Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3829,(R Z7719 u110 110),(R u84 Z177 84)⟩,⟨Z1260,(R Z4758 u72 72),Z1260,Z1260⟩,⟨(R u106 Z2171 106),(R Z5504 u87 87),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3073,Z6729,Z3073,Z3073⟩⟩,⟨⟨Z429,(R Z4044 u72 72),Z429,Z429⟩,⟨Z1470,(R Z4890 u72 72),Z1470,Z1470⟩,⟨(R Z2373 u42 42),(R Z5699 u120 120),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4334 u87 87),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1765,(R Z5026 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z5864,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z7119,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R (R Z7280 u18 18) u82 82),(R u65 Z27 65)⟩,⟨Z811,Z4628,Z811,Z811⟩,⟨Z1960,(R Z5421 u87 87),Z1960,Z1960⟩,⟨(R u113 Z2943 113),(R Z6303 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,Z7768,(R u65 Z237 65)⟩,⟨Z1292,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1292,Z1292⟩,⟨(R u108 Z2223 108),Z5531,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),(R (R Z6756 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z481 u42 42),Z4088,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1500,Z4909,Z1500,Z1500⟩,⟨(R (R Z2479 u40 40) u44 44),Z5774,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R Z6934 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4365 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,(R Z5088 u87 87),Z1815,Z1815⟩,⟨(R u84 Z2682 84),Z5980,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,(R (R Z7173 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R Z7411 u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),Z4706,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2010 104),(R Z5445 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2990 u42 42),Z6568,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3885,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1337 u92 92),(R Z4833 u72 72),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2285 108),Z5580,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3165 127),(R Z6826 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4136,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1533,(R Z4961 u87 87),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z5802,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z6993,Z3319,Z3319⟩⟩,⟨⟨Z697,(R Z4410 u120 120),Z697,Z697⟩,⟨(R u108 Z1852 108),Z5111,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2732 113),Z6071,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R (R Z7200 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7644 u92 92),(R u65 Z127 65)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z4737 u72 72),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2102,(R (R Z5478 u87 87) u120 120),Z2102,Z2102⟩,⟨Z3013,Z6667,Z3013,Z3013⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4010 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4863 u72 72),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2344 u110 110),(R Z5647 u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3203,Z6860,Z3203,Z3203⟩⟩,⟨⟨Z562,Z4174,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z5827,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R (R Z7041 u18 18) u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,Z5151,Z1897,Z1897⟩,⟨Z2787,(R (R Z6172 u18 18) u82 82),Z2787,Z2787⟩,⟨Z3581,(R (R (R Z7232 u18 18) u82 82) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R (R Z7257 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z758,(R Z4580 u120 120),Z758,Z758⟩,⟨Z1942,Z5183,Z1942,Z1942⟩,⟨(R Z2881 u24 24),(R (R Z6228 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z189 u72 72),Z3837,Z7731,(R Z189 u72 72)⟩,⟨Z1267,(R (R Z4765 u72 72) u120 120),Z1267,Z1267⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5508 u87 87),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3084,Z6738,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),(R Z4048 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R Z4894 u72 72),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5705 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4346 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R Z5033 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z5868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z7128,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R (R (R Z7288 u18 18) u82 82) u110 110),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1969,(R Z5426 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2953 113),(R Z6460 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z3873,(R Z7792 u110 110),Z247⟩,⟨Z1300,(R Z4814 u72 72),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5548 u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4104,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u22 Z1508 22),Z4916,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2510 49),Z5779,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z6969,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,Z4370,Z678,Z678⟩,⟨Z1822,(R Z5093 u87 87),Z1822,Z1822⟩,⟨(R Z2694 u120 120),Z6008,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3503,(R (R Z7182 u18 18) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3742,(R Z7419 u110 110),(R Z87 u82 82)⟩,⟨(R u22 Z1025 22),Z4714,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2029,(R (R Z5451 u87 87) u120 120),Z2029,Z2029⟩,⟨Z2995,(R Z6587 u110 110),Z2995,Z2995⟩⟩,⟨⟨Z300,(R Z3974 u72 72),Z300,Z300⟩,⟨Z1341,(R Z4837 u72 72),Z1341,Z1341⟩,⟨Z2295,(R Z5584 u120 120),Z2295,Z2295⟩,⟨Z3182,Z6837,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z519 15),Z4144,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1542 96),(R Z4965 u87 87),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2534 113),Z5807,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7000,Z3323,Z3323⟩⟩,⟨⟨Z708,Z4420,Z708,Z708⟩,⟨(R u104 Z1857 104),Z5118,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),Z6095,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R (R Z7217 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7657 u92 92),Z139⟩,⟨Z1141,(R Z4742 u72 72),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z5484 u87 87),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6700 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4018 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1397,(R Z4867 u72 72),Z1397,Z1397⟩,⟨Z2351,Z5666,Z2351,Z2351⟩,⟨Z3214,(R Z6879 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z573,Z4182,Z573,Z573⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4997,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z5833,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z7045 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),Z4480,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z5155,Z1905,Z1905⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R (R Z6185 u18 18) u82 82) u92 92),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3587,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R (R Z7263 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4601,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1947 u40 40),(R Z5187 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6264,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,Z7740,(R u1 Z212 1)⟩,⟨Z1282,(R (R Z4800 u72 72) u87 87),Z1282,Z1282⟩,⟨Z2203,(R Z5518 u120 120),Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z6746,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4063 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R (R Z4898 u72 72) u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5757,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z643,(R Z4354 u87 87),Z643,Z643⟩,⟨Z1789,(R Z5048 u120 120),Z1789,Z1789⟩,⟨Z2647,(R Z5872 u120 120),Z2647,Z2647⟩,⟨Z3454,Z7135,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R (R Z7292 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4684 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,(R Z5430 u87 87),Z1990,Z1990⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨Z262,Z3877,(R Z7813 u110 110),Z262⟩,⟨(R Z1312 u18 18),(R Z4820 u72 72),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u108 Z2273 108),(R Z5556 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3140 63),Z6783,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4111 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u22 Z1518 22),Z4920,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2518 49),(R Z5783 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z6973 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5099 u87 87) u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),Z6031,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3519,(R (R (R Z7190 u18 18) u82 82) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7457 u110 110),(R u1 Z91 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4722 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u104 Z2067 104),(R Z5465 u87 87),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u106 Z3003 106),Z6600,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3990 u72 72) u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z4844 u72 72),Z1355,Z1355⟩,⟨Z2304,(R Z5595 u120 120),Z2304,Z2304⟩,⟨Z3194,Z6846,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z543 79),Z4154,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4971,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5811 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z7012 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z718,Z4432,Z718,Z718⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5128,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2753,Z6125,Z2753,Z2753⟩,⟨Z3559,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R Z7685 u92 92),Z152⟩,⟨(R Z1154 u24 24),(R Z4747 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5495 u87 87),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),Z6715,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4032 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z4873 u72 72) u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2358,Z5670,Z2358,Z2358⟩,⟨(R Z3224 u110 110),Z6883,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4314 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1734 u42 42),Z5001,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,Z5837,Z2594,Z2594⟩,⟨Z3397,(R (R Z7051 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z738 15),Z4498,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1919,Z5161,Z1919,Z1919⟩,⟨Z2806,(R (R Z6199 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3595,(R (R Z7242 u18 18) u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R Z7269 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4612 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z1953 104),(R Z5191 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2930 49),(R Z6280 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z7764 u110 110),(R u65 Z226 65)⟩,⟨Z1287,(R (R Z4805 u72 72) u87 87),Z1287,Z1287⟩,⟨(R Z2214 u44 44),Z5527,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,⟨(R Z1495 u95 95),(R (R Z4902 u72 72) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5762,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6921,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4361 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5053,Z1809,Z1809⟩,⟨Z2668,Z5955,Z2668,Z2668⟩,⟨Z3460,Z7150,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7297,(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R Z4698 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2004 104),(R (R Z5440 u87 87) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2986 u42 42),(R Z6555 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z282,Z3881,Z282,Z282⟩,⟨Z1324,(R Z4824 u72 72),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5565,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3154 127),Z6791,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4120,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u96 Z1527 96),(R Z4956 u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2526 113),(R Z5787 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6980 u92 92),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z693,Z4404,Z693,Z693⟩,⟨Z1848,Z5105,Z1848,Z1848⟩,⟨(R u49 Z2719 49),Z6043,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R (R Z7194 u18 18) u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7575 u92 92),(R u65 Z116 65)⟩,⟨(R u22 Z1085 22),Z4730,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5470 u87 87) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u106 Z3008 106),(R Z6616 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3998 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1381,(R Z4848 u72 72),Z1381,Z1381⟩,⟨Z2321,Z5639,Z2321,Z2321⟩,⟨Z3198,(R Z6852 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),Z4166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z4976 u120 120),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2543 49),(R Z5815 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,Z7036,Z3335,Z3335⟩⟩,⟨⟨(R Z722 u110 110),(R Z4458 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1892,Z5134,Z1892,Z1892⟩,⟨(R u22 Z2769 22),(R Z6155 u110 110),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3572,(R (R (R Z7227 u18 18) u82 82) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,Z7694,(R Z164 u20 20)⟩,⟨Z1242,(R (R Z4753 u72 72) u87 87),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5499 u87 87),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3062 127),Z6721,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4040 u72 72) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R Z4880 u72 72) u120 120),Z1447,Z1447⟩,⟨Z2368,Z5685,Z2368,Z2368⟩,⟨(R Z3228 u110 110),(R Z6897 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4322 u87 87),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u106 Z1749 106),(R Z5018 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2609 49),Z5859,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3413,(R Z7078 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),Z4506,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,Z5167,Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R (R Z6209 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R (R Z7247 u18 18) u82 82),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R (R Z7254 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4572,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R Z5180 u120 120),Z1933,Z1933⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6223 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z3830,Z7720,(R u84 Z181 84)⟩,⟨Z1262,(R Z4759 u72 72),Z1262,Z1262⟩,⟨(R u106 Z2172 106),(R Z5505 u87 87),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3075,Z6730,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z434 65),(R Z4045 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R Z4891 u72 72) u120 120),Z1471,Z1471⟩,⟨(R Z2374 u42 42),(R Z5702 u120 120),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3237 63),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4336 u87 87),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1770,Z5027,Z1770,Z1770⟩,⟨(R u113 Z2624 113),Z5865,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z7120,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z7281 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1962 104),(R Z5422 u87 87),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2946 113),Z6412,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7773,(R u65 Z238 65)⟩,⟨Z1294,(R (R Z4811 u72 72) u87 87),Z1294,Z1294⟩,⟨(R u108 Z2224 108),Z5543,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u92 92),(R (R Z6758 u18 18) u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z482 u42 42),Z4092,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u22 Z1505 22),Z4911,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5775,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6935,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4366 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z5089 u87 87),Z1817,Z1817⟩,⟨(R u84 Z2683 84),Z5991,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3467,(R (R Z7175 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7412,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4708,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2013 104),(R Z5446 u87 87),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2991 u42 42),Z6572,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3886,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4834 u72 72),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u108 Z2286 108),(R Z5581 u120 120),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3166 127),Z6833,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,⟨Z1536,(R Z4962 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z5803,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6997 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4411 u120 120),Z702,Z702⟩,⟨(R u108 Z1853 108),(R Z5112 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2733 113),Z6079,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,(R (R Z7201 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R (R Z7648 u92 92) u110 110),(R u65 Z128 65)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z4738 u72 72),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R Z2104 u42 42),(R Z5479 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨Z354,(R Z4012 u72 72),Z354,Z354⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4864 u72 72),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2345 u110 110),Z5649,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3208,(R Z6870 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z565,Z4176,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4993,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z5828,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R (R Z7042 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z729 15),Z4474,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1899,Z5152,Z1899,Z1899⟩,⟨Z2796,(R (R Z6176 u18 18) u82 82),Z2796,Z2796⟩,⟨Z3582,(R (R (R (R Z7234 u18 18) u82 82) u92 92) u110 110),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R (R Z7259 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4584,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z5184 u120 120),Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6231 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3842,Z7733,Z194⟩,⟨Z1268,(R Z4766 u72 72),Z1268,Z1268⟩,⟨(R u106 Z2182 106),Z5509,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,Z6739,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,(R (R Z4895 u72 72) u120 120),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5706 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4348 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R Z5044 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R Z5869 u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,Z7129,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R (R Z7289 u18 18) u82 82) u110 110),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4676,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1975 u110 110),(R Z5427 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2955 113),(R Z6472 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3874,(R Z7793 u110 110),(R u22 Z250 22)⟩,⟨Z1301,(R Z4816 u72 72),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5550,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,⟨(R u22 Z1509 22),Z4917,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2511 49),(R Z5780 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6970,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z684,Z4372,Z684,Z684⟩,⟨Z1828,(R Z5094 u87 87),Z1828,Z1828⟩,⟨Z2700,(R Z6015 u110 110),Z2700,Z2700⟩,⟨Z3505,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z7444,Z88⟩,⟨Z1049,Z4716,Z1049,Z1049⟩,⟨(R u104 Z2057 104),(R Z5452 u87 87),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z2997 106),(R Z6588 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3976 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1343,(R Z4839 u72 72),Z1343,Z1343⟩,⟨Z2300,(R Z5585 u120 120),Z2300,Z2300⟩,⟨Z3183,Z6838,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z525 15),Z4149,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1551 u86 86),Z4967,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2535 113),(R Z5808 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7006,Z3324,Z3324⟩⟩,⟨⟨Z709,Z4422,Z709,Z709⟩,⟨(R u108 Z1858 108),Z5123,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2744 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R (R Z7218 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7663 u92 92) u110 110),Z141⟩,⟨(R Z1150 u24 24),(R Z4743 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2110 106),(R (R Z5485 u87 87) u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),Z6703,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4020 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,(R Z4870 u72 72),Z1398,Z1398⟩,⟨Z2352,Z5667,Z2352,Z2352⟩,⟨Z3216,(R Z6880 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z576,Z4184,Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z5834,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R (R Z7047 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z734 15),Z4482,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1906,Z5156,Z1906,Z1906⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R (R Z6188 u18 18) u82 82) u92 92),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3589,(R (R Z7238 u18 18) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R (R Z7264 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4602,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u40 40),Z5188,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,Z6271,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R Z7744 u110 110),(R u1 Z213 1)⟩,⟨Z1283,(R (R Z4801 u72 72) u87 87),Z1283,Z1283⟩,⟨Z2204,Z5522,Z2204,Z2204⟩,⟨(R Z3096 u44 44),(R (R Z6748 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z4899 u72 72),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5758 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6915 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4356 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,Z5050,Z1791,Z1791⟩,⟨Z2653,(R (R Z5886 u18 18) u82 82),Z2653,Z2653⟩,⟨Z3455,Z7142,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,Z7294,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4688,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1996,(R Z5433 u87 87),Z1996,Z1996⟩,⟨Z2965,Z6539,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z263 22),Z3878,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1314 u18 18),(R Z4821 u72 72),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2275 108),Z5558,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),Z6784,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z497,(R Z4112 u120 120),Z497,Z497⟩,⟨Z1519,(R Z4952 u87 87),Z1519,Z1519⟩,⟨(R u49 Z2520 49),Z5784,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3291 127),(R Z6974 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z4386,Z690,Z690⟩,⟨(R u104 Z1845 104),(R Z5100 u87 87),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2713 49),(R (R Z6033 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,(R (R Z7191 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7458,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4724 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z5467 u87 87),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z3004,Z6607,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3992 u72 72) u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1356,(R Z4845 u72 72),Z1356,Z1356⟩,⟨Z2313,Z5613,Z2313,Z2313⟩,⟨Z3195,Z6847,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z544 79),Z4156,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z4973,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2540 113),Z5812,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7014,Z3328,Z3328⟩⟩,⟨⟨(R Z719 u110 110),Z4448,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1871,Z5129,Z1871,Z1871⟩,⟨(R u22 Z2757 22),Z6131,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3560,(R (R Z7224 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z154,Z3800,(R Z7687 u92 92),Z154⟩,⟨Z1235,(R (R Z4748 u72 72) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R (R Z5496 u87 87) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),Z6716,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4034 u72 72),Z406,Z406⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z4874 u72 72),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2362,Z5671,Z2362,Z2362⟩,⟨Z3225,(R (R Z6884 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R Z588 u44 44),(R Z4316 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1735,Z5012,Z1735,Z1735⟩,⟨(R u49 Z2597 49),Z5853,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7052 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z739 15),Z4500,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1920,(R Z5162 u120 120),Z1920,Z1920⟩,⟨(R u63 Z2808 63),(R (R Z6200 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R Z7270 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4614,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1954 104),Z5192,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2932 49),Z6283,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7765 u110 110),(R u65 Z227 65)⟩,⟨Z1288,(R (R Z4807 u72 72) u87 87),Z1288,Z1288⟩,⟨(R u108 Z2217 108),Z5528,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,(R (R Z6753 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z470,Z4076,Z470,Z470⟩,⟨(R Z1496 u95 95),(R Z4903 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5763,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z6930,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4362 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z5054 u120 120),Z1812,Z1812⟩,⟨(R Z2670 u20 20),Z5959,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,(R Z7159 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,Z7298,(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R Z4700 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2006 104),(R Z5441 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2987,(R Z6556 u110 110),Z2987,Z2987⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1333,(R Z4825 u72 72),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5574 u120 120),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6806 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4130 u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 Z1529 96),(R Z4957 u87 87),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2527 113),Z5788,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6988 u110 110),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z694,Z4406,Z694,Z694⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5106,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2724,(R Z6055 u92 92),Z2724,Z2724⟩,⟨Z3528,(R (R Z7196 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7633 u92 92),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),Z4732,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5471 u87 87),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨Z3009,Z6628,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z320 15),(R Z4000 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R Z4859 u72 72),Z1382,Z1382⟩,⟨Z2339,(R Z5640 u120 120),Z2339,Z2339⟩,⟨Z3199,Z6854,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z4978,Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z5816,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R (R Z7037 u18 18) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z723 u110 110),(R Z4460 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1893,(R Z5135 u120 120),Z1893,Z1893⟩,⟨(R u22 Z2772 22),Z6159,(R u22 Z2772 22),(R u22 Z2772 22)⟩,⟨Z3575,(R (R (R Z7228 u18 18) u82 82) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3826,Z7695,(R Z165 u20 20)⟩,⟨Z1254,(R Z4754 u72 72),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5500 u87 87) u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3063 127),Z6722,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4041 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,(R Z4881 u72 72),Z1452,Z1452⟩,⟨(R Z2369 u42 42),Z5694,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3229 u110 110),Z6899,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4324 u87 87),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u106 Z1755 106),Z5020,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2610 49),(R Z5860 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7095 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,Z5168,Z1929,Z1929⟩,⟨(R u63 Z2820 63),(R (R Z6211 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,(R (R Z7248 u18 18) u82 82),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R (R Z7255 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4576,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,Z5181,Z1934,Z1934⟩,⟨Z2870,(R (R Z6224 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z183 84),Z3831,(R Z7727 u110 110),(R u84 Z183 84)⟩,⟨Z1264,(R Z4763 u72 72),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5506 u87 87) u120 120),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3080,(R (R Z6731 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z437 65),(R Z4046 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z4892 u72 72),Z1478,Z1478⟩,⟨Z2401,Z5703,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R Z6906 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4338 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1773,Z5028,Z1773,Z1773⟩,⟨(R u113 Z2632 113),(R Z5866 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z7122,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R (R Z7282 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4638 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1963 104),(R Z5423 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2947 113),(R Z6455 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7784,(R u65 Z239 65)⟩,⟨Z1295,(R (R Z4812 u72 72) u87 87),Z1295,Z1295⟩,⟨Z2235,Z5546,Z2235,Z2235⟩,⟨Z3124,(R (R (R Z6760 u18 18) u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u42 42),Z4098,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1506,Z4912,Z1506,Z1506⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5776 u120 120),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3264,Z6944,Z3264,Z3264⟩⟩,⟨⟨Z669,(R Z4367 u87 87),Z669,Z669⟩,⟨Z1818,(R Z5090 u87 87),Z1818,Z1818⟩,⟨(R u84 Z2688 84),Z6000,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3498,(R (R (R Z7176 u18 18) u82 82) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7413,(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4710 u120 120),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2015,(R Z5449 u87 87),Z2015,Z2015⟩,⟨Z2992,Z6579,Z2992,Z2992⟩⟩,⟨⟨(R Z298 u86 86),(R Z3963 u120 120),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1339 u82 82),(R (R Z4835 u72 72) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2287 108),Z5582,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3175,(R Z6835 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨(R u96 Z1538 96),(R (R Z4963 u87 87) u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2532 113),(R Z5804 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z6998,Z3321,Z3321⟩⟩,⟨⟨Z703,(R Z4412 u120 120),Z703,Z703⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5113,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2738 113),(R Z6087 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7649 u92 92),(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4739 u72 72),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2105 u42 42),(R Z5480 u87 87),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6691 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,(R Z4014 u72 72),Z364,Z364⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z4865 u72 72) u120 120),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2347,(R Z5650 u120 120),Z2347,Z2347⟩,⟨Z3210,Z6871,Z3210,Z3210⟩⟩,⟨⟨Z567,(R Z4178 u120 120),Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4994,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z5831,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R Z7043 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z4476,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,Z5153,Z1900,Z1900⟩,⟨(R Z2800 u120 120),(R (R Z6181 u18 18) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3585,(R (R (R Z7235 u18 18) u82 82) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4588,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,Z5185,Z1944,Z1944⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6232 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R Z7737 u110 110),(R u1 Z200 1)⟩,⟨Z1273,(R Z4767 u72 72),Z1273,Z1273⟩,⟨(R (R u106 Z2187 106) u110 110),Z5515,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3092 u44 44),(R Z6744 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4061 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R Z4896 u72 72),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5707,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4350 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1787,Z5046,Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R Z5870 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7133 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R (R Z7290 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4680,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5428 u87 87) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6479 u92 92) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3875,Z7794,(R u22 Z259 22)⟩,⟨Z1304,(R Z4817 u72 72),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5554,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3137 63),Z6764,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4109 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1510,(R Z4918 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z5781,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6971 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,Z4374,Z686,Z686⟩,⟨Z1834,(R Z5097 u87 87),Z1834,Z1834⟩,⟨(R u49 Z2706 49),(R Z6016 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R (R Z7186 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R Z7449 u110 110),(R u1 Z89 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4718,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u104 Z2058 104),(R Z5453 u87 87),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z3001 106),Z6591,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3978 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1344,(R Z4841 u72 72),Z1344,Z1344⟩,⟨Z2302,Z5586,Z2302,Z2302⟩,⟨Z3188,(R Z6844 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z531 15),Z4150,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4969,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z5809,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z7007,Z3325,Z3325⟩⟩,⟨⟨Z711,Z4424,Z711,Z711⟩,⟨(R u108 Z1859 108),(R Z5124 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2745 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R Z7219 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7665 u92 92),Z146⟩,⟨(R Z1151 u24 24),(R Z4745 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5486 u87 87),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4028 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z4871 u72 72),Z1404,Z1404⟩,⟨Z2356,Z5668,Z2356,Z2356⟩,⟨Z3218,Z6881,Z3218,Z3218⟩⟩,⟨⟨Z579,Z4186,Z579,Z579⟩,⟨Z1712,(R Z4999 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z5835 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z735 15),Z4490,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5159,Z1911,Z1911⟩,⟨(R Z2804 u86 86),(R (R Z6195 u18 18) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3591,(R (R Z7239 u18 18) u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R (R Z7266 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1950 u40 40),Z5189,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2920 49),Z6272,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7746,(R u65 Z221 65)⟩,⟨Z1285,(R (R Z4803 u72 72) u87 87),Z1285,Z1285⟩,⟨(R Z2211 u44 44),Z5523,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,(R (R Z6749 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,⟨Z1492,(R Z4900 u72 72),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5759,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4358 u87 87) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R Z5051 u120 120),Z1799,Z1799⟩,⟨Z2659,Z5922,Z2659,Z2659⟩,⟨Z3456,Z7143,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z7295 u92 92),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z4692,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),(R Z5438 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,Z6547,Z2966,Z2966⟩⟩,⟨⟨(R u22 Z267 22),Z3879,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1320,(R Z4822 u72 72),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5561,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6789 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4116,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u22 Z1520 22),(R Z4953 u87 87),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2524 49),Z5785,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4388,Z691,Z691⟩,⟨(R u108 Z1846 108),(R Z5101 u87 87),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2717 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,(R (R Z7192 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7475 u110 110),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),(R Z4726 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R Z5468 u87 87),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u106 Z3005 106),Z6608,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3994 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R (R Z4846 u72 72) u120 120),Z1364,Z1364⟩,⟨Z2318,Z5616,Z2318,Z2318⟩,⟨Z3196,Z6848,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z545 79),Z4158,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z4974,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2541,Z5813,Z2541,Z2541⟩,⟨Z3331,(R Z7032 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R Z720 u110 110),Z4452,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1874,Z5130,Z1874,Z1874⟩,⟨Z2767,Z6135,Z2767,Z2767⟩,⟨Z3564,(R (R Z7225 u18 18) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3808,Z7691,Z159⟩,⟨Z1236,(R Z4749 u72 72),Z1236,Z1236⟩,⟨Z2125,(R Z5497 u87 87),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6718,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4036 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z4875 u72 72),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2363,Z5678,Z2363,Z2363⟩,⟨(R Z3226 u110 110),Z6891,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4318 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1736 u42 42),Z5013,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2598 49),(R Z5854 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3410,Z7069,Z3410,Z3410⟩⟩,⟨⟨(R u15 Z741 15),(R Z4502 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,Z5163,Z1922,Z1922⟩,⟨(R u63 Z2811 63),(R (R Z6203 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3598,(R (R Z7245 u18 18) u82 82),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R (R Z7271 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4616,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1956,(R Z5418 u87 87),Z1956,Z1956⟩,⟨Z2935,Z6287,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7766,(R u65 Z232 65)⟩,⟨Z1289,(R (R Z4808 u72 72) u87 87),Z1289,Z1289⟩,⟨(R u108 Z2218 108),(R Z5529 u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R (R Z6754 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,⟨(R Z1497 u95 95),(R Z4906 u87 87),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2477 u44 44),(R Z5765 u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),Z6931,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4363 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z5055 u120 120),Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R (R Z5963 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,(R Z7168 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7303 u110 110),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4702,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5442 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2988 u42 42),Z6559,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3883,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4828 u72 72),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5577,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6819 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4132 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u96 Z1530 96),(R Z4958 u87 87),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2528 113),Z5790,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4408,Z695,Z695⟩,⟨(R u104 Z1850 104),Z5107,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2727 113),Z6063,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7641 u92 92),(R u65 Z118 65)⟩,⟨(R u22 Z1096 22),(R Z4733 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2083,(R Z5472 u87 87),Z2083,Z2083⟩,⟨(R u106 Z3010 106),(R Z6659 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4002 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1387,(R Z4860 u72 72),Z1387,Z1387⟩,⟨(R Z2342 u110 110),Z5643,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3200,Z6855,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4987,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z5824,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R (R Z7038 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4462,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z5136,Z1894,Z1894⟩,⟨(R u22 Z2773 22),Z6163,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3578,(R (R (R Z7229 u18 18) u82 82) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3827,Z7696,(R Z167 u20 20)⟩,⟨Z1257,(R Z4755 u72 72),Z1257,Z1257⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5501 u87 87),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3068,(R Z6727 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R Z4042 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1465,(R Z4882 u72 72),Z1465,Z1465⟩,⟨(R Z2370 u42 42),(R Z5695 u120 120),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,(R Z4330 u87 87),Z602,Z602⟩,⟨(R u106 Z1756 106),Z5024,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2621 113),(R Z5861 u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7103 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1930,(R Z5169 u120 120),Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z6212 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,(R (R Z7249 u18 18) u82 82),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34329 ok34329)
