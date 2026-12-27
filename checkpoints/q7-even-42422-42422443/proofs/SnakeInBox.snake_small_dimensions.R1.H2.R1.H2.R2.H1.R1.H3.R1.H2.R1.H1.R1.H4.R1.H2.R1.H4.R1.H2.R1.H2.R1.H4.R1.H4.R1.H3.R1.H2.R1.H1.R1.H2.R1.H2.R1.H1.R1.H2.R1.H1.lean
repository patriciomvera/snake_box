import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s22685 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7453313342881852227592) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 8560280153176907939914) (lf 25841409253391) (lf 25841409253391)) (lf 7315693637) (lf 3244337)) (node (node (lf 2885787659) (lf 97866467393556) (lf 2885787659) (lf 2885787659)) (lf 5704818693) (lf 131957302051044) (lf 3539313)) (node (node (lf 14161191059) (lf 828753594659766310) (lf 14161191059) (lf 14161191059)) (lf 62128917192721) (lf 2023543) (lf 123156980039726)) (node (node (lf 56628003266567) (lf 16375513136) (lf 56628003266567) (lf 56628003266567)) (lf 121510733439131) (lf 1056865) (lf 105015708942372))) (node (node (node (lf 4630585349) (lf 115457848393736) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914795094032) (lf 8707908158857985982556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 7986798631) (lf 3547567)) (node (node (lf 1206973497100812292) (lf 134150351650836) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 126457663250566) (lf 8855513644349823500462) (lf 3539325)) (node (node (lf 188423) (lf 945849385739485226) (lf 188423) (lf 188423)) (lf 133605361361107) (lf 16577650871) (lf 136351656640566)) (node (node (lf 1035927981531652230) (lf 8707746009480191049784) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510321749) (lf 3416479) (lf 13154902084))) (node (node (node (lf 2617319431) (lf 7231889365801174908940) (lf 2617319431) (lf 2617319431)) (lf 134152768077972) (lf 8121032745) (lf 3457359)) (node (node (lf 13892706443) (lf 134148203610148) (lf 13892706443) (lf 13892706443)) (lf 1486246156383641610) (lf 141303419314385) (lf 116557896908816)) (node (node (lf 153935386165256) (lf 11945787440) (lf 153935386165256) (lf 153935386165256)) (lf 64327672045589) (lf 1153058410315284712) (lf 136354475212896)) (node (node (lf 57728185999397) (lf 8707908139066776682552) (lf 57728185999397) (lf 57728185999397)) (lf 1827031) (lf 3490073) (lf 7305577260705321746440))) (node (node (node (lf 1122313) (lf 9002947933666353479692) (lf 1122313) (lf 1122313)) (lf 9076653868811560468630) (lf 7315742763) (lf 3473761)) (node (node (lf 114908697043081) (lf 1044943972181000228) (lf 114908697043081) (lf 114908697043081)) (lf 131405532717255) (lf 16577880275) (lf 113260972589096)) (node (node (lf 1269911) (lf 1062957271447273520) (lf 1269911) (lf 1269911)) (lf 1761367) (lf 1720445434319454302) (lf 666607518017028104)) (node (node (lf 127555698237576) (lf 8707908145663846449220) (lf 127555698237576) (lf 127555698237576)) (lf 876647) (lf 3309861) (lf 91268592222216)))) (node (node (node (node (lf 1161938600137375748) (lf 8560117987306438590472) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218744414351) (lf 129756331606096) (lf 96218744414351) (lf 96218744414351)) (lf 6778560549) (lf 3195187)) (node (node (lf 10403029131) (lf 8560172037099036901396) (lf 10403029131) (lf 10403029131)) (lf 14228693124) (lf 7584210991) (lf 3375481)) (node (node (lf 14161240211) (lf 1044926379994775590) (lf 14161240211) (lf 14161240211)) (lf 132506252353681) (lf 7986896951) (lf 123156980039726)) (node (node (lf 10847144912192706764806) (lf 7453367409167124955186) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 138003407855771) (lf 17249018097) (lf 12819185706))) (node (node (node (lf 2483200005) (lf 134149546344456) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 15638257863) (lf 3293509)) (node (node (lf 1171471) (lf 91262686642212) (lf 1171471) (lf 1171471)) (lf 7047012421) (lf 70926084186161) (lf 3441023)) (node (node (lf 5838921751) (lf 7305793452179133595690) (lf 5838921751) (lf 5838921751)) (lf 1089990970954121427) (lf 70926621122617) (lf 1785946)) (node (node (lf 22542605918217) (lf 8707755016679445807160) (lf 22542605918217) (lf 22542605918217)) (lf 123709890978005) (lf 3244301) (lf 14765514844))) (node (node (node (lf 4765048839) (lf 1044912086343614476) (lf 4765048839) (lf 4765048839)) (lf 31339772698647) (lf 136904835915945) (lf 3293523)) (node (node (lf 1187857) (lf 891813885987192868) (lf 1187857) (lf 1187857)) (lf 129206509461643) (lf 1153054011731837136) (lf 113259361976336)) (node (node (lf 119857170497674) (lf 891813885987192880) (lf 119857170497674) (lf 119857170497674)) (lf 121510330785941) (lf 1153058410315186360) (lf 119860995244116)) (node (node (lf 57727649128457) (lf 7674755369545411149892) (lf 57727649128457) (lf 57727649128457)) (lf 1585337444088922204) (lf 3440925) (lf 8707529810309797806088))) (node (node (node (lf 2751602697) (lf 81367081975828) (lf 2751602697) (lf 2751602697)) (lf 8120639529) (lf 15906726091) (lf 3162467)) (node (node (lf 936828446616682632) (lf 13959299108) (lf 936828446616682632) (lf 936828446616682632)) (lf 8781650092566125265038) (lf 16309182643) (lf 136350717116456)) (node (node (lf 1237135) (lf 1044943972181000240) (lf 1237135) (lf 1237135)) (lf 118211661586583) (lf 2105535) (lf 828737104602660872)) (node (node (lf 15772016811) (lf 9002947965552190685254) (lf 15772016811) (lf 15772016811)) (lf 1892581) (lf 3227943) (lf 93467615510536)))) (node (node (node (node (lf 1138823) (lf 108860778528776) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 120960372670546) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16443613413) (lf 3522871)) (node (node (lf 13624270987) (lf 114359142055956) (lf 13624270987) (lf 13624270987)) (lf 1630279) (lf 16175194343) (lf 3539321)) (node (node (lf 172051) (lf 107763280150566) (lf 172051) (lf 172051)) (lf 131956429430928) (lf 16712130803) (lf 116560447045686)) (node (node (lf 100616656707719) (lf 108863597101106) (lf 100616656707719) (lf 100616656707719)) (lf 9224371956933029609626) (lf 3162371) (lf 1564720))) (node (node (node (lf 10000343173) (lf 666609713886167052) (lf 10000343173) (lf 10000343173)) (lf 1515699) (lf 16577781959) (lf 3424585)) (node (node (lf 5301739535) (lf 1044926379994693668) (lf 5301739535) (lf 5301739535)) (lf 7047012361) (lf 111225898279995991998988336) (lf 92368640737296)) (node (node (lf 14429642887) (lf 9002893906963499352106) (lf 14429642887) (lf 14429642887)) (lf 1744981) (lf 13872528070710259417144) (lf 123159127523406)) (node (node (lf 57727649128487) (lf 8560226100085774745656) (lf 57727649128487) (lf 57727649128487)) (lf 14832845012) (lf 3440913) (lf 16376127604))) (node (node (node (lf 11208302727) (lf 9002839847275296391180) (lf 11208302727) (lf 11208302727)) (lf 101717107859607) (lf 136905372803241) (lf 3473751)) (node (node (lf 44533509398541) (lf 891820483057057828) (lf 44533509398541) (lf 44533509398541)) (lf 128657491845258) (lf 7852679251) (lf 136349106503696)) (node (node (lf 19059671060) (lf 1044936275599491120) (lf 19059671060) (lf 19059671060)) (lf 121510330671253) (lf 138004951548122) (lf 123159932829786)) (node (node (lf 101716168335497) (lf 9002947964452679057476) (lf 101716168335497) (lf 101716168335497)) (lf 123709890896033) (lf 3408159) (lf 882780298319003656))) (node (node (node (lf 756683911430455428) (lf 765693303735009300) (lf 756683911430455428) (lf 756683911430455428)) (lf 16711622825) (lf 16846250187) (lf 3244397)) (node (node (lf 1204243) (lf 14764703780) (lf 1204243) (lf 1204243)) (lf 7583965263) (lf 136905641320661) (lf 8855401018067335692328)) (node (node (lf 15100813457) (lf 990906273405468720) (lf 15100813457) (lf 15100813457)) (lf 1108007568553853078) (lf 2023663) (lf 1044940126038065160)) (node (node (lf 1941675) (lf 129755660517446) (lf 1941675) (lf 1941675)) (lf 1990887) (lf 3195179) (lf 828737101985349640)))) (node (node (node (node (lf 1089541) (lf 8707773004689676255240) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 129757136912476) (lf 62125695688721) (lf 62125695688721)) (lf 1892455) (lf 3473723)) (node (node (lf 7453250302387237781643) (lf 115458653700116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12027736550504854511622) (lf 16040943791) (lf 3391869)) (node (node (lf 14295408773) (lf 120957419880486) (lf 14295408773) (lf 14295408773)) (lf 12470512453668838203410) (lf 16577880279) (lf 131953610063926)) (node (node (lf 819750800968704134) (lf 7305793459875714990136) (lf 819750800968704134) (lf 819750800968704134)) (lf 6510321755) (lf 3285391) (lf 12819251250))) (node (node (node (lf 13221666949) (lf 882782497342259212) (lf 13221666949) (lf 13221666949)) (lf 1515669) (lf 1908841) (lf 3293515)) (node (node (lf 9731956871) (lf 107756703318052) (lf 9731956871) (lf 9731956871)) (lf 7047094281) (lf 132507192074449) (lf 95667175669776)) (node (node (lf 3825377289) (lf 127554758180906) (lf 3825377289) (lf 3825377289)) (lf 46734814781461) (lf 136905775456441) (lf 136353669906516)) (node (node (lf 31339370061861) (lf 120958627840056) (lf 31339370061861) (lf 31339370061861)) (lf 778327) (lf 3375385) (lf 666607514057605128))) (node (node (node (lf 11208417415) (lf 9002893890470824935436) (lf 11208417415) (lf 11208417415)) (lf 7010591510958326464662) (lf 1117024664621465768) (lf 3318163)) (node (node (lf 79724190736521) (lf 1062957271447273508) (lf 79724190736521) (lf 79724190736521)) (lf 131405666967755) (lf 16577896691) (lf 116559507521576)) (node (node (lf 1319067) (lf 945863679390810160) (lf 1319067) (lf 1319067)) (lf 1098999269653364884) (lf 208915800096860) (lf 136355548954736)) (node (node (lf 101166412513416) (lf 129755526299716) (lf 101166412513416) (lf 101166412513416)) (lf 1153045214564843680) (lf 3178789) (lf 1062924286098178056))) (node (node (node (lf 92368641532038) (lf 909808493555744788) (lf 92368641532038) (lf 92368641532038)) (lf 2572330) (lf 1941613) (lf 3441009)) (node (node (lf 5570453523) (lf 1044956066809085988) (lf 5570453523) (lf 5570453523)) (lf 62127843434513) (lf 16712114405) (lf 1425454)) (node (node (lf 1315106069458231300) (lf 1062964968028782640) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 1558297154291458130) (lf 9445859000902036996286) (lf 12818939916)) (node (node (lf 1433647) (lf 8117504252211544850506) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 3359023) (lf 1044909887320358920))))) (node (node (node (node (node (lf 90119) (lf 7674674271766769500168) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 115462680232016) (lf 61026049810471) (lf 61026049810471)) (lf 7315693605) (lf 3309873)) (node (node (lf 5033271307) (lf 101165002326036) (lf 5033271307) (lf 5033271307)) (lf 1459221260487139332) (lf 1957999) (lf 3178869)) (node (node (lf 12013723795) (lf 882796790993518630) (lf 12013723795) (lf 12013723795)) (lf 132506252353743) (lf 8121147495) (lf 131953073193006)) (node (node (lf 56628540137479) (lf 1062977062656868400) (lf 56628540137479) (lf 56628540137479)) (lf 121510733373595) (lf 8658034801) (lf 107758515421220))) (node (node (node (lf 1409392645) (lf 120955406614536) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862660448272) (lf 9003056064037875679324) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 6912794663) (lf 3178821)) (node (node (lf 9731940491) (lf 8560280123490093989908) (lf 9731940491) (lf 9731940491)) (lf 126458200121478) (lf 1974385) (lf 3359103)) (node (node (lf 450583) (lf 11408900138) (lf 450583) (lf 450583)) (lf 120410819158163) (lf 9150697582724241866934) (lf 1687630)) (node (node (lf 1384489) (lf 7674737348549831868472) (lf 1384489) (lf 1384489)) (lf 6510321749) (lf 3383707) (lf 13289119814))) (node (node (node (lf 4764803079) (lf 828739301008605196) (lf 4764803079) (lf 4764803079)) (lf 1499191) (lf 108807751488355205487820840) (lf 3490127)) (node (node (lf 11745222791) (lf 882803388063301668) (lf 11745222791) (lf 11745222791)) (lf 1486246157188947978) (lf 9445818464107210014928) (lf 123154966773776)) (node (node (lf 153935386148872) (lf 1044932977064558640) (lf 153935386148872) (lf 153935386148872)) (lf 64327135043605) (lf 9445854497302812360888) (lf 136355548954736)) (node (node (lf 57727112224777) (lf 7453376426261984362564) (lf 57727112224777) (lf 57727112224777)) (lf 1827023) (lf 3522841) (lf 7453151213295266594824))) (node (node (node (lf 73733) (lf 120955675049996) (lf 73733) (lf 73733)) (lf 1515577) (lf 7181262891) (lf 3490145)) (node (node (lf 114909770817677) (lf 1062958370958917668) (lf 114909770817677) (lf 114909770817677)) (lf 8781650092566125297862) (lf 16577880243) (lf 116559507521576)) (node (node (lf 1269903) (lf 1098986069003108400) (lf 1269903) (lf 1269903)) (lf 12618104422856248672278) (lf 2105595) (lf 105012487553032)) (node (node (lf 1400875) (lf 9003056050843736145988) (lf 1400875) (lf 1400875)) (lf 942183) (lf 3326245) (lf 8560036922513145774088)))) (node (node (node (node (lf 1106053) (lf 8707691939896383438856) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 134154378182736) (lf 131403384971431) (lf 131403384971431)) (lf 15906709733) (lf 3359031)) (node (node (lf 11476770955) (lf 108861583835156) (lf 11476770955) (lf 11476770955)) (lf 15302434948) (lf 7449927727) (lf 3424633)) (node (node (lf 14161436819) (lf 1062940778772693030) (lf 14161436819) (lf 14161436819)) (lf 131956429430990) (lf 7986798679) (lf 9150512897748741242926)) (node (node (lf 100617059377319) (lf 107764085456946) (lf 100617059377319) (lf 100617059377319)) (lf 138003407790235) (lf 17249018081) (lf 105015708942384))) (node (node (node (lf 4630683653) (lf 9003056017858387312648) (lf 4630683653) (lf 4630683653)) (lf 16308953267) (lf 15638257831) (lf 3342661)) (node (node (lf 1140973579) (lf 828753594659684388) (lf 1140973579) (lf 1140973579)) (lf 4765294601) (lf 62129722499121) (lf 3473791)) (node (node (lf 12282159251) (lf 7748515309948968140842) (lf 12282159251) (lf 12282159251)) (lf 1089988771796639890) (lf 66528306077753) (lf 1835104)) (node (node (lf 57727112241189) (lf 111063023042616) (lf 57727112241189) (lf 57727112241189)) (lf 123160135155924) (lf 3293453) (lf 14967079004))) (node (node (node (lf 79187223900077411688054791) (lf 7231925394598193938444) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11437512781245968597014) (lf 136905372803301) (lf 3342675)) (node (node (lf 26939175854093) (lf 12348489764) (lf 26939175854093) (lf 26939175854093)) (lf 128657491869899) (lf 1153054011731804368) (lf 119856431841296)) (node (node (lf 6241296397) (lf 909828284765110320) (lf 6241296397) (lf 6241296397)) (lf 134704470319301) (lf 1153058410180968632) (lf 123159530176596)) (node (node (lf 57728185999369) (lf 111063828348996) (lf 57728185999369) (lf 57728185999369)) (lf 12987084341976450695248) (lf 3490077) (lf 747672307484622856))) (node (node (node (lf 335881) (lf 882786895388770324) (lf 335881) (lf 335881)) (lf 12416639145) (lf 15906726059) (lf 3342691)) (node (node (lf 936836693155233932) (lf 990906273405468708) (lf 936836693155233932) (lf 936836693155233932)) (lf 8781650092016033906830) (lf 9224480056519836713138) (lf 8265069178910537269288)) (node (node (lf 1564823) (lf 13556596784) (lf 1564823) (lf 1564823)) (lf 1108007568553951430) (lf 2056439) (lf 891817738707189768)) (node (node (lf 15771984011) (lf 115462009143366) (lf 15771984011) (lf 15771984011)) (lf 1925349) (lf 3424553) (lf 8560054936911655288840)))) (node (node (node (node (lf 1204359) (lf 8707754990291166740488) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 127557442535506) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906676933) (lf 3359035)) (node (node (lf 11476885643) (lf 8117504222524730900500) (lf 11476885643) (lf 11476885643)) (lf 5839118407) (lf 16175194319) (lf 3187075)) (node (node (lf 172037) (lf 9002893904764476096550) (lf 172037) (lf 172037)) (lf 1728595) (lf 16712130791) (lf 117659958689846)) (node (node (lf 127005875314855) (lf 114361155321906) (lf 127005875314855) (lf 127005875314855)) (lf 9224371956382669815962) (lf 3187075) (lf 778288))) (node (node (node (lf 13221568645) (lf 7231790286609372577804) (lf 13221568645) (lf 13221568645)) (lf 1466517) (lf 16577781927) (lf 3457353)) (node (node (lf 3154239495) (lf 93461709930532) (lf 3154239495) (lf 3154239495)) (lf 7047094341) (lf 111225898279995991730552880) (lf 92368640737296)) (node (node (lf 14429905047) (lf 114360618450986) (lf 14429905047) (lf 14429905047)) (lf 51132995625029) (lf 13872528070710125199416) (lf 136353267253326)) (node (node (lf 31338833174537) (lf 8707800052675719594040) (lf 31338833174537) (lf 31338833174537)) (lf 15034196180) (lf 3457297) (lf 5460866824533992112136))) (node (node (node (lf 13355786375) (lf 7453367388276404027404) (lf 13355786375) (lf 13355786375)) (lf 135802102669479) (lf 1117024664621465828) (lf 3359067)) (node (node (lf 44533509398537) (lf 936856480001851428) (lf 44533509398537) (lf 44533509398537)) (lf 1695823) (lf 7852679219) (lf 95668786282536)) (node (node (lf 19059671052) (lf 1062950674377408560) (lf 19059671052) (lf 19059671052)) (lf 134704470204565) (lf 8658002029) (lf 131956025983066)) (node (node (lf 128105521160359) (lf 115461874925636) (lf 128105521160359) (lf 128105521160359)) (lf 1153045214564942032) (lf 3440927) (lf 909801896485879816))) (node (node (node (lf 79174032212100) (lf 7231889370199221420052) (lf 79174032212100) (lf 79174032212100)) (lf 136351858475176) (lf 16846250155) (lf 3342701)) (node (node (lf 3422724115) (lf 15570108452) (lf 3422724115) (lf 3422724115)) (lf 5436465169) (lf 16712114419) (lf 8855446054063609479208)) (node (node (lf 160531382312964) (lf 1044949469739221040) (lf 160531382312964) (lf 160531382312964)) (lf 9076798001593970114710) (lf 2023615) (lf 1062954524547579912)) (node (node (lf 15906201741) (lf 134153707094086) (lf 15906201741) (lf 15906201741)) (lf 1990891) (lf 3260715) (lf 882780298319101960)))) (node (node (node (node (lf 872488965) (lf 114358336749576) (lf 872488965) (lf 872488965)) (node (lf 62125695639569) (lf 134155183489116) (lf 62125695639569) (lf 62125695639569)) (lf 7047274567) (lf 3506491)) (node (node (lf 1155085) (lf 120956211920916) (lf 1155085) (lf 1155085)) (lf 118211393151111) (lf 16040911055) (lf 3416479)) (node (node (lf 116558232961156) (lf 127554489745446) (lf 116558232961156) (lf 116558232961156)) (lf 120410953392339) (lf 16577880247) (lf 136351656640566)) (node (node (lf 1035927981531660455) (lf 7674728341350577111096) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6510321755) (lf 3293443) (lf 12819300408))) (node (node (node (lf 882786900221427845) (lf 9395535884) (lf 882786900221427845) (lf 882786900221427845)) (lf 2007225) (lf 8121098345) (lf 3342667)) (node (node (lf 11745239183) (lf 393252) (lf 11745239183) (lf 11745239183)) (lf 1477237857751449608) (lf 141303419347177) (lf 100065222246416)) (node (node (lf 1261038683465875464) (lf 134151828045866) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 64327135158293) (lf 141303956283625) (lf 123159664394326)) (node (node (lf 26940786647049) (lf 127555697705016) (lf 26940786647049) (lf 26940786647049)) (lf 778319) (lf 3408153) (lf 6272559592575707807752))) (node (node (node (lf 13355901063) (lf 108861046964236) (lf 13355901063) (lf 13355901063)) (lf 9076653869361651925158) (lf 1117024664621449384) (lf 3375457)) (node (node (lf 114908697059469) (lf 1098986069003108388) (lf 114908697059469) (lf 114908697059469)) (lf 114912858300559) (lf 16846332147) (lf 123156577386536)) (node (node (lf 1319063) (lf 13153894448) (lf 1319063) (lf 1319063)) (lf 1098995421161226388) (lf 1056887) (lf 9150593986731289870426)) (node (node (lf 127555698237606) (lf 134153572876356) (lf 127555698237606) (lf 127555698237606)) (lf 843877) (lf 3195173) (lf 747672308155727880))) (node (node (node (lf 92368641532036) (lf 945837291111579668) (lf 92368641532036) (lf 92368641532036)) (lf 1564855) (lf 1639371844329750628) (lf 3457393)) (node (node (lf 10134659219) (lf 1062977062656868388) (lf 10134659219) (lf 10134659219)) (lf 7584096337) (lf 16712114389) (lf 113261375242286)) (node (node (lf 160535408844804) (lf 14764703792) (lf 160535408844804) (lf 160535408844804)) (lf 1558297154291458122) (lf 2105473) (lf 1044940126306500620)) (node (node (lf 26941189349415) (lf 120959835799626) (lf 26941189349415) (lf 26941189349415)) (lf 7047258181) (lf 3506479) (lf 97865662087176))))) (node (node (node (node (node (lf 155655) (lf 7748461248061741924360) (lf 155655) (lf 155655)) (node (lf 11142328842871013425166) (lf 120960238452816) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 7852564549) (lf 3326257)) (node (node (lf 5033517067) (lf 7305793440084505690132) (lf 5033517067) (lf 5033517067)) (lf 125908377182341) (lf 7584211047) (lf 3277173)) (node (node (lf 14161207443) (lf 945847186716229670) (lf 14161207443) (lf 14161207443)) (lf 123709085573265) (lf 8121147479) (lf 136351119769646)) (node (node (lf 10847144912193109426215) (lf 101167015591986) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 138003542139035) (lf 8658034785) (lf 1564708))) (node (node (node (lf 2483134469) (lf 127552476479496) (lf 2483134469) (lf 2483134469)) (lf 1466419) (lf 16040927463) (lf 3227973)) (node (node (lf 9731940485) (lf 8707908119275567382548) (lf 9731940485) (lf 9731940485)) (lf 1035945575865442438) (lf 62129722695761) (lf 3383707)) (node (node (lf 712727) (lf 1044928579018031146) (lf 712727) (lf 712727)) (lf 133605361377491) (lf 2039929) (lf 1736788)) (node (node (lf 26940786663461) (lf 108863999754296) (lf 26940786663461) (lf 26940786663461)) (lf 794717) (lf 3457287) (lf 13557555274))) (node (node (node (lf 4764852231) (lf 882782497342357516) (lf 4764852231) (lf 4764852231)) (lf 31339772796967) (lf 136905372803303) (lf 3162451)) (node (node (lf 13892706439) (lf 11945787428) (lf 13892706439) (lf 13892706439)) (lf 129207314800843) (lf 1153054011731837160) (lf 131951059927056)) (node (node (lf 14698111123) (lf 1062947375842476080) (lf 14698111123) (lf 14698111123)) (lf 121510330785989) (lf 1153058410315284664) (lf 123159127523406)) (node (node (lf 31339370061833) (lf 108864805060676) (lf 31339370061833) (lf 31339370061833)) (lf 1843297) (lf 3375389) (lf 81372987424776))) (node (node (node (lf 2751602697) (lf 127552744914956) (lf 2751602697) (lf 2751602697)) (lf 3825655849) (lf 16040960235) (lf 3514795)) (node (node (lf 114909770817673) (lf 13556596772) (lf 114909770817673) (lf 114909770817673)) (lf 8191291231262545068174) (lf 16846315731) (lf 123156577386536)) (node (node (lf 1564827) (lf 936857579513495600) (lf 1564827) (lf 1564827)) (lf 12618104422856248573974) (lf 2105591) (lf 860280996443275272)) (node (node (lf 1342130966160039946) (lf 9003074065242245660740) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 942187) (lf 3162407) (lf 7231889363602151653384)))) (node (node (node (node (lf 1138821) (lf 9002839845076273135624) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 9003002014245277368400) (lf 855780147877691534) (lf 855780147877691534)) (lf 16443580645) (lf 3424567)) (node (node (lf 13624254603) (lf 8560181044298291658772) (lf 13624254603) (lf 13624254603)) (lf 125358554259588) (lf 7449731119) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 101166210285606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 123159329751184) (lf 7986798647) (lf 1490998)) (node (node (lf 96218610196615) (lf 8560172053591711318066) (lf 96218610196615) (lf 96218610196615)) (lf 9224371956933029675210) (lf 17248952545) (lf 108864469516336))) (node (node (node (lf 4630814725) (lf 9003074032256896827400) (lf 4630814725) (lf 4630814725)) (lf 133602945163411) (lf 16040911047) (lf 3293511)) (node (node (lf 1140973575) (lf 882796790993436708) (lf 1140973575) (lf 1140973575)) (lf 7047094343) (lf 62129454063665) (lf 3506559)) (node (node (lf 14429642899) (lf 107763548586026) (lf 14429642899) (lf 14429642899)) (lf 1089990970819895442) (lf 13872528070710259515448) (lf 1966192)) (node (node (lf 31339370061863) (lf 8707773031077955321912) (lf 31339370061863) (lf 31339370061863)) (lf 123160135155924) (lf 3326221) (lf 15570821224))) (node (node (node (lf 9597689991) (lf 7231952416195958210572) (lf 9597689991) (lf 9597689991)) (lf 101717107957927) (lf 132506789388457) (lf 3359063)) (node (node (lf 26939175837705) (lf 1044936275599491108) (lf 26939175837705) (lf 26939175837705)) (lf 119860593516682) (lf 1153054011597586640) (lf 123154966773776)) (node (node (lf 19059081228) (lf 945857082320945200) (lf 19059081228) (lf 19059081228)) (lf 117112149942421) (lf 16846315739) (lf 131955623329876)) (node (node (lf 89464347826477860678582280) (lf 8560199085085080240196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1585337444088922192) (lf 3522845) (lf 74770012209160))) (node (node (node (lf 92918464454791) (lf 9932406804) (lf 92918464454791) (lf 92918464454791)) (lf 16711622839) (lf 16040943819) (lf 3211625)) (node (node (lf 936836693155233928) (lf 1044949469739221028) (lf 936836693155233928) (lf 936836693155233928)) (lf 1712209) (lf 8121131093) (lf 8855364989270316662824)) (node (node (lf 1564815) (lf 1044946171204288560) (lf 1564815) (lf 1564815)) (lf 999917328870719638) (lf 2056431) (lf 12818907144)) (node (node (lf 128654538793098) (lf 120959567364166) (lf 128654538793098) (lf 128654538793098)) (lf 1990885) (lf 3506473) (lf 8707628889501600137224)))) (node (node (node (node (lf 1204363) (lf 111059801817096) (lf 1204363) (lf 1204363)) (node (lf 26941189333009) (lf 134154512400466) (lf 26941189333009) (lf 26941189333009)) (lf 16443547845) (lf 3391803)) (node (node (lf 13624369291) (lf 8560226080294565445652) (lf 13624369291) (lf 13624369291)) (lf 6912925767) (lf 16175194287) (lf 3219847)) (node (node (lf 696341) (lf 108862791794726) (lf 696341) (lf 696341)) (lf 50033618231379) (lf 16712130775) (lf 119858981978166)) (node (node (lf 100617059360903) (lf 127555295051826) (lf 100617059360903) (lf 100617059360903)) (lf 1810525) (lf 3219847) (lf 127556167467056))) (node (node (node (lf 10000375941) (lf 76969035464716) (lf 10000375941) (lf 10000375941)) (lf 2007219) (lf 15503777959) (lf 3539273)) (node (node (lf 5301985295) (lf 97859890708516) (lf 5301985295) (lf 5301985295)) (lf 5436383241) (lf 132507192107241) (lf 8264898028930557345808)) (node (node (lf 963870385950048390) (lf 8117504234619358806058) (lf 963870385950048390) (lf 963870385950048390)) (lf 64327672045651) (lf 136905775554793) (lf 123159530176596)) (node (node (lf 57728185999399) (lf 115461069619256) (lf 57728185999399) (lf 57728185999399)) (lf 794719) (lf 3490065) (lf 630578717038575624))) (node (node (node (lf 11208351879) (lf 107761535320076) (lf 11208351879) (lf 11208351879)) (lf 100617327796375) (lf 1080992019110461608) (lf 3391835)) (node (node (lf 10035389073414974177288) (lf 13153894436) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 100949364644900102929432590) (lf 7986896947) (lf 100066832859176)) (node (node (lf 188431) (lf 891820483057057840) (lf 188431) (lf 188431)) (lf 1098999269653364932) (lf 7852630109) (lf 131956428636256)) (node (node (lf 128104447402121) (lf 120959433146436) (lf 128104447402121) (lf 128104447402121)) (lf 1013431976714698912) (lf 3490079) (lf 9127100424))) (node (node (node (lf 756683911430455428) (lf 93468420816916) (lf 756683911430455428) (lf 756683911430455428)) (lf 21072592938) (lf 15772246187) (lf 3285391)) (node (node (lf 5570207763) (lf 15838576676) (lf 5570207763) (lf 5570207763)) (lf 62128917192783) (lf 16443662549) (lf 9150593959243499175976)) (node (node (lf 160535408869413) (lf 14093533232) (lf 160535408869413) (lf 160535408869413)) (lf 1794139) (lf 1958111) (lf 1098983321566609416)) (node (node (lf 1941645) (lf 9003056051943247773766) (lf 1941645) (lf 1941645)) (lf 133056612319460) (lf 3309867) (lf 945830694041813000)))) (node (node (node (node (lf 1409359877) (lf 8117504215927661133832) (lf 1409359877) (lf 1409359877)) (node (lf 1369121227842846736) (lf 129757942218856) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 7047274535) (lf 3522875)) (node (node (lf 1140957195) (lf 127553281785876) (lf 1140957195) (lf 1140957195)) (lf 126458200178887) (lf 16040911023) (lf 3441021)) (node (node (lf 1237015) (lf 801734195516145706) (lf 1237015) (lf 1237015)) (lf 133605092925651) (lf 16577781975) (lf 117659958689846)) (node (node (lf 1035923583082487942) (lf 107764488110136) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6241869909) (lf 3318163) (lf 12348809272))) (node (node (node (lf 1105927) (lf 990868890009763852) (lf 1105927) (lf 1105927)) (lf 16443187349) (lf 66528037642281) (lf 3359055)) (node (node (lf 13892722831) (lf 127550328537124) (lf 13892722831) (lf 13892722831)) (lf 1477237857751433224) (lf 132507057856721) (lf 1179664)) (node (node (lf 153933104447496) (lf 882803388063301680) (lf 153933104447496) (lf 153933104447496)) (lf 64327672045637) (lf 136905641238713) (lf 136353804124246)) (node (node (lf 57727649128485) (lf 129754720993336) (lf 57727649128485) (lf 57727649128485)) (lf 1843423) (lf 3424537) (lf 6567707497755597504520))) (node (node (node (lf 13356032135) (lf 114358605185036) (lf 13356032135) (lf 13356032135)) (lf 9076653869361651925142) (lf 1925227) (lf 3408225)) (node (node (lf 114908697059465) (lf 936857579513495588) (lf 114908697059465) (lf 114908697059465)) (lf 131405666967751) (lf 16443662547) (lf 131952670539816)) (node (node (lf 1319055) (lf 990899676335603760) (lf 1319055) (lf 1319055)) (lf 9003002017000365523092) (lf 974959) (lf 1564767)) (node (node (lf 127554691580040) (lf 8560280149878373056580) (lf 127554691580040) (lf 127554691580040)) (lf 876645) (lf 3227941) (lf 6789149491433807593480))) (node (node (node (lf 1138699) (lf 9932505108) (lf 1138699) (lf 1138699)) (lf 1564847) (lf 16175177963) (lf 3482023)) (node (node (lf 10403094675) (lf 1099008059235991588) (lf 10403094675) (lf 10403094675)) (lf 6510223377) (lf 16443547861) (lf 116559910174766)) (node (node (lf 1368103) (lf 15570108464) (lf 1368103) (lf 1368103)) (lf 121510733439179) (lf 1056889) (lf 12819005460)) (node (node (lf 26941189316623) (lf 127556905664586) (lf 26941189316623) (lf 26941189316623)) (lf 7047258149) (lf 3522863) (lf 7231952413996934955016))))) (node (node (node (node (node (lf 155659) (lf 101164197019656) (lf 155659) (lf 155659)) (node (lf 11142328842320922066958) (lf 127557308317776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 7852564517) (lf 3162419)) (node (node (lf 9597722763) (lf 107762072190996) (lf 9597722763) (lf 9597722763)) (lf 15302557893) (lf 7584211023) (lf 3252619)) (node (node (lf 12013756563) (lf 11140464678) (lf 12013756563) (lf 12013756563)) (lf 132505178595473) (lf 8121147447) (lf 113261375242286)) (node (node (lf 10847144907794660253702) (lf 8707691962986127622194) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 138003407855819) (lf 8657969249) (lf 12819152934))) (node (node (node (lf 4630618117) (lf 129751499767816) (lf 4630618117) (lf 4630618117)) (lf 1378164161762451474) (lf 16577798375) (lf 3260741)) (node (node (lf 79174300680324) (lf 9003056024455457079316) (lf 79174300680324) (lf 79174300680324)) (lf 5436399685) (lf 62129722695729) (lf 3408255)) (node (node (lf 5838659591) (lf 101166478721066) (lf 5838659591) (lf 5838659591)) (lf 133605092909203) (lf 66528440393785) (lf 1753174)) (node (node (lf 31338833174565) (lf 8560181064089500958776) (lf 31338833174565) (lf 31338833174565)) (lf 761941) (lf 3178765) (lf 14094426194))) (node (node (node (lf 2617434119) (lf 9395634188) (lf 2617434119) (lf 2617434119)) (lf 65424767508531) (lf 132506789404841) (lf 3277139)) (node (node (lf 13892968591) (lf 882806686598234148) (lf 13892968591) (lf 13892968591)) (lf 120410416439435) (lf 1085498367919587536) (lf 136349106503696)) (node (node (lf 14698111115) (lf 882806686598234160) (lf 14698111115) (lf 14698111115)) (lf 134705007206611) (lf 1121531563521933496) (lf 136353267253326)) (node (node (lf 57728186064937) (lf 9002902928456405270596) (lf 57728186064937) (lf 57728186064937)) (lf 1585320401457348688) (lf 3391773) (lf 8559955857719852957704))) (node (node (node (lf 139273) (lf 8560280119092047478796) (lf 139273) (lf 139273)) (lf 8120639543) (lf 16846266603) (lf 3539297)) (node (node (lf 720655664502898824) (lf 990902974870536228) (lf 720655664502898824) (lf 720655664502898824)) (lf 8781650092566125297806) (lf 16846315699) (lf 131952670539816)) (node (node (lf 1826971) (lf 13288128560) (lf 1826971) (lf 1826971)) (lf 135804116164807) (lf 2105583) (lf 860285394489851912)) (node (node (lf 11745452171) (lf 114362497499206) (lf 11745452171) (lf 11745452171)) (lf 1594336947366314084) (lf 3211559) (lf 7453250292487068925960)))) (node (node (node (node (lf 1204357) (lf 107761266884616) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 9003056057440805912656) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15638241477) (lf 3506487)) (node (node (lf 11476787339) (lf 111060607123476) (lf 11476787339) (lf 11476787339)) (lf 125358554259588) (lf 16175194347) (lf 3506553)) (node (node (lf 1220629) (lf 8560118003799113007142) (lf 1220629) (lf 1220629)) (lf 131955422773392) (lf 7986667575) (lf 113261912113206)) (node (node (lf 127005338443943) (lf 8707746006181656166450) (lf 127005338443943) (lf 127005338443943)) (lf 9224371956933029675162) (lf 141303889133792) (lf 114362027737136))) (node (node (node (lf 9463472261) (lf 666609713080860684) (lf 9463472261) (lf 9463472261)) (lf 133053122240658) (lf 16040911015) (lf 3375433)) (node (node (lf 3154255887) (lf 11140382756) (lf 3154255887) (lf 3154255887)) (lf 5436399625) (lf 111225898279995991999184976) (lf 3539327)) (node (node (lf 12282159239) (lf 8560172049193664806954) (lf 12282159239) (lf 12282159239)) (lf 1089990970954113170) (lf 13872496543863466164280) (lf 2031736)) (node (node (lf 26940786663433) (lf 114361557975096) (lf 26940786663433) (lf 26940786663433)) (lf 15034196186) (lf 3375377) (lf 15839256684))) (node (node (node (lf 10134560903) (lf 101164465455116) (lf 10134560903) (lf 10134560903)) (lf 101717107957911) (lf 136904835899561) (lf 3424599)) (node (node (lf 44531361882121) (lf 1062950674377408548) (lf 44531361882121) (lf 44531361882121)) (lf 128656686538890) (lf 1990771) (lf 131951059927056)) (node (node (lf 156136825323532) (lf 12348489776) (lf 156136825323532) (lf 156136825323532)) (lf 134705007206597) (lf 16846250203) (lf 136353669906516)) (node (node (lf 89464347826477860678565896) (lf 114362363281476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141302345474257) (lf 3359007) (lf 828737101985251336))) (node (node (node (lf 92918464454789) (lf 747678905225494548) (lf 92918464454789) (lf 92918464454789)) (lf 136901614297257) (lf 16040943787) (lf 3178861)) (node (node (lf 936836693155217544) (lf 1062963868517138468) (lf 936836693155217544) (lf 936836693155217544)) (lf 6510223439) (lf 13724918087124272316500) (lf 8855392010868080934952)) (node (node (lf 8191210140627507527822) (lf 13959299120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1108007568553951382) (lf 2056383) (lf 9127583752)) (node (node (lf 1400973) (lf 127556637229126) (lf 1400973) (lf 1400973)) (lf 1925351) (lf 3162411) (lf 9002776794681489833992)))) (node (node (node (node (lf 80273610948740) (lf 8560199052099731406856) (lf 80273610948740) (lf 80273610948740)) (node (lf 62125695688745) (lf 127558113624156) (lf 62125695688745) (lf 62125695688745)) (lf 1099008067021611204) (lf 3440955)) (node (node (lf 13624500363) (lf 8707800032884510294036) (lf 13624500363) (lf 13624500363)) (lf 56630687883271) (lf 16040943823) (lf 3375485)) (node (node (lf 14295408787) (lf 114360350015526) (lf 14295408787) (lf 14295408787)) (lf 12470512451469814947858) (lf 16712130743) (lf 123157516910646)) (node (node (lf 127005875364007) (lf 134152364916786) (lf 127005875364007) (lf 127005875364007)) (lf 53332555817045) (lf 3252619) (lf 134153237332016))) (node (node (node (lf 13221601413) (lf 828739301008506892) (lf 13221601413) (lf 13221601413)) (lf 16443138197) (lf 9076870068535266164902) (lf 3162443)) (node (node (lf 9731956875) (lf 101158828245028) (lf 9731956875) (lf 9731956875)) (lf 7046995977) (lf 132507192107217) (lf 8855193839290336739344)) (node (node (lf 3825393685) (lf 120957688315946) (lf 3825393685) (lf 3825393685)) (lf 64327135158341) (lf 136905775554745) (lf 131955623329876)) (node (node (lf 57727112241161) (lf 8707809059874974351416) (lf 57727112241161) (lf 57727112241161)) (lf 778331) (lf 3522833) (lf 76974940848136))) (node (node (node (lf 13355835527) (lf 8707745985290935238668) (lf 13355835527) (lf 13355835527)) (lf 135801968418983) (lf 1117020816129425576) (lf 3490139)) (node (node (lf 10035389090457605750792) (lf 1044942872669356068) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 114912858300615) (lf 7718199347) (lf 1376296)) (node (node (lf 157236471185422) (lf 936856480001851440) (lf 157236471185422) (lf 157236471185422)) (lf 990909030104334484) (lf 208915800162396) (lf 136354475212896)) (node (node (lf 128105521160329) (lf 127556503011396) (lf 128105521160329) (lf 128105521160329)) (lf 1153045214564941984) (lf 3522847) (lf 1044909887320260616))) (node (node (node (lf 92368171745412) (lf 882786895388868628) (lf 92368171745412) (lf 92368171745412)) (lf 2572338) (lf 9224444023324234301610) (lf 3375473)) (node (node (lf 3422740499) (lf 16375513124) (lf 3422740499) (lf 3422740499)) (lf 53331750412305) (lf 136905641205973) (lf 100067235512366)) (node (node (lf 1315106069458231300) (lf 1044950569250865200) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 51133398278219) (lf 1958079) (lf 891817738975625228)) (node (node (lf 15839084684) (lf 114362765934666) (lf 15839084684) (lf 15839084684)) (lf 1876069) (lf 3326251) (lf 9127198728)))) (node (node (node (node (lf 2483101701) (lf 9002947931467330224136) (lf 2483101701) (lf 2483101701)) (node (lf 1369155862660497448) (lf 134155988795496) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 7449927719) (lf 3350935)) (node (node (lf 1140957189) (lf 129752305074196) (lf 1140957189) (lf 1140957189)) (lf 117661570228358) (lf 16040714415) (lf 3506557)) (node (node (lf 188435) (lf 891806189405732906) (lf 188435) (lf 188435)) (lf 118211795902611) (lf 16577781943) (lf 131953610063926)) (node (node (lf 1035927981128999046) (lf 8560172056890246201400) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 761947) (lf 3326211) (lf 14966784056))) (node (node (node (lf 1006706695) (lf 7231871351402665394188) (lf 1006706695) (lf 1006706695)) (lf 2007189) (lf 7584161833) (lf 3440975)) (node (node (lf 11745222795) (lf 129749620228132) (lf 11745222795) (lf 11745222795)) (lf 1486237360290619402) (lf 141303419347153) (lf 113259361976336)) (node (node (lf 153935386165268) (lf 945853783786012720) (lf 153935386165268) (lf 153935386165268)) (lf 51132995510293) (lf 141303956185273) (lf 131956428636256)) (node (node (lf 31338833158153) (lf 134152767569976) (lf 31338833158153) (lf 31338833158153)) (lf 1827035) (lf 3473689) (lf 7231790284410349322248))) (node (node (node (lf 7305658333200028598407) (lf 8560226075896518934540) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9076653869361651826838) (lf 7315742795) (lf 3440993)) (node (node (lf 88520417976457) (lf 13288128548) (lf 88520417976457) (lf 88520417976457)) (lf 114912858267791) (lf 16443662515) (lf 136350717116456)) (node (node (lf 1564833) (lf 1044942872669356080) (lf 1564833) (lf 1564833)) (lf 1098999269653250196) (lf 974943) (lf 860264503768612872)) (node (node (lf 1044936279962468488) (lf 8707854102468317904964) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 942181) (lf 3260709) (lf 7231871349203642138632))) (node (node (node (lf 1006739467) (lf 1044916484390125588) (lf 1006739467) (lf 1006739467)) (lf 1613893) (lf 16175177957) (lf 3506545)) (node (node (lf 12013707411) (lf 7231889380094826070054) (lf 12013707411) (lf 12013707411)) (lf 7583965201) (lf 1117027414004498644) (lf 117659421818926)) (node (node (lf 30239724216359) (lf 15838576688) (lf 30239724216359) (lf 30239724216359)) (lf 138003542139091) (lf 1056881) (lf 12818186276)) (node (node (lf 61026184060967) (lf 134153975529546) (lf 61026184060967) (lf 61026184060967)) (lf 7852630117) (lf 3211569) (lf 7305739390291907379208))))))
set_option maxRecDepth 524288 in
private def p22685 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf419b8883137226d408080f080370004403801b057f0adc4ce401b8002201c046884f0036025c493807d002a004416f89bf07ee0fa420988cb137a070c23081770bb217742c985970cd216a415f89af0aaa26e42ca89b509a20f9c20d8a8a8b2b0fb41a28a90857f006c06780a081e30fb419883371525000607889bd0002104c15f40f188f2000416f8439082e2a0400089ab011a213c04b892708c20fdc54385dd0b2e253c33884a708f5000616f89bf07ee0fac00088cb150626742098033137a005c0788883005217bc2ca890d083a2a542ec85df0b261664334864708be0f9a2cac2df137e00044658a83133a00cc00b85ef0b461652323c647135517be26884d3136a042c4c24595919603c4441802905be26fc00083f702f217642c986690bde177c2cc8a83133a00cc00b8413137a0fa43cf8595124e118453889ab010a0f9c0f2841b03f226940d082a305120c7c53a4a7187d6191e32382d08b2b00044658a83133a104c4de80f1110600a41fb81790bb616542ff83eb129e129c54e8a7104412a7601980c900e503c646582df137e0004541899d0066005c07f898509a603c41fb8413137a2a7c0ba8101136a2a741988288953f168c4654a9d8bb2164c322831906ea15544dc835107612a6e22f847a9507232c01682df137e0fdc54d803111062a0c2d04a9b919600b400082df137e0fdc00b8a83153316841418883066e04044da45e588c211ea000c5e5119600944278001151307bc49340018bca232c028890d03562a244de8053134a106c01e894f03f617c40004a898826232c016899c8bcb179454488ca8c4b189454bc6870ce12a26028890d07ee2a2254ac3f711962a260d581788bcb232c01e8053134a17642c985e500a2243420d81ab030e2a2449381fb129d2a261f58053134a106c028890d0bb2164c2f2803d0356061c538c1f903d90b7e54488cb082a26740168411137a0fdc1f482b305520adc4d789a5100e014c15082d71356117c16f8a709513105415fc2bf13392a0e314859d0bc229c60bb85a3837a253a16fc5a3110610544ce840d13760fa43cd879f05660aa415b89af134a201c02982a100620b7c00b8a4f01ca01ca2d1c5e10b3a18a42ec85930c6e10544ce840d13760fa453889ab05660aa415b89af134a201c02982a105a60b04041884f005e168a538c415133a0fac5418a7105a12a0e4658415133a00b41fb828294e30ce419f8a708c8f191c1a0833b14e326e41be89b48c8f191c5388a8294f7232c01289bf07ee05ec1fb83ed0bb217842c9859d0c6e18a414185a106620cf419b8883137226d4080832d06ea0df44d5808308be0b0a163c5210266097215fc2bf13560b1c314859d0bc218942cb85a9011a213c53d83f700fa2a2405042bf94f60fdc15f86290b3a178454b4a7b805a232a15fc3f707d201f400882bf137e104420689bd1376232c22f82a9134a0a8416982c10c6e164c2ec866f02ee10fc23d42bf87ee0a0c19883ed002a0cdc4da832d057e269415382ab152a26bc4038a7b109d0afe1f68015065a0dd41fb83e900fa004415082d3057e18dc2c985d9152f05ec4654a9586ea01f415482ab1376201c53f840b019226f422f80a114d20b0a163c3f707da0054046884f004e0a0c19882c7134a0aa44dd840d137e0cf419b89b9152726d4548c37d06590b1e19883ed07d2005400882a105ae0b1c4d7832d056626d44dd8337081a26fa547c807019a253a546c4a3061d2a26046884f004e2a240bb88ca9517269416b82a095130324008800d034601a403a8806950f232c542c02502f52a06465800d1502220c1448413137a10544df8351150715544dc4a81882626f420a89bf081e26ec1fb802914ee17742cb867108be11ec253894e94ff0044006807294fb18dc34985d894f7004400685a381c201ca2d0c40500560d0c141403f801204840a985c50b8e168c2d085cf0b76055c01f814094f312ec25a857894ef101c0bd4a758a4204cc1b74a7382ae0f242e786a50cb529c61ba837d136a29be2688a6d81ea0c62535c403004a05ec2ec85dd0b26165c31b85a90ce20b04050847b05a6032425182f9061e26ba534c6370d26169a533c5350a7615e2532c0370515298e092850514c3050452fc53114bb1704332868e94b7124c2644a5982ba056c109857104bd295e24a821280f7048c283824b0a62182c352868880f301ec005807887b30ef41ec4a558856074c12884cd80b2067a263c4c70ace1332529c475012e0b3a528c3f50942136c2bc4a4f81fa03ec0b742e7893e0b9a526c2d705160fac1674a4b84fa0842524c3c3093e0baa523c3c305cd18b632c862c8cef158425986a30d4a19da522c6930c6d290e34985ee80030004520c46103c928fe2cc86468cdb16543364639881e0a2a2f3c5e70d2a18222fac6390be917c62f88186947b1a542f34a3b882a0d4c147420d84fa083231cc59d0c7117c62f386950be121ae4358239118d28e634985e4946f19842d9c67d0b6528d60968131002d28ce097812b002d28c6264840b099528be02e819e945b184c3528696945701b40378016945312b425589c0944f0aa415b8810944b28943a2c2fb05e21d12512c75505fa1b3a3dac05500b205ba3d9c037051d007600e87b30036007c41747b3803a1ee401287b2803b007401180290f69) (ReplayFast.packedGroup 6 0xd9257fc06701ad2bc60548afe89632bc42584b2b879a2b740a04b29806e0a22593c5bd0b612c9603780a501d12c8e519825e964302d416a4b1f83ea03a258ec47f07e92c6e05280a3002d2c661c9839106360eca337c3a50b020ed432d865d0c26171c342827904ee05440a985590aae1a64040846109a603cc23d866f148603bc1f381e5044e143424585d4962f00d40534b15817203b2589c3bb016a167a350c5590b9b17343504b1183da07da587c1e303ed2c36028819c95072a0c1e54b0b88560672584c413050d2c1e21482e2960b10d41514b03873e0dea580c11502a12bfe13c81e314952bf605d8a4a95272a4c57dc88302a52be605d8aec95ef05c41eb45bb8b8e16ea57ac17107b12bc657883cc95e70a4c15d4af18bde19fa535ca6b01ad2bbe31e85ae95db12545254aeb893e292a574c48d04092b9e214845695cb078c04d847903ed2aee20782869557035c53584b2947f28fc3134a838ab22a06342865c94ef167c32d4a73809a013c0b74a7182ae19a2535c5b70d01296624982e88987124c26146d58162035a357c8b9080a2302356c5810d570e941e446a9817e0832353c495041d1a9613c861d8c3a199a34dc1e304f11a662ab83ff0ab108b613d822c8d2b10442404693876a29ca346c27d15551a1e5388a6a80f7099c03d4315876e0c5233ec6d51575199610d8a808cb3118c541465782be2962310c02914ed0b7e01782de87970ed41e5437b876e0dea2e7c6210b9d1876310861c8c23188430845fd8c4217f22e1c6210b8516de31085b682af19940ab45cb8cca172a321c6650c85187e33286568b6b19942da45c18cca1702004c61f0011181630f86048bc7187c2f145ad8c3e16b22cdc6590b3516ae32c85aa8c931964324404b8cfa012a33dc67d0cf5190633e86408c6719f4319464f8d1a193a318c68d0c611a1634d86988cab1a6c32a46158d3618522eac6a50ba9167e352859e8ca71a94329464d8d4a193231ec6a50c79184e35286128c171a9430546758cea1a12300c6870c0116a634385a88bff1a542ff43e78d260f9a2c8c6930b21191634986448ac31aac2b046a38d5e1582335c6a70ac119a635685608baf1aa42b045d58d4615821f3c66907cd174e33583e682af17540ab45cf8bae055a2d2c5d302ad167e2e781568097169402540098b3e00222cdc59b001116462c8800886f30edc1bc436387720d8a1b2c3b906c90b561dd82d487930ed41e443c7876a0f1a571c403150918de1df863694af09f452b420f84fa083a175c3c305d50e361df838c85cb0f0c17242e387860b8a174c3c305d1096e13d825a84bf09ec12f426184f609821b9c3c106e50dc61e0837086df0f041b7425984f6096212ec27b04b90dae1e0836a86db0f041b643d7877a0f5a1c9c3bf07250e3e1df838e87230efc1c843d5877a0f521e9c3bd07a529d61e08a74858f09ec1634ae1806e18e251dc03914752b7e076805503392b7632f85bd8d1a16f2108c199033e10bc10845d18ba2055a2f5c68d0bd51836346860c95b701540b74ad9892a131256bc4330856150a152c05d086a0a9256ac0c3017e005a44cc89906760cdc443489991320d0c4e94ad384fa02ec52b4ad1816e05ba567c40b08ad2b3633381510b9b18842e64315862a0de21e6c3b507990a36019828c959710ac22b4ac993ae227419f8a16958f124424783f4958b197c345c68d0d152b0e1da83a307911b5613482670da9188e0778622958313a4085832a957f0e8c3ab4abd88ea0fd22fbc46101020f9c0f2866b0c3e17da55dc6df04ca1c6a55cc10106592ade5598ab480e3004c0384ab580a2067a559c433085e15e2558c2190e092abe215819a955b02bc102421384fa084a555c20f1553127424c83f4954f2a9c4eb82b113892a9e15b82ab13dd2a962b585630a911d4e3a983990ea92a8e2bf85569543009c54fc401050518a632c8628953b0fbc1f8855095330fac1f68550945f10d45174a95817603aa549c3b50b0e0c041e54a8b880611840408a8503ca2a2652185d8950f05c43ce453f8a7214fc2bc4a83810a0792303c1e703d20b42077c6930c0d03a6077815d01d12a0610b86b894f729ec203840313c929ee46c83ff11b529c60dd81af115929ae45c81a9120526d602b80c7054908b600b8a33045a09724c2c08d059917e635285f8910719742e3c69b0b8d1e7605d80ec8ce30234167466388e20b2c2a683f485cf0f0c06382e68c8f023416846378a9a0c841c745ef8cca198a2cec035149e005a2ccc0390515164e132870c82f30ff40bc454b81260fbc0f642df81c201d2078c495099100061fb80011376103c465899d005a05ec00089bb081a26fc2f0859d0c5217642c98637081e267420589bd14f6213c465802d07ee0fb41418a9906620cdc07889b513560cb422f837505860214544403f88be26aa00dc0e1014d000600088071196070c2cc83f70a96104c4de81770bb2164c31b8591003626ac16f89bf0bde213c01b81ef124e021401f82888bdf15544dc845f010600fc2d182c2807f117c3ce855513720d141a889b5110603d4535803e8b470dd41d8454b80020afe15f88068a8f152c2b285468b33007c465401b8036000440383eb059e168c2cc89ae8b47000415c88068b330b5c15889a48b2f2a5c2ee45958c9a1a942dc40f18686)) (q (ReplayFast.packedGroup 6 0x60660685a318262fb4609840708ba1344198864b0ba60c5c14a800b07de0d8415180331021049e1ff86210bc217745e785ab152e1ddc40d404b9826049c1128019007200cc198847508d211742688407009605ec07a85d90bbe1d843e487bb07ce19d454584ef091615f4281866b0c2a09da093c0330072304c02580f901ea1ef2025c331080e002c00c803309a211a423a817b0bbe19d4277857d08ba17641f3864507de0c6418b83b706c20a8c40987e90a16020454585910916049c0598181052e012c2b048138fda204c04082970b21307e25e848107de119c232853f17b92f3e041845f179d307621482a098370a8c3e045a38b46306601980390f89168e60685a31825305e1bb87488b47168c019814b1045168e310833b09a203d42d14c1588d20b3a609c0330fa9168e2ec86450b460c62608c3ef0339303e23a82d0981b00cc414477788be3024605877708f5302e04180a09813020c22f82c0980f0ac446f4c05856227c25fcc30505412fb62f18620977f0fac1f482d70542004416745e9830e088430085e8947f28fc1414797834a05da0ffc7850f421e5c204802d066207fa3cbc7970f41179e20384d302ee089c1efc0ef0bb106165df85d902ee0f7c1ed82270bce06125dfca3901de2fe23cbc7850ef22ffc3cb833f0ef91e5e5ff877d0f520d0c6028409005a1e5c0bb85d91486106c3c881fb0cb22fb45df87a48f2f106c0d281a70f2e08ec3c54c0583de1e22601c0e117e52fee07c8bfa98031024016817a97ff10245fec02d03fd2fee26b83188ef71dec334462983f61e420ffc62902f507f620d81fd03fe29c25fcc18507c6089a5fbca39030d2fd626f84fe97e700bc5e94bf1801e005405346258506189423d4bef835205da5f6c3390f4d2fa60bb86298bc218a41414bdd88162fa23c3c1750b2f165c23d47658bb22914160441b8f0e106c3b28bdd0f412fae20584bd09012f7613d827d155e07545ee876d05561e8a5f4c4bd08a51d963c3841b0ec9194632086508eeb06843b9c3e907de120209fca5d027d1dc610c86fc8ed7189c269867509dd1d963b287ac8ecf020405047658f422f7415487a28ec709f43afc475012e07b220dc78717ba1d7c1fb840f082a104c13e827b07d2066c0d181a100a20fac00881ed07da004c117841b0f5a0ac43d1441b8eea1dcc3b587710ec61d943b384610836134c1f385d902e92f9623083e68ebf1d7c5f2446388c60b025f2cbb10ed91d7e3af8786951b086437c4721951a1c823afc06117ba09ec13e859914ca0a2c005800d001e00640cc81a103460fbc1f8842b03da08bc3af87ad0f461e143be87890f32010c1fe808101e62f925f3c3ef059d2a36133872e8ef70eec05a81568eef0b4c0648a8c8ebf1dec3bb82b10ebd2f965f081768c9319242f04be389ae0f9a5f0c59b0bc12f7e117824097bb09ec13e8bdb886a01740d04bd9802206825ebc4690c8d2f56207859897a701cc5e8c011014d2f3e2ec85e10bba29142d58a970582028417c847a979b0b5c5294bcb80a60a8a5e4c08508c60b0a3d9c4150f652f1e26e84fe8f670d3c3d94bc584f6042e08584e9045d2f0e2348480961f026c5874bc18b5202825dfc37d07612ef63a182670e3119b618380ec8b5316a42ee44438bb619b42ee8a9707fa129c23d83e108852eee20a828c977310a41514bb789ae03e418b4bb58ad215cc2a24bb382f613bc33a85de976300cc1454baf89a613ba5d6c27b04fa2eae028819894b30c1c52c4ba987e20a84193837289cf162422884c489c7139c2714ba78e2e0bf435d4b5b802e2b545ad4ba5805205ca5d1c41514c92e86525821303d2063c1fa4b4f82e20c245a74b9f87b205745234b9d88d612025cdc5650ae213125ccc505024a0d925cbc58b0a8902e605b80b9002d2e5628f8260873316041cc83ca97270bf41e64b91874a054a1b1c1250a0a0d8a5c7c6150cd52e360df88bc97172e2c5c688cd037625425c6c1c9038622da5c5c7f1101206f43e746678cbe1984345867b0a6215742574611879a2e143088666971328cc00b822904b92e1e51a83708b3b022c2ce4b8184ce2e025c2c2670246141c1254b8388b61a225c0c12316f10416084810502dd2dfe19183ae96fb00cc03b4b7b85d60c2a38ec1250e392de62c28b2a9697019c5a546d1893e031c174445b8c2609e2180c6d10eae0c043ac445988b20fa422d4b77818606541094b7586360dba5b9c3b5024a29dc1e64b63893e2d8a5b8c16904c12dbe033814096db00c40394b6b825609625b4c6410cc12d9e09983708e1702c4057870a950716045414b6595aa084a5b1c0c704252cb6596863e96c305140b74aef95de035a350c6a102a52d7e2de85a496bb17342ab4b5b83ce292a5acc18b041e08342b8816904bd2bae18d8a748c57031c57545ad8b5a18aa5abc17d0872077a5aac1f301e12a0654083c896a7058c0764b5180660a225a4c31306b52b0e08a8b491585053e08a814e8cab195432e4b4f8b1a0f625a6c64d0cb60f325a5c123028118d62db8634955710fc0348aaa96932b740a14b478b5a19ca5a2c5190af1138e27185788bdf17bc1e64b4388e607b25a0c591167f17640bd4b3d8cbe2cee31882ba967319bc59bc3a5078d2cd620a828e966718cc3304b318316097c0b48a56965f190c3344b2d8c9e) (q (ReplayFast.packedGroup 6 0x5a40764ce182d203aa66fc31d06dd33760d081d899b709c466cc4fb172d335e2128452965f126c5974add874604541e38add02793356443888b05561f12669c5770aea293c08d4cd184e213cc5cb4ccf913e129c44e46898d12325a666c26b03163312665c56d0ae20c7427a84ea9993062c1378c7e998f00d408d4cc58456096a661c36f06d604c415044e989d20fd2660c50f0ba932fe115825c98a700bc03b491b937606f446546898a0a193434485308ab7100c0bb453398a606f40d2891a8a5f14cc2ad852e997b14142984c1b983607145c54afb95f60f1a64ec371193a0daa65dc91703f624ca65cca07139e0aa44f3426582460992596c0b5025304a459645cd8b9a054265bc70509da1bf22e8c6150ba12a065408558965b0a4c2878b2c996b06f40d287e2996704944d8c5811655268e1358000933726c44d182a9133532c66248c2703b927a64f489e3055a271a657c1bb11e52b7e5868ade995b17fc2ed4cab839206bc0dd88b0988709c462145bb8b7604ea296c13f0a5932a61588c32994f0c342634ca582660982651cacd0795220e44183c890c3224450288e917fa273a42fc85f0a562182617c43b185d328615388d699270bec6494c9f85f61982596cb2d05a928de2c280b1146d23b646988ec8b2b049464b859502813276096832c99370a445b34c998316274613581da91bb27a44e848d391ba234a64bc125192b0a4c28283648e2b161c1e643158e2e1c4438983150e292a9e0aa82d4912f2a9c44b407b887601ea649c43b0cc132460818240991f0c1457a4c8d8a0e099c29846618b0e19841e64c8b904a129c4134c89820e05ba530c50702462982643c58705f62caa642c5ff0bb605d2641c2ab139d1d96016876502ed20b64138c0514391f2641686210f9132060a08a5d0a59215e016802510ad31fe099825e80f7160c03d4c7d805a05da5fbcbf70bb131ee009807298f30bf42c28a37879a28dc06a429588460a5263bc2f300ce206a63ac15b07b131ce2ff85db02ed317e0738c5f01d131c601287670b5316a40bb4a7d904e276415589f0858729f41614b8f971e09e2637c34317fd26d615289b5041931b615080c3041931ae631805d093e283a514c1c7035a22c24d9ca291366129c4d849c19382202c15b89a098d300cc0394c678b0a142a632c7d511d20ad446a4c6380ba0672630c7cb03621f5a52fc7d5035e22ba513c50714be2d2a44bc825144e203a44ac8971129229e50384a71411229644488a3114d225e25684ab1149225644b84a71129317e0b8830a98bb08d420b4c5b8ace15c42a44c59801a004403b4c578afa3156283812314e1314e47981b1115d314652a816e989f01440278260989b16141e64c45918e31143e748e391f6238c15488d89897048c5954b3b893e0c3a477c8ef09562cea477c8fb095a23ba624c2dd00ba0a8259dc4a711d918fe59d863e988f1f5446a82ab11bd18be1498af306ca19343174c4585562322621c5670ae213e422785429883159c2b884f90a892cce59983cc987f23cc25388f4987b0a4c1b24c3b82d2039a61cc105065d30de2b385710a81142e28583cc986b16ac6054c338a0e14c2618c053183930be2c18507095e14c43458678985b02ec10646618cc219ec2574c2b82b2058c0734c2985b219c2613c05305412e860798a888f0f100c3c3439795522e8218ac3970629110e0de8442956f2eb455b4be5884a2f92612c02902ed2e360978b8c94b302f452c4c2382b2058c0754c21855a0acc4684bfd88120cfc5fe4c1b971606e40e387d6948302045204c1986fa0b425b3c52116cd305e21284270af1304e2078bb0981b022c0438a4a84cb01ac132814097db016c14f4be997d20ad415789c497d32044153880e9753004c0968ba897cb119420583f4941f10b4150475580ae05ba366c755141e1b323aac2fd05de1b22367c75505fa0bec36747558d9a0bfc3aa4b8d8322097a5b0c1c503962e32507c2f30e61033e5078b61019e034c4234b618f6e03443fb4a0f92de206c066885c91470cf41a188a293eb09b4138819a91bb0aa415988dc93d327a415482a7141d27a64fa82b313d1061e20e818687870f0c05e816e969b0e8c44d4b2f892e0fd2582c0b105f2121c16a4383812a0e0c1684ac5877e2d82545c171061203aa32ac4fb0a8d0c5618a8655078d2a26269822686c716145a68362950b137419748138c9a1a22310c62115121962316c62d0bc1006e017808b00351f0e37982ef0dd91ef60e88ab48f730ccc60b4777882629923b0c3f917c91a7659782d48c4b014403b461f87fa2a121bbc37717f5168e1f58bb08a172b14298450387820f0c14b448b877a0efc1d7437b805a2fa218cc25d04be08ac0c983f4859711a4165429780a60a7a0c0c45f08021892093c05d1609012e2c48548808b304c0258c0d0b46060460c804509a20cc40198019001a2b8c2ec864506320dd41688ae30bb229140938814808b00640c08c0d080e168c1988c1909a218842ec85e10bbe191433a8319062e13bc1db8125029615f428285590d3a1a7c327861f06ca0dec041859b008a055a14ac049030d060601c80330301012e01980390096060607a87c48097168c606804b09a20cc401980390032002c0c087b90f86101c0418b3f07de117432283e70b220c5c1b082971835) (ReplayFast.packedGroup 6 0x131c0eb8ae1122b26bc4ce82a7134917a602485e891df340416cc465090102ce059846505b207d42f788ee8e0b1c14589873291df340424042d985b21cb244ac5d50b7118661d28a8085b300f4397858301663414232847900de01b424181f5112a2ccc16c815b122a089421d86110c310b660ed8b53017a160c23c84830ae203ac17682d9171207c404c8161122a089421d861984ee12bc33d8618912b00f43978583016611e4030848304c609ac649843b14c21c5a430c5770aea040c644485f8aee15d468f821d15a117be0b880bd060a03aa059c0b302e2218401e80610aee15d40fb81e308de347c10e80b702de03ac08e83051666098c0a0845b88b616e21b1c25d03a2098210ec0931a3d02ce396803d10c207dc23785ef04c62ccc24d8abf1a3e024c05b875f00da03240d1856d016603ac172815b05462c641d7821d11de245411a8233112a00a45d285e10b56184442f814b181627e210ec263007a15c40ea825f0ec902ce2f78263007a2afc43081f71a3e024c05b807d03c6018406481a30aee15d424182ed01ca05bc08e8b4903b605f43478133187e1cac38a865f0cb616f42fc813d00522e942ec85dd0c020d8c10e80f5040e02cc2c84b49807a075413185710eca096c1128cf10e5526ce5bc87010e2e1cc428383bb0ef517be43081f71a3e02dc5a480eb02b62afc01e8571180a26cc21c81d504be1c3430885ee980b2d2401e81d709592d2655f886103ee347c04980b7007a01842bb857505da03940b7811d16f21caa599cd03094210bc0ed4abf90c207dc0f18abe958b2ccc15d4abf8e821d0c2c382fb0d4a0f324cac02d0052221a48ac57104ba2d4c0ed48a7820e28aa441c2a305c9218601e80e110c212b439648619a06125c24d803d01b2038406f80a300da15dc2ba857103ae345c5158105149e3244562864705ca0dbc151483b8202046a01ec03d10c203a425b8d0508ca341c16e883a90c307d401e483b8902104c44b47538ea60e4a408c0bd05c91d96133870c8ea70e4419183b28e37007c2f3468f80b22d4a021c04300822452285c9cf141227dc22f8765010a12a60f78932807b12a401e8cfb00ba077201ec86119ae0fdc0d1803d01d22b8463281750bba1804064856715ea345c28582230c230bec395450b939e2824505855517fe281419883b2895300f425482af9a3a0abc15c82ad10210abe41282af13dd12b645384ad09562872254c03d01d20c565708be8807b218418a803d060a340c6808d0703ba29941f78c49112d00f618a80a3014a218418582dd007a018e2b88b86807b218418a830b05b20b7417680c90ea620ec13581a303de08ec11c8231095233ec0ee803d02fa018c3a1873f0b0a184438c40639916333c61f8063174a176460289fd1272265404280f30b2112a6241843919ae2b841fb8c4702ea1774300822314fa12a4395868f0a160d7c38d8abf0e71142e28585ef0a0a1c4a41dc1e10002335a3a9c861062a0c2c16e809b0192068c13181e119ae2b841fb8c4714fa05d42ee8601044612a4441872a8e7b2e345c4431585da21840648571185630ec0fb8d2303c60c1416e82d91a3e0dc4008831504c607645a9825d044a32c4395436386c61c9a18ac1f71a3e004467d8cd707ee345c68a8439034615b4241800104d608e400e883b0d1e0e441af871b0ea61cbc2f783148e37275441182ab13d91a3e1d98b490e3517be2c18c330d1e17bc395471b844629f439584a9076a0f34692865b0e7a330438d4d2586c6142c2838712980b129c6024d239a12341a690c93703f6246268fc46f03d9347640d8a070562279a68dc81b139e0adc5034d1982722242689cd130515345e2068cd69a2b103c66b4d13801a2c42688caf70615343e216829c9877056c61d4d0187d2340267ec01100160644519805e99f707740f0826b16a532c6678872c9907237c3ea82b111e521865a78d0f092602942488cb1098e338c5708861053a2fa65f48c8290c3131c2268ae10926123c248857119860dc4507801307ea0c741d9811b19ea2182641c9e71906206a658cb4f1a1e028c05284910926120c2b882ed097207840ee8cb102fa2e1c1358cfd13d216141e686110cbe196c389864f0c7a33ea116cb8d0459338e0ad8ce29a1f03a425c848f03ee07740f0826b16a6343600881ec9077180c2ff85ab0bb605dc41d8c0b11c9341e2508d031a0d342e4fb89cf14061ee45024d0988de07da683c42f03b91d163a2872c9a0b102c66b4d038aee15b42ba8567182e335c680c3eb094127a64f4874099fb1c0439d8731016a33f2094c73d0e6604a438d4b538aee15b42ba856716a533fe23682ce99fb1cc4094871693d31c1439e873313d21c6a67dc3650e1d33e6044808702dd33de01c834d051d2a9e02b82a086cb14141498aa706c92d4e55981a082b305645a94cf58e560bbc3914ba98922124c0748c270ae22b1c5d483710172056c075452d84ce14b2670c15b19c133ce51685588d270e6c3494883874a220c5c8413f8a0a049409f8530985f099c617452d8afa0454276852c99e31c5430e827499df15c45c682c70266283c274837296d30bbc1498b69079933b6212845496d32da459049e9816a0bbc09448dd93d22372675c32509d533a60dd87e08a5b048c283852c99cf056c1b74ce584ba096c097819c99c7)))) (q (q (ReplayFast.packedGroup 6 0x1ac0a04085810a118a2bac5770aea041419547cb995632d463045f3837e1f6a0e5c6750be506de0db81cb0fae1f2c0da87ce8397072c0e081a70fc5072e6028808836f06dc0e581b3037e22c20dbcc3f115606dc4664c3f838606a448748fb88020fec47d49e187fa100c20489e0986710bc0ce4c0583561f72357c6af080e10244b147f992b626041a1887c8f9b1fe40e087cc83030d0c0c04bd18fee241c0d488ba9753259c4ad82ab0fed2c06580896e974f259c3fb82b112f92e0e3fb897d036e241a5bcc73f042e1c025b4c7f71176070c4be4b53900e232c0d4890c969b0bc43704b49887e2b22599c441087e1d62589c40307f223ca580c7f7056a256a4b9c86d0272232a4b2c40114f5255e4b3895b055225f23b8c9570ee2257c153896892af255c4b282a912e52b6e308872c8e930e6c3a4470f84ce1c3a568c99b05660ab44cc4ab1887612ca546c571085a330c6874955908e25f445d892307fa31c2428cb850e2d179e07985e68f7325ec4ad896b0f7225d23b8c2ad05662552295c94f12fa14ac4c044b18b0e12c23a9c11516990c6613583188dff079c05181f68df70e7c1bc45cd8b9a1562361c20b03b117a65ba83ae85ef05143a942e1884617a2059c80d019a2142031c2ab10a900f603182e105ee1cbc558803d151a124424783f50dfe0b8424986fb015e00f403180b30ace120c2b886c3077615f462a870c8dff0b8424987228df715f424185710df60eec0588c550dee09ac11582c704ba1bfc08e8770951b02cc55f46c384d61b0a059c48f097212dc05981f714fe07b2355c04903110bde39582f705c2128c35548838ebe07da17bc2e10926128c3a088830cde0bdc59b414380ce050a51bc3ed05b11aae33786aa903f0e9c58046ab8afa1aaa317c06705fe10ec28281250c5d1dc62828a708d7733cc13c46b98d721aea38cc02f014d1c2e3b8873680c700f4031850b17e633ea35fc861002d1a3e2bb85750d1e2b6c0d042f785ee1d1a350c4ab0d411ae6385871880c70b8425c844d00c61ae4212803d0d7e2b1c2b385710d8731d465f46bf8a162fcc66e42e1956204a6546872c80c71ae401e857100c62e3451b82e1156200f435c857100c62e3451b81290906268c3618d17076a161403382fd06222e4c40f865b0a4e1752170c6bf05c12ac601e86bc946f00bc03946bf884a1134247849319dd04a635c84251626000422940638d72109404d803d03462ac425184b50972124c5998ad100c6099c3878717174e019c51b40638926120c09486bf14fe00bc6138062966700f421286b915622c4c363c6c704ce1aea589c4b509461ae40d18ad1937a232c3c3845f08c226ac3af89269563268c2298001177a099c35d870b84321bda094c70b02520bcc3994a618a160a8214dc29b00bd1dbe15589f28d731dbc35c848f092619c425c81d303ae07bc11c823b0e0a034c3f087d5102a20a43e287e9112b07ec31046bf98ee1cca35cc76f007a220c249848304d61ae435f86bb077602d462b4883807a1b1a3b7c8830df2086401e89a304d61c6428381d704c6120c0338b4b0afa1dbc44a4883887200f44d1826304d61ae436285830d7601ec61981fb17051b0e36188830e7d268e3638ab10e85220e10c8700862b04041aa42e185c215b42bb85750ae20c5453c84931a1e12dc157485f90b60ac44324713903634644d7431585c2124c687848f062a02cc25c844d1a262fa218ac2e10926343c01e8315194d1c164748cbb126627dc448862114150c5625c831485c30b843828cfb03ba017415742e185c21c142bb856d0aea159c60b8d031a0a07dc3af8d1f0022023c44142e1807a0b846828cfb0a17002c5e842e18e0a00f417080371a2a0abc2168bd105450b8638282e103ba049c5f442e1807a340c1698cd707ee1c140d18be918ca0b84367850a8e0b00f418840b399f607dc0088d1e807b02cc5a7803c843b02d4103403d807a02cc382821d157e15c40378ac704d62b4210ec713007a02cc0368493141e128c03080c903460bb425c821d023a217c11185ff0bb6268c5d8872b0346313432f85bd027a2e944d9c8f311be0aa446a49a383460fdc0ba88f311be14ac15488f7082a235242fc03d01661c1425c806d0926283c4d189b2843b039406e85770aea05bc10e885e9347268c3824713807a02cc3828a61157e15c4389826300de2b1c568c22d0146338465f4a618eae00f405982ed10be078c352c6a5166d1c4e0368493141e15dc2b685750ae2298455f8bb115a229e43894ad19762131c0eb8914957f113423f84c694c312e40368493141e268c4d9cbb104d627a242fc0e1096e07da382c03d01661c14036847f176212dc2b685770aea15c453c8493141e1c4e67a8cb88e0b00f40368b530166124c507806f09061c1442f826304ce1c5c37b870f0b0a2da40ed87130972113403180a31751217e01e80b30e0a298425180c90346088c2ff85db157e131c030849314c20bb4072848303ee217c08e857d13652afe0d181d7109e232c4de8a81804a156a4f4c9a513760aa44ce4705807a01b45a980b3092601bc241870504c6076c25c844d15022ea44f44a8180da01bc0518493141e120c03189e88e0b01b42498a0f0e0a039426381d718262452382ca61092601840fb885f023a050438285b894c301b42498a0f01c2) (q (ReplayFast.packedGroup 6 0x1e1400387af005a00140238799047e1df407981f10f12106c0b5816d02be05943c881a503f60614122823b0f3500163c28081008e1e643d8802d0812001c3d7841b02d605b40af816503e21e240bd85d901de2ffc1a1877d04721e6c12281a715121e4400283dc8103001c3d781f50ef1011e5e287a7046a1ec419b8bfe800f001c3d880470f322f1411b87850f4e1df419c8bfe808f011c04d827f083e07fa023c5530f121de43c28081004e118400387b108021d7420d816b02da057c0b28b3f148629040fd820104062b8c2f085dd0b562a5c050847b047615fc555879b048a011a2a9c41f0efa03cc0f78779004e001c3d8842183de1de413e875f0f4a106c0b5816d02be059411d87850f361e440d382451b06061220fc007047e1ec2003c40108361d7413e8b45066e1e9c5e2879909a61e1401680070f121d7c0f787a50ef2117c0418bcf15c617642f08553148a0f9c2d58c090846108420f80a101621a72003c785005a2d141a1877d066e1e9c5e287990802106c230817b0bb2290c0778d951512001c31481e49b2b106c0b5816d02be059412282390f35060e07784d301e60f9c2c8818315112d165ff878487830f045a24d9387e20fb422b4b9184f21a9430d82ed0b9603ac04d8b908bef138c117450d87da1202284c613074a09e42ea85590d322e44284850d0bed36461af8c1906b5363e1a78b349aaf00c46ab45cf8246173a582c8f1068223da577c0b115de2c12480c51b045609823f8c1a703521fc22f9c5f312012f3e2018bce9aa703e46a94d8d88d20b426c5c449089e0fd26c4c6d70df2085c3964d8784ce13b438843fb87f6101450f4bcf804a2f3a644c3ef07d6114a573cb6718c631fa2f2c27d0b1a12542bc45e388a2162413785488ba709ec0958c8909ab145c12e43e3845209620c4c40f15cd03de56384c4808f00940b985d91486290410084610806177454b80ef1472178c2f2857f01ee062402384d50ba503de1f18421044e19a407b815689ab13545384d858806165c5404c35986a17826c1c45f150200943c385e1043230d2596c48d165936061d2874a8be302042c843dd83f60f721f0c41317850f7604083db87c20f741ed85f103c90f860bb8bf70bb20f8452181e497ef2fdc0bb44f798c6031c61f44f189ee13c41fa4d7f958e132a6bec235058d35ee214829c828f0d3c6b94145828e05126aec02f1ab935e60b883d4858b35b41fa82c5072135de2148bca96bb0e9c5ae881e9aeb103427f4d73882a0a1a696c4111a5935c6192836e828b051400b4a2784ce289a673ccd30a2a339a6b7cbb101d12f3e5e78ae29adb15342a783f49ad7124c5234d69817a0ba26b3c039051d359666b845308520ba26b1c09505a13586213851907e9357e2c583d29a5b11a41fa4ab98b1634b21a4c3491571357604680169ab7022c00b4d59810e02345234d578202005a6aac58d07a5130e2c684c29aa7135c113479788121e5a6a8c2d7187d353e13d85170af12c7623e8b1c981f025c6074d4d892a132c2648429154e18ac173846b012e0b441e0849504fa28c455e84e31a66350428c854d09d5352e18380bb14ae30fe02e8c3e9a93112c22283f48f6b1ed40d0486590aa216c1548864987f10d415045338a6630fa6a3c51d06e135161f783eb08ad2ece2038bb298a3314452b4d438186067a69cca531a720b3a6a0c4e509c215e269fc5190af213941b94d3d88260a2a69dcc1514a634e605f8a4a9a6f0d145844d35834a0a52553cc1d08522a9c02e8a5698e731cc10f4a2d8856067a2abc57d04f228b42ab4d3389b613642bc4b5583a62b2a574c58901e11e7e05a8ae88f371e7c3cd816e95172be42c6830916aa2a2a298c55d0a6134c620584529a5f144c28883f49a5b14542a04a69981629a46044d2b8606124c2c684ca9a530da4693c05b0545349628a8370951702ec5454cab891202bc5554c9187d20fb46618c9d065a004c15048a98fee25f415b895a8da71b4c36e470b8e161b020dacc91195607040da88a89a1f0a746878d23886215e2682cd0508b11dbe4ed876f10511b4e36982190d6134760938213093e343a68cc58b07ad341e00b8ad500a2084a487c1a50372243a542c35f150a0d5a558c58315610d962438583087612cc33c867f0c9e190c1b24d0583b210ac2294cfb87e2114a679c3f1154d01d603a804d00a60ba2648c951192222da02bc2a300ae291a678c05300e9257e4bb895f067221fa677c0390511337e2b68563098933762b1856b0a81334e2c583d8999b16242654cc9885211525f0cbe102e533060dd8a8093e7287c15889f296f3104c2404ad196f21b6a4cdc99b15a2267c15389a691f7102447d496588f2259265fc51919bd32ee28d8cbe996b146c6664cb18a2e3322590c48d164131fe2908c7e98c710d46314c2988da30a260fc40b183d2aae17f8aaa995724240d388bc98d710bc6354c9385ba283a648c1ab1201322e36b82690e5d31de07084c698eb003c009807698e3256c4b782a712cd3186212840f08a9315e1c0814895932b24626cbff13ad31260298a0e987f22ec4be81ab120d30160188cd29707104c5d847c382c20e3a17ac2f50f8522c625c80e8915712dc07447e38176039a0d8c9bb036224323e5c42f03351b863e58b8285eb1b9417a86e08fb710b416e84a088c7) (ReplayFast.packedGroup 6 0x5220a6c0350136043c04480fd1456056418482ed08a2005c0ec817d032205342e485c70c1a197427b88510e8113de27b83cc843b123410e4c238ae2159c2a14a6b80ce29ac5584c218856103429d8a671a6611cc1fa4c11885a348a604cc2301312f9e272837f065d18fe01484d389a62eca149c2930c7d234e2b684ca82cf05940b3437786660dda3f8c1a50fe11e5e01687968103125404045e5877a17921f1c12b07c50b2624b82c88c33160430c422d8a3608b2347cc2111a510be217868e936b144466848af8c5626d2326c0bd148d16ee0d988ae82a316ec0a842d5852618f432682d50aba30f25e7c77918592e6624f8cfe956b10ac0ea8ab48cdb02f43364813997a204c5cc46d3896e12fc69946658cca1b4a5e2c1390fed2efe205848093330ac44cc48098b122b623ffc7ff055220224d3c2ab056e269a5bfc4bd112d17ce3f885f29697145c12f477b87761dea5a2c5830876289a5a0c12304ce2d7c5a54b3f8926131259ec55b09891dee246877a960b0c2c1888ac5817a0baa51fc2931641059e0b3857886ef00b42048a3f06ed2aae55581b9035a22ba555c8bb034e241a51ec40918f91aae28b825a8c1309146a98609147a1aaa4f7ccb9054e0acc4f74a8b91be0aa44794a5f804a020c5a0437b88120dea524c01f0806165c0bb45e38a2e178a508ca5f034a33a244cc56b0ac61512355c4230d5506d644c89db11420ce450a41b1836206d247ac253033d1eb604d81528a0728444ea833714350e3e0638a4884030fa41f8844501ed07f65178b62808f011c555820100a6140c61f8435145e27840998c59071e2c7403c841f1ae207f227bc5850e5d0e3e1008047158a2a2c02382010a0613dc3d68c3f11ea291c2638acb081a01e43d684c7155623d40c48a290ac62bb40f48c5900a601dc629803118460b441c7831b160a0e9c3924b059436226c4ea8c6f11e12a2e02382010a0628bc4f08aab026601e454585e8958b352c03c45038402140c02387ad155623d45b18ad31862014c1508a0f02ba05a4562858d194e07c43534ac5886209f45148579061a2a741eb837f06dd2aae0938b63052d23d603c85890176352c6a68d1c869b0e240a4420180f208040238c3108b210e40308291069a18ac0f182790c2e18c456d82ba8a532ffc47a4201808e09f4281805300f201dc6298c5918ea02ec0198d1d141e30fc21a8c6b145e18ac2f789e1026614a413681f10476163c20b85791ada052410081fd148d14a60238079017634740298a0f145e04cc61f862b00ee00cc16381e90a5207c462e4a0f96c6283c10943878af20e1c5264a97989a23ca2f4c5e907652a2627c8546808f011c03c4a838df2085435e4a4d9a820cb2514c4c9099610a45674047808e1b5a503c307098d278621885211795249e2c3843b158920ee4e78a0b0686224231fc63f1641011e023883a8f5302f418380ea808f1ea402984291a8a2b3c023490f96320eba023c04700ed23ee1d28a828f531ea46c44629886214545e541b18c5228a40d8483b98c614ca3d8c37f0aa11ea63d483071862318c3d7c5330dad1ea66c485890f5a1ea426547ad892631223d4c58900a610a46188bcb017a124c52d841f08d216246298ce101d635241ee815f09ca0f023d3c05318a51e960b88cd28f47119423385788f37048c13381408ea72aa41fa846b14951bbe37987530ddd1e66582886c8f2311942358afc8f13082c0fb46f78d7a1bdc36b4785825a0f7226ec4dd06590b2606082c887f3278447d88d907f2235a3bec17101d51de65b18a528edb0c7c1ad475d80a600bc6ad42178dfa085c39b46c18dfa0854360475b87660ebc1be835a8e072dfc1d946c585ee0eba101c3f30405199633286c50e051bde10d872c8d8b0854362469d921a07ec4934529886a14a45174629837a243a2adc4950079154e2b2857109950b261648a468a5332ec1fa42a598c628bc31582c70549071e0e381b911e5149e2c585150a91108605d8212883f02f42498307148d0f7628a836e86a30bec59e8714869b162c64742378a423292101c1e90d1908060b780e500f107f616881a9182107962258d2e8353303c31582cc830f0fc41f68452830b067c55780551495060e1a88cee826f2efc16b828b001600345f382a08103062c1094047801a00bc5884007940e075c4d74005942e129c50c400382ca000c3cc8bc50ade00141c787a902be15a41eb816b02da09ec2b98235046608c43d883590f3615141cf83a51b0e1d6a002c0030f322f143d3875d083605ac0b6815f02ca09ec13e80050f62134411982310f0a1df43cd840700520cec0d381770bbe04dc33a84ef0a52149c13386f703fa1e42002c0030f3200143d0827b09be08bc0078d8e80071e1420d815f02ca05ac0b6800304721e6c0d38245047e1ec420380050f4200e40ba85d901de2a2407c87a7069a20ea001c0030ef21df43c28029000a1e8420d804700661db402081a902e6176404087af0806001a040c41b03e21e241ee8790808f00143d08d3d00061de43c2877d00521ebc57184030bb2001e0fb80f3083609f43af84210f4a1ec422f80830305000e3c2877d005200143d0841b02da057c0f780370f1207d43c887af034a07ec2ad84610bb2290c51c865903ca0a543d2800300fa1e8c0c38a4d014e1eb460980ec800b))) (q (ReplayFast.packedGroup 6 0x31fa71ccae318fe35da170c1fb05c132b61158ac68fe3039406e816e87830f042bc47dd8b1208023c5c221195a05ca2f9c5f30fe206ec0dc87dc8f031e2c0d2878091c315942b488e0859b02541664e378f4e253a6cbc82311e206ec4bd4bd1961628465088bd08393256c5ff88ba837b07240de87d495572aac6cb47a7900e06ec465466d8f5229643d3866c9c6b38c42654e338006299a718c48f0922375226fc4df158d38be012861e9b3700c463a811a8fc306fc0d387e09a8f05f40cd8ab388362aca5cacbed1729191e1f78646972b318c5ca829c98d731ac11b416582ca366a65cc161013228ca560cac1036904d609a816e97172d3c1d749ef828a358a3a8c35f0e970d6c1c083ae873b0e8c3a8839d0e951f363e68b8a89ff33bc27f49c5997227bc4e282ad13ad348e6918d4707e920be015882e9bf304b46fc4e2d836a1c923f9c6870fe538ae527810506b538a612882729c4718947114e2787d20fc427f4e258fd20ad44964e2398b228cc6eb4e2183ca352467785449c3f09b47064e1d8a2e09b42a44e1b89f635ca70cc2371c2f30fc5b34e158bee09025f3cbe706b5384e21385229c2325f4159895a9c1f296420f8d7708d23582706cb9b00951d960ea8c768e431d9439048fd81be23f2705ccc302d2291a704c51b04b9381e53f81d894ab05a452a82129c0b011c5b38ab49c0705a45764b7196e2295a700cc210a8937fe28d82609bfb11dc1fa4dfb9be207626fcc31f06d937de5658b949beb000c2bc4df3897a2fa247ec0d9149e28aa202c4050812259447e4df188561ed26f7ccef1a1e0d6a42dc58b15ed018e3db806310b530e661c85789bdb08c411c810c9bd715c42b385449bd3355c0ff81049bcf148439e4de58852351a0b5c57302d60dc2650c117002d26a64ce89af056a201a405c9a110160aac4d448df91aa0a9c46f4ad79a5e1502476cad70a86145c0d048e1805e02346ae8a35020a0dba347c68f11da32844704dd98006376209ac0110269378e16381269bc3343c195416d82be05b407348d38ac6234a6efc1c5035a1f826eecddb19f205226edc0e301b605ba6ecc51b0af1067e02a819e8a3b004428e4dd784be08c41304dd598fa30da6e9c27d0af2084c28d8433033d36de24a827d0b1234bc2bc4ceb9566067a28ec00b1b6d0f061e0851d07e9217e42f87b684cf1c5c1338740911b0da40b748859a1e0d623e0cd6d19d51efe082832a8a3f0d0c1a089d4856f0adc44487c70556223215bc51f056e0aa43e0451f8f7e0ac4442451b8a3e146c1fa4dd1828a0e426e7c49d093213c461b4dcd88e215e26cecba30a8d229e4538d9c919331f412048c7918e233415488c89b9711ac1fa4135802a04d26e4ca4f0481371e46a886d067e23c21aec10506b9371651580b90131370e2b4857709893706001816e913f227c4134dbf98b6139a47ac43311e9227e09c889e9b7b05f420d84e304ae1e8c1fa4dbb8172039a6dcc17d083605bc51987b49b6f004c6834db583a22c326d9c26b17b536c62c48c5b099536be55981a09b5b012c2a384111a5d03fe07f80169b57369412f4da9812a05ba6d3c15f02da03aa1c6cd6d071936962b285710991229e04988a69b47260445d863f1281366e2b783908b53101c61240d181a200942d48d9a9b4328d41b6447588ea2c426cfc8a714563676081816e9b3700946054d9988be36125e0c4f117810b0e22f82c29b2f253c46581a5121917c652b8c610425169e3b385f10b4d13de0098011088a13da1c4c38902cd36566b683909b0f25fc4bd8555130130e66b68c389b07020c3d54d7d821a02e26b8c34b1ae535be3bb84131add1bb61838a5a8dd704ac08646b78b12114456c40759ad201d2177c2ef05f60bc435a8d690dd50bbe37986b705de35a43764d5b9ac22e1a6a9c40b1991353e1b3837f070215e402d8c9294bb016402a816e81eb134407a479b8b0a323452e879a9a9b024c0b7473d84d61cf268fc20b1a3d35062b884310c9a0a8269fc9730fa9136627f8cfb09b2136c25c84c10af133ee67d84fe9a670d3c55d43bd880605d202dc3bd00b530861de8c2098230ef460846d3877a1b4a3d1c3bd0f450e1e1de8386949b0ef452645f7877a17da2e9c3bd0ba5348e1de8d3e98a30ef46284cf9877a33e2687c3bd1a8133be1de8d3299d30ef468747b5877a1ed260fc3bd1a9d305e1de8c1696c30ef460f44e3877a138a2cec3bd0b3904161de810494e70ef45394ab3877a2aca55bc3bd156d14fe1de853e94cf0ef45334a79877a29e2528c3bd14a1293e1de8a4e8af30ef42bc416f877a05ba3e6c26316c2306c3e64c39877a350461c4bc19a5e15122d6c3e5058116862d685a095c701440ea8b0a8c3f2f0430f47ab95c600945e0476187e20fb422a442388460f9a245c4d10ec10ef61de848b0f5533461228d52949306ec52443bf885611521dec3bd077e1d261d2839f0ea10e8e1d187489983144c2888571163a139a55fcabf158e35fc2648447163932f62b885670936125c653cc7d0a89329611d8d7c98fb13e427983f498d7318c5b340f581ea0ce418b4c5d8a2a15125cfc58b173d1d5618d836c80b7016c3aa4c4d818a005a61ecc6305ce30fa61ac0cd003e30d46604851922e1f8415a891080bf10ac214805f002d13de2258308829b08e40a643099ada) (q (ReplayFast.packedGroup 6 0x7642b2856b1b4a06443768ddb028a26140f78476880302940518a3304f6131c0ef8b9b1bb6064412e810f820e2c6a049c40100de01840a68e3f04f603240fb81e30ebe107c28c84c71736274407280dd0e7a30fc03e809302de047412a854b17621054120810f08b604f22a5c8651366009430f87ab1439146671f8ae3088e11341f18a2b03d6146c66283f4880303a41838c3b034605342518cbb03c238ec223844d03ee0fd4529845d0a3216642008d3f0f0e227a28ccc470f0e29f2200c84f137a253c4038d8111950d5e1c983451b29057e57081e0829b057c2f988a70802028c0528a79146a152c1ab844d088e39140ec817d08362cac2b285711b4a146437680db1bb60e5c61f814d0342004c6a587550bee13641204d4b8146029451a8b2d81c63772595c0a5014623c45c3805d17b62c6c05d8327072d29e62f9815f114e0764093840102be39141ab8ae1114e1c8465348a78a9617cc1ab840115c20294051809b00da038406f80d91b4a229c5158de911e1229e20080e106ae2b84722815f1aee39222a5c1f508030d5c2a580e9098212f4183816d1162057c2f9844d088e391425180c903b207dc529840115760a2c2cc800b001e068405d85f7072e13d4120454b86ae152c2f981f71c8a057c25180c9114e304c52984018e4200fe200803f1379229e037806d089a111c20f8a59060e2af404b82a31b4a28ac19388f08a9717cc1ab8e4502be12f46708da70a962e0c25e8447184e39222a5c5f300da111c52c82a3089a12ec25a8b1d1c1e11ee687836e86af17cc0af8a7906ae31dc0f043578be6057c0f08a79098e337c5cd8dc30be6281c0af806f01ca03742a58af9092a079c23d8d391a96341c1b988a7149e041412086c505ee0d5c1d1c41517610d5e1ab872b07462cb22a5ce4502be17cc53c8dc319be131c176806100da039406e81db03ee36bc0d0857b0a9605bc08e872116561caa53cca791c8d392e07089c49c931c8448a4e478be639140af81db17b61c8471e4e4582be17cc2288cc100952aae0f581f68be72aac2f981ef15f12aae55586d69633041c0b74aab82be2c645578aaa9c6b2d4c36b45f3963238d4074816d097a13042f98e45081e0a2c0fb8acb08ae00345698b43182d39162f9867d163238d42f9815f1c87000422b8429194f267440382ab13492d1e35286da8be738d4074815f163212f445884c102da388423d844b060e0fcc2f98e1b051616640078bde8be72abc0fb84730af214546bd8c470be61b5a23dc1e915f110064ce884f137a26ac200802708f62d1c60541ad888a162465341a78836069c0d6877e93db15144f68c7c9c8316242a24e3582be2c6436b8ab515551e063c0841a9c63111425d847d194f07946534d81986a26aa665c47d1b592c666658b190cfa36026fecbff133d36060af894f008e38f2691c0011761332e0af8cb78f9a1b5a639c94f008e27a258cc15f1c1a11f40af8dac9587332c563415f82be2d3c3954a179a8a2c424f6c4731be924de1c283ae8f7b0fcc2398e130af10f161e287bc871b343c1c648f1946a0dba3dec3af074a1c7650b89ed0562208a1aec145002e0ebc1ae415f8e3a057c0fa87bd1b0223c457081d303de2be404d83c5047208ec48c835f072a1d6c20f8cf515f5243e5638dfc91e307bc57c81f5014a028c2638a071736077461f8b8710c70bb424747bd83ae31da38ec15f0e3a075c0748307097a0bb461581d315a6113422381f714a60f1411d848f0f7a35b458c47bd878a0ebc1d289fb10c6361c50c88f1186a208a38ec7bd0e3a03a418382ed1876057c5cd81a3094608e40ee801d187e0dc44168b13091e07e45d38c7319051ef638e80e9060e0bb461d816d02be11f423f88ab03e212fc57c81dd17b6348c0f88af9091d0dce0378a2b146a04141b9471d926e131c5038cdf03ee294c1768061078a098c064823904761c7448787bd16320ebc1d289fb1432218c6c188f0921f0f145618751121e0d7a49bc15f1b0207c45c181d115a60f1411c823b12321d447184919878a0ecc1d08a1b123225ec49b81fb196d38c6037835f06b61d6c3818dc49b0309c40af4c4b816e2c425f3c09303d90e861e283a09717041458d47bd81c22ec40fb83e907d6024c3de8ad303d92a161ab810515092cb614b89b193da285c15489d48a7f2f9c1af448f8e1a1be43938b2d0e45057e0af827284030ecc1bf835a82bf162424782011362057c18384a31896112c25c80030a7e198c6b68b8b074a28644fd897b1046117c52488f09897123c3364b1f820a2932336c5890cd929e60f88af887430e846c0448f82be12f424749b19362123a518c0030a7d26c60af80e118b212e425e8ab515a6000c58881f708e614fa247c589091e19b671884c4891f162423e847f1a5e08ec2a0415f891e057c33684950f960f1467a881b12de245c0d786d68cdb16242478a7901d1123e62c866d02be30c458f848f146201844d84b1f8cda057c6188c5900c21624264847d146226c61e2826319ea1c762c089b118961c72561c7250b022b0a53cc1f5099128c62258d5b1a4a0294670466d8b1238d20afc589083e124c376866d08d2132c518815f088a14e453c8b1f18b235b41684e3f83162b4a71ec9bb134a00044f482b11762201a71dcc3f085231fc14e4b15983a30c458a4e179c2e) (ReplayFast.packedGroup 6 0x278c1a089dc874f04541d385cc8aeb199c22c8b830ae91d2e5d68051175602ec1084741832e0fd22bac5750e77322c63945758cce11645c180790aea17bc333873a8c3f25f4423895b12d622ec01380830c3d1cee62c8c1504e6090c11d82310472386431182971b1226cc0fc81f10dae2ccc50f86db8db624e2286c3f30a1901c600780708ddb0d7c1ad83a9065d15d633381f10ae91b6e4fe86211139188e35786228aeb163c11c8231047609cc13d82430dae14cc12982510f4612041f483f707da104c5868623008e1bdc5b38afd0176271407287f10ea21c942ba81b48c4722ec4c0894110fa256c3fc80291742188c14146c186622b02333c03f00f117d632c85f51791193e00f8bee8be702dc604459583aa3812101c3eb04050d961788364834f069c3c0454b86fa0d141f582d1002a0fb4196451982fa2aca1a6c5830ccd0426084834c89ef11a46c84477807e317a20fc2fb124d086e10d8caa878b322c4a743438e5e13b4392430780620902116ca830dad064e163819709d1053643a8343127504be4ea89db0682221a095c6c10db1043e4b1893d117218fc43b409386f6273a01fcb4f007e053408785891c3900fe0a68093025612f401f812f19c6314c670412b829a00fc097812b1636053401f810f0b1205a40ad8161032612e460f809304f630ec62c81f7168611cc6288e20807f043c0a6803f04da13520c9c10f029a145c01f8093088a2ba41368ce4821f043c0fa8192845325c440e81bb11d5064e08781ef15f2028c052803f012605340c984c71736281c176822904c631ac20f8581079a197c32787230e5e325c3934229946609720c9c10f03de2be411680a3014a00fc049814d04f603242518ae1146608a41fb840d078a0c1c6ed847704c608e463581930ea235ec5d48c47132a05ec2ee8601083e0e846cb822288ef11dc11443c5829a024c01f810f014a028c5198ae103de2be41168da504c2318c5f4422d821e03840fa8093007e05346d28c4f18a5043e01f814d045a03a41838c3b078a11f423f80930a36098461f810f0dae1cbc5d3844109b732bc412441f8e761b6c3a0873100d616521e2c22d01d20c1c0fb8a53029a30ec01f810f1736098461f8cdf1856225c127c24f078a1caa127c39307220d141d9422d845a043c01f8093029a09ec127830701ba039420f847d08fe2e0c25f84b70a36313c03b803118d62e5426d8533086e2c7461c86d31bde06d437144db961a0fc428d8c4f00ee00c413d85791706136c71487f1126e08ec2a8835f071238b226dc6d71916246c4a7441f81263164116810f0f5e2c341cec3ef1621093e049822d021e00fc0a684c719c2154c5c1826118c62712116c22d01ca2be40f180bb17221caa116caf9021e07c426342299bee115a087c10f01d212f404982291a8a2c440088bd10dad08a608780e9029a024c6c98d45098222c413d8ad3159610342078c8b0002094c11c85790dae15441008d9703130e94395410f8126043c25e818918b2285a0c4c093021e2b4c565840d029a12e462c8c751a0e00c460984c1191606240a4800104a60e243a88e2c8313024c5698acb029a039406e827b18a20002087c10f08fe11f4670803f029a06245718dfe8313043c25d8093096a11fc23e8c13029a2ddc56980bb032e374c1fa84db09ca35b41d78355073a140c392410f807e33840a68da504ba08e411d8c13021e33d44e7883b17fe23a2087c03f19c205346d2825d012608e411d8a59008e041e3fc81c8807f043c0c4822d007e053413d851701b6028c0528a3301c605bc0838b1b1c3e162425c84f70af106260a6803f045a387c087814d007e145c2c4822d04f612e42bc84e31a9211cc0fb410f807e1624116814d098e13242258cac807f00fc0498a59029a08b450383071b4a043c1148c630c56079c02e841f007e024c52c814d045a281c1838da5021e08a4631862b03ce01740c4842901d2011c5c48457006210343fc8c8b049d107e0528b88849f251c5ff88b6845310a412f8c7f025e0a8a087c24d049e375a02fc1b90fed00fe049822d007e0294051814d146608c4114841f021e02e402f847708ad043e05180a5146609ec070810f1b55107e118803f045a024c63b8cb6807f024c0a68231083e00fc61d851908ee2b2a28ccd4504be146c23bcc8b000100fe118841f0126351411680c90946304c62c82cf007d107e1188093196e08b411880930192128c20f805116fa07dc529803e883f024c11881b10dad00fe645803e845b07d4116410f81be0364028810f02dd08b6116830719c2296423f814d08fa146c1158b1d086a375a116c14d08fa08b423b8dad083d11de23f847d0a3609ec25a84bb097a138c6708b1d0856097a20fc22d08fe053423e851b012607c457c84771876097c631841e88ef07c457c822d029a024c5738297083f322c71e422d829a093c126847f08fa146c6eb4093829a09ac04941938e960eca049c09303ea024c23f847d029a09ec20f806f0a3611dc0c98b1d045a02dc65d815b19c21ea425f84b70af2198c0f88cb888ef38fc20f89d108fe11f457184bd19c2116e28d825e883f11fc23e80e9187622ac28d84bf1c12097c200c1931b79024e0a68093014a028c20080e10eca369459144018126053405280a3045a10042268ac7088e0fd4519827b0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x36240118c5300a601e4070802f005615dc03a803f0f1e01240d3832a809300ac3bf802318a6014c3c6807901c21e3c20d857704f600fc06482730092304c3d2879503560bba024c2a70f4100ae02480231b3600ac6098353009e29942218547020d013e011802b18a601e4070805318261742015c4430d06008c03c8c53009e00bc02980e1007e18943138b4b0f4a164c01589ae888708e4024c4430c3e01240118c1300f200fc594802f0c4a15d46c444438046314c02980491826199c03c404980f2187c0118c5300a6013c070802f0c4a01245a585931229012603c803f0c3e1a0c31187610046314c029804f1a4a037c53980d918ea14f422187bf036a01e4011803f005e1894357804888870d7c221835a8d5f07bc61646238046188c03c468380f2008c0708c5300a631c2333c0e10ba1041e0118079007e11643bb80e1000212b4083461f80f2008c31387770c3e038401f802f0c4a116425685330dcd189e03c8023007e1164311cc5300a6392a30fc079004600fc629805301c211642e8c96f12fa0ab44b345cd828a0e4a2d1c11b0b43000c527459584f6040c5b54591802e040e0818b188aeb373c21045298f461a52269cc1907e62a42236c95b10fa0cfc4bd438987122c7a141cb330505110e1c0832e87f30e441684269914a09a42e6439188da37321c3c6e705f61b92015cd890da21d12013c7a90056009c418432b969a1b9a14bc2971796126c3264309983e33aa146c27b0a2e1e8a087c6af021d0096016802485071b7c36e4269914a228c19f8a2283fb05ac1e041c783fa1b420e0c75b05d506e60f487408363145c5c440779bfa2332011c0770046304c0d880770046322c69141b19512151c27d828c820f1b74134874280ef01dc01186670372316c39d40778cce071c10b8003038231d462c8079020e01dc01181b116222bf4683842100622ad42ca8c210a2e09045cb86c104aa1fc43a88724838f07040118aa5151201dc03c80dd0cce041c02382ed1b122bf428e81e913d2078c6e981c70b162d1a10bc3ef07d611520e0c107008e008c3338459191627a2083c1b10cce041c22c897f12b6211c0018079019231d445d8bff1b060cc44b58d9b0ff221f429d853506720e1c4ba410780ee008c4a7895700f203244be88bb0382187c5e6895480ef01dc0118667020e06e66768c4108b1041e03f8077020e10940118667037237ac20684548373199c22c410780ee008c62d83c480ef01e4333802300ee06c403f84590f4a011c06481f703c6041c10b81b905de2d1a10bc8df11d1041e023891480ff011c4e240778cce01fc22c8c7100a6332403b84f90062041a03fc079004606c403f854719c203240fb823509aa1dc451784210ebe187a0a8ce1112dd01fe1e28023847608e418481b100460cc403f8c13006630dc62c8c75051a18945b283eb162101fe0118667061215d4023826d04c6018403c8c7500fe2ad40da83311b122f3c210856d19da0fb4195832d1a4a04740b08391072a04540a8407f8aea008c18481b119ba30dc0fb81e304da199c02389c505da01e41988d8908422adc2c583b3168e2d243964049842e1b62011c667061215d40118c13006630dc62c8c750b41008e2ba8047061209b429282630362199c03c823103ee078c1418ab507f2012403f802510d6008c41c407f97fe009c417404992ca110c26988ad10d620e446888db11861e0c02480f3175e1a0c0778591174201fc09185d104f1134e0bd85d9147203246c48bcf03f214a426989131a6a271a294c84b1b062622221cbff153e189c33a88f7175e23121fcc52911b227944c7885709a50a0e1fc85a30c4623541418025804a00a441942838506110c0bd462397fe2a2a2d1c8e317fe2762141c8d7131a134c4f1410f821e2ffc14188c10ed622d22bac1b103ee08ec18485250aea304c0198c3718b231d468385a303d915d6357823104721fe40878bff106a22fc46088b50ed62a82199c56d09d62cba184c3330cce0c246c4433398b20c240d883330b462c42199c239046208ec1998272861308e4118823b0362199c1398575001600cc19980470c4607dc0f480470cce116420b827318ea316403c86f10dae2ccc37983cf06121e2429946f3959226ca378c04704e62d9c0f182ed0cce116420b8c7518b201e413180610b1e0c243c485330de61bc44d98ccf0876275c6378a1e861302ec13e84211ba609440cb83090fe1188e22c89c48aeb31d462c8d070ae2388a199c2430c450a961998a14836306c403c8667054a102c3c842a5836201e433382a508221e42152c6670aea01e40d882a503e221ba2d0cd071b110a962ba826d036201e4333874a836321dc20886670ece06c443b84110aea13ec1468956836301e406485a103e221dc11a84110cce332415281b112a921de2d085750cce151c43ac40b0ecf1dcc22a45a184761d9c2d084130519168603c80c90aea1494118823903e21fe42d0810e8ecf0cc42ba807901921494118823903e216845c1810e8b432ffc41a88c1116621a401385a10ecd21be6118afd1b1121964378903067224122c9c5930dad1bd60418e2e8de71a9437a46f18de232cc3794845965e0ba240ecaa904251ea6422802310ed1e466c487658f2212023a5c1f10e961d923c0cb7716b51d966168d888dbf10fc21d86de8b9b) (q (ReplayFast.packedGroup 6 0xac4e182ad1391028623c82ed014200f4477832f060a0b32050cc2d1675009600389c502da07442818421019208e40d1800708f2038407280dd03e2255c4d98335004a05d42f085ab028a0cc41af81c107520c14165837b0f4238ac515807d0142214c420883310b2225441f4145936609ac41781450e4a09a409782a913622ff4445414581ba0394070806d00de0ec40a2869f036a0df46e286a98006041234fc73905da1bf439b8711091230ba0e0c1c10615140e11c826b02da20bc0e8800704c627143c8832f80c211e4197835f072a255c35c89a3024605042be85c10d3e1562197c32f12ad13b65b186a8852b290c51c865912520a5447f4465864637b2216c0c105d10cbe4d1870b09da15f44d186b90a0e048c6404007800e10b40b68c49093e36d428184650d2a30dc19781508e9f05141c946a98d522e62281c0531925024e04988e8800f08ec00343898aca140a003c38902da008c138874f00a6098c3b982a1054602f4326823910961d6c56d8006909705c457a88e10ef90e263a7816d01ba0394011827103a21084029877305420a8c182858f047214fc0018725036a04141c4474f82da008c138816d0046014c1358073006208ec437874f0662072419889a310962a5a3a7c74f13461ae4296870a90df07c4346484b88761cb23a7c7f90e491d360018d4e87f7000c608400786be0fec003874d08761d3a417c27100451d9e5f88d5c865f011c6248b63007905b60b68ba9065e10a44378d30865f22a40b6c16d10961d9c138816d065e212a0b6c82f109607d40b68b6090df09c46a9486b8ff6262c15589909097212c417827103e207d44358d889097212c44b486b817618ac23b484b905e07d40f884790d1a21ac1398c630462212c2f7861915a121ae0f8868d107120d63468bda905f20d441787ff1069215e0e983be906b0ae441a8896909708dc5ca4835909620d433288a8909720e441ac1f110690cbe205845308522fa218ac355062a0cba41cc78303b91a36315868c8187347406180c7053d20d6315830e8d1b1a3461f83e918d920be1388874904b05741eb47ff99122efa3d1c0030f451fc606d8b7a862b0c541af47e180061efa3edc829066e20823bcc7790ebd1ec61058b5a8f531a34631479582e21f8a3c8cb6308420c3a354ca530d511e3e3158c0f071d1e362868773082234b416c82ea8f13168466347839b66318a1aec0e306ba376a3bfc12714ea2f6a062c2e505c60314619468d8c5630fc3468cf304191c1e24484870e0d1dae3b987b48ecf354c5f440c1818231323a8c05505d11d2e597830e859b1cb437c82cd0e551d0e688830e8a071d041b744e589ca1ec204cc09914690fee5028a0b067a273a1c4c3890ae20d9c6f043898f461f6c6f0838911190cd61fd840707fa278a152c503054a0cf419a42a5854a276a21ec5650e850d3621e834c8e8715ac2b883c08a6f14dc29447418ad615c42b983c08e7711a46b14335866a274a36cc6d9098d1bce22f817a872735b41c946d9967e0c3234ec6b305fa1b92313c08f1a99165e2cb85928a272a3c42742bf8d3a269c3ff41af807e08b2021c043035e332c379429b8a26189a13dc1310535010e0d78e31035e114402141df88be29220dbc46102f506be36c803f057e1cec0ef867d08fa11fc28d825b04562b1c1f18c7f04f606dc35881f5019e12fc0d785788db31b6439dc1d9008612f425a84bb14522fa2378c80f019a215215fc2bf0de212f44d446b58c321ad2378c6f10db11bce0ec80428537031414d46f183b2390a36cc1df00851a764cf89990ff905be048816e8087010c5cd804b19160afa2e8c67d0b2f188c44b42bf857e26ea29fc35b06d2174226fccf9014d135621484271bca32741b581fd02b60dfc1eb447b9bca0fd46b0847a82f7100c2cb817a836712543c0404380861f740d9817d09be106c25c853f099a14d40c2823509aa380c67241b38d3a06cc36b469d8086112c3ee8e3502fa106c26f84b90a7e30840c28ca50d3a049c653469d94ca07da26fc44b0fba16245748da509922abc67284df0a8914fe2c488990a8a307c0f286f1033510660f7862a8087322c02141af846608d429f40439a8a000422b8acb083210a44a78807121a06bc02189bd0002232c201801f17ee07e434e8ca714ca213c5888c35012e26aa29fc6c10a7e1b620d9cddf03651bc60f481848dbf12545b246dd881e359a02bc0571af5095e12b82408d5f004c0a446ad87522a72341c4fb050d19be23985508c4730fc31144cd899a31f2333c03f0619189e2b58511121d071633786ac8367253c3fb81b3120d06fe4a78bc510f9017e71b805f1c6e07140df4625818a2c2a153c2a716a5188e63f829d17da10c412f461f9132307a15ccd1b05722094159880e85730ae415a89d68bd3301c3ea45d186b60d7c1b385e8830b10ac0c245bb88162b2a2bbc5791822148a2bac0110026315c02d41498022052452e44fd8a36096a266c46f08e6299a258c103045d110e5278cc686a7046465041bf8fee06fc45d42a78fc20a9a177ca75145e0dac1b684330999017e02f87d4859b122425842a78b761f520d5cb2f05c5069e2fb8a37045d041e27a84fd155100ae01588d680eb1af417c8722809f1e8c5df4049828a0b32015c9e3139a24bc3108888804701e4015827d007e) (ReplayFast.packedGroup 6 0x1e542c78c3b18560164139820116c6127c12981970af200141d783b3049a35b2002c795003a01641398243046200fc14281bd0dde070c1d08004850b016413981f703d208045b18253007e1e542c7849f0af2065c61d8c2b049a22141fa424d850a2a642328780803f007c02c824d18c60cba126c059174e038e01f8d88803f07bc07180db00b209cc1738c2d15fa094c1268aa907ee2bf461481f90d1a2e9c06481bd003d09ee61f889680b308e402c417582e202f418280ec80b30164138826b04c605d401f8c89177e0804074830505da10e417b420181d200fc18584770f2a312a0bac17500b22b8401f827103de09ec2c7820107660e845028823056a2752100c05903a630b4570803f04e2061c135835f06b60ebc100831b1c2615e401e8b0085ef1cbc3958c670a0e1c3213dc17500b2338c0ac8ae102e20f0c58a8be882eb036c02c8ae104e209ac0e9803f014a028c0f7820d02ea163c13d83b305970e8448c8a1b1136147c39a427b807e0c2c5708187066209ec70984db06be08042bc803d039109ee06d827a82eb029405180db059600fc64483050ce2038c5df8ae1080a061c0d182f7146a376c39281b5020a0cb41ba8381025e1e640a681750bb229145e489ff13f60d0444742f781c6036c570803f030e1efc71642cb81c6036c570803f030e0d7c71583a916361bb40988b2c80b308c402c424f807e35bc003405980b207741278783055d093e07481ef014607746718159164a07e4543818d05ce2bf43158017093233fc34f82f70e920b2c5438095807e1d1202cc05903ea00fc0038321082630ac0ee809509021e0c1f08467049d0c86209820b807e1d9204ac05902e200fc0fa8c2b0fc60774135876a80b3082c07180db03ba068c02c8305187e02540fc818d1636041408181ef05ce2bf42b88c2909d62aa41fb8ba70192007e00f882d064217a464285aa803f320c416801f0e821b6c15443218fd61f5c40b87c70c4220aa0a4c7d910321f243f6409583ba0164105826b01c602540098a5d02920c1461f839d06420ea41ac439d870220b415485550e390c865948896812b0c1461f81a107d2299444b4059841600fc185841904e209ac10581dd0f0607745d3803f0b1e0c2c05180a501c6036c01e87f1112e2ca414583e907d60fb40d087b5012a0b4402c87550a450b9e2b682cd83de2bf2105c39d0fc605c405d81dd03f209c400e8c3b1856068c01f81f70b1e0b9c0938d5104160ecc1908d868417082c138826b0a7e32fc1cb8285059a0a52190c0c907420ecc50c868716260c842d5c4a704410c8630185ff0b56176c0ba88e7181620f2173c39d03ee08c45d387e302e200fc185838f0f1e0dd40f486ff0fc605c40ee818f03f2007461d8c2b0346032441686b9066236441738295050a0fd419082a90e8223cc44e8a1302e6192453747418bd2129c3c547399a1e37b21cec1dd04d630ac0fb875f0e7205c407387b5016e0e7239cc1dd0f061ce4064882d12d6211c39dcd8311751ce60ee878304e200fc01e8ac506150d765fd8a6f110109ee51a827b06b919be271866f0af113861b3843109c2148a1c5c3eb1089043e60882a2804f009c087424d849a06545c584ea82cf25744ee84a713bd025617580950716059a39bcdfb03c110162028a7a8e67017400b47119a0233b21c5c38b05a11c3e15c8bb917d11bf63f48659102901fe03f81508de313ec5ef44db875e0c520decb69037a136a343c86711f228846c18a00818305a408680c08a7f37bc29f41a58fe61a1c3e881a50fbd0c7e00a831f11e11b2e0c58b628d931e7c55686c88d8b34ec2348bd9059d15de576819f041d14fe29f835f0aee0d6a27fc41109fd03464d7894f109e232c4d580d1137d17362b585cc8d730ecc1d0871c8d6b000c687469f87660b9c362409981323492347c519034117de0c781da880305f420d84bf096e10042fb46658de2256a09ac0cf0d69023e0f68be7011e04d21d0c3a10e5510de2bc84371ad915de1d7837f0aed193e38787328bc3142c3b341b184da06c22c0c4070c9d139623384e48a1309ac01145038b0214221abcd6d06ad136623787bc87e3103426c438d85fe29aa0c9c19318fd02660b08169013105be39d816f1b190e260c58c7e86fb15943a0433791e228d41c44335901a1ff419b88048633146c18c4045904201143db407580ea1cb2191c39f0d9505961f8816507190b9652382e509360a8a0cec19d04e221d40ce882f04da09c400384130ee60c8c4fa832f8dc21b5a191c4810ee614341018d430ea50b9e00a810d06460b42062c2e718c60312068c40701a106763ff800708260cbc011827309021dcc2358231033a0a2c00582a1061e0aba0cec28b001618ac332819d046e0a8c5d341c3917625f43fb81c309d90cbe1978335000d0cbe197826b06f913b64c0887d1176179c4a0437d800e104c145800b0ee90cbe003832f066b2e0c0ee432f83a207c4315830f0d1a0aba166c31f1bd90b2e4fc88eb126a28343108892855327cc4144295831a1ec20e0c18d16b505b661f82e70efd05165ad81a08143000c60b400782da001c015c1d70045001e0b680230476001a012c00f18f5001e11c81f1004a09ac0b6882f03a2068c003826305b20fdc050802b007a1dc2015c1f909da1a3c46e81750bb20d0c198837b052a))) (q (ReplayFast.packedGroup 6 0x2822049c0010126037c06c84fb0f12037c06c809b004601b40ff8b8b0046026c0ff8001089e024c27d853b0a6a0264224808f00da01bc01f8c7d07221d3c1d687451a15024e04c80230002023c0eb80930146046a049c0d901be02545da84430662008c0d180928237037c06c809b03fe367c120409980460004227806d00de02f404c809b01be046c29a814d002a37a44788d7709e621120a6c0010132008c0eb8a2b197a356208dc02303ae000404c811b145637ac6ac411b804602f4036809901be005404d8de9000201bc227811b1ad21e146bb411b8ae21afc1994099804600040eb8da7023637ac0118001013235a46bb814d064e1e120a6c44f089219346c58abd08d207da08dc5350a7632f43268cef0722362a04cc02303ae0004224844f14560b2404c8c7d004628ac0fb80971bd6193204cc2c9007e1202000c03f19122efc04c802303aa00fc047800106162d8c0708c1303ae07dc0a6875f05a60324562803d0235053601181d5007e023c000830b16c6075c21c8061052238e40a6411b92a6251c45b8843129600b453440998046075401f808f00020c2c5b180e1182632240eb843900c202640fb81eb023607dc5b1816b081a2b142b8803d0e4231fc12d82330d8207220f5c097162105ae01f8cd70ebe2b1204cc03f0ffd000601f8c89177e304c01181d70132000461889148003026401f802303ae02f40008d64829b00fc395872f083e1e6c38f40998046075403781d7013202f40a6881105d215c43908b2304be0234670414d8132008c0ea8b63011e075c21c806102370a4471c803f04ce0d445de4099982600fc644808f004607540eb8099081a046c0f78ce108b61c8208dc02300da046a04cc02300da026408dc1f701b2037c0fb8b1b0b2a1c8204cc03f0e8a008c0d181ef19c21c8412c82330299023e01f809919122efc01f8099030e094c1828c311826008c0eb81d50872023c20680dd060a03840b8802300da01bc08d816b04fa1bfc715801682d70c140b582ed00c207f20b5cc7f0e42000208dc1f714a605c4011806d00de07ac63f811b15ee15942b18dd11921046e0b5802300da01bc1d8811b0b9a0daa08dc17100de041408d8bde83d7000c00087bf0e4a1c840da83e30235023e1298305004603840fb8099007e061c6448c1301ba075c0b881d500de114c66b881d084e07ac2b1856f168600543a186ad09aa0a14047825b02361b0439241fd8df21c8c149872683d700fc04c8453084e061c12980dd0046075466b830514a632246188c1303ae01b403781eb18fe09342b481fc849b03740b8806d00de068c1b98579002a0f3c1b58dd1065a1c84198899d06f6232a0f5c03f030e05c40018579079e374412683290e4a0a14152409984a6304c01181d70892113c04c858b060a00fc3a180dd0006008c037806d02e20984529858b007e09a451581eb03ce34bc5288b9684d304143a783b084c3162c5e081eb002e336c27d85731c5502660118253060a075461680e103ee113c01f858b09020a340378c311786026443142538f4a0984129803f191200fc5df81f684c3028c0118a2b04c203640b8802303ae293c081826904810a162068cfa84d3103406c81711826008c0eb81d50b2a00fc3d2845308523922130c56915e9094e0f781f10f4a00fc22c8253002a32240b88a951621094e03780b91456022c3be424d950a08fc18a422d908e25fc39d896a838700fc3594091881611a421583f50122025c00a8011001a12f425a84bb15da05146878dd90efe10b4331419d903607d40f788270fd21fdc255846104721f5402f878682df0b8c174816902dd05e65ed8751034105ce0b980cd057105ce0b980cd02a105ce00380cd04e2156c265858d03a229fc11c823b03e21a9c0b984f70eb624641d08d210e1105ce382872b05fa1af20a6c83b012503360018b61047600745c18007105e12dc25f814d061a142403c81a303a22d8c11c81f1019a0d7c16540cd87661d6c19880cd12ae26cc0b9837b13b624b44e588951221053611d814c82e721b41bd8886829b00745c18007060611fc23e84b7097e05cc0e8802514fe305411c81f1033a0f041be822d0386014c6138073153a00641ba8e2d06fe068c3928269025e371c0bc814d0bb229145e489fb067a27fa0e1c36b086e29320cec02503363784716419b9bde1bb20b9c023003b08ec0fa801c8183058c06040cd86b608b42708578803b08e40ce823103e2066c13581dd106a225c41a81a3097e34f400580cd061a18ac6d781a1153a0dd45848331003a2e9c154885f1906070c0b9871d0bb234dc322835d1426208415889ea819b34f4006800b161220d40d184bf09460c0c60a801d174e217c0e1871d049a07e464181730bb2177452186010dfa0334110424d9b5e1ab40d041c38d7a03340a587c4833708e40f88231033a12fc23f847d15ae09cc0e1819a845b0d7c272835a838711fc3d48243037a007415481c30403019c35841c38faa1fec2f387c48337067423f847d097e2b5c1398231096e07c410786e1048608e400e822d09d9038e129819a803f297447a4005800a007c02c803f019207dc3af80e30506212445e896d1b06260a002c01f00b209cc118803f0f2a1bfc0fb8c2b1876163c0f480050076105c28d82611a3e06e439c8780800b007c0fb81e9007e) (q (ReplayFast.packedGroup 6 0x584692848e823b02d41dd864302ae28fc08e8d250e4d09f617d83a50e2a18740b3420780c210e412e86f90e5a12242c5872b0c220e9438a827d193d059e57d814f961e09e2030c1af04ba03d439682710df207840ed806f051a162c395861100c211e430c406182fa018406486550e2a19742e3865b0bf20e94244872505120ecc56e816702aa047c0908281040e169c0a7428d835e097407a827103c201bc03681db11da0a3416184330a91097612e81af835e36221a8c47f08fa16240108ad68683058c16d8392867b0fcc0d68d9286670cf4450432f800203a210cc12516be0862196c53d1a2d0ca620183fd1305095612a831080f300fc03c8042864f02dc515802285af0b5c3384005807e116400243218b9e1a44646431f825e147c19f8a1a862b1d2444d416b82d6325a102c48904090c362a58345051e003400784d28617331c07dc0fd01f62fc2183c00311f90bde0108dac81c7038c56f401f8ae6007a173c00f063d0b8e001859c84cf163413342a980660aa216ac3b50a050b261358e16858b145c39e41b182fa106c3da8a5d03610b0e63e81a10362028c555428d8ee61a5414681a0854b0e9459b88fb04fb1a9432e847903c6171c3d681f684d3132c01084c8849b0934265425d99821144138804a84ab124c12c42238afa141c2b04211806a137a0fdc0bb072d07ce1b7836d08620a820e1c57f0e59067e31b82c4833b020c540839f058506462c68b3c82e7008415c40c3818605be01f802102e5030e2098bb11a6e09ac01f8021019a05bc0ee85530322030c157419186d605e60f8883482df104c5d8803f0042033441c82ae82db05a412e819e82532bb410882d5034103e646789a1135a26dc1bb898681eb04a435e405180a20a92071c0bb0125034e08184b10322095467c40118022368202cc00300b103463b180970b21024608182551b52005a02bc56b0aca1464071404796c61c8a010c4bd008e00fc02b81d700421ddc06786bc80af011c2238003097a12ec25a840b007e11f455f8d0f09c633bc06880f901ea10f43e080d300ae0fe40488e0681f30d542cc835881eb12ec25e8047007e2afc25a80d1081603d422380f90006343c2718d550d9a05b40ec86c502ca2c24685416d98262ad44d788e912de280c4c98917139e1e5c1ef8cd081f3000c25a84bb097a011c07a816c81a303e4068804701ea111c00184bd097612d401f816d182a1b14703416d807e2afc67784e3088e05b40ec8d77004a0c1c216416d824e1b440bc40f988fa03441c184b50976000c25e8047007e2afc67784e31a1e03d4223840b087a11ec3e083f91986056c0488a7f16c61cda068c4bd008e12d400184bb157e33bc07a845103ea068c39080d081eb03e41218047088e068c00184bd097612d4205803f08fa2afc28d8dd91a1e138c677825d171a35b453a84fd02b62ee40b781d507b21b3407a881a81f309ac02340f59326282c4748a0301f21c6a069c43d06d5011e06984bd007e03d401f84bd01a6011c03c8b00808f011c01040f580f22fa2069c4bd18261ddc067840b05162c2400580d31422070a069c47d0976102c2158acb145a09b45e040578852015c705847a808309f413480c31a1e0bba010c003097a2fa421484bb096a102c069846b1b96343c67784e3004209a4061816d087a1f04303402198ca2fa40f9877f142221440108041056a1f6c1bd404193a6262c40789db10aa03e4020840714be1d7c4e540d3897a319407a800316022fa421484bb096a128c1118a1110a2008471281fb01a608842ff8b1d0bb633bc51e880f0b02276a069cb01019e034c0ce40f5800612f45808be9097612d463281f10446010c5088851004203d4069880f0f8a0dec6378331105214f427f40f585722c045f4899503e238941118a1110a207ec07a42238d1a12ec25a840b08521ea43bf8127106a074c69483671b7a097207ac4a30f15008600182b9097612d42518c651602102c21c8be908520a444e7881b081228f42ec85df0bba290c32286010042224411180cf044207ec4998dcb1a1e33bc5018a0b10760b2407a4223800607cc49981fb0cb227dc5eb846906ea0fd46878cef09c6280c505883b06b9008640d8041004200fc2518223019e00d40f9893303f60f6c03e80a6844728f42ee860104450b5622381e085270a4c21582a68597074401142c989a219d4277857d0272204a158c4591596010a154c05300e508be0ea80228323005c0c8822e83fb1af437c872f03fa1cb2152c1db004503ee07d8dda8527068c01187cc850b0f441af426996c62a9a133c30314b509861ea83d70b1a0c3a12cc6670615094e125817d16c5093606684c4843304945b741ff80461fda0fec0af091208641c641eb992a0bc40b5c651147d05360928462823701840ba40ed81621b5416a85ae817310e42a44099804603a2049c02301d9023e05c80ec8003008c0378001089e0a2c04780990126039406e80e103ee078c5c84099807e1cb404784790126008c0ea843905da1984241848908421be2047c08f0e55024e01181d703aa023c0008099012633845a58439007e046c23c814d185a186439f8619012a1c5c3808731091a02d41dd857f0b9e1a04257414d8236008c000844f089200fc2868dca8237023c04c8093007e07dc5298745019227dc474885d1b06) (ReplayFast.packedGroup 6 0x2ae2e08157027602ac056811302222f8204dc123003e068c00480b70276044c088809b03c6079c38c80f104f2185c30d860d01aa055a078c0cb015602b45f0883681ab00241dd855f04a61c8a04dc0090c5601d439183bb0162167c2d7869701aa026c0a581f708f2070c2ac40b7824600242dc85bd0c2602dc0918009009e2bc42d2404f80120eec0278722816f127c39183bb0162169205ac549089e2f0204cc5130d790246352872a811f2ce43ab407183822d92027c69b0c55010639581890d4a23ec5728a92803f007c02780410a4a11641418c8b1375013e001801f0082149400486d70dee02ec0118273009e2a1c0b8879508b214cc0ca8b1b149e08ec0fa8004809f007c02086d704c61cac02782ed03120f1c32d872d0c260d3423c8166809f007c00486f70132106400f80090dee008c0c480410a4a09cc027819501322c6c0ac82510dae37b438187450451013e0208525003e1b5c22c8532803f007c016c72b0946071200fc0410a4a002400f8d2b16c616ec133401f8046002402085250dae007c2c68495009e13140388d451a722a9c33e84a3011e202c62281bb0ffa200401686f2811f0104292801f04e501c62078bb1159609cc153404f8dae00242c6849508fe013c5d88021007e093460d404f807e00240208525003e19f436b858d092a008c0388533145e093415f401f8046013c004801f0dae01c413d853280e32a9c6f9404f8012007c23f86d7008214945d8804f0f9a0a4c567404f8b1a125401f80210499007e36b80090b1a12540208525098a351400f840f1826115c565851b01220a4a00fc0230006013c004803f003e079c24a80410a4a16342628b770dae02d420680b7011e0d4c119872500d6322c163833500e23782047c58d0012125426280410a4a013c05a840d003e023c36b40b78472023a05acd451596146c158809184622dc2047c0090b1a12542628aa701e200ec0d9808f0e4a0a140018e2b188e08245ff81a4811f163407881b5011e0f4418f8cd4811f000c01d81b3020a0824508407180e21e9a027c1ef003f002424a80410a4a16342628d451a721b5c1078acb081a103c011801f06ea000c01f800915da05740b481f7042202fc25181f900d6029c0a48019009e1fbc3f387e503021eea027c5f5036e1f4a00fc003007e0024576815d02d2163424a84c5008214941078acb03ee084420681631b2635142a885e5003e095a020c6d7011e1af4027872f011e1bdc0488009092a112c2228589183e35b439483b716ee010460e8723016202d4011805e816b098c5b382190e4d010622584450b12125460f8d6d0c562d8c3c7804103710246004809105da0bcc0e387228123000c004808f0dee1254027872f088a15dc22581e91b6e35b439483b71a92079438684cd0b1202443958593035a29541a8804106e2099c393872301620862048c3990cbe16f4132408f809e0004004872f0872023c04d80a5014602d41ca8091150e05c40ba858b0dae1c8c035815300060bb42e485c50c62194c57987270a2a28d447883710626353c10340b58e5e216c048c03f00121cb4047809b038607e439581890d420182047c03f009e000400481c303f20cbc3ca82ed0e56062439680618796197434285c70cb6184c47d86a504ee054c34c8aa3103e29040e58bae809f1cbc02780230379013e0278023001201843ca808f1b9e0b32047c003004600243ca8171017600fc37386e308862ca408a82b70d1a07c46674061809e002401f86e5074a023c24f806105ea1b8c59b81151599023e00486e5074a00fc373857f15fa078c5a384ab0d7501866e78008809f1bdc004880908fa11fc6978589092a09342a4400980120184027872b04fa1cb2027c00901ea023c17686f9009e1cbc182872302d61c9c05a83bb0e5a10ec2be81af05920c84386408f8006002407a817100c2013c397857d035e00f459286f90e5a023c39282890a5a0454386811b0a4204cc1358de718fe0b1c5c680a3016e189c04885f2823710ec3938af5095a04fc2b2800104c62e34387408f887615f40478727024a046c0f587210e4605d42f78d691ab2278439e411b8d12298c08d8722811f05c457a84ad0aca0004173808e80c3002439686f9091203d43b98479009e1cbc2be81af0c321cac0fa85ef074e1c8c1dd80b518aa1c341358061023a0c9c0748bdd03c1047600480f502e21cb4027872f01ce00045c1843b152d0186135800f002a004c5c48de70a021c9c092877a801300fc08e81b10e56161435e8b93076a1be405780090e4e049453b4009843a0024394803f023a06c439586bd05fa019c5c0870d15d60182004c03f0d7a06c439586f9015e04740338c79013e02742c28b930cb6194c17e806106621a4c1cd8b73023e0484004863b0c960de418b85ad1605087601f811d03621cac2c286bd1726196c31e82fd00ce2e0438686f902d62c8464d8726840f1bec39441b1807e1af437c80af023a06bc027803d0b1a09a417683030e460eec0b5872716820b24386411d809e1cba030c04f0e5e15f41a18b5d0e49013e00186f904ba03d4396848900c210e4103811d08f2013c64f85150a2e1cac3d28c8f10c504760d7825d01ea09c4030800103b205f4224872d0df209f4395817102ea30fc39182f1023a17ec10e81e303ee029405181b1058a)))) (q (q (ReplayFast.packedGroup 6 0x75401a815d00f6021c0458121011308cc1634087807e2c5a03dc03f0a1500d601a8451089a2d540ea844700f605840b180fd0112168c39980170eaa041203dc035015201ec043808b011e04cc090407b815228d407f80171b820b1c080807b018e07ca04fcabb12b500a6228809f081a2f1c6ba84cf12de2fd401081a312f224fc43d840301e600a40bb85d901de089c55d81a312b20ad40d387f506f625340ea824510c9069e0eb8b0082eb05d411141a582ea29c20cec1750ced066e0ba85d4832b05d42eb412f82ea1a8a030c12f063e018444d41918042332c0c883510822162429e84f31afd064601f847d019a0bda0c4cde3106905ee3b98be5081a34c40bd83f4830310342608e330142115a0bdc4671c6505d6004879282d7162c62e41678c5a0a6209ec06715fe2c9c09e40b380021f8c05940f78ba633f458d40bf87d60fcc23580bf01ed05960048ba880b7016c14f41578256114438541539b162a920a7c05b1839052618184930b1a09a2096c12d163504fe11d8058820700fc000805908b102ee05d8c3f0842283c0818a8c827722ec4bf884712f606744b5412980a22db2002c1dd0f060782001c003000903ee00180fa8243000c09440d38006034a08fc0030c4d0076001801c821f000c087411d8006066a08dc0030cdd044e00187368223000c29b410780063782082c0030d5d040e001857481f3000c26640f5800638aa078c003020503ae001839081ab000c29440cb80060c2205fc00309b102de0018dee8167000c6f840ab800633aa054c00314b9027e00183f080b7000c02d409d8006308204dc0031499023e0018cf88103000c674407b80061ed203bc00316c101c65ba831b0f85018619f8332801f003c08c86f0809f0c1c011404180060c2a00fc0030b1638042934015801a00540384009809e002403d870c8013013c3868041007e01840e1801f00121b2c0c58421090601dc30a872f0e461c9c1dd85050cd501de0208009003e062c2108571185a078c13a822504d6096a030c04f003e002404f870c809f090c020803f03860024030804f0e5e05f42838b63185a108439181e309060eec5c74061808200fc39681c3003e00240fc852504e201dc0b8872b03122b6c030404f848600fc02740418d7a0204047870d0e5a007c020827101332d1439740918e5e1af4513870c811f0204020826b003d020600f8009092a026c04783950122062c04082030d4e1de40b181691932000c223844d0982365428d866f1bfd024600f809d0b1a00240478395092a02a4001801f0122027405b809b001202640c881db03c211f40c6818f004a0fd45b684010da6090204cc0030132007c048809d016e026c181858d00121c840478395092a008422380ab017e07dc0f48a5307ea343c271816501f2090419180b30a3a2db2059c555016502fe0018009181a2fc458b8e148157000c04d809d0606002400f8aa7088e008404c8091016e16343908495094633bc1fa839708ba07a410180bf03ee07540538019188a05ec4054099803e024404e80b70e4202ac5d88a65013102de226847f032102ae04e858d0012007c0478395092a02a612681d3104a295a04ec189011f128c00f81a3001207e404e808f03161a9c3bc81e3043e18142ff857d0d76155c33985db07fe2a6c1de88e4813f09ac1c4408f813a026c04783030d7a1c8c38683bb01622d0204ec0910e5d023e04d82ed0122128c04784a301360bb400f81a3001207e435e872b043e2bec1da85850792180c651809d0196027c088859b024229da04dc009092a09a42bd858d0136062439583c90cba171c32d8613029e054a04dc009092a09a42c684790c321caa048c01f001209c40018cc108a21adc2c484950a8633bc2fb8b1c80f7007c004826f0316145c32b8b310122010203bc0030012010405d801f00ee07a403d8a4f020607bc073800103b605f40c788c9009d01ee0f38a2b0fc61b0c052807080ef000c00f8041001201ec05d80c903462bf4106868d0932063404d80ab0152293c58d80eb01ce07dc5f58b83180a28ac198807d00ee231c1bd8e2f109902ae004804115fa1264346801f00f6041c68b86951ae607840fb80e1133502a60018567048221840d38b1b03ed026e00180bb041a063457e8499093a310c63e820b03ee1bfc0528b1b0d7e372203dc0030012010405d801f00f605c4048872101362bf41068571093a12640c68c7d1886336c10581f70dfe029422186bf0481026e001807b0012007c0208171012202ec0f381e9013600045158a4f0206076c0048721003e063c464409b801207bc3f1409181762d640c5859503ce108451586c280f7002402080bb003e01ec5ac86cb0316195c2ca81e704b228ac3ce407b80821cac3968adb0b0e0f3432d865d0b8e1a14004870d0e5607e403d8afd09060b5203dc1e30121013e396870d00f61cba020c6bd0e5a007c00480410d9632640c58389196a1c8c10187271b1618bc3974041803e0024386809b0246013c39085cb103e0bfc392804109f6162c2a38c5d136a113c3938397077202a40ab404f8c36026c004872d009e070c13c827703c6091c3158669090e1c8a04dc72d0e1a019c091801f0346026c3e78769016e02ac30740b7803e07640be81e1024600245c2872f089e0bfc64388030e560c3c4da80c7072d) (q (ReplayFast.packedGroup 6 0xf741518ac5157a133c02280ed12e62ecc09c88a081db26fc5d988ca814330ec1b7407781de018e01a840f051600345708063017e2d541f7842500ee1e445884077881e018c05f84c1014200442138b55006a0a2c0068ae1046207dc5a18b7104e5018e01a840f0516003457081f700c628c425c827118c1018e2b68b43004e215c3c8403580ee103c01a8287097a02d414580ed17ca2de41f080f3191100d62078287097a1664031828b01da002c5d88ae108522ee405f83f50a2a1e8c2c5831118762dd41b78035062903ce0798b0481df103c5d88d0480c7018c207828b01da0a1c25e80b515c22de403b83e10ee6322407780f3972e003e28b800e81df2ec4143831118560d5c3a483af1045018e207828b01da2f9414384bd016a002c5d88ae110ea2de403b83e1173a1dcc644846703b203ac6158afd06ae068428b8b970e920ebc03140ed897a1432075c311061e2e5c2c5862b0a2e1a3a065cbb107d22f2a05fc4570022114a03dc40f1a2a2c1c229405f8c4633f2025c0110046017c36b4027804e012c065851709f63902025c0bf088a112c24a8a311ada14e429e802706620084574804b0b1214940fb811b0472002403d4027801203ac05f802115d2012c24a8539088a00440768577146211cc11c80230896162452a8d490d6a35b408d853d0a4a009c516821302c6043456a8abb0075009e005828f036a009a076c26d01d702fc22280110196145c72080f915da1a9c11a816c819702fc2258445002212542bb80f9113207a46db40bf8b122b6424a847d007e162412682f681770dbc1b58131183901ce1bf8385029e0daa028c05100e502d6286817a815713a470440a982fe2ab42ae824a813f27145c182ae811304940338088813b0044263409b8012253a044c2f301d901ee6d1887c80f300440ee40618012004c12c82dd00022ea402ec013007e01741968c6104b2125c030405d800200fc6308d150ace15c40444013800200fc0b8805d02e20c142b3803f0026026c0fa8079187e01ec38880bb07ad01ee000805903b101e604d80a3014a036c0098171060a10942b88001007e01e46f58459030e340c5c381d9031a02742d0807a80f3026c06d8013000200fc02c81030ec201e411c809d82e2027439280f50dd9027619887e10369026e0098171060a159c2b88001007e1f8c3888d03011301642a240138ace1094182817107ae004c000816480f700fc58d87e31a12128203ccd25187604c409640138ace0a8414e8a8d00260d1c3a684dc80bb3454630805d0a7a0162030c4250ace15c468a80b51575017668c8d331bd5012e0258191002236fc138804b80c2012c0c885890fba38342258ae1097201740d6833d00f201ec075847105b62af428b8a4b1a8d01ee175838f0c49017603081911c1a096425c8ae108961f7403d805d01f206046b6825909722b8401f850b07620b7c130804302ba292c585405d807e06447068b970a2e017452981850bc2010a03dc06100f62b8403c803f09f616242a288990a16145c055407b80c206447064061832219b4011826d009600fc222844b15c212e4518853d1ada01ec11c81ef076215dc0308157175101ee29e802304da08e4198852506b6042c4358c4719aa18fc3b7405d889606440f7829a809700fc03d8bf30b12026c0258011097208e402e404b8b1200fc03d80890a8208f4025409b95c228ec2a080898a16023a03dc1910fba00fc03d830314c101ee0c887dd00f6162401f82550db2139c2258ae1013e017429e8a3106be35b41d7405d8b12010c044805d0ad6032a03dc03f17e201ec2c4808f0136150411d804a813701ec2c4808f192637d40f7809d1652064401f8011088a112c60e82df1ada0224346826701360eac29e806102561ee204fc02f19e1027607582d6811f15ac28a810e8113112c008858900861514026c09d0f5100d618d83ae805301341754011805200240084029801200a2018ccc306de05a46b54029805221f4010897f089a128c0d188bb14ca211c6c28a8107ca117c23085d912d6248c3228031130215544bd830d050e303c4ba8331006900c6226802914ca211c13f887d013e0d3c0a5897a805321f44ad88bb03460dec19887f9067200a2008c0310022023a018c0890022008422381a3007e075c0188bcb12fe241c4a789670152117c230896b124629fc05f80130dbe1d7a05fc03101fe355c4a0860912e902a6251897f0f0e22ea044c011089a00840d184a312fe22ec3c3845d08be11844b58923012e0224047c23903b102260188d5b066e014c6ab4087913626e409c882280c704e44dc403586ea29b200ac93112560cec439401180221b7401a81d50042068c25180150012211c45d897f1b3225aa00ac087002a3544031408780122c02031c4a3175229f4623806315021774300822103f2220a00ac0cf1aa20592008c021089a07542288b55006a111c0088127015200540c581f70662068c251875f0b32021a00ac021006a07dc0ea8451088e00fc36380cf022e046426084b9028a0a5405f8d0c80230cc40d1803f011200546fc80a90d8e0464119808f158633dc00881448153201c4d282ab0b32267200ac127187e124c044805d17b600541a9408f988e0dec3324087975229f4623837b101e077c4e54035806a049c0ea8ae102c900d6228844d16aa) (ReplayFast.packedGroup 6 0x49c61e81e7037206a419282ee8057066402a80768053318c5178127032629d2012c011001b00340008bf2801b01c4024800100f201ec0008a7f03ee08bc5b18b43004a00ac5888475006a00a42c58b6d001901ee0388001045e01e45b181f714fe11bc588407180e2102c16c4071809202d443a81d70816304c0008bbf0ee62f0c01a8b970c5201c40ae82eb00f30c3c004807512dd01c65cb862902d6162c68c8cd3061e00a4175802516da04741d881070681012600086cf001201244b740618a9a153c0a940538a2e13ec1368b9680a319f4139809a8097019c57f8635057901260008310807b00f4011403980fe0ae2019c4f309f20e5a018c31112dd00be0048956803b00244b78019002d006e00486c8801f006c00782a90066001400b84c7001225bc005802f003a2894180852b082a28ec59a834b09ea211411a80c0805f25441568948803b005c007802300160024390801d0a561cba00ec0331b1e0f541e9823500c1006e0078005002e131c004896f00162ec45a88023082a14ac3ac82fb05e21d5c3a38d7915ea17bc1a285670036193200bc01d0072003c601802f0192008c06e80e500da168400b807d001222ec4be8e2f108d00be00e8129001d00760028009001e2ec401984150482007402880c900460374072806d01e2005c03e88bb12fe1eac423401d81c22f4a007c00b0012003c51d852b03c21f34374400f801206fa006ce33183e37d42888bde8017003400c8c130c722f5455d800b001e357c2c587a519a60d141a7815d19ce15146f58bb905d21c4c00c80051b4a01d2007c00d15c22f546098019001e1624389832f0d9d003e70d800d0c722aec2a28511001d003670d8546800b104c0028019050e00bc32a800d082600bc2c5828b0016001400c8b83006200fc00e4031801204440248ba6805f001400c8b83001200bc0f083c4805f104c145800b000a00645c1802f03ba0334105826b007e1dd2017c00500320024066803f005d00360028b8308262994145800b001a35c401885650ace12fc3b983e106222c1405082a2806300142098a6500322e0c00480310346012c06481f112a9012e188801d01d900c6006800508260a2c005859900322e0c0048031019a06fa018c259007e02f401880d5011e1e32018c03f001200be141897c801b001400c8b8300122e9c017800508260a2c006859914ca00645c18137006101260478540806309641698009108e21f44b581bd1176260404185a90bb2291404282c1124611740f6402f800a09640f8862a800b00142098bb114ca033a002cd6f000a00bc004896f0d6601d443a83e1018a14ca002c02f1ade00244b784130d9e01d45d882d90a1a2e741f08b9f03561a3403d8004805f0024209802f0022154c469847d17060a1c145807901da002c00680c3174e10d415183f5063a01c46c68030805f00fc3598b83004206f200dc02f011a178400080d900da038406f803d03b60c1c0f7818900362e64525401b80360fbc1f98db90716012200dc017059e27bc6b486eb085d0056011801b011a178406c806d01be026c01e804b04720052025c6a9163500f606f804a802b006c2f0802301360744070824f0002068c0f7800912de0ca4045803d10e224744908c2505660ab42ec801500a6247a01ec03d121612942308786807b0ca420e887d184a00f42ec893f128a122c1598997174624f201ec41d011a30942ec8645007a25e426b83e708ba0b441ba8bfb06620ce45a88960807b30942ec8645083a0ab423082b3007a2f8c4ac403d805e0a244b38975066200f2045c32913062494484894312ee21fc5d2846109ae1764211864512d200f41988b5112bd014e322803c802b0cc45a8823b002900f65db8bfb06c20dd43238bca80372fcc00d8001001225f200dc43900362fcc07089c500462fcc03680d901c2350414b80df005e028c58d86a911e1006e0178bd300a6008c00d80e10192068c04d81d1007a25bc4f38917094e0b84254403d855a00244b3401b81c200fc53283e9005e0a2421c80cb184e006c315864d01d600f44b784a50e59014e21c8023005e014c0658777051229941f48c2700360aa4070862b0c9a03ac01e897e80a72fcc3bb89f10eee03841568a088037014c017801b01161d740538d4105cd03e624485af0b6a17e433f820516ae12ca079c72d05fe1af2077c3e907de065c27e40ed80220782075cc37092e126c2788bba81cf008c33e82630caa151c5528d7304b2225c293858b010102ce2d082e31456039a043c2ed007e024c05e832a80ef318c3e582e880d700244b74063881a02fa014c053005101862b2815b06c5017636586f8809728ac06c80f0808b01ac100403587de0fac05f40198032018c0254019806a01dc00c858b081e0a1c0318bb115c211245e083f300ba0114030817115ee30ac05981470c3d0186207828b00c601dc00c858b050e11245e083f300ba0114005830f00c222642a280eb183e023c55e838f03410186207868300ed0176207805d0e950116031840f1762076201ac063081e0a1c03b8019042e34bc66c4019806a103c570831104b202f400c8217077e17c4689401986220964030807700c600d42078287176216645708449185607dc07c8019033e1d240434019862207dc5d88c3b04b214941438331051600640058599068a))) (q (ReplayFast.packedGroup 6 0xc0048030800f003439280210006001c37c80af0e1a002400f400d8002003c3968021000e1be400680111a561c8c2468003015e1c3400480270e5e05d4283857d0b66190400b819501ae2c843458ca88043003c39680210019003e251801d0006001c37c80af0e1a003c01180278a2a000466d800c80470024392801f8246045409e400f8e5e1c3428384a30386001c37c8489001210ec0ce400780020034011801f001e0024003896e803f000400680230e5a1c3400180990002127c5b1862b04e2007a011c58d0009003636b870d06c2000c0068593024605042dc85bf0bf2182c2d986330cf600bc37c809b004609cc3ea8027000600243968049003a070c21f84b301ae0aec15e8c01090a02b40b34001801200b400040318876160c01586810d2214c4558402b8b6e170c57f815516dd00a61818028800b0014015402f842a02a200fc515003d002e27984f9046a329435580ef037222ba000c0010015007600080f28037000463440198002006a00ac00103f9004e0008090801f000403a400d80020112003c001061d000e35e8001801a000409f8001002606f4001803f08b1000e0098007001a0004136800f15c2000c5178a10800700040018be8801f0034009826d001e000c2998a2f003a0062009c00f00a2004a007c0031af2000400180e9001e05c4006800100060ae43d9803703062ca402c8345046201da007c00d000608ec3d28102801b0034009803f15b50036003800d02e200040018af50aca2c94051873d00a9003600681710002000c071829302e2021c009400d8136003400187a51915003600081d880171b3c0184007801600060068001000e008c03681a30006005467080130012003c5a8802f012a02f440882e51a820dbc1a2813a805f2ec41f580150002001c038800319c205c454a811f1621003e0118015000201c40e8877880030034000800e801b00040064015814600f40178015009e090200ac00904c6005445d402f8012000400183a302a100ae0088ad88053001400884c280430bb4002809c802f02bc09781a50bfa09245564005800e11f417b847f004200141768017006a00a467a849305d205a404d83190e4100a6010800505da00d4003803f08fa0bdc23f858d1a560f6404d815b063200a2002c0050056005c5bf8172805701ac25e8b83002e00ba014c64f05e61b1a00bc021002e00d4010803b0056049a00bc0210052005c003812703b5005e0118021000e11fc0f887a9002e010a014c029004200ec015c03314ea00aa014c023000e11fc23e8029000a010a01dc0070042076a019c369004210d4003847f005611f4055402b800e05e40ed401d8da200aa00cccf50027000c035400d8012000c0a8400b81d2000e00182ed0549000e395800d006630ac0b883050006053c00c8164800700cc005800303c1002e00980031916002c18285930c4600cc0b240138136000e019813f02e2000c68c803f00821d8400e8515060a02ec0098a3100e608ec0268171001a0d24019803b07621db46dd40418006010400e404d8032051c55c404184762ae200ec01d0082000c2c581711a3201340a3854100ae1eba026c04d008200cc44b404d801a05c418280331856016a020c43904c6007418282ed007e070c3968707001212cc33c86d70e4e16f40a64003847208ec001401d801a05c401987e2800700cc0038002801b002400e800d02e20c14019803f0082004c22c8019146214e40518ba9029e35ec08480ba808300cc5d38305001a30fc3d7401d83ea00cc00e80410872367444b800d009a007402084391b3a0c14019803f0c4630fc29986e701ce129c4e0404d80660c1400e804108722e9c293858b154a0202020c01d001a0c1401980090082254400585968083002400e800d060a00cc00c8ba91af601340b5401d85da007401f800d08b20c1401985d101350036019813f0066078405280db02e200fc02f842b001a01040c3806300f10106009805f001a029406d81711a3226d4020807900c20ec202fc03303b101061e780130066057c06d8171060a10ac0208b1b01f603d405b8063081a07ec03781a080830ea40b88104801b0c1401981d9187e057c05180db02e201041a9805f00f605c401f8d190e42003203dc3a9020901e6069824080df188c07b405582b21e740894033804600cc07080090002068c0648954806700cc011806d00de0374072805501a2025c3bc80b30596090202ac1f101c20324004822c806708fc01980551c4e0e8c0048079076611b40e44079804601b40008bf912ad00ce00480230346038400080c912aa0024011800100de038406e80e509f6032401985a30ebe1c9408a883110fe21e437a886880ab0e8c1988054801b27a40068ca680c3018471940778126338c0ac8d7c809b103421480bf08aa12e4026804280e3001c0fb405580120722003c055000e00140b74055800e015406680350042001a02ac03f000f001400340518d3a00fc1c3404985f21b5201cc00903fd00d601a809f098d00d62638039004600d402187770a6636c423c803f009234ac09a40498c46014201cc4c708fa00e402484911baa09ca01cc03900460aba01cc4c7006a00e458e822b120208dc6934039806a14cc26388d3007e0fec2c68039004611e43bb8134809333341394035898e11fc6318a2f0f52) (q (ReplayFast.packedGroup 4 0xd9421d87230d96004a003c003000a1c9c000800901121c8c014872d003a070c003870d0a1e002c37c80af09122bfc0cd85ae801700040018009000a1c9c044872300ce002c006858b093e15ac0c780090c5627b40e887f6801b000c00480050e4e0224391800b024e063424f80c70002019c2c58df50a220e5c227895700361fda005c003001200143938089008d001e0018009000a1c9c044872300ba145c137800300020024002872701121c8c01481c3003a1cb42c580af09122bfc2da867f017212ca002c00100060024003800b000a32c42f1826f03861be4396801d0a4e02bc01280f915fd001600580070266148400080030012019c006858d0052001439186f905e6003a006c00b003a005a005c01f0e5a0074005872f19160032005c003003e007436b80690e5a0024000800716ce0a4457787230386086c37c80c7093e10fc109817d001607342f685cb103e0062005cb670a42098c0058b96803f001c000801f16ce00841368622804304cc1ee858d09260c0c6958c1f0d6a35242388b9e803f000400186d70e5e007c0a48722803f11046458069001202c41798aff0056012c2d886910b7a17ac297814318de073a00cc0530e49005e396872f000e000c00480150062098c1c4400f891a1b542d785f9003205f4135825e801b) (ReplayFast.packedGroup 1 0x6000436b80650071000600287270002000c0048007002234ac0448722800f001c397857d000a1c9c004872d002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22685 : (runProg 6 (evenMask 217) (s22685,get4 s22685 0) p22685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u14 := (R (R (R (R (R Z5139 u32 32) u38 38) u78 78) u96 96) u102 102)
  have u29 := (R (R (R (R (R Z5654 u32 32) u38 38) u93 93) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have u62 := (R (R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102) u126 126)
  have u13 := (R u29 (R u15 (R u14 Z621 14) 15) 29)
  have u16 := (R u15 (R u14 (R u12 Z759 12) 14) 15)
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u61 := (R u63 (R u62 (R u29 Z3128 29) 62) 63)
  have good : Claims4 f s22685 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,Z7812,Z1141,Z1141⟩,(R u49 Z2547 49),Z3547⟩,⟨⟨(R u1 Z200 1),(R (R Z7102 u44 44) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u36 Z1727 36),(R (R Z2800 u102 102) u126 126),Z3832⟩,⟨⟨(R u65 Z441 65),(R Z7308 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2050,Z3018,(R (R Z5460 u32 32) u96 96)⟩,⟨⟨Z936,(R (R (R Z7560 u44 44) u88 88) u108 108),Z936,Z936⟩,Z2328,(R u63 (R u62 Z3267 62) 63),(R Z6186 u82 82)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6869 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1205 u22 22),Z7849,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u49 Z2609 49),Z3620⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z7166 u44 44) u108 108),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R (R Z1814 u97 97) u100 100),Z2855,Z3879⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z7405 u88 88),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z2115,(R u127 Z3063 127),(R (R Z5623 u38 38) u102 102)⟩,⟨⟨(R Z969 u81 81),Z7650,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u62 Z2360 62),Z3331,(R (R Z6550 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u90 (R Z1338 u82 82) 90),(R u36 Z2667 36),Z3684⟩,⟨⟨(R u79 Z341 79),(R (R Z7214 u82 82) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1894 u33 33) u38 38),Z2902,(R (R Z4852 u32 32) u96 96)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z7496 u44 44) u88 88) u108 108),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z2155,(R Z3118 u108 108),(R (R Z5748 u32 32) u96 96)⟩,⟨⟨Z985,Z7685,Z985,Z985⟩,(R u127 (R u79 Z2446 79) 127),Z3437,Z6739⟩⟩,⟨⟨⟨Z141,Z7021,Z141,Z141⟩,Z1393,(R u49 Z2707 49),Z3761⟩,⟨⟨Z392,(R Z7262 u82 82),Z392,Z392⟩,Z2015,(R u113 Z2952 113),(R (R Z5277 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),(R Z7529 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2189,(R u63 (R (R Z3247 u31 31) u61 61) 63),Z5959⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z7766,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u49 Z2514 49),Z3495,(R (R Z6774 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6826,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1167,(R (R Z7825 u44 44) u108 108),Z1167,Z1167⟩,(R u49 Z2551 49),Z3555⟩,⟨⟨(R u65 Z225 65),Z7134,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),(R u63 Z2815 63),Z3858⟩,⟨⟨(R u65 Z450 65),(R Z7317 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2076,(R u63 Z3031 63),(R (R Z5477 u38 38) u102 102)⟩,⟨⟨(R Z941 u17 17),Z7589,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2340,(R u127 Z3295 127),(R (R Z6330 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6877 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1264 90),(R u113 Z2623 113),Z3639⟩,⟨⟨Z300,(R (R Z7174 u82 82) u88 88),Z300,Z300⟩,(R u36 Z1821 36),Z2874,Z3883⟩,⟨⟨(R u15 Z531 15),Z7444,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z2130 u97 97),Z3084,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z973,Z7658,Z973,Z973⟩,Z2375,Z3375,(R (R Z6674 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6956 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1349,Z2682,Z3704⟩,⟨⟨Z353,(R Z7229 u82 82),Z353,Z353⟩,Z1913,(R Z2909 u88 88),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z7503 u88 88),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,Z2169,(R Z3122 u108 108),(R (R Z5797 u38 38) u102 102)⟩,⟨⟨Z989,Z7741,Z989,Z989⟩,(R (R Z2477 u16 16) u44 44),Z3454,Z6746⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z7039 u82 82) u88 88),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u12 Z1414 12),(R u113 Z2732 113),Z3765⟩,⟨⟨(R Z402 u88 88),(R (R (R Z7273 u44 44) u82 82) u108 108),(R Z402 u88 88),(R Z402 u88 88)⟩,Z2028,(R u113 Z2958 113),(R (R Z5283 u38 38) u102 102)⟩,⟨⟨(R u79 Z751 79),(R Z7536 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2230,(R u127 Z3252 127),Z5983⟩,⟨⟨(R u86 Z1053 86),Z7781,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u113 Z2525 113),Z3501,(R (R Z6788 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6851 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),(R (R Z7833 u44 44) u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2572 113),Z3579⟩,⟨⟨(R u65 Z233 65),(R (R Z7153 u44 44) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1765,(R u127 Z2837 127),Z3864⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z7357 u44 44) u108 108),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R (R Z2082 u100 100) u102 102),(R u127 Z3045 127),(R (R Z5601 u32 32) u96 96)⟩,⟨⟨Z951,(R (R Z7600 u44 44) u108 108),Z951,Z951⟩,Z2345,Z3317,(R (R (R Z6382 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6887 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u90 Z1315 90) 94),(R u113 Z2634 113),Z3654⟩,⟨⟨(R u15 Z309 15),(R Z7185 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u36 Z1828 36),Z2883,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u79 Z556 79),Z7452,(R u79 Z556 79),(R u79 Z556 79)⟩,Z2136,(R Z3096 u44 44),(R (R Z5728 u32 32) u96 96)⟩,⟨⟨Z977,Z7670,Z977,Z977⟩,(R (R (R Z2399 u78 78) u102 102) u126 126),Z3394,(R (R Z6686 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6981,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1375,Z2691,Z3721⟩,⟨⟨Z369,(R Z7248 u82 82),Z369,Z369⟩,(R (R Z1922 u97 97) u102 102),(R u49 Z2920 49),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z7509 u88 88),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,Z2180,(R (R Z3175 u93 93) u126 126),(R (R Z5807 u38 38) u102 102)⟩,⟨⟨Z1004,Z7753,Z1004,Z1004⟩,Z2495,Z3462,(R Z6754 u82 82)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z7068 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u90 Z1435 90),(R u113 Z2743 113),Z3813⟩,⟨⟨Z406,(R (R (R Z7283 u44 44) u82 82) u108 108),Z406,Z406⟩,(R u36 Z2036 36),Z2994,Z5300⟩,⟨⟨(R u79 Z793 79),(R Z7548 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2240 u108 108),(R u127 Z3257 127),Z6018⟩,⟨⟨(R u94 (R u86 Z1111 86) 94),(R (R Z7789 u44 44) u108 108),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R u113 Z2531 113),Z3519,(R Z6794 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6861,Z35,Z35⟩,⟨Z1192,(R (R Z7844 u44 44) u108 108),Z1192,Z1192⟩,Z2594,Z3594⟩,⟨⟨Z244,(R (R Z7158 u44 44) u108 108),Z244,Z244⟩,(R Z1791 u33 33),(R u127 Z2847 127),Z3874⟩,⟨⟨(R u90 Z505 90),(R (R Z7388 u44 44) u108 108),(R u90 Z505 90),(R u90 Z505 90)⟩,(R Z2108 u33 33),(R u127 Z3056 127),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R Z964 u81 81),Z7643,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u62 Z2351 62),Z3324,(R (R Z6430 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6907 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 (R u90 Z1326 90) 94),Z2647,Z3668⟩,⟨⟨(R u79 Z331 79),(R (R Z7205 u82 82) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u36 Z1837 36),Z2891,(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u12 Z579 12),(R (R Z7480 u44 44) u108 108),(R u12 Z579 12),(R u12 Z579 12)⟩,Z2145,Z3106,(R (R Z5736 u32 32) u96 96)⟩,⟨⟨Z981,(R (R Z7678 u44 44) u108 108),Z981,Z981⟩,(R u63 (R u15 Z2420 15) 63),Z3432,(R Z6731 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7000,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1388,(R Z2698 u100 100),Z3756⟩,⟨⟨Z380,(R Z7255 u82 82),Z380,Z380⟩,Z2006,(R u113 Z2940 113),(R (R Z5261 u32 32) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z7525 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2185 u108 108),(R u62 (R (R Z3201 u30 30) u61 61) 62),(R (R Z5814 u38 38) u102 102)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z7761 u44 44) u108 108),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R Z2505 u108 108),Z3488,(R Z6762 u82 82)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z7087 u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61),Z2753,Z3828⟩,⟨⟨(R u1 Z426 1),(R Z7287 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2040,(R u90 Z3006 90),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z7555 u88 88),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R (R Z2318 u13 13) u61 61),(R u127 Z3263 127),(R (R Z6082 u44 44) u108 108)⟩,⟨⟨Z1129,Z7799,Z1129,Z1129⟩,(R u49 Z2542 49),Z3536,(R Z6803 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6822,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,(R (R Z7818 u44 44) u108 108),Z1142,Z1142⟩,(R u49 Z2548 49),Z3550⟩,⟨⟨(R u1 Z201 1),(R (R Z7113 u44 44) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1737 u33 33) u38 38),Z2806,Z3842⟩,⟨⟨(R u65 Z446 65),(R Z7310 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2064,(R u63 Z3023 63),(R (R Z5461 u32 32) u96 96)⟩,⟨⟨Z937,(R Z7564 u88 88),Z937,Z937⟩,Z2330,(R u63 Z3269 63),(R Z6195 u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6874 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z7850,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R u49 Z2610 49),Z3632⟩,⟨⟨(R u86 Z276 86),Z7167,(R u86 Z276 86),(R u86 Z276 86)⟩,(R (R Z1815 u97 97) u100 100),Z2859,Z3880⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z2116,Z3068,(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z970,Z7653,Z970,Z970⟩,(R u14 Z2361 14),Z3341,(R (R Z6582 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6947 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1341,Z2669,Z3686⟩,⟨⟨(R u79 Z343 79),(R Z7217 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1896 u33 33) u38 38),Z2906,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z7498 u88 88),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z2156,Z3119,(R (R Z5750 u32 32) u96 96)⟩,⟨⟨Z986,Z7733,Z986,Z986⟩,(R u127 (R u79 Z2447 79) 127),Z3439,Z6740⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z7027 u44 44) u108 108),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1394,(R u49 Z2719 49),Z3762⟩,⟨⟨Z394,(R Z7263 u82 82),Z394,Z394⟩,Z2024,(R u113 Z2953 113),(R (R Z5278 u38 38) u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z7530 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2212 u44 44),(R u127 Z3248 127),(R Z5962 u82 82)⟩,⟨⟨Z1023,Z7767,Z1023,Z1023⟩,(R u49 Z2515 49),Z3496,Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R (R Z7826 u44 44) u108 108),Z1168,Z1168⟩,(R u113 Z2568 113),Z3572⟩,⟨⟨(R u65 Z226 65),(R (R Z7140 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),(R u63 Z2824 63),Z3860⟩,⟨⟨(R u65 Z452 65),(R Z7318 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z2077 u100 100) u102 102),(R u63 Z3035 63),Z5486⟩,⟨⟨Z948,(R (R Z7592 u44 44) u108 108),Z948,Z948⟩,Z2341,(R u127 Z3296 127),(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6882,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1265 90),(R u113 Z2624 113),Z3641⟩,⟨⟨(R u15 Z302 15),(R Z7176 u82 82),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u36 Z1822 36),Z2875,Z3884⟩,⟨⟨(R u79 Z550 79),Z7447,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2133 u97 97),Z3086,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z974,(R (R Z7662 u44 44) u108 108),Z974,Z974⟩,(R (R Z2395 u102 102) u126 126),Z3378,(R (R Z6676 u44 44) u108 108)⟩⟩,⟨⟨⟨Z113,Z6961,Z113,Z113⟩,(R Z1366 u31 31),Z2684,Z3706⟩,⟨⟨Z356,(R (R (R Z7233 u44 44) u82 82) u108 108),Z356,Z356⟩,(R (R Z1918 u97 97) u102 102),(R Z2910 u88 88),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u14 Z689 14),(R Z7504 u88 88),(R u14 Z689 14),(R u14 Z689 14)⟩,Z2170,(R Z3123 u108 108),(R (R Z5798 u38 38) u102 102)⟩,⟨⟨Z990,(R (R Z7743 u44 44) u108 108),Z990,Z990⟩,(R Z2478 u16 16),Z3456,(R Z6748 u82 82)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z7043 u82 82),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u90 Z1422 90),(R u113 Z2733 113),Z3774⟩,⟨⟨(R Z403 u88 88),(R Z7274 u82 82),(R Z403 u88 88),(R Z403 u88 88)⟩,Z2029,Z2961,Z5288⟩,⟨⟨(R u79 Z752 79),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2236 u108 108),(R u127 Z3253 127),Z5994⟩,⟨⟨(R u86 Z1059 86),(R (R Z7782 u44 44) u108 108),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u113 Z2526 113),Z3510,Z6790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),(R (R Z7834 u44 44) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2573 113),Z3589⟩,⟨⟨(R u65 Z237 65),Z7154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u36 Z1770 36),(R u127 Z2840 127),Z3866⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z7361,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z2083,(R u127 Z3049 127),(R (R Z5602 u32 32) u96 96)⟩,⟨⟨Z952,(R (R Z7613 u44 44) u108 108),Z952,Z952⟩,Z2347,Z3318,(R (R (R Z6383 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6891,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u90 Z1320 90) 94),(R u113 Z2635 113),Z3656⟩,⟨⟨(R u15 Z317 15),(R (R Z7188 u82 82) u88 88),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u36 Z1830 36),Z2884,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R u79 Z557 79),(R (R Z7469 u44 44) u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2141,(R Z3097 u44 44),(R (R Z5730 u32 32) u96 96)⟩,⟨⟨Z978,Z7671,Z978,Z978⟩,(R (R (R Z2400 u78 78) u102 102) u126 126),Z3395,Z6713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6993,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1376,(R Z2694 u100 100),Z3733⟩,⟨⟨Z372,(R Z7250 u82 82),Z372,Z372⟩,Z1977,(R u49 Z2921 49),(R (R Z5211 u32 32) u96 96)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z7510 u88 88),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,Z2182,(R u62 Z3188 62),(R (R Z5808 u38 38) u102 102)⟩,⟨⟨Z1005,(R (R Z7754 u44 44) u108 108),Z1005,Z1005⟩,(R Z2501 u108 108),Z3463,(R Z6756 u82 82)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7072,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R (R Z1445 u76 76) u96 96),(R u113 Z2744 113),Z3817⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u36 Z2037 36),(R u90 Z2995 90),Z5307⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R Z7549 u88 88),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,Z2241,(R u127 Z3259 127),Z6022⟩,⟨⟨(R u86 Z1112 86),(R (R Z7790 u44 44) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u113 Z2534 113),Z3522,(R Z6796 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6864 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R (R Z7845 u44 44) u108 108),Z1201,Z1201⟩,(R u49 Z2597 49),Z3595⟩,⟨⟨Z247,(R (R Z7163 u44 44) u108 108),Z247,Z247⟩,Z1809,(R u127 Z2849 127),Z3875⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z7389 u44 44) u108 108),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z2110,(R u127 Z3057 127),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R Z965 u81 81),Z7645,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u14 Z2352 14),Z3325,(R (R Z6474 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u94 (R u90 Z1327 90) 94),(R u36 Z2664 36),Z3670⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u36 Z1843 36) u44 44),Z2896,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z7482 u44 44) u108 108),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z2146,Z3108,(R (R Z5739 u32 32) u96 96)⟩,⟨⟨Z982,(R (R Z7679 u44 44) u108 108),Z982,Z982⟩,(R u63 (R u15 Z2421 15) 63),Z3433,Z6733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7004 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1389,(R Z2699 u100 100),Z3758⟩,⟨⟨Z383,(R Z7256 u82 82),Z383,Z383⟩,Z2007,(R u113 Z2943 113),(R (R Z5264 u32 32) u96 96)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2186 u108 108),(R u63 Z3233 63),Z5864⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z7762 u44 44) u108 108),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u49 Z2509 49),Z3489,(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z7089 u88 88),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2776 u22 22) u38 38),Z3829⟩,⟨⟨(R u65 Z434 65),(R Z7290 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u36 Z2047 36),(R u90 Z3007 90),(R (R Z5456 u32 32) u96 96)⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,(R (R Z2319 u13 13) u61 61),Z3264,Z6090⟩,⟨⟨Z1130,(R (R Z7808 u44 44) u108 108),Z1130,Z1130⟩,(R u49 Z2544 49),Z3542,(R (R Z6813 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u31 31),(R (R Z7823 u44 44) u108 108),(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R u49 Z2549 49),Z3551⟩,⟨⟨(R u1 Z213 1),Z7128,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1758,(R u63 Z2811 63),Z3847⟩,⟨⟨(R u65 Z447 65),(R Z7314 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2065,(R u63 Z3024 63),(R (R Z5462 u32 32) u96 96)⟩,⟨⟨(R Z939 u17 17),(R (R Z7573 u44 44) u108 108),(R Z939 u17 17),(R Z939 u17 17)⟩,Z2331,(R u63 Z3270 63),(R (R (R Z6214 u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6875 u44 44) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1235,(R u113 Z2621 113),Z3635⟩,⟨⟨(R u86 Z285 86),Z7170,(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z1817 u97 97),Z2871,Z3881⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z7408 u88 88),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z2121,Z3071,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z971,(R (R Z7655 u44 44) u108 108),Z971,Z971⟩,(R u62 (R u14 Z2364 14) 62),Z3345,(R (R Z6610 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6949 u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1343,Z2678,Z3697⟩,⟨⟨(R u79 Z344 79),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1911,(R Z2907 u88 88),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z7499 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2167,(R Z3120 u108 108),(R (R Z5792 u38 38) u102 102)⟩,⟨⟨Z987,(R (R Z7736 u44 44) u108 108),Z987,Z987⟩,Z2454,Z3451,(R (R Z6743 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z7028 u44 44) u108 108),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u12 Z1402 12),(R u113 Z2727 113),Z3763⟩,⟨⟨Z397,(R (R (R Z7267 u44 44) u82 82) u108 108),Z397,Z397⟩,Z2025,(R u113 Z2955 113),(R (R Z5281 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z7532 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2214 u44 44),(R u127 Z3249 127),Z5970⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z7768,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u49 Z2518 49),Z3498,Z6783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1176 u88 88),Z7829,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2569 113),Z3575⟩,⟨⟨(R u65 Z227 65),Z7142,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1762 u97 97) u100 100),(R u63 Z2826 63),Z3861⟩,⟨⟨Z455,(R (R Z7338 u44 44) u108 108),Z455,Z455⟩,(R (R Z2078 u100 100) u102 102),(R u63 Z3036 63),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z949,Z7594,Z949,Z949⟩,Z2342,(R u127 Z3298 127),(R Z6366 u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6883,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1277,(R u113 Z2632 113),Z3649⟩,⟨⟨(R u15 Z305 15),(R Z7178 u82 82),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u36 Z1824 36),Z2878,Z3885⟩,⟨⟨(R u79 Z551 79),(R (R Z7448 u44 44) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2134 u97 97),(R Z3094 u44 44),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z975,Z7665,Z975,Z975⟩,(R (R Z2397 u78 78) u126 126),Z3380,(R (R Z6678 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6972,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1369,Z2686,Z3716⟩,⟨⟨Z365,(R Z7235 u82 82),Z365,Z365⟩,(R (R Z1919 u97 97) u102 102),(R Z2911 u88 88),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z7506 u88 88),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,Z2171,(R u127 Z3162 127),(R (R Z5799 u38 38) u102 102)⟩,⟨⟨Z995,Z7745,Z995,Z995⟩,(R (R Z2479 u16 16) u44 44),Z3458,(R (R Z6750 u82 82) u88 88)⟩⟩,⟨⟨⟨Z173,(R (R (R Z7048 u44 44) u82 82) u108 108),Z173,Z173⟩,(R u90 Z1424 90),(R u113 Z2738 113),Z3794⟩,⟨⟨(R Z404 u88 88),(R Z7275 u82 82),(R Z404 u88 88),(R Z404 u88 88)⟩,Z2030,(R u62 Z2977 62),Z5289⟩,⟨⟨(R u79 Z754 79),(R Z7543 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2237 u108 108),(R u127 Z3254 127),(R (R Z6010 u44 44) u108 108)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),(R (R Z7787 u44 44) u108 108),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,(R u113 Z2527 113),Z3514,Z6791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6858 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1188,(R (R Z7836 u44 44) u108 108),Z1188,Z1188⟩,(R u113 Z2575 113),Z3591⟩,⟨⟨(R u65 Z238 65),Z7155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u36 Z1773 36),(R u127 Z2841 127),Z3868⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z7365 u44 44) u108 108),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z2084,(R u127 Z3050 127),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨Z960,(R (R Z7624 u44 44) u108 108),Z960,Z960⟩,Z2348,Z3320,(R Z6390 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6903 u82 82) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R u90 Z1321 90) 94),(R u113 Z2636 113),Z3660⟩,⟨⟨(R u15 Z320 15),(R (R Z7202 u82 82) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u36 Z1831 36),Z2886,Z4780⟩,⟨⟨(R Z562 u76 76),Z7470,(R Z562 u76 76),(R Z562 u76 76)⟩,Z2142,Z3099,(R (R Z5734 u32 32) u96 96)⟩,⟨⟨Z979,(R (R Z7673 u44 44) u108 108),Z979,Z979⟩,(R u63 (R u15 Z2411 15) 63),Z3397,(R Z6714 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6996 u44 44) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1381,(R Z2696 u100 100),Z3735⟩,⟨⟨(R Z375 u16 16),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z375 u16 16),(R Z375 u16 16)⟩,Z2002,(R u49 Z2927 49),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z7522 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2183 u108 108),(R u62 Z3194 62),(R (R Z5811 u38 38) u102 102)⟩,⟨⟨Z1006,(R (R Z7759 u44 44) u108 108),Z1006,Z1006⟩,(R Z2502 u108 108),Z3465,(R (R (R Z6759 u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7077 u44 44) u108 108),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31),(R u113 Z2745 113),Z3823⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2038,(R u90 Z3001 90),Z5308⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,Z2295,(R u127 Z3260 127),Z6026⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),Z7795,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3524,(R Z6800 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6865,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z7846 u44 44) u108 108),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R u49 Z2598 49),Z3596⟩,⟨⟨(R u14 Z249 14),(R (R Z7164 u44 44) u108 108),(R u14 Z249 14),(R u14 Z249 14)⟩,(R (R Z1812 u97 97) u100 100),(R u127 Z2850 127),Z3876⟩,⟨⟨Z512,(R Z7398 u88 88),Z512,Z512⟩,Z2112,(R u127 Z3061 127),(R (R Z5619 u38 38) u102 102)⟩,⟨⟨(R Z966 u81 81),(R (R Z7647 u44 44) u108 108),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u14 Z2355 14),Z3326,(R (R Z6475 u44 44) u108 108)⟩⟩,⟨⟨⟨Z88,(R Z6913 u82 82),Z88,Z88⟩,(R u90 Z1330 90),Z2665,Z3680⟩,⟨⟨(R u79 Z335 79),(R (R Z7212 u82 82) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R u36 Z1844 36) u44 44),Z2897,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z7491 u88 88),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z2153,Z3112,(R (R Z5741 u32 32) u96 96)⟩,⟨⟨Z983,(R (R Z7680 u44 44) u108 108),Z983,Z983⟩,(R u127 (R u79 Z2437 79) 127),Z3434,Z6735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7017 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1390,Z2700,Z3759⟩,⟨⟨Z386,(R Z7258 u82 82),Z386,Z386⟩,Z2009,(R u113 Z2946 113),(R (R Z5265 u32 32) u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z7527 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2187,(R u63 Z3241 63),(R (R Z5935 u44 44) u108 108)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z7763,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u49 Z2510 49),Z3491,Z6767⟩⟩,⟨⟨⟨Z194,(R (R (R Z7090 u44 44) u88 88) u108 108),Z194,Z194⟩,(R u127 (R u79 Z1599 79) 127),(R u86 Z2783 86),Z3830⟩,⟨⟨(R u65 Z437 65),(R Z7292 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u36 Z2048 36),(R u90 Z3011 90),(R (R Z5457 u32 32) u96 96)⟩,⟨⟨Z917,(R (R (R Z7558 u44 44) u88 88) u108 108),Z917,Z917⟩,Z2326,(R u63 (R u62 Z3265 62) 63),(R (R Z6150 u44 44) u108 108)⟩,⟨⟨Z1135,(R (R Z7809 u44 44) u108 108),Z1135,Z1135⟩,(R u49 Z2545 49),Z3543,Z6819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6824 u44 44) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1155 u31 31),(R (R Z7824 u44 44) u108 108),(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u49 Z2550 49),Z3553⟩,⟨⟨(R u65 Z221 65),(R (R Z7132 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),(R u63 Z2814 63),Z3854⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2066,(R u63 Z3025 63),(R (R Z5473 u38 38) u102 102)⟩,⟨⟨(R Z940 u17 17),Z7576,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2338,(R u63 Z3272 63),(R (R Z6274 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6876 u44 44) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1259 u17 17) u26 26),(R u113 Z2622 113),Z3637⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z7171,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u36 Z1819 36),Z2872,Z3882⟩,⟨⟨(R u15 Z530 15),(R (R Z7429 u44 44) u108 108),(R u15 Z530 15),(R u15 Z530 15)⟩,Z2125,Z3075,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z972,Z7657,Z972,Z972⟩,(R u62 (R u14 Z2367 14) 62),Z3372,(R (R Z6654 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1345,Z2680,Z3703⟩,⟨⟨(R u79 Z346 79),(R Z7228 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1912,(R Z2908 u88 88),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u79 Z659 79),(R Z7502 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2168,(R Z3121 u108 108),(R (R Z5794 u38 38) u102 102)⟩,⟨⟨Z988,Z7740,Z988,Z988⟩,(R (R Z2476 u16 16) u44 44),Z3452,Z6745⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z7031,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u12 Z1404 12),(R u113 Z2731 113),Z3764⟩,⟨⟨(R Z400 u88 88),(R Z7268 u82 82),(R Z400 u88 88),(R Z400 u88 88)⟩,Z2027,(R u113 Z2956 113),(R (R Z5282 u38 38) u102 102)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2229,(R u127 Z3250 127),Z5978⟩,⟨⟨(R u86 Z1052 86),(R (R Z7777 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3500,Z6785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6843 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1177 u88 88),Z7831,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2570 113),Z3578⟩,⟨⟨(R u65 Z232 65),(R (R Z7147 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1763 u97 97) u102 102),(R u127 Z2834 127),Z3863⟩,⟨⟨Z459,Z7340,Z459,Z459⟩,(R (R Z2079 u100 100) u102 102),(R u63 Z3037 63),(R (R Z5600 u32 32) u96 96)⟩,⟨⟨Z950,Z7595,Z950,Z950⟩,Z2344,(R (R Z3316 u96 96) u126 126),(R Z6374 u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6884 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1287 u81 81) u93 93),(R u113 Z2633 113),Z3652⟩,⟨⟨(R u15 Z308 15),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u36 Z1825 36),Z2880,Z3886⟩,⟨⟨(R u79 Z555 79),Z7450,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2135 u97 97),(R Z3095 u44 44),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z976,(R (R Z7668 u44 44) u108 108),Z976,Z976⟩,(R (R (R Z2398 u78 78) u102 102) u126 126),Z3392,(R (R Z6682 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6977 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1370,Z2688,Z3719⟩,⟨⟨Z366,(R Z7236 u82 82),Z366,Z366⟩,(R (R Z1920 u97 97) u102 102),Z2912,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z7507 u44 44) u88 88) u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z2179,(R u127 Z3164 127),(R (R Z5800 u38 38) u102 102)⟩,⟨⟨Z996,(R (R Z7749 u44 44) u108 108),Z996,Z996⟩,Z2494,Z3460,(R Z6752 u82 82)⟩⟩,⟨⟨⟨Z179,(R Z7054 u88 88),Z179,Z179⟩,Z1429,(R u113 Z2739 113),Z3810⟩,⟨⟨(R Z405 u88 88),(R Z7276 u82 82),(R Z405 u88 88),(R Z405 u88 88)⟩,(R u36 Z2035 36),(R Z2989 u26 26),Z5295⟩,⟨⟨(R u79 Z757 79),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2238 u108 108),(R u127 Z3256 127),(R (R Z6011 u44 44) u108 108)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R (R Z7788 u44 44) u108 108),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,(R u113 Z2530 113),Z3517,Z6792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6860,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1189,(R (R Z7843 u44 44) u108 108),Z1189,Z1189⟩,(R Z2593 u82 82),Z3593⟩,⟨⟨(R u65 Z239 65),Z7156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1785,(R u127 Z2846 127),Z3873⟩,⟨⟨(R u90 Z495 90),(R (R Z7378 u44 44) u108 108),(R u90 Z495 90),(R u90 Z495 90)⟩,(R Z2107 u33 33),(R u127 Z3051 127),(R (R Z5604 u32 32) u96 96)⟩,⟨⟨Z961,(R (R Z7626 u44 44) u108 108),Z961,Z961⟩,Z2349,Z3322,(R Z6398 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6905 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z1324 90),Z2645,Z3661⟩,⟨⟨(R u79 Z328 79),(R (R Z7203 u82 82) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u36 Z1834 36),Z2888,Z4781⟩,⟨⟨(R u12 Z568 12),(R (R Z7479 u44 44) u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,Z2144,Z3101,(R (R Z5735 u32 32) u96 96)⟩,⟨⟨Z980,Z7676,Z980,Z980⟩,(R u63 (R u15 Z2417 15) 63),Z3399,(R (R Z6726 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6999,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1382,(R Z2697 u100 100),Z3739⟩,⟨⟨(R Z378 u16 16),(R Z7254 u82 82),(R Z378 u16 16),(R Z378 u16 16)⟩,Z2004,(R u49 Z2932 49),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31),(R Z7524 u88 88),(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31)⟩,(R Z2184 u108 108),(R u62 (R (R Z3200 u30 30) u61 61) 62),(R (R Z5812 u38 38) u102 102)⟩,⟨⟨Z1016,(R (R Z7760 u44 44) u108 108),Z1016,Z1016⟩,(R Z2503 u108 108),Z3467,(R Z6761 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z7085 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61),Z2750,Z3826⟩,⟨⟨(R u1 Z420 1),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u1 Z420 1),(R u1 Z420 1)⟩,Z2039,Z3005,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z7554 u88 88),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,Z2300,(R u127 Z3261 127),Z6066⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z7798 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,Z2541,Z3525,(R (R (R Z6801 u44 44) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z7847 u44 44) u108 108),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,(R u49 Z2607 49),Z3613⟩,⟨⟨(R u14 Z258 14),(R (R Z7165 u44 44) u108 108),(R u14 Z258 14),(R u14 Z258 14)⟩,(R (R Z1813 u97 97) u100 100),(R u127 Z2852 127),Z3878⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z7402 u88 88),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z2113,(R u127 Z3062 127),(R (R Z5622 u38 38) u102 102)⟩,⟨⟨(R Z967 u81 81),Z7649,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u62 (R u14 Z2358 14) 62),Z3327,(R (R Z6476 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6922,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 (R u90 Z1333 90) 94),(R u36 Z2666 36),Z3683⟩,⟨⟨(R u79 Z340 79),(R (R Z7213 u82 82) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1893 u33 33) u38 38),Z2899,(R (R Z4851 u32 32) u96 96)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z7495 u88 88),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z2154,Z3115,(R (R Z5747 u32 32) u96 96)⟩,⟨⟨Z984,(R (R Z7681 u44 44) u108 108),Z984,Z984⟩,(R u127 (R u79 Z2443 79) 127),Z3436,Z6738⟩⟩,⟨⟨⟨Z139,Z7019,Z139,Z139⟩,Z1392,(R u49 Z2706 49),Z3760⟩,⟨⟨Z390,(R (R (R Z7260 u44 44) u82 82) u108 108),Z390,Z390⟩,Z2010,(R u113 Z2947 113),(R (R Z5266 u32 32) u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z7528 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2188 u108 108),(R u63 Z3242 63),Z5954⟩,⟨⟨(R Z1021 u88 88),Z7764,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u49 Z2511 49),Z3493,Z6769⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7092 u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1712,(R u86 Z2792 86),Z3831⟩,⟨⟨(R u65 Z440 65),Z7297,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u36 Z2049 36),(R Z3012 u126 126),(R (R Z5458 u32 32) u96 96)⟩,⟨⟨Z922,(R (R (R Z7559 u44 44) u88 88) u108 108),Z922,Z922⟩,Z2327,(R u63 (R u62 Z3266 62) 63),(R (R Z6178 u82 82) u88 88)⟩,⟨⟨Z1136,(R (R Z7811 u44 44) u108 108),Z1136,Z1136⟩,(R u49 Z2546 49),Z3546,Z6820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22685 ok22685)
