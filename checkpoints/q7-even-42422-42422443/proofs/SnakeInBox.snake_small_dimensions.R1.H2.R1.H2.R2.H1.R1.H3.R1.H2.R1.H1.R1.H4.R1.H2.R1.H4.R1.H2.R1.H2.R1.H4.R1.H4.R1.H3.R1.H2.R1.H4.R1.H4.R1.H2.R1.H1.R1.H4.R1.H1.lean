import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s29991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 7305757431078695960632) (lf 57349)) (node (lf 303139) (lf 7600878297068635340824) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 778248) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007283) (lf 828739301008506892) (lf 2007283) (lf 2007283))) (node (node (lf 2885902347) (lf 89620398735384) (lf 8707755023276515573828) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151127) (lf 129749620613156) (lf 5839151127) (lf 5839151127)) (node (lf 70926889558125) (lf 828743699055018004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1243008891927830532) (lf 13087146048) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550600218) (lf 123152819290158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 14966980688) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 846770192460890148) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 1116992771199516688) (lf 12550627475) (lf 12550627475)) (node (lf 127007083520135) (lf 1135043453861691456) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943819) (lf 846770192460890120) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 8707691956389057855526) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3277173) (lf 108863999754296) (lf 1204359)) (node (lf 10847144907794593103878) (lf 981868287690801176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 909832137485139980) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 7231889365801174908940) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946296333) (lf 107212853215260) (lf 7674755370644922777670) (lf 1946296333)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 8120967241) (lf 1044940128856637490) (lf 8120967241) (lf 8120967241)) (node (lf 1153060609606910140) (lf 7674611227969055965204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1237015) (lf 117658683834454) (lf 1237015) (lf 1237015)) (node (lf 1423205656064114716) (lf 1135007169977516086) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6778560549) (lf 15839256684) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 891813885987192868) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 1008916274136809488) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 138554371817700) (lf 891813885987192840) (lf 138554371817700) (lf 138554371817700)) (node (lf 3547567) (lf 7748569350945473429542) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 8707908139066776682552) (lf 4630683653)) (node (lf 12550758539) (lf 9150512885654113337368) (lf 12550758539) (lf 12550758539)) (node (lf 62127843385361) (lf 909832138022010900) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306077753) (lf 7453331359479384997900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143082815497) (lf 136350381572142) (lf 8707908148962381332554) (lf 18143082815497)) (node (lf 135801968418983) (lf 102258876825646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1062952873400983612) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 7453367392674450538516) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 819738698689216528) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1116994970222854202) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 891789696731021320) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 909834881834975268) (lf 3522847) (lf 3522847))) (node (node (lf 778255) (lf 119854284357648) (lf 778255) (lf 778255)) (node (lf 1044949476249747652) (lf 9298167937122211463254) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13577380161132323209296) (lf 13288128520) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408207) (lf 8707746001783609655338) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 13086752784) (lf 111063291478076) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 85766202310684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 105015306240036) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 7674755338759085572108) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 963872585778118714) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 981894675969933358) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 909835989198389318) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8707800032884510294036) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635278484) (lf 963856087935844368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369576645) (lf 981897974504865856) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 91262015537160) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309867) (lf 1062963868517138468) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 702645112269930520) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 6375637000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 16375513096) (lf 16846315731) (lf 16846315731)) (node (lf 3539291) (lf 107764085456946) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548869) (lf 3244397) (lf 8560136028093227171896) (lf 548869)) (node (lf 1368227) (lf 819738702581776408) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 129755190755336) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114405) (lf 909804095509135372) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 963877532842246168) (lf 9002920942854914785348) (lf 11476770955)) (node (lf 12685041813) (lf 981870486714056732) (lf 12685041813) (lf 12685041813)) (node (lf 135804116066455) (lf 14966636582) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 936830091722522644) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537312403) (lf 138546787147840) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 138546787516462) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 14094426194) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 936842186350477348) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 1116994970222805008) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 963880278936961096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 1044928579017981960) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 103365233573926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3424633) (lf 7674755362948341383224) (lf 1597579)) (node (lf 15503515783) (lf 1134990677303099416) (lf 15503515783) (lf 15503515783)) (node (lf 5436465169) (lf 14966423564) (lf 5436465169) (lf 5436465169)) (node (lf 16577880279) (lf 97865930522636) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771370446980) (lf 1116982328255512604) (lf 9002947965552190685254) (lf 85771370446980)) (node (lf 31339772698647) (lf 9150548916650155622428) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956272712) (lf 909828286174543928) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1056879) (lf 7305712375291212873748) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 1008926174237950042) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 9298059833138968330294) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 16375513183) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 1044936275599491108) (lf 3277077) (lf 3277077))) (node (node (lf 846764701413228692) (lf 963883575726948368) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729796874309) (lf 981897975981359182) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 891816085010481160) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 9002947947960004640806) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 7674728343549600366652) (lf 13221666949)) (node (lf 1548459) (lf 9150548914451132366872) (lf 1548459) (lf 1548459)) (node (lf 14027440328) (lf 945837291984273428) (lf 14027440328) (lf 14027440328)) (node (lf 136905775554793) (lf 9002857861673805905932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035389081661512728588) (lf 107214598045750) (lf 127557308317776) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 1008908577555300398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 936856481008582724) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 8707745989688981749780) (lf 2056383) (lf 2056383))) (node (node (lf 1677910025) (lf 927825091356721168) (lf 1677910025) (lf 1677910025)) (node (lf 11806492703664705601568) (lf 9298059835337991585850) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 1044912086343319560) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 1062957271447273508) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 136347495825424) (lf 1319055) (lf 1319055)) (node (lf 127557309112516) (lf 1008926170815397978) (lf 127557309112516) (lf 127557309112516)) (node (lf 8255348851) (lf 936859778536783880) (lf 8255348851) (lf 8255348851)) (node (lf 3227987) (lf 8707908131370195288106) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271621) (lf 123156241842192) (lf 8560226102284798001212) (lf 13745036271621)) (node (lf 32439284424723) (lf 981870486713909276) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400389) (lf 107758515421220) (lf 16443400389) (lf 16443400389)) (node (lf 16980599019) (lf 114358605185036) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1116994973108994106) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 1135017065582231598) (lf 1515673) (lf 1515673)) (node (lf 942187) (lf 14966898758) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 1134992876326060048) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1135020364117164096) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 103358119837704) (lf 15638241481) (lf 15638241481)) (node (lf 3457327) (lf 16375513124) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 837753097467314200) (lf 6509830173) (lf 6509830173)) (node (lf 7315480645) (lf 97862910623752) (lf 7315480645) (lf 7315480645)) (node (lf 2007157) (lf 666609713080860684) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 7674737345251296985138) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 7453367412465659838520) (lf 286739)) (node (lf 160535408844834) (lf 7379535382582227583000) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532717255) (lf 666609717040283660) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007269) (lf 1062926485121433612) (lf 2007269) (lf 2007269))) (node (node (lf 11476885643) (lf 107212585173016) (lf 9002947964452679057476) (lf 11476885643)) (node (lf 16443220153) (lf 1134992876326354972) (lf 16443220153) (lf 16443220153)) (node (lf 1108007568553853078) (lf 11409285162) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245805) (lf 1062930883167944724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537345173) (lf 1117002666804314147) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150619963546) (lf 9150422830154240180278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1044950569250971730) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1098971775351734308) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 117653516058640) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 981894677446475848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194667) (lf 891810587452260360) (lf 7584194667) (lf 7584194667)) (node (lf 3277117) (lf 107763280150566) (lf 3277117) (lf 3277117)))) (node (node (node (lf 872488965) (lf 3219847) (lf 114361557975096) (lf 872488965)) (node (lf 1908921) (lf 8265042148516679974936) (lf 1908921) (lf 1908921)) (node (lf 6510223433) (lf 105013292859412) (lf 6510223433) (lf 6510223433)) (node (lf 16577650871) (lf 7453313345080875483148) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 102265520603182) (lf 8707908146763358076998) (lf 3154255887)) (node (lf 65424633258023) (lf 1116978477548830748) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844702937114) (lf 1044940129259290680) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007711) (lf 6936804515414115024916) (lf 1007711) (lf 1007711))) (node (node (lf 10268893331) (lf 1117015863829921888) (lf 10268893331) (lf 10268893331)) (node (lf 2072765) (lf 1116992771199991862) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 1099008064269221996) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 891816085010481188) (lf 3375389) (lf 3375389))) (node (node (lf 270363) (lf 1117005965339246608) (lf 270363) (lf 270363)) (node (lf 7047094345) (lf 9150593980134220103758) (lf 7047094345) (lf 7047094345)) (node (lf 131407344877774) (lf 891820483057057800) (lf 131407344877774) (lf 131407344877774)) (node (lf 3260743) (lf 7231925411090868355114) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 123156241842243) (lf 9002893916859104002108) (lf 1543577607)) (node (lf 1548429) (lf 1008889886931681304) (lf 1548429) (lf 1548429)) (node (lf 1728595) (lf 1044940126843371540) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 107761535320076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 9003056057440805912656) (lf 1543675923)) (node (lf 35737953558553) (lf 109955995140142) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 13154115652) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 8560181044298291658772) (lf 1958111) (lf 1958111))) (node (node (lf 31338296188937) (lf 83570400100368) (lf 31338296188937) (lf 31338296188937)) (node (lf 614467) (lf 1135009369001164858) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 846758097832804360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 1098987168514752548) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 6715317487938654404632) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1135030259722092640) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 945870276460675080) (lf 8255332403) (lf 8255332403)) (node (lf 3178841) (lf 8560118010396182773810) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760533807327459983364) (lf 138549404860432) (lf 129754989428796) (lf 79791760533807327459983364)) (node (lf 92487031319406406267060242) (lf 1134992876326207516) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16376283332) (lf 122609505796132) (lf 16376283332) (lf 16376283332)) (node (lf 16846315707) (lf 127552744914956) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 113262784528448) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1117005965339246638) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1098987173548294214) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 882796790993436708) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107144219) (lf 117653515911184) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 1117010363385823296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 114354578292744) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 7231889380094826070054) (lf 3195187) (lf 3195187))) (node (node (lf 4362346513) (lf 963853888912736280) (lf 4362346513) (lf 4362346513)) (node (lf 5436383245) (lf 108864469516296) (lf 5436383245) (lf 5436383245)) (node (lf 1675407239156768882) (lf 7231790286609372577804) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3539297) (lf 114361155321906) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 8707746009480191049784) (lf 1204357)) (node (lf 1368103) (lf 9297996766251510611992) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 860288693293219852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896983) (lf 7231871351402665394188) (lf 7986896983) (lf 7986896983))) (node (node (lf 1155085) (lf 89620667023388) (lf 134153572876356) (lf 1155085)) (node (lf 134153036562610) (lf 900805694897848348) (lf 134153036562610) (lf 134153036562610)) (node (lf 6510272537) (lf 909832140035276850) (lf 6510272537) (lf 6510272537)) (node (lf 139104664527037) (lf 8560036929110215540756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312389) (lf 1008919577168183374) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 981884780365217846) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 15570108479) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 11945787428) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 138546787123216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729259987013) (lf 1117002666804641864) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 1044932977064558600) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 115461069619256) (lf 1409392645)) (node (lf 58827831894059) (lf 7896134288639582126104) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223377) (lf 860290892853379092) (lf 6510223377) (lf 6510223377)) (node (lf 66528440295481) (lf 8707691942095406694412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706439) (lf 13086752814) (lf 8707800062571324244042) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 900819985864507438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999919527894007962) (lf 882810542942093372) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 115457138689183988937637950) (lf 7231970434992514236436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 138549404860528) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 963872580610555962) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 801717702841434120) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1044938474622779428) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 117655261069328) (lf 221199) (lf 221199)) (node (lf 114912455614661) (lf 981902374027870294) (lf 114912455614661) (lf 114912455614661)) (node (lf 111225898279995991999184976) (lf 1044942872669356040) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260747) (lf 9002839863767970807850) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 108864268189756) (lf 4765048839)) (node (lf 129754989936780) (lf 1134990677303492632) (lf 129754989936780) (lf 129754989936780)) (node (lf 12470512451469747699730) (lf 1062972117538930708) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1121531563521933496) (lf 7674737324360576057356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422773267) (lf 102265520652346) (lf 129757942218856) (lf 3422773267)) (node (lf 1405158271937331224) (lf 123151745286190) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709957996704) (lf 1062957271447273535) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658067577) (lf 8707773011286746021908) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715094462613) (lf 837755296490422288) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 109958679560256) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 936830091722391560) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 1098989367538040868) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 7600761203478323494936) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 76972189384712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 1098992666072973320) (lf 16443662547) (lf 16443662547)) (node (lf 3342681) (lf 8560136024794692288562) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205143287027277828) (lf 819744752580083736) (lf 9003074060844199149628) (lf 9740205143287027277828)) (node (lf 12550824083) (lf 9297978754052024352796) (lf 12550824083) (lf 12550824083)) (node (lf 134154513055892) (lf 778276) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 9003074034455920082956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182728842672787832836) (lf 119859854393408) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1117010363385823278) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1062960569982378058) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 11140382756) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 136347495284752) (lf 10537361555) (lf 10537361555)) (node (lf 127007486189767) (lf 1117015860944044096) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 134148203511816) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 6936804525309719674918) (lf 3359031) (lf 3359031))) (node (node (lf 15100813469) (lf 1134990677302951960) (lf 15100813469) (lf 15100813469)) (node (lf 12249124497688330010636) (lf 114362027737096) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16712114419) (lf 8559955859918876213260) (lf 16712114419) (lf 16712114419)) (node (lf 3309923) (lf 127555295051826) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 7453331383668640809016) (lf 90117)) (node (lf 319523) (lf 7896026202248525037592) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 1826824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582645) (lf 846753699786424332) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033517067) (lf 83567380529176) (lf 7674755369545411149892) (lf 5033517067)) (node (lf 12685090995) (lf 900805692213428252) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038389123694614) (lf 134153237332004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366077) (lf 882786895388770324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657363) (lf 136350381572160) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648939) (lf 1117015860944044078) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 1044949475577888848) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 882798990016725028) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 102258876825616) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 8265069196502723313736) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 882798990016725000) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 7231970444888118886438) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335431) (lf 3309941) (lf 8560181064089500958776) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1008889885857677336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465225) (lf 936853735249412108) (lf 5436465225) (lf 5436465225)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 963877533110681628) (lf 114362497499206) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 927827292662120476) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510157849) (lf 1062972119552196658) (lf 6510157849) (lf 6510157849)) (node (lf 1139548161054703804) (lf 8560054943508725055508) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1677910035) (lf 1117010366271782998) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656265465884) (lf 8265042165009354391606) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906709733) (lf 15838576735) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 936849882931986468) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 109958679560208) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899528713) (lf 9150548944137946316878) (lf 4899528713) (lf 4899528713)) (node (lf 7584211051) (lf 936849882931986440) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 114360350015526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 9003074058645175894072) (lf 4630814725)) (node (lf 15772115115) (lf 9298086838244058185752) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 936853735786283028) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131065) (lf 103363488743436) (lf 8121131065) (lf 8121131065))) (node (node (lf 44531361882121) (lf 138549404860462) (lf 9003074068540780544074) (lf 44531361882121)) (node (lf 135801968418967) (lf 900822184887795758) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 891820491177246788) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 7674728321559367811092) (lf 2105535) (lf 2105535))) (node (node (lf 7896026202252887867526) (lf 837753097467133968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 1135009369000771642) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 909804095508938760) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 936856480001851428) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 123152819290128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114362699792580) (lf 1117010363386036310) (lf 114362699792580) (lf 114362699792580)) (node (lf 13577380161132188991568) (lf 1044943972181000200) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3490127) (lf 9002893906963499352106) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 109962102112272) (lf 8707773033276978577468) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 900805692213280796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 97862910623780) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 111060070252556) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 981886984287633466) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1008916274136809518) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 945864779774967878) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 127553281785876) (lf 8658034785) (lf 8658034785))) (node (node (lf 101165338640532) (lf 1008892084880637968) (lf 101165338640532) (lf 101165338640532)) (node (lf 13490495621) (lf 1008919572671742016) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 93461307228168) (lf 16712016103) (lf 16712016103)) (node (lf 3326251) (lf 1098992666072973348) (lf 3326251) (lf 3326251))) (node (node (lf 2214830105) (lf 9150287705672744402968) (lf 2214830105) (lf 2214830105)) (node (lf 5436432453) (lf 105014769303560) (lf 5436432453) (lf 5436432453)) (node (lf 16846315699) (lf 1062977062656868360) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 8560172053591711318066) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3260781) (lf 8707709980683172020280) (lf 90119)) (node (lf 1400995) (lf 9150404799263056248856) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 129749620613128) (lf 114912858300559) (lf 114912858300559)) (node (lf 2040053) (lf 936825693676011532) (lf 2040053) (lf 2040053))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 114362363281476) (lf 13624254603)) (node (lf 16443220147) (lf 1008892084880932892) (lf 16443220147) (lf 16443220147)) (node (lf 1108007568553951430) (lf 1062972118746890278) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553852) (lf 945837291111481364) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1220755) (lf 138551552344128) (lf 1220755) (lf 1220755)) (node (lf 7010609527555859234970) (lf 1135043453861691438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 14093639762) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 11408850980) (lf 3416479) (lf 3416479))) (node (node (lf 8043618171440365453450) (lf 1135009369000722448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 9150548940839411433544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 1062942977795899400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 8707709970787567370278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3449251) (lf 111063023042616) (lf 1335443)) (node (lf 1035927981061849222) (lf 7600959361861928157208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 1044940126306500620) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 6936804511016068513804) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 1116999920441557020) (lf 127556637229126) (lf 1171471)) (node (lf 65424767508519) (lf 9150566931048665137180) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054145536024) (lf 936853738202202168) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1056863) (lf 7674647256766074994708) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 1008926176385433690) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 9150512902146787754038) (lf 12685107357) (lf 12685107357)) (node (lf 15906676933) (lf 16376389748) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 1062950674377408548) (lf 3293461) (lf 3293461))) (node (node (lf 846764701413228684) (lf 981897974504865808) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7047028805) (lf 9150566958536455831630) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 936852081955274760) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 127554489745446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 107762072780933) (lf 10939293712) (lf 107764756545596) (lf 107762072780933)) (node (lf 1400973) (lf 9298122867041077215256) (lf 1400973) (lf 1400973)) (node (lf 15034097870) (lf 12819005460) (lf 15034097870) (lf 15034097870)) (node (lf 136905775456441) (lf 7305793435686459179020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035389081661512728584) (lf 900819991971561526) (lf 129756331606096) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 102262098051118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 945863686705791044) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 7674737328758622568468) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 963853888912556048) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 9298086856935755857978) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 1062926485121237000) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 1098986069003108388) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 138546787516432) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 13556596744) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 9003074050948594499626) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133315338245) (lf 10939662352) (lf 8707800054874742849596) (lf 40133315338245)) (node (lf 63225878470707) (lf 1008892084880785436) (lf 63225878470707) (lf 63225878470707)) (node (lf 14161584277) (lf 108864469516324) (lf 14161584277) (lf 14161584277)) (node (lf 16980599003) (lf 8560226075896518934540) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 109962102112320) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 963883575726948398) (lf 2039993) (lf 2039993)) (node (lf 942115) (lf 1044943978019749958) (lf 942115) (lf 942115)) (node (lf 8657838145) (lf 765703198936973348) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 102258474074128) (lf 1946378259) (lf 1946378259)) (node (lf 47834058006599) (lf 981902372551442496) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 107756703219720) (lf 16712016073) (lf 16712016073)) (node (lf 3506479) (lf 1062977062656868388) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 83567179055128) (lf 2214797329) (lf 2214797329)) (node (lf 5033730061) (lf 105015977410568) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867123) (lf 6124985642184786214924) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473761) (lf 108863597101106) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 7674728341350577111096) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 8043618169236979400728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 105012755988492) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1098955282677268492) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 1116982327987077144) (lf 8707809066472044118084) (lf 13624369291)) (node (lf 16443187349) (lf 7600959364060951412764) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 1098983323848310826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 1098959680723779604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268876933) (lf 1135017065582231587) (lf 10268876933) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1062964968028889170) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 846774590507466788) (lf 3211529) (lf 3211529))) (node (node (lf 85835946946058649289785356) (lf 123151745286160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 1008916275210747976) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 909824986230177800) (lf 8389501035) (lf 8389501035)) (node (lf 3350935) (lf 8707745999584586399782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 8560226100085774745656) (lf 1409359877)) (node (lf 15570763942) (lf 900803495874592792) (lf 15570763942) (lf 15570763942)) (node (lf 7583965257) (lf 801722103908155412) (lf 7583965257) (lf 7583965257)) (node (lf 9150697582724241866934) (lf 7674674273965792755724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 4295344163) (lf 9003056051943247773766) (lf 5301739535)) (node (lf 65424633258007) (lf 1134992876326748188) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 1044936275599810616) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 7231952420594004721684) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 1117015865977405536) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 9298276005921082507318) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1099008066416705644) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 909830483788398628) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 1135020364117164048) (lf 270351) (lf 270351)) (node (lf 5436416009) (lf 1117005965339525198) (lf 5436416009) (lf 5436416009)) (node (lf 62129856946281) (lf 909834881834975240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 7231952432688632627242) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 10939662403) (lf 7453376421863937851452) (lf 2617319431)) (node (lf 1941693) (lf 9150593950447406153752) (lf 1941693) (lf 1941693)) (node (lf 50033618214931) (lf 1044916484390510612) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284712) (lf 8560172032700990390284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1812111379) (lf 100066497790006) (lf 9003074071839315427408) (lf 1812111379)) (node (lf 66524816023607) (lf 113254932676654) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 14966882372) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 8707754996888236507156) (lf 1958079) (lf 1958079))) (node (node (lf 2214797321) (lf 1116976278524854288) (lf 2214797321) (lf 2214797321)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 882786895388639240) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 936859778536783908) (lf 3227943) (lf 3227943))) (node (node (lf 1564827) (lf 6862891440528599253016) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 9298276029010826690656) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 13959299080) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 7231970451485188653106) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205138888510980100) (lf 734172511369134104) (lf 134153036005436) (lf 9740205138888510980100)) (node (lf 12550856883) (lf 819740898383806492) (lf 12550856883) (lf 12550856883)) (node (lf 14094467220) (lf 115461539381284) (lf 14094467220) (lf 14094467220)) (node (lf 16846250203) (lf 129751768203276) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496403) (lf 117658683621440) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064487979) (lf 1135020364117164078) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 945866985240674378) (lf 1990885) (lf 1990885)) (node (lf 141304157634784) (lf 891803990382395428) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 3959644179) (lf 119852807602192) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 1135024762163740736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 294920) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 6936777503711955402790) (lf 3227955) (lf 3227955))) (node (node (lf 6509830161) (lf 1008889885857529880) (lf 6509830161) (lf 6509830161)) (node (lf 7315529741) (lf 108858027065352) (lf 7315529741) (lf 7315529741)) (node (lf 1675405039932162148) (lf 7453151215494289850380) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3162467) (lf 8560226096787239862322) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 9002893914660080746552) (lf 1335429)) (node (lf 30239724199943) (lf 900803493190172696) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125297806) (lf 882810539720867852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896951) (lf 7305658327697637818380) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944059559947) (lf 819744752848519196) (lf 8707908145663846449220) (lf 15944059559947)) (node (lf 134152768077972) (lf 9150485866255372320796) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120885321) (lf 936853737799548978) (lf 8120885321) (lf 8120885321)) (node (lf 1153060609606975724) (lf 8707610881700160389140) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537312389) (lf 1008919579315667022) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 1008906378532094006) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 15570821224) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1044932977064558628) (lf 3293453) (lf 3293453))) (node (node (lf 10478020865789331144716) (lf 927851479636181008) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 40136939708425) (lf 1135017065582559304) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 1062947375842476040) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 8707755006783841157158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 127555697705016) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 8043708241229526974488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965201) (lf 882786897200971796) (lf 7583965201) (lf 7583965201)) (node (lf 70926621122665) (lf 9002839847275296391180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 113259295359110) (lf 109962102112302) (lf 127556905664586) (lf 113259295359110)) (node (lf 93696104730988573316399126) (lf 100063074762798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331868826) (lf 936853738470637628) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105595) (lf 7674692292762348781588) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 981886979388473402) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 828739301008310280) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1062952873400696868) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 1117010363385823248) (lf 778267) (lf 778267)) (node (lf 128106595147973) (lf 9150566962934502342742) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323242088) (lf 1062957271447273480) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391821) (lf 7453367404769078444074) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 8560181066288524214332) (lf 11208351879)) (node (lf 25841409253391) (lf 9298275989428408090648) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1098983322371915796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315186360) (lf 108861046964236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570453523) (lf 107214866481210) (lf 134155988795496) (lf 5570453523)) (node (lf 1405189058262908952) (lf 7516717102) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 140752589668512) (lf 1062957277017636932) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067569) (lf 7748569341049868779540) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349909) (lf 85766202163216) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 1117002666804314176) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 9932275720) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195179) (lf 945870276460675108) (lf 3195179) (lf 3195179))) (node (node (lf 1826967) (lf 7895909108658213191704) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 105013292728328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 14093533192) (lf 16443662515) (lf 16443662515)) (node (lf 3359067) (lf 8707709977384637136946) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 878301993096364056) (lf 7674737355146901635140) (lf 1138699)) (node (lf 16308986035) (lf 7379535384781250838556) (lf 16308986035) (lf 16308986035)) (node (lf 16376168596) (lf 1826852) (lf 16376168596) (lf 16376168596)) (node (lf 2072701) (lf 747678904554389524) (lf 2072701) (lf 2072701))) (node (node (lf 1243008891927830546) (lf 123156241842240) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 67623924949035) (lf 1135024762163740718) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 945870277333106768) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1062940778772611108) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 138546786975760) (lf 10537361547) (lf 10537361547)) (node (lf 113812943986823) (lf 1135030259721961536) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 882796790993436680) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 7231952430489609371686) (lf 3424567) (lf 3424567))) (node (node (lf 15100813465) (lf 6863008534118911098904) (lf 15100813465) (lf 15100813465)) (node (lf 1495254455284219916) (lf 114355585286152) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16712114419) (lf 8707529812508821061644) (lf 16712114419) (lf 16712114419)) (node (lf 3342691) (lf 134152364916786) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 7674692312553558081592) (lf 155653)) (node (lf 352291) (lf 8043600154838469885976) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 127556167467016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582645) (lf 882782497342259212) (lf 16980582645) (lf 16980582645))) (node (node (lf 9597722763) (lf 107212584779800) (lf 111063828348996) (lf 9597722763)) (node (lf 12416606357) (lf 927827290380304412) (lf 12416606357) (lf 12416606357)) (node (lf 135804116164807) (lf 882796790993641510) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619436) (lf 891794094777729044) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268876947) (lf 136352529055808) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648923) (lf 1135030259721961518) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 1062963874087403600) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 891806189405683748) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 900822184887795728) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 927851481917931592) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 909820588183601160) (lf 16846250187) (lf 16846250187)) (node (lf 3309881) (lf 7453331373773036159014) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3342709) (lf 8707755016679445807160) (lf 1204363)) (node (lf 12282290311) (lf 83570400428056) (lf 12282290311) (lf 12282290311)) (node (lf 6510223439) (lf 945860934504169484) (lf 6510223439) (lf 6510223439)) (node (lf 16712130775) (lf 6936777489418304241676) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 8560226107782356140102) (lf 10537246859)) (node (lf 31339772796951) (lf 9150512887853136592924) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120967193) (lf 1098983324385181746) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609204256956) (lf 8707628896098669903892) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1677910023) (lf 1117010368419266646) (lf 1677910023) (lf 1677910023)) (node (lf 1548475) (lf 900819988549009462) (lf 1548475) (lf 1548475)) (node (lf 16443580645) (lf 15839518828) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 945857082320945188) (lf 3522833) (lf 3522833))) (node (node (lf 6936696433977169445004) (lf 1117002666804314128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 9298122896727891165262) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 12348489736) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 8560226090190170095654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 7305793462074738245692) (lf 10000375941)) (node (lf 15771984011) (lf 8265105198911463276568) (lf 15771984011) (lf 15771984011)) (node (lf 123709085573321) (lf 936830092729516052) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121032761) (lf 8560136003903971360780) (lf 8121032761) (lf 8121032761))) (node (node (lf 10035172900632860393480) (lf 837769597188259894) (lf 115462680232016) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 927843783054671918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 891820484734795844) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 107762072190996) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 83567178874896) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 900822187572265018) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 936825693675814920) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 13153894436) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 1117015860944044048) (lf 1319067) (lf 1319067)) (node (lf 127556839325892) (lf 1135024762163953750) (lf 127556839325892) (lf 127556839325892)) (node (lf 1990771) (lf 1062958370958917640) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 127554758180906) (lf 3162451) (lf 3162451)))) (node (node (node (lf 891803995751956615) (lf 113260637044752) (lf 9002920938456868274236) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 927827290380156956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 105015708942372) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 8707773006888699510796) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 1008908582051905594) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 109958679560238) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 13289119814) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 129752305074196) (lf 8658034753) (lf 8658034753))) (node (node (lf 101165808427158) (lf 85769423388688) (lf 101165808427158) (lf 101165808427158)) (node (lf 15369543813) (lf 113257214492736) (lf 15369543813) (lf 15369543813)) (node (lf 15638257865) (lf 97859890610184) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 15570108452) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 9297861658262689251352) (lf 2214830097) (lf 2214830097)) (node (lf 7315529803) (lf 93464864047112) (lf 7315529803) (lf 7315529803)) (node (lf 16309182643) (lf 1099005860212703240) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 8707746006181656166450) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 9002857885863061717048) (lf 155655)) (node (lf 1466531) (lf 9297978751853001097240) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 134153237331976) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549861) (lf 9395535884) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 16443138197) (lf 85769423683612) (lf 16443138197) (lf 16443138197)) (node (lf 999917328870719638) (lf 882798991828877354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347516) (lf 9932406804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86321931657349) (lf 1008916278633300040) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 837769590544482358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 14966997074) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1044928579017981988) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 109955995140112) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 9298122893429356281928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 846774590507466760) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 9002857875967457067046) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 8707773031077955321912) (lf 7158066364012550996100)) (node (lf 1515687) (lf 7896107267041817853976) (lf 1515687) (lf 1515687)) (node (lf 53331750412305) (lf 1062954524816015372) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 1134996726765027356) (lf 129755660517446) (lf 1140973579)) (node (lf 65424767508503) (lf 9150593952646429409308) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 936849883938816056) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 97866467393556) (lf 1007735) (lf 1007735))) (node (node (lf 3691175943) (lf 119857707090010) (lf 3691175943) (lf 3691175943)) (node (lf 16980091067) (lf 963870383332311094) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 1062977068226936936) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 1098979471933243428) (lf 3326229) (lf 3326229))) (node (node (lf 846763051944411276) (lf 1008919572671741968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899512329) (lf 9298140911126400680014) (lf 4899512329) (lf 4899512329)) (node (lf 16040943823) (lf 12616957960) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 129753513033766) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 10939293742) (lf 8560172059089269456956) (lf 1105927)) (node (lf 1941675) (lf 981868289167409176) (lf 1941675) (lf 1941675)) (node (lf 123159329751240) (lf 9932890132) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303956283625) (lf 7453367388276404027404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035389081661512712200) (lf 927841589735833654) (lf 134154378182736) (lf 10035389081661512712200)) (node (lf 9076653868811560468630) (lf 1116994970222805038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 7748524305053594992660) (lf 2023647) (lf 2023647))) (node (node (lf 1677893641) (lf 981868287690473488) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 9150566947541339553850) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 81366276538376) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 936857579513495588) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 1135043453861691408) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 1117012562409291866) (lf 6107553867) (lf 6107553867)) (node (lf 7852679219) (lf 1062960569982205960) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 6936804531906789441586) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 136350381572112) (lf 9002947960054632546364) (lf 40133852274697)) (node (lf 11289920813158002606098) (lf 85769423536156) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443400341) (lf 111063492804644) (lf 16443400341) (lf 16443400341)) (node (lf 16980598971) (lf 8707800028486463782924) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 109964249595968) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 981897974504865838) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 1044943972181205062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 828753594659684388) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946378251) (lf 4295344144) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768226848834) (lf 1008923970718318656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 108856349065224) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522863) (lf 1099005860212703268) (lf 3522863) (lf 3522863))) (node (node (lf 4362346521) (lf 900803493190025240) (lf 4362346521) (lf 4362346521)) (node (lf 7315480589) (lf 107764957872136) (lf 7315480589) (lf 7315480589)) (node (lf 13724936103172250681444) (lf 6567707499954620760076) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490145) (lf 111062620389426) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 107764488110136) (lf 1106053)) (node (lf 1315106069256880132) (lf 837753101091291160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 860280996711710732) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 127556503011396) (lf 13624500363)) (node (lf 16443220117) (lf 7896107269240841109532) (lf 16443220117) (lf 16443220117)) (node (lf 6510272585) (lf 882803389875388466) (lf 6510272585) (lf 6510272585)) (node (lf 141304224719085) (lf 7231871355800711905300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876933) (lf 1135017065582231619) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 900819985864589366) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1062972121699680338) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 882803388063301668) (lf 3260681) (lf 3260681))) (node (node (lf 10477894764999764770828) (lf 7516717072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930661) (lf 936846584397053960) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 9002893904764476096550) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 8707800052675719594040) (lf 2483101701)) (node (lf 1400875) (lf 9150485864056349065240) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 860288693830090772) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 101164465455116) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 10939269166) (lf 9003074066341757288518) (lf 5301985295)) (node (lf 65424633159703) (lf 9298275991627431346204) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855771) (lf 1062950674377728056) (lf 138003407855771) (lf 138003407855771)) (node (lf 974943) (lf 7674674278363839266836) (lf 974943) (lf 974943))) (node (node (lf 12282175639) (lf 136350381572208) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 900822184887844922) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 666609712007053320) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 936852081955274788) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 981902372551442448) (lf 778273) (lf 778273)) (node (lf 57729796874249) (lf 1135020364117442638) (lf 57729796874249) (lf 57729796874249)) (node (lf 70926084186217) (lf 936856480001851400) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 101166478721066) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 89620398407696) (lf 7674737350748855124028) (lf 4764803079)) (node (lf 1941645) (lf 9298167903037351002136) (lf 1941645) (lf 1941645)) (node (lf 12470512453668972421186) (lf 1062954525352886292) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445854497302812360888) (lf 8707745985290935238668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 127557442535506) (lf 3422724115)) (node (lf 66524279136281) (lf 117653516058670) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 1044942878508122180) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 7674755343157132083220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825410057) (lf 1134990677302771728) (lf 3825410057) (lf 3825410057)) (node (lf 1614019) (lf 963880277192015936) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 891794094777597960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 13556596772) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 702645109048705048) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 1135043453861691504) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 1044949469739221000) (lf 16577896691) (lf 16577896691)) (node (lf 3277145) (lf 7305757427780161077298) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205143286557491204) (lf 878287699444989976) (lf 8707908141265799938108) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 7379517370382741323804) (lf 12282388627) (lf 12282388627)) (node (lf 16376283284) (lf 115455096930340) (lf 16376283284) (lf 16376283284)) (node (lf 16846250171) (lf 134149814779916) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 117660831105088) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064422427) (lf 1008923970718318638) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 13556768842) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 909818389160312868) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 123151745138704) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768159698950) (lf 1117012562409111616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 127550328438792) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 7231925408891845099558) (lf 3277107) (lf 3277107))) (node (node (lf 6510092321) (lf 83570400280600) (lf 6510092321) (lf 6510092321)) (node (lf 7315431437) (lf 111063492804616) (lf 7315431437) (lf 7315431437)) (node (lf 1675407238955417700) (lf 7674512144379207122956) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3195235) (lf 8707800049377184710706) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 7453376419664914595896) (lf 1597573)) (node (lf 56628540137479) (lf 927825091357048856) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 882782499154460684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 91268860657676) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946263563) (lf 837759151358033948) (lf 9003056050843736145988) (lf 1946263563)) (node (lf 134153036513428) (lf 9298059818845317169180) (lf 134153036513428) (lf 134153036513428)) (node (lf 5839069209) (lf 945860937054306354) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513900345131196) (lf 7231889370199221420052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286293) (lf 113260637323342) (lf 1286293) (lf 1286293)) (node (lf 68723839311901) (lf 100063074844726) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 15570108511) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 846777889042399268) (lf 3375377) (lf 3375377))) (node (node (lf 10478020867438799912972) (lf 963880277192015888) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5436416071) (lf 9298276015816687157320) (lf 5436416071) (lf 5436416071)) (node (lf 16980484331) (lf 846777889042399240) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 9002902911963730853926) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 129754720993336) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 8265069170114444247064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192777) (lf 891817739512496148) (lf 62128917192777) (lf 62128917192777)) (node (lf 8658034805) (lf 7231970430594467725324) (lf 8658034805) (lf 8658034805))) (node (node (lf 9346855575561) (lf 119857706909742) (lf 129755928952906) (lf 9346855575561)) (node (lf 135802102669491) (lf 1116992771199516718) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331803290) (lf 12617244732) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105591) (lf 103364025614356) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 702645106632753168) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1008908577555349562) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 846753699786227720) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1098981670956531748) (lf 3473695) (lf 3473695))) (node (node (lf 188431) (lf 1135024762163740688) (lf 188431) (lf 188431)) (node (lf 128107132035271) (lf 1008923971792142422) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577312605488510992464) (lf 1098986069003108360) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3457357) (lf 107763548586026) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 8707755018878469062716) (lf 13355835527)) (node (lf 61026049810471) (lf 819740897712652316) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 105014769303588) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410180968632) (lf 8560181039900245147660) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10134659219) (lf 900822190994817082) (lf 9003074085033454960744) (lf 10134659219)) (node (lf 1405189058732695576) (lf 136347495432238) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1153045214564843680) (lf 1062957271447494724) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067553) (lf 114359142055956) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278484) (lf 900805692213133328) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1613893) (lf 1135017065582231616) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 1044916484389896200) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244331) (lf 13959299108) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 8043483061248158040088) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 81370235961352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 15570108424) (lf 16577880275) (lf 16577880275)) (node (lf 3391835) (lf 7305793456577180106802) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 837759151089598488) (lf 108864805060676) (lf 2885787659)) (node (lf 16308920467) (lf 8264979100320919928860) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 127556167467044) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 765693303332306964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243006692703223812) (lf 123158389325888) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67623924949019) (lf 119854284357678) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892547) (lf 13960208464) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 801734195516096548) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 100059853537296) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 136347495825472) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 936839987327189000) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 7674674288259443916838) (lf 3522871) (lf 3522871))) (node (node (lf 123156108116120) (lf 819738699360550936) (lf 123156108116120) (lf 123156108116120)) (node (lf 1495254455284170764) (lf 115455096930312) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16980549875) (lf 747674506507878412) (lf 16980549875) (lf 16980549875)) (node (lf 3178857) (lf 8707908135768241799218) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 103366441533496) (lf 286725)) (node (lf 417827) (lf 8264961083723387158552) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 127550328922120) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114405) (lf 891789696731217932) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403029131) (lf 963859940656201752) (lf 8707773037675025088580) (lf 10403029131)) (node (lf 16443187379) (lf 963856087936139292) (lf 16443187379) (lf 16443187379)) (node (lf 118211661586583) (lf 12819152934) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 909808493555646484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 138549404860480) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 136347495825454) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1098992671106433104) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 909820588183601188) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 963872580610506768) (lf 14698111115) (lf 14698111115)) (node (lf 127008023044231) (lf 8265105225299742343240) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250155) (lf 11408850952) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 7674692302657953431590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3252619) (lf 9002902921859335503928) (lf 1335435)) (node (lf 15503646887) (lf 1116976278525181976) (lf 15503646887) (lf 15503646887)) (node (lf 7583965263) (lf 9396019212) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 7231925394598193938444) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 89620667564060) (lf 8707800060372300988486) (lf 10537246853)) (node (lf 65424767508531) (lf 9298086840443081441308) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120770585) (lf 891813887665029176) (lf 8120770585) (lf 8120770585)) (node (lf 1056891) (lf 7231925398996240449556) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 1135024766928781398) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 9150485880549023481910) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 16376127604) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 12348489764) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 1135017065582231568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436416069) (lf 8265123242996786741326) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 882808885621522440) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 8707800042780114944038) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 7453367414664683094076) (lf 13221601413)) (node (lf 1053944578863022218) (lf 963853890657894424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159329751240) (lf 945860935041040404) (lf 123159329751240) (lf 123159329751240)) (node (lf 113643749955258445950943288) (lf 8707709956493916209164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389073414974177288) (lf 100066497396790) (lf 9002956978249003581520) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 963872580610506798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 8560172037099036901396) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 900803493189845008) (lf 31337759301641) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 9150485882748046737466) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9395339272) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1044942872669356068) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 1135030259721961488) (lf 1319063) (lf 1319063)) (node (lf 127557309112518) (lf 9298276023513268551766) (lf 127557309112518) (lf 127557309112518)) (node (lf 7986913395) (lf 1098987168514752520) (lf 7986913395) (lf 7986913395)) (node (lf 3195219) (lf 134151828045866) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271623) (lf 117658683621392) (lf 114361826410556) (lf 13745036271623)) (node (lf 1466419) (lf 963856087935991836) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 9002920912068589207564) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 102265521045562) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1117002666804314158) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 13288333382) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 134150351650836) (lf 8657969249) (lf 8657969249))) (node (node (lf 101165808427156) (lf 1116978477548142608) (lf 101165808427156) (lf 101165808427156)) (node (lf 1026930679425286276) (lf 1117005965339246656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016101) (lf 101158828146696) (lf 16712016101) (lf 16712016101)) (node (lf 3440943) (lf 15838576676) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 819738698689396760) (lf 4362346525) (lf 4362346525)) (node (lf 5436432397) (lf 105015306240008) (lf 5436432397) (lf 5436432397)) (node (lf 9224480056519836713138) (lf 1099008059235991560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408225) (lf 9002893911361545863218) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 7305793459875714990136) (lf 155659)) (node (lf 160531180961796) (lf 837753097870065688) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912858267791) (lf 860268902083624972) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072821) (lf 1044912086343516172) (lf 2072821) (lf 2072821))) (node (node (lf 13624270987) (lf 89620399128600) (lf 8707800059272789360708) (lf 13624270987)) (node (lf 12685090965) (lf 1116978477548437532) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951382) (lf 909832139498405930) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025498824900668) (lf 1044916484390027284) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10537345173) (lf 109962102440008) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 1044950575089516626) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 1062942977795899428) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 113254932676624) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 8265123239698251857992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 882803388063301640) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178813) (lf 7305793449980110340134) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7748569360841078079544) (lf 1089541)) (node (lf 1908903) (lf 8043681219631762702360) (lf 1908903) (lf 1908903)) (node (lf 62127843434513) (lf 1098983321835044876) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 7305739392490930634764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 100066497314862) (lf 134153707094086) (lf 1140973575)) (node (lf 30239992635415) (lf 9298167905236374257692) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 12348809272) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007727) (lf 8707664924895688933396) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 123156241973344) (lf 5838921751) (lf 5838921751)) (node (lf 1548445) (lf 9150593966940080570422) (lf 1548445) (lf 1548445)) (node (lf 1099008067021611204) (lf 1099005865245966440) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424537) (lf 882808885621522468) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413179532) (lf 113257214492688) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 57729259970569) (lf 1008919573745631310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 1044938474622779400) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 9003074048749571244070) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 10939293760) (lf 8707746011679214305340) (lf 1006706695)) (node (lf 12684976269) (lf 9150566928849641881624) (lf 12684976269) (lf 12684976269)) (node (lf 15034097864) (lf 14966489108) (lf 15034097864) (lf 15034097864)) (node (lf 136905641238713) (lf 7674728317161321299980) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1204243) (lf 963870386754863158) (lf 8707908152260916215888) (lf 1204243)) (node (lf 1515577) (lf 1135009369000722478) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 13154902084) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 108861583835156) (lf 2023615) (lf 2023615))) (node (node (lf 3825410069) (lf 1008889885857349648) (lf 3825410069) (lf 3825410069)) (node (lf 581699) (lf 9298167921729048674362) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 747678904554258440) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1044943972181000228) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 702645107840745496) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 1117015860944175200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1098989367538040840) (lf 7986896947) (lf 7986896947)) (node (lf 3539287) (lf 7674674294856513683506) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9739988966106397196292) (lf 136352529055760) (lf 127555966140476) (lf 9739988966106397196292)) (node (lf 11289920815357025861650) (lf 1116978477548290076) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443285653) (lf 114362027737124) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 9002947933666353479692) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 113260637044800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 113257214492718) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 846767993437601828) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 109955994992656) (lf 3959660571) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 117655261069376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 111055640756232) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 1099008059235991588) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 927825091356901400) (lf 6509830169) (lf 6509830169)) (node (lf 7315529797) (lf 107758515421192) (lf 7315529797) (lf 7315529797)) (node (lf 13724936103172250681444) (lf 6789068428839538032652) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3514795) (lf 7748569357542543196210) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8560172056890246201400) (lf 1138821)) (node (lf 1315106069256880132) (lf 9150422813661565763608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297862) (lf 860285394758287372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 129755526299716) (lf 7453250302387237781643)) (node (lf 103366442500244) (lf 8265042150715703230492) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967255) (lf 891817741525762098) (lf 8120967255) (lf 8120967255)) (node (lf 141304224719037) (lf 91269397528596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253525) (lf 963883580894396494) (lf 1253525) (lf 1253525)) (node (lf 35738222026781) (lf 927841584031465526) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 1098993770618060882) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 936846584397053988) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 136347495432208) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 11945787400) (lf 7584194661) (lf 7584194661)) (node (lf 3408193) (lf 7674737338654227218470) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 9002947957855609290808) (lf 4630585349)) (node (lf 32438747488267) (lf 9298059816646293913624) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096337) (lf 828743701672427540) (lf 7584096337) (lf 7584096337)) (node (lf 66528440393833) (lf 8560117989505461846028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 4496818222) (lf 114362765934666) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 100059853537326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 1098983324787834936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 909407) (lf 101165002326036) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 136352529055856) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 927843783054721082) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 76968229961736) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 12616957988) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 1008923970718318608) (lf 221207) (lf 221207)) (node (lf 7047028745) (lf 9298276019115222040654) (lf 7047028745) (lf 7047028745)) (node (lf 62129722695761) (lf 13153894408) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162443) (lf 8560118005998136262698) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617434119) (lf 107212584452112) (lf 7748524327043827548220) (lf 2617434119)) (node (lf 15906349197) (lf 1116976278525575192) (lf 15906349197) (lf 15906349197)) (node (lf 12470404365078690807826) (lf 1062930883168428052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315284664) (lf 9002893890470824935436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 1116999922186387510) (lf 9003074072938827055186) (lf 5570207763)) (node (lf 66524816023577) (lf 119852807749678) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668560) (lf 1044942872669577284) (lf 140752589668560) (lf 140752589668560)) (node (lf 2105473) (lf 111060607123476) (lf 2105473) (lf 2105473))) (node (node (lf 84626873552489231146975240) (lf 85764994203664) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 1008916274136809536) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 909808493555515400) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 1062960569982205988) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 7379400274593406222360) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 105012755791880) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 1062963868517138440) (lf 16846332147) (lf 16846332147)) (node (lf 3293529) (lf 103366038880306) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9740205143287027277830) (lf 89620398587928) (lf 9003056046445689634876) (lf 9740205143287027277830)) (node (lf 16308953267) (lf 9150404801462079504412) (lf 16308953267) (lf 16308953267)) (node (lf 134154513055892) (lf 1564708) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846119099) (lf 8707908114877520871436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 119857706909760) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 117655261069358) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 14966931530) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 936839987327189028) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 7516569616) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 123152819290176) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 129749620129800) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 8560090982201348735014) (lf 3309875) (lf 3309875))) (node (node (lf 10805813401) (lf 1116976278525034520) (lf 10805813401) (lf 10805813401)) (node (lf 1495254455284219972) (lf 111057050353672) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1675407239156768868) (lf 81373255860236) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3228003) (lf 115460666966066) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 7674737348549831868472) (lf 1138823)) (node (lf 10846928735012479320070) (lf 963853888912883736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 891817738975625228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 9002758782482003574796) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 89620667170844) (lf 9003074065242245660740) (lf 15944059559941)) (node (lf 134153036562580) (lf 7896134290838605381660) (lf 134153036562580) (lf 134153036562580)) (node (lf 8120885273) (lf 14966734898) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609606975676) (lf 7305676346494193844244) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220741) (lf 1008923975214694486) (lf 1220741) (lf 1220741)) (node (lf 1423205656265465914) (lf 1116992771199598646) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564517) (lf 15571083368) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 882806686598234148) (lf 3440913) (lf 3440913))) (node (node (lf 86322065875085) (lf 981894675969933328) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 8265105228598277226574) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484325) (lf 882806686598234120) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 9002920926362240368678) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 134152767569976) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 927825093638864920) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750363153) (lf 891794096455729172) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121131113) (lf 7305757406889440149516) (lf 8121131113) (lf 8121131113))) (node (node (lf 44531361898505) (lf 10939662382) (lf 134153975529546) (lf 44531361898505)) (node (lf 100617327796375) (lf 1135007169977434158) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1044940129527726140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 7305793440084505690132) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 83565970915344) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 102262098100282) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 882782497342062600) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 891820483057057828) (lf 3490079) (lf 3490079))) (node (node (lf 516111) (lf 1008926169741606928) (lf 516111) (lf 516111)) (node (lf 128107132035269) (lf 9150593984532266614870) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577380161132323242064) (lf 936857579513495560) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359055) (lf 8560172049193664806954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 10939269136) (lf 7674755365147364638780) (lf 11208417415)) (node (lf 61026049810447) (lf 837755296490569756) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 122606955348004) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 8707754992490189996044) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 138546787123246) (lf 1515703) (lf 1515703)) (node (lf 843877) (lf 1098986074036666436) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 8560226080294565445652) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971199107220) (lf 927827290380009488) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 963883575726948416) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 1062930883167813640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3260715) (lf 1044949469739221028) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627507527822) (lf 8264843990133075312664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 12818087944) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 15838576648) (lf 16577880243) (lf 16577880243)) (node (lf 3490139) (lf 7453367409167124955186) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 83567178965016) (lf 8560181070686570725444) (lf 5033271307)) (node (lf 133602945163411) (lf 837755300114546716) (lf 133602945163411) (lf 133602945163411)) (node (lf 5839151175) (lf 129755190755364) (lf 5839151175) (lf 5839151175)) (node (lf 68727732019261) (lf 801722100888141844) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1243008891726479364) (lf 10939662400) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 1117012562409111598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 13959422032) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 828755793682972708) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 900819985864507408) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497927) (lf 138546787516480) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 1044926379994693640) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 101166210285606) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 7379517368183718068248) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1564680) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 801717702841630732) (lf 16980549875) (lf 16980549875)) (node (lf 3211625) (lf 7231970454783723536440) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p29991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1386406872889bb192432686d4843f011c1b341c18cd612ea06fc4cb09b903761ac8589012a0f7205fc675061902ae272855a800f001c002875680d7037c06e81de801302cc03580bf001202ac12a80351ecd06fe3b7882f103902ae01b8035006200cc01791071bd238147058e1106aa14ac1b3846f0772384c70385110ded00260df80b1017e01ac03480b3015600d4019802f0012001488986a522320d540e08e8909c2092c0528e7d221e1d6c3ae86fb0dfa1d443d787c9043e1ffc73d8e850412018c1dc854f005a0d9c1c7852d08c211f47498e8b0b961162270c0350066092c73e88bb221e1a0474241c18d4a446401a8355005e07043ac8c7118de138477f910f0c763bda3acc46f06aa1d641dc811113d91d6612581a3005e1d643ff88070f5e3bac37d875b221e317c62e8efe8eb3143c7a88f051e6218fc88786830c6e1f2a382c3550772101c1b384f107b9070601780a9011207043ac84e104a2443c3828f348eb3143c45d87590def14dc3ff87ad0dee1ff431f855c8eb33c14128910f1e621c163ac882f0e093bae7758ef3221e1a0634087fe91770ee453147058a1e445a352c8bb006a00bc7788705221a44543524eff833e068405281df01ba3bfa778c02f006a0d54403870506ce3bc47af83bb1e993bc688a83b91e9d1a961178ef68d471a8c35d86a4917700d401b8f431e8e22ec7784eff841202a4016819f1dfd22ee01b803500663a0c01788071e7e0d5c1de82311176298c4f681a1014a04c40b24ef1845e3bc277fc1a121c51d5e2e6826c8837134420d47098e121d5a403c009000e000429e822106e21ef63aa87b38fc61eca39ac6b90b822104387c843101d1c2e41787b68d030c7c3ad463ba212087a2bac6f70f59087e00380010a7208820dfc0bf037206cc01b8031006606fc0ca83fd0e6a205c3de41bfa2320d548898575031a02c405f806b016600d4019802f015202240df81c11d1239f4749910f0a5a1d6c1b386fb07721ebc3ff8e84838311bc7b441bf806a444c0c6802f0152022404581bf0ae615c478341bfa226063401780a9011202c401a8007000606fc37b8759047a3c2a0dfc1bf0d0615d4287806b0ffa2074385863f0ae906fe889818d005e02a40448575043e02c403581b9036600d4018803303261cc43878841038215cc88781bf0c6f20bc3ac41c184a23c020dfc00700061a0432081bf0fee1bf43ae823d1dfe08b477541bf900e1ff42878637037e166c2ad853321fd06fe31b863b0a1e07040df8009000e16cc2aa86b90b9213b288cc035006e3d1288bc6830c7e1f2a889c035222300c470646818a1e07040df87fd0f961574340867d0a6614d435c510f800e000c2b9823c9e2b04dc0ef4f0f8ae615c47dd4f038efe0b6a3e5c7fd103a1c2a380c7010f951ffe00480010f1f14dc1b847758aba1dc637d87fe8e17157427385ec8aeb02fc38585748e9f149c88a470b806a00bc382910d222a3d72382c0350a4e3d922bac21f006e00d4778822f1e8d0fe63808774863f1bec3d7421f831a02c405f806b016600dc01a8033005e00240038001043e0c7c29c82210e9e1d5437b87050ffa1ecc1b8857507f202a40448e7d04aa3c3c287846f0aba02a4044863f1e2115d601b8035006200bc7028e0b1c0e0d541dc83670a1a14b42ae863f1c250c7e01b8035005e441c18f83f90a4e4454270c24b1e110fe61258f02863f092c786423b8ea220c43b8421f816202fc03580370062001c0018001043e14e4110874f0ea21bdc37d87fd0eb608f427085730aea15dc2ad855d0dc216fc408870b0f760fe210fc0b1017e01ac01a802f000e000c000823b220e087c886831f06aa445412a8f610ae608f43ad86fb0ea2088429e8f4d07760d9a18fc037006a00cc003800300023c547a18e83221e09547a48573047a1d643ad86f70df620743a8822109be139c298853d1e7e0ef42b6863515a20c742f7828d1e95087e01b80350066001c001800109e613dc286910d0a4e148c8898f151d06443c7a480e10ae61a0c11e87590eb61bdc37d878f103a1d4410f82210542139c140828505e23c7c2f782d3063d443601a8f64a20f00dc01a8031005e441c7028e0b222a383a885c6db0b811dce4188750847702c405f806b016600dc01a802f0012001c00180010ee608843a887550df61c143ad87b304760dc4179910b221a443c293911504a23cd23b9c035000e0014001800109ca139c29e823d0eb61d7437d86fd0ea21dcc10f82a322164444179826ea22b0d541df8366a22714942938f4aa223443412882311e39443e1288f2ea21b094479c510b806e00d4018802f220e38147058e0f1c0e0d541de8366a2131d44418875aa20f38142938e0ea20b20bc3a751038ee6209c3ae51018a72157287fc1c1037e1a0433e86b8a1fb1fac87dc8170e4143e609d813f005943de09e8139005904c60998131005943d605880ca86930cdc1a4470d8b4e10dc37384c5016207cc26a87e50fd61c3c38687db0e42205425880c907da16fa879d01507d640aa878d0f1205a0fd480850f187da0fac80c50ef87ea411a876d07107ea390a875c201042543a636186bb02fa0c3a873cb930872268a872c431086a108c4d650e380be077a870d0e121c600c401a8de8a1c743846a6803b1a6943860198039007e34da86fc1f5068d) (ReplayFast.packedGroup 6 0x135626184d486db0d3c1b64373869e0dca15cc33b0571088e10182228443080c1104265867a099215dc33b0575098619e826084e3081c138426f840e09ba3d0c33721bd0d1e19b8346868b0cdc1a24343866e0d0a22cc35308b10dbe1a7836e86e30d3c1b84375869e0dd222ac35308a9115e1a984568963131425844038992100a39dc7a10e751e7e3d0879e8f1b1e843c6477d8f421df23b6c7a10ed91c963d0872483871fbc0e147378fde1cda3e1c7ef0f851e4e3f787de8e471fbc39140138f26004a3a6c7930e991c663c987188e071f8c38147d78fc61f5a38dc7e30e35205640b88148ed3205c3b44821906e20d23eec8370fb91eee41b87ba8f1320dc3c447f590861fd2383c8430e0d1f6e42187da8f7f210c3df478790861e1a3bcc8430ef1203640688208fab20343ea4791901a1e423c1c80d0f051f4e41887d28f0320c43c047f3905e1fca37ac82f0de91f1641787c48d73211435c47fb90921ae23fcc8470d711fd642086b889db1fd427647f38fe613b23a0c7fb09d91cfe3fc84ec83871cfc0e1473d8e7a070a39dc74103851c1e39d81c280271c1c00947038e06004a37fc6ff00251be637c80128deb1bd400942178402145c10b42ff86720bfa180c339060112be26284ae8907131c24144058992101222dc35308b5456e19f915a838313340e051478996451a890c4cf2241452e105914aa2830cfc8a0511783e6445a3ffc6eb0ffd209e2bb88269ea30d647a84f6986b23da285cc5e521711d6e28d875aa2e307e43e547b7869e1eda3e4c3550f91087e1aa821e98e3133463840bf867e02fa20fc4d1083d0d9e1aa8366896f133425b43e186b20f821edc35907b50f661ac83d88833134420c441789a2105a20ec4d108390b1e1a082c685970d0416542cd86820b32189c33f06250c3619f830c86170cfc185422b841208aa233c35b08cd0e3e1ab838e8927133c2494491899e1242247c4cf091d0b161a082c485930d041644281841a0a02123c20b048d0e461ab8390871b0d5c1c6438986ae0e221c5c35707150f761ac83dc87bf0d641ef448b899e122a246c4cf091912fe26684be8977133425d44b9899a12e225ec4cd0979136626584d889af132c26b516786ae459a352c4cf0d491d461a087509057011c3a7472f90561cba8b7c04106bd1dee415877a837f06fc136516d82fa0692411c5f306be1ea4411516b8e56208a8b4c0630789459e031854f07214596106866d0cce0a021afc34d06bd458e0f3831722c305bc0cb515f83d21fc48aec1970e731e8439c515b8cda0c328acc341026a0b123f4c7e9105320ac41451579b5e35240c88d5ca2ab36b46ad81911a8d399e1f483f51ccd454e35e86c50d3545460bd80a50349453e267862d06fa12428a6c3c50792101c1c8514b86b216242854f899d2e38740c88f8889b7132c0fd86ef09b50c3e19f830ea29307140e7815ca28f07ec26d51458ae601f4276823d0ff61d8e3c987628a9b450c0fb81cf035115262a685490da909b6103826ca28707dc0ae51418cda0c3a89fc53700aa157489ec0752277200c38bc7e30e2d1d962e0870f8e1e1d92384c0b104c9173e29d85cf056213b411187090ff50c4619f8310a2730cfc3368310a26f05f40d551358a261572899c20500fa08fa898c3c9078a10341c8512f894e2e1a896c49f093212745ca4def82aa05346f7512b9cc639441f48e72a2530ebc289835ea24f0fc41f39084a24b1b1435d865aa2471b6c3445121826e123a88fc3eb212d44760e281cf02bd209e1028083047d1ea63f187a88fef07140e781648ebb18ec07e472b8fc61caa396c7930e591d4e27c84fb0cf11c8622181f30dce130c2d3833d01620bc43f287eb1086205c39d876510821c8440a911b04ca032406585bf0b8208d429c805300fa00c42b9850f047e1d843ae87e3104e1c0c3fb8753002613b4111812b0c36070c35c81690cbe0c4288dc5a7067a02c413148118db619842cc868b0b7e20d441b8810a2331b7c1a3511789861b9c22184d49dff029477f805b0059445628b9113806a43aa887c6370e85443673686ed0da944261ab84d1099e0e42759c155029a3aca325c64b0ca21b5287fc14d01f9438e041823c8edf20bc3b7416782ce147c28d909e82cf3d2428b8f4a82c7058c0e38166a17303b423342b786760ada841c65d0f491ffe19b87fe84ff00b487b827f05913da604583da9ea305fc0bd83da9e9f1e54785c8430ec9065626184d5032a3c1e3f38733906e1cca782c6e7098616942028ef38b823bc638787be9cdb19a4333850a9c0f39b48478e07210539b677883eb07d239b2778d0b907ea3982775c58507ba0f64013866f0a1537266da8dd707d23722749c1b901913a2e33586a09c9f05c42584e0787da0fa47274c718cde118c25d4c5f866a1a8a62ecdb51bae0fd46a248bb9cd2432c1fa908a9013130c0fa87ff09aa201e3ce87ed8fde1fb23ffc1f506951f2e26584da8f9301241b341af8c061a7a0d6c1ad038a06ba10ac51504291ede29e805906e51ebe87587ad80e61c4e3a2865d90621c4a32cc65d0d7a1962108c20104211d6e100803b042d1d6641388088eaf1a0c2fa47518c620504164472987fe112237ec7b7105e1d0a109c03d040a148410946fb81ae03fa37bc51f042d1a963188141091d1a0607f863b8e92)) (q (ReplayFast.packedGroup 6 0x854959c7030e9548de21081dd0da64ac420e86c303964acc1b180df21cb48dc8728b830852268295ac6c903a611a425d52b386ce08bc9588421078d4ac61a092af8a9e018c1154cb7996e19143218d2e996f32c431f8cb6a55b00fc0a5863aa5572e7c21b8ba0a5530d041ec83db09f24a9e00f822aa54b149c1df87c8a547007c05452a182aa01d294fc0350a420eb494c529d880e037294dc04307564a668cc90eaa52f14dc1b652958c7e17ca940d281042117be3a4880d0bdd2ade55b82d513d54a4e19f8341252303b42f28280a51f15f42d0528d84a20a7a3acc7590b35000e0018005047e440c1374b1d96fa0b5458e47778b9a0354946826d0eee1dbc395881d01fa0b5c2f9528d85a60b4407e916b0be544ce179857322654a2e1d6835e8c7703f431d8214a5130e9429b805506e549f601f927ca48b010c92252878a860e3a942c5d301b61162941c6c30d9e195a940c5f324ff20343a4527d81fa49ee270874921d549e62e685f2a4ef209493ac74d21d549ce2d385bea4e30ce433187f48ef31de43ca526f8dd246b60f891aca4db1e7c3fd45df8bc6177a935c6630d1549a601f820ea4cf14b410f52658f961af424852638b4e11042e052618392106a92fc1cf097d47a605a91e8a4bb04dc0af525b806a147c92cc07524af1c4c8755255831219dc25d52538dda180c32b52518de2195a927c6f122e149368c1834aa49705bc33182fea4930cb489c51fb8de21f2a216c1f3085a47ea923c61f025e0ae2922c52106bd468e18d91a2a487129424c8bc6a25f43dc0168275059144b616a9085824e185c15c4bbf977e410432190dc977f18fc3229042948b2efc5298a31093629125dfd12d225e2efa41bc8372109490625184a113c520de2518836a25705042495085a10a2e2c2528a2ca10b125c24c8a34906f128424a8a4881d744ac41b908507ea42f2073c0eb01ce077a91fc49713b548f622e848aa3971b7c33091caa47705f41884bb197622f3c4e4842d17652ec691d8443085e2ec291dc9c5085626c291cc56d04651e263c48796a30307d48c051a18cca468291bc425087210c44cd523588420494919d233138a10dc4e45233887210ec5e7523183e2446c3748f0b0f2a0d2a917c1e50db6028437f51f78fea47da749c1e50e461cdc749522d8142079487ec43921f948ae05981e5085a43f68ea8115a1fa0322082c105022a00b28fcd1f9019148a622e848ea44f014c1115225828212423b1c6dd0ec5488e22e86c5097548861ad83590971487e0be81a8a43b05940b181150261486e35d86bf243312f490bc1d10835485639c8198a34705bc33191a30331437e3f586af21bd484e0e884bca4231dc4276520f847e014c906c7030ec1482e3b887a4a41307e426c52078cea090c18851e7867e479a902c6ef09ad12063c981710cc2070c24084aea40711bc351520182fe06aa8a6d14d080547fe3ee87e6a3fb0d240cc87370f3947ee05980c8a38311bc8365199a3820d7a37fc59923b10496377919882470494091826d07f21bfa8e7c16f239d05e60bc817b0059473e18d91cea3f343ec39e47c18fba1f028fbc80f0b7d47d60bc810903511c360bb86650e1947ce35e86c50d4147c61238258a3df1efc20151ed8c521b528f5c3cd23d316ac20151e78ce20c3c2efc5df0da947962d58262a3c715748f0c7710e89477e33a8310a3bb1d0c87551db8dde1f2a8ecc0b10b4e43fa8cdc31d233545368a680c8a36b0c6c8da51d7816203228eac6dd09a9474e33686ef0d4146ce18e91b2a3a308d488d51cf8cc60c0278ac4cf1e29473636f91cb86921a2c086c8210f2d040e08681030059472603680caa38f04440b1517f83ea45fa8e2c42109ad46a637491a8a38706e48d651c18e9a1eaa8dfcf0b0e3946f633283cd096146ee87b82caa37302d420251b383ce46ca8dbc677097d46d60b781e90fce1ccc0508198a367110c8bf51b1816246b28d7c045015146b61a49183019146ae2d391a9a30e469e8bc85bea34b166436d81710cc20f34345918d0961468e34587398e7220fa8d0c1770961467e0e481d702bd46761bc850a8ec71d8c26a4e939d2606628cdc6df069146660fc80dea32f117425b51958b4a100a8c9c54f071d46460b8918f8cc212c28c6c7931079462e0fb8111034d46260c486770979170e1bb841d0d9612422dec5c30d5216f28c3c1e7230b1ba41a451838e461e728c0c6eb069145fe3758349100f201c26a517d902a1702783c1991e0e13528bdc66b097945e63cf881aa2ef13548bac7ed103145ce39280caa29b1efc38e5145819644fe39285c0a2531984257511f83ae05923b1c68b10421f9a3a0c7630e8144660e187f8a1ff03242df87258e4a206a411c51d104543d61bb8490a1c702cc06550df902a16fa782c78d0fe13bfe34485170d151c8619f87209dd7011477f4e4f86b24532424c205228909fe1a0827e8b9f080c2e74847874a44fa0cac1e903291ebe01a87ae908b00cc87f48438a3e1d5a404c337101121062158f04906f0fb488f4835806e44a2384c33d0e1120c619b9118905f15dc8714817898a393a3c7c34f0f1d1bde01f86f68fdf147c8754215840208523f1c3591dd506be37681ae841f0804107434b866e0d2a131c33d04c508fe102823e847b081411e43cf86a20f3a3efc1f121e9) (ReplayFast.packedGroup 6 0x43ac3a587a906be0eb45ff4d2f894e2ab2693c521008643aa687c51f0b9a43ac1368cdf8ede1d0a66ac1e723f9332e60f87f8996f0a8c16d4cb1801e09ba62dc79f1059202e406880a98731e7c1a54c2f8dca0d2a612c4e704d9033e0678c769837101c2244c0f877a15b223cd1050441033e0678521199d033e9498ccb1836333c02180cf184a303c06b8479185e0a1c60c90eb0e961cac07e814b17ad11e660d8478819f4a4c61c80cf1a1e316c0218cb698b74a4c68780d7008634bc1438cb121d61d2c39580fd02963012067cc5b0c6a337c0678043067e0d0487587430e961f1439587a901fa03fc1af818d23c60a0466a85c5093a116266fc043067e0d04875874b0e921cac40685f30b8a48441404c5b8462337c62d4ce5865e0a7a66fc5e92519316e021833f0682033c875874b0e561ea407f835f031a0e4c8f18281188f13ec279856c986b08c461a4c39a526311c0218251187243ac3a4880d19be316c2e58843246d337e19f83410bb60a0401280190152072c0e981a8819f033c67244798bd24a4c23c4cdb898e116265bccb721d532e6291856c996f172c06b87430e961d243e2872b101a116407e849f0be5306e1468cb70b8a0a246938c1b04221d244068cb919be09544218cda9a4f010c93b8d26a4730b4c16b89e69a4f32dc2e2828d247217cc69352478b3243fa91cc04321d61d2c3d48285196e13cc27d835f072618d404e8219247148de12a8c5499974a6c6655211819e03fc0c691e3803200940544ccb8422306c665825519b5332e3a4880d1836154c9498ccb013a08641198251050e32e466f85cb108545361d28c9c9a6301cc89d855a80070bcc0014d178e2649a2684c03f18962f6a643c15524b50276643822f013933ce58a82d516b533ae280824699cb035c66ac33f06824a4c14085db1a2d319e06a80d718c24a4c639473f8f661cfa5f1c5750f460d7a3a0c5770e82209a04ec09d17c6335428a851318cd335666a852118f9338627c85a099870a7c65b829897c7321c04e8be2996f0cfc1a08ca581c20a02650d2730e1e1c2264ec05500e9325e01f814b24b1324e2c887f297c72f8c68d4bed87fe0dc25f1cbe319262fb402192b117e20e6494c4c9397be2f8e9588be3198631ac1d7804325312f8e5c58c768f1f00dc1f783f507d21e3a5c5c537074a015401a90eb0e861d2c3a285750e2e1dc41b98075093e15723c7c537074a01543a1874b0e8a15d438b87710f1e01d4039855b03d602cc2d9914c8e2b162404a8246813b02741b08c87013a1434293852d0a560d04277822b067e13c400f84f300420a04026833f048e4ac438a8c0d18122fc46028bdf17c62f9c2b9834f0a6e0e8431f82010b9a1df6908855c8e2b4ac436781d90922325c3be8714922347842ad471587461b0c3678653067e0d045c58911168e2c9c23f8c9318fa343c650803508d631440a6871499270e8c1a7833f048e14dc2ae87fd193a32946988c9304d615cc3f94c9d874614dc2ae8801101a32645fa8c6099330e8c29b855d100a1d349544c9799d631ac64b8cf1006a173431f85f324fe0852625c035006630c2610c033029a1ca23bbc4f907b904be06a8bf522d6211204ecc87246e02741b38c99077e4a54672812f0eee2ffa5fac51117e91dde91b809d06ce32641df8ce50eee312c02a83930066053403a865d0e8a3384019814d184232749498ca50e52320a3bec22d196d1dde64c83bf072611a43bb803300aa053403a87110aea1f143be8d0f08fe035c3e7c37309ce11623bec53706e611fc684477780aa3144623853708fe0dcc3da874d255230c231dc7010f61120e28a91e3042904be64392b119d62fc461e812f256200cc300863b18d504be64392b1187a05340198ceb0d9e076424886c30682194c67885110c7e29245058a270c3e04bc23a84512526120c64b87cf0efa1ddc9234ce5a46e02741b3929507264ac4237846b17fe33940e586c30f96074c36484bb1a36015436186cf0ca614dc6798d1708fe0dcc3da874d19064aa601a821499e714dc288863f0aba1ff42ba878f06e60ffc23f92a919e60f3452792b589322f2a94ac1d90396045c0af4ce19a5e1fbc63e4c9d80aa01d438885750a6e30841b9847f1a2d3266958822f078d323e18b917e90131bac4044c41893e12944db49c59376254c24c89c49843144431f8846983f132405a81c28e2b035403a84e18e2a138407e4c1792820b4c4a24c15829a01d231dc33f068205343948c970502033c31d472981aa18ea04ed2b1067e0d0400a8017003200bc024804706c608ac27c84fb0a6215141408c1519ca02746288c4317b630c428a83a500aa43ac3a185750e520dc204ec09d17fd2fd62e69294813b0d3c19f83410502091c02a809d07be2fd403f8c77182e0e9468d4c17840201541a7833f06820a0460b85750dea0dcc06b80d508fa119c64e409d83b21b0c0e586cf256a057c3298c21013a31f460f8c8298431b0c36786531942329460fc3b7029a18fc51a409d8402035404e821521d6147c697409d8e861d2c37a872b013a03fa60ac33f048e30ac60f8bd7182630541d2805507ba08541ff87430aea1e3a60bc74324d12fd66208ce1191e2fd46368c99069e081403e805501aa4acc9344c159856303c60f8c1718422f5c6098c15069e081c06a80550106))) (q (q (ReplayFast.packedGroup 6 0x4e6651181e315154cde37286e9173144c6898854707892d8e99b8437084e2d8a9cbc4f10b612d360b8816f16994e3e36986c70da21afc9c753958aae37749c9d0ab073642529c8c087010a077a9c7c5490455153608782e90a9945061399141271b073c164538b86b60d5423853898416083447b933511b14e1e09082cca70b071c16448c9910a0b544645383822e0ba40b1478b8f160bfa9c0c45f091d49c630a92708383073c0e0537f85d6182c928537d82fa0c9c9bdc273061d4de6104820d058d4dde29f856ca6eb00d43d692a8a6e70ddc9b152fd8b5e4bf29b8c27b061d391e8318e47209d4dbe17585fb24a14db61ad835709154dae106835b0bca142a9b4c56b0cb54d9e0278072a6cb43e4248536388be122a9b0c45f0d494d7e05d81dea6bb07a44ad51eba37a1f048f5535b8cc205c434487398e72065a9acc1410599457e8af84d4a6af0a0414d532d838a12ea5e7d32d1726129c5e7535585ae0b445985353839e0b32987c127261d201e32e86f88f431bac40387a0a6a314dc24150a7a14e375a035c06b02854d3e25184a516b54d361b086110a5d4b2e01a92caa1e343c471c8e2d07d238c29a5c683207d4d2606b8458a68f0504165447988f21d0a3accde321360e6c85847478eb21d1a853d08f0736429a9a2c1c709214d0e1d190a4a683079c418c31d10611f763ee8796860706c46e283971b7506c61d683a321010676181829a8337066c0d8819c908b0354422533f979e295c24c8bc2a67b2d6459282d114654cee7a48e1107d63d5a99cd33907660e9c6b553399e860eb46b8533796ee10945b2533583120c4a98ed31d1ecd4cce2528950a66326bc21289c2a65f04a40938b2ca65b128c2528b98a657117423847b38c2e049c88c47558eaa1ecc3db4f3f9e7e35ac1cb8d6c9e7f0e8c1d68f3ea6530fb42015327893e1eda992c0331ad54c8e22280dea6430e941d79080a63f045c14f531d9e8a0fa47aa531b85e63ff2720ce4107d238f2702d31b1e820fb4702531b87ea0fa47044e4787d6391a98cd09f21860fac73c4eeb84123baa037c03500dd1d7e2e9875e8d0300ec340474186a21d0213fc50704fd22260f88888a52b143c94a478f8a321e3a394c03f0e5132862d38ca0a45f10ec91751ab8dd246aa8d8c1f123614c1e29f9306a5f707cc97d4c1f867a307a8f5c0b523d546f60bb91bca3af07c48eb5301827a4c02961c135258548de0219236a4970c6c925519b83ce466a900c1f924014c5e0f491d4906b0d3441a482f840a20ba37bc2010ded1e8637587a0a62b01f411ec57304794a2e28e928aa44b18c491253138a7e150436a53118a4e087a987c617056d4c3622e930b82fe12ea1c5c06107154c260e781c7034d4c1e2bc85230a154c162a3838c80bb01740ef5303886210d421989c2a6030894165488986863d3c384406fa4ae01ba443c8871112142a97fc1e703e207b449e4923924612644985061a0960fa483052fd8b5a142a97dc0b10886045488b52f5816610bc2d28404a5e71bb432952bb8c16196295ac171255b07a40cc520b85a60b4452951dd8b9a09b289ac5d908cd34ce000835e837f03542e681bf17e9345610086f7221e20ba64bc515255a003464b4ca3807e4aea62cc03518b1322e882871099131c643da4c5980a64962488c52b043d114e2298c7a8ab3163c2ac4803a41644d2229c4531a3e24446448c591006322c9748d149007133c26885390a6e200a645c4cd09a2080428a8c8b194615bc1ec4ca386a61fcc2e985cb19460a346994cef80a61eba645c03b0a2a4772644d2df07e63402488d2c908a5207e48890ea844314e40298220900733bc8b38c8a8d9b139c2f9445388a6313a360c775103d114e97a8cf700fe4bec9798d1f1a56144436086cd08d63434329863f08a60edc6014453a5f20d4426584cf099a134497e847f19d2459c6448c030406014c2ae87fd10061bd438b8453256a01d297ec4cf099a13445dd83cd17454bee0188c02a5f3133c26885390a6e4bde644916719d14bd6627846f19ee4bce1f58cd2a5e30bcc41352ef899a13447b452ed8aea1f1422c845709ce0f341b652eb80b214f41b852e9899e133426883db07b20094280846687c302542c483e0a5cf28f4972c437147d04360868686a4f749ec07b52e3899e133485c516b81fa45ac2fa52e185920b2c13b82270a154b7e26584d10895479605a91e4a5bb07a4969d2d309a94b6e25592d98fa61e9296bc6e90b4a07c421792d5a59e0d2a969d1750b814b463748344a59f45f43cd52cd821a1a22965d25700f142e61ad90b8a5931334268857d07b147f63779170a38710ec05081e50db60c748e191fca58f19dc0c48310a58b0c7418d8a0ea327018c8c9514186524502961c2e5059531062288474938b31044e2464b8b4213e42bd85790c9632e2960c51b21d51bee2a1838c8d031a043ad445b8df6116c3e28726a57f18fc25452bd8cd612da95dc1910d0243aa95cc5ed0b32156295bc58907bd4ac629b83a500aa0dc294dc539244d4a6629b83a50ab94a561da85b70ab549fe36286bd0c1a1a72895c631225549de27884ef080e0e3400f83dca46f00ec01a8d3ea42309040c2830a8ebf036c1378cdf21d50fe601f82f301aa08fc3af863707f21d0c13784e321d51dce3b9874497ff31dc66780430a42) (ReplayFast.packedGroup 6 0x451aa37c6e709a9166e34185170b3547a605a91e88f4307d43d052b7812a4adaa34c06328d151b60fd84d8a8d71afc20e54698a9e0e32a33c62d092136466c883971b1d17862f085dd0da9519629583668bab175c2ea86d4a8c7188c310850aa4c7110437487df0e4a498a9e4c59d2791517e0f8945ea28b07c405986e90b4a10bc8a2546186ee43d40eb841ca8bf4934065545d86ee0f1aa2dc6ed0d35516616b87fea8af121c030838e80f31894248407780f2000403b523b864e48eaa2ac54b0da9514e989856ca8a307c4a09513588f644d4239544f83e20d22a26c32f021e06b2387c5a70b7e1c3c132520b8dc2482a8f4c5ab23d2469c132544ba49a032293dc03f24f551262a1856ca88f04440d441018b4a0402a22c42f24dd510e24889c4a37b1e643ca877b0f0e46f415b5441866a50f2a1fc331287b183c351543b81320962a11c60525bb0cc435151a78f861daa080c6e9234e0d1207dc101000a03ea959c20100a64acc10745b98dce4b72258c3cd0b4a1b6c2cc86610b7220643c987c309622da60dc8402967b073c0eb8096966f14ac2d04a85950a2cdc18d8b6895670c645594a7d94fa2cf2a02c24128454f3e2909404a73316349cc4b7b8dc62dea9c0c1eb279d4d8e3149380a61f0b5498753478c524d8a8dcc5ab23714a2e01b928aa26318c49a34481898a1202325c5230c951bfe21d86fe8247049c0914b4f969e44c2a1cc60f053d50be08b847aa60b10349824e3187e60f947184e079c0e50bc1f783f307ca3932a1bd43728720fbc1f98e2ca87338cc1fa9012a86f40d480c83f11c7150d61f29010924750cc4918892a86750cc445849f123d50ce2528497110d50c62c083d8a85f50bc1f383f1210d50be72a83e31cc950b6307829ca14b429483d83a1211942961d58397214950ae048830701d2062a2d8c39707560e9c852453f8a7e16c2a14c3772449509e36386cb092650960e784baa81b50347015423830a4f2a9efd3df27d950868bb8b6d96da2de28bbc6e722ee16faa0fc60f283b0cc498f540fa81e4fb2a0dd3eb0dd207b461ccc3910355066139915aa82f045c0b154158a8e10342d853dfa2f24f7aa09d40f230950466a083991a91503e8bc93eaa81b3cbc1f58f328e271c4c10751999a4e14840219198a81714747b65257806a495c03854098a2a4372a03cdc907c60fbc6e654058a32144c7b554038a2a146c290909aa8033d841f48f52a7ff14e424153fd8b9a17d29fdc5cb0be94fbe18b93ee886310c4219892ea5a71b9c96953f9805608348ad818aa5e718149794a0185a628029fbc0530f5f146c3d74e1b80aa014c70d4f9b80aa014c7cd53f5807e354a9ccc51902cd1836306852e955f2abc9cc53f3886e10cc5ab52cf8dd24b3c8c353f197320b4c59253ef82de335258bc2d5162d29de71c83e7205927464e88a76a75707b416b93eca7334eac9cc49d185ae2742905c5570b812cbe0fa81ed1115281e9058b2f05ae281a46bc1ed03ce275a43dc87b11ad4fb6374834a96db2db424f8a229193124441b487b90f60b5c46453eb8dd216fa8bad1750b794fa61cd8e5ca7cf047414f53e5894a129c5ab53e385ae0b4c43c53e1902a16ea9efc6e90b753ac60a68eb0a7bb45e48c252e185be4de49704b4f86ae0d541e24aafa75607b40f389de94fb2abc18c831d14f92abe5a78317155d11de0768476a7b70cac18847398cc605bc39c53d98cc205c425747398e721a2a53bca7705a2278a9ebc28105393c163dd87e696a74c5c78291ce965f482c5974b11942e0b4458848d791ae225255acab506320c745404ab5956a0c5c5a95345a68a0a7a9eaca5b05a22cca991c1fb264526664ac8998a747073c0eb809702611b4636986d10b06091c9d1808d03bd46f60db82fe9e0f07cc783518d8dbe0c648de918d24d53c1e0508f069cc30f34730405980b2088a4c1c11d0359256e0508e4292b325644ad831b13054f4e2cc926aa7a3071c3e550039ffe402c1f4900296f71b945bd495986320c744ac4baf88522eba9e7c1ed03c6256a819d0330c7e40da9e6c5790b414f2e1928310a793167c285538d90421a129abc0f105354d161929356982f09cc9c6830e93034d1406f497d9302305c16b82d512f926064cb895305a22602509c6610cc6284a9e3c1c501bd4f1637286e113294f0e1c28064a783166456f53738d964dcc97e4af989322be257ac4a5093e2bd24e2c14513894efe0718470a77b006c01380a8a7770dec03252a3802a4a8a9dcc1c705954ede8f0821093a3275416989d093f7283c16989fa90f72324169887a96f71b645bd48d7920a0b4446b53b592060b4446a53b3864a09cc90853b18bfe09dc14c53a381224e8a9d7c6e5068d2cf65458b3d06362dea5a5c317169529ee18c8a7aa67f4cfc9d893af14a14ec6252849f17794ebe24b8a46a6ab0fac76447638b321d8a4f3c2d313cd282650482d314492c769aa8b1c8f5b00d43d6820ea75b2d645cc82d714652cb630a861716594eae0fa81e903de27529d4d301225d4e9e85c8474a4e3131c93853a5a74a0eac1db8da6a74b41341d68daea747160c12353a1a44a20da9cfc52526ed4e5e2779396a73b008c00f8015044a43dc032539b8b32468a5bfcb7f151a0c6c59f4a458d8e1afc2fe869c906f20dc522427fa60209fa9b2d36d26c9)) (q (ReplayFast.packedGroup 6 0x4bf220ac4c3073e47142628bbd08270ddca4c439f977a10841cf845d242d0e7e5de91c5073e074420a922308250e7e1e88bbd238a060c2618421073e130436385d7083a0ddc21883590306142c231852d075113062108bbd09820ddc20e845d284d13062608183177a1754210839f07a20d6467c850b0a5a304267cc01b09ee0d9c60845d58bb212ec0e781d3292e1752608cbbd0306130422e84bb039e074ca4b85d5182232d629483a898232ef4210841d06ee0e7c1e88359238a130c218850a977b47144dbc4c7098626da4dfc5290b4126ae337850b07a212f23aed269007e03543ae491f831219dc1874629907e1e7c1a4450d8c4a43d2259c34b0927316c3234465934210ec5c9441383ba075c26084210daa11941ab838308260ddc261843107a619ba232c4930966105a1d4d48719a10e7e2d7838308390e561ca83a9073e3312231c3590a5252321e9c1830a5214b42328cf907c633720c1c4210306135c1e981831356108435e846288cb0f941f78cc688c726fc91444118d7e1af4a3043d38992131c1e98ba1087626a21e9c3d3030626ac2868421240a4e2c26b84d9243607140e483d1251e31c420e84c7082210d421d8b8912424672208c4c7137a26e42cc8d2287a7060c21086bf09ad060e1e9818308e10f4e0c1841108420f0c1ad8629082226ac28684c7098610841bb8379123e19bc23192fd0a160f4490c41838c5210444d5850d098e130c210835503062ef41bb837b123e11942318363005a4bf41e980b708352ef61aa84c70986117448f846508c60d8c97e9213083a0f4ca4a41839a52060c3e3874529162ff463a87d38a3e444a0c1c4c70986108431484110a1a4afc4d58d2918220eec6578393063e1f4c25484ab0c6a190c0c185af0a8210745de81d70876510a0c1c4c70986247c1dd83550cde45ec1b184c70986247c1dd8355072613241e883d30a16060c026836f0462329a0c1c4c70986247c1aa802d030631c2608c3550726131c26183c7180e3444a42837706f60de4629891f0cde012490b84bb07a62f62314c4111356143426484c709862e7c48c891b0c52304422e836307ae0df433784b6982318a426484c3123624642638b9f082226ac286845d06c60f5c1bf837d0cde12ec0498bd9830600b2314c62913550bb61768162970f1bb417686568c53130c26484c726562e7a1ebc45d268e48f424686c50c5a073c87c850b07ae12fa208c4c9098610445c186290ca30e741d98bf28c53130c2648411170618a495f85430766301a314c4c3099210445c1850d071a00541b38488882326ac208845d098e130c5c384c709865272208c4c709861044a4f448987660e9c5f744119356108465784890d961b1c208925f091d12262108caf07060d5c4d5850d091219bc00d836708e112264d584210c52075c20d83d3027632bc1c28357257e143469484891a22522c38087a70ca2301c1d98bd88ca34afc69484c32946335c486851d06be00bc0164489884232bc31484890982076436a81d7083604dc1c183570d4a143426194a9260628c4591856d1726443432893f3172e4a3c1688cb497b3130c09b8a310f92087c9868a9713420284608814d17b152a626184308c531084657838306ae26ac28684c3091e1b1431494a908360f44285801b06ce2434a518421195e0e0c286848f0c4a15b2a54c1d1082612fa657c48d0916075c365841c97931bc48e24bbb898e13145dc843b136926fe0e384d89357131c4d584c51a5226fc21084d70de22eec95f8d1d0c8632ba4d5cbc9084226fca548377099213144d59205175926ae2648bc9084226fca548377098a48245508b61063a26ac0dd86ab01423352a54c4c9098a4824a5380df23b61af435f849103ae10745b08aa113562ea48e18baca94f071c24894a58d7a135a65ac5991969528e95f94a493832704a518b90938310d421989c0a94b0e9c66b4bc9898a2f2421994a38876267a5e4c4c5172210d44e049bf898613144df843b1791528620b84190d96075c24953c783a212fa909c41708321b1c9095217896e12e43639216a36f06248db517b897e074420c4ced8dde4f1c8bd466f8cde19cc28549b7936e10ec5de4caf846232ba1cacced072a335a31dc63b06dd527e5c3949d886a26daa4dd3770ada150c20e549997922e3c22089bea92f1b2c2088492886310c44865495817200b25d1c4c9098e130c5d18b9f29271bc426b54918af615f425b52bf876234a460092bf291f1f643a692a918f152362be850aa5b319ac640c6ef0d3d15de26484c5010615dc1e7450da5b214341d8948c97a3011c054450d9a524b64a4794910a1a14ac2db842107ca33d402384c3011602a41288c5f241232f43418bd08a1b14ac640850d257e1f643a6911318155246613852b07e6348aa47d2d9291b149c68e52bf898e130c95f548986ee0f0a96cccd11a525234a44850d18f2010c26384c30c7e0d7c96c84a8a91b0fbc69185231a3952261d394890762335aa44d48919a1522e2e584c5098e1152a44c523290f0fbc6915471818651c2a42c4c709860534255947d0f8a1f42a41c7d50f615206042808b08354a5e26484c7252d51fe3ea84aaa8fb131426380d708ad51ee2ba9288a8f3071c246547780aa0dbaa3ac08b015109b62e9826ca8e719141db8560a8e300c403951478de2) (ReplayFast.packedGroup 6 0x3fac7f88071a4ee101c1b38015002e1ddc1c6403987da0fcc01c801700e20d4c1b38c4f1fe10d4e6088ff081f3172c29b851708fe18fc22c87c70f8a1dc440e92b880e300e400b83f31fe203e47fd852d08d20d9c6cb80711fed03e66cb80551e3205341d1835280730fcc1f6863b09f2365c01c84691fda3fc47fd814d01f23fac02a83a31e320d4e28b8c9881f30ee466987048073328c7fb8d970c7613c427c83ed00e20d9c00a80131fd60e342038fec8027053406b8353007201541d1801280e3053406b835300720e4c1dc8feb00aa004e23f87cd09d6139c1b987b50e5a1c6400980f9013601c23e6c14d01ae00e402a847f08b230a43e64cd3802a32d6203838c99470fcc7f8463b8c76365a64fc3bf089d18ee1f683f30c763fc47f68ff707ba11a47fd84070a2e3fac0a683a300aa3c6464cc6f724ae1d2c050872b01f531ee05080fa8c770fcc1f680d71fda3fc41ef83dd095a0ffc2038d971fd601541d1847f0c76115a627cfed24ee3faa614c72d0e3203e4050807098230ee47f54c03a306031a5ecc1e5014247623b2c5a708761d9488d45b9886e16e25dec317230d2eee168940e975b05bc18d8198895f07a4a3791ff095d2eae29185a0975344cc31b87430eb5133e26791ec974f177c1404ba58db6491a5d1c4f30b412e7e217941288b72c7452b40cd81ae328c271845a818f031c0d980cc884b109452884271479109621292e4970f073c1874b838dbe05c466a4b618166511258cc67126e12a8621c8f0695271b6c9e94a3b888645d488b4a398c0a1962502c6270cb5245e48b8e791cae0fbc737426d81b609b24e0c0db19be09b24dbc515042124ae06d8d0e92374e5c9e64917922e0fc41fa90d2922f427c1f990908df31be41f883f5219d1be684d83f321191bd62be83de8d63158c2b3850a8ca31b14187406b80d6077a303c4ff09ee15b21a8c3ef06a1175e289940a8bab141427b85a089a3140c27a85a0899b13e4278856c88a709d4162444d82f20692223c5390ab50d461ae88bb07e239ca0edc1ed03e2253a0e6c605170d01fe63d81cd1a3e145403f81db0726113496f8d010b6e095469241db80fe111c66992ef19ee132c26889111a4a0f941a841cd9806111c669807f105634040e68d2525de0f9467b41cd888e334c03f882b1a024bbc67b81db099607342688911077633a4200845308fe34342358c4f02be053497344538996133c26892aa889b4be42ad88050e9a4aa4601444780fe132c268844708963402223c4cd09a20f8c7b48cf680ff01fc6014351889a340203fcc290076111c695851f0bae01fc67b90eb0e961ea41a88cd30c0e0d7a1a8c03b21d61d0c10084cd09a24b241ec92e907b634942b784f11a1a005c1f9835306ce34043f983bf25f2347a03fc4471a56147c614807f06a21ac401d82010996134487583eb0e861d2c66986f50e2e175462784530a4e1be406186511a011be603983930f91111e22386b1899e1344029805525ed111e614803b0402132c26886b119ee0d4403f83eb07ce334c680846f189e111c2ea839307721be40a68ce90cba3272358c03b099a134496483d925d20f6c69284f909e2343400b801f0a360fcc1fa910924ea34046698ce90f6a0d9c1df8d1f08fe4a22328c3bf0899181e1c984cf09a20ebc1cd8d1f030633a22eac0d701aa17522ebc5cd0b96175664f92e31a1916ee21b946e898314ac94744898a2a326223cc47921d5119625a847288631a1c35785ba882b05fc0fc81a887a702c48fc43a98c0e17e428541b585161d420c1c5430711043620a8183084204340da839589b207142348430821b04340dac4c9072a1314210841516c2060c2f486b1036a1aaca36920909ae28ec55086f10dde2eac5d483d3175904360c18cb5084210549048489072a132426383a909b213040e381fb021a2a7c8a78a92821b11742108415240a0e540c185e90d6213240da86ab098e2d7c5d28a39063a2e8c16b810d17410ea6210841503060ea42eb85d9265a13621d4c421082a0e5426484c709820ea422e8916875310840c1841509820d6c26c81c508ca0ea2260c4d9038a10c625d86bb09ad10561ca84c9098e130c5cf8415098210c41bf837d0ca20eec26184c91232246c2638b9f098a2e9c22e85d50d6a047c23945d5923624642ea492988ba50949144651882a0e5426484c509862e9c48d8919098e2e7c260843106fa19bc1bf845d0ca20d8c25d86b5830e2f62328c43108420f222eac66f0975130626484c3072a13043288b828983130c1ca84c9082a246c48c84c7173e13145d384c106c60f5a260c421078512ce0fb815e88cb19bc23184bc882b060c2968cb4878348543444395872a10542108411078210c6261930308c910561e089b688271a544df43d385ae0c74086c3d3021a4eba1e0c3c1072a1bbc35d81830842486c26c83d1038a26fc25d846907510f061e08bba87a7060c2f486b5036a1aac2db84b287830e542628421082227021cfc39f05ae0b4c502439f94420b5458c4395977a471426284c3073e104c5de818308420e542ec8cae872b108426291c509860e7c4958929177a0e5497e841d03ae0f4c0c18caf28ce11a423183a8872b060c26284c3084214b4292839507822e3a1e9d1c5098613141cf892912562ef40c1842107a61054a5084170bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x66414e80f1043a22c469588f9117908768b188b48333230c41f8899114216ac45f8325116223040cc82e910ed06660cc82df115d066645a81e710621e543c391cf2496198c0b7879710421e7439b87990ef60c74374884d03fe09a413581271fee03d40cc868b1dfe01f498a88490ec21874381821d05713fde45a81e710623fc63ce873722c5230645a81e710621e7439b820d053603c48b148a18b5622d41068209059e0a6c08b887705ae0b447f888c0907f16ac106832f1e9116ae45a860f118616ac18e83191132228445845ab917e183c46185e9116a1ba42d5889911420cbc45885990cc61a1c41f879f25a20834167811d052d3fc646d88ae8b57183c46185e9116a16ac45e8ff111d916ae45a88bf0c1e230c2f486e91a5622c433185aa9fe320fc3cf919a9fdb0b9c46d48a1841a082c19588a09fd710dc8bf4d899b120bcc6cc4f49823a0a72695c1891a553d06106820b0652456a347c1f9034d1a3634786a70d193c1e237846b21ad39e604591ae9cdf14e428a855c9cd71b7c96683449ccf39ac73383a7072e36fa735ce671b620e746da4e6787460ecc1d6907a9ccb07a40f381e5132534ae106820b0cee0c4a68fc1e703ca217a066c1910199332e97f834297b31ba496a4b9f8876109c4a44b878a3a0d7a5b4c393089d24ee3c082da912f169c44b47df8fbe46fc38447818f021d1249bc6c70d3d249e2b592ba924b166438748ab8c4e4dfa451c6f126d1225e10c82649123189c165488da1e638d2443c6c50d3d21ee98c8e6721120fb472b435789920d5a403c80700e921d62d3873490df07b49f6485785a61ffa2d5d2cd2335141e1928273052d140e3e18793084e0f345b4918e89fb0c9c90f435b863645821abc5ab19950d569c687e6803b0d541ab835b003a44ac9b6848d1a5639bc35e81c70f9622342388473052621ec80a91991e4d007600e835506b6045c23944f58b4a2e7a00ece7910ae007428184fd09ea141c443835506b6228c23884731cca24943078293052a0b5c493831d200d215e7328e7906aa0d6c42b860f08e1215e00e8857093e24ec4558937238621ba42bc01d112e21d444891c310ad2e0e18e8b829267107c22548b98ba622e2485c6df28bd24161d8907e912b1ba42e0488d9a56223425184a7126522367378d2b111a128444a48fd88762f62240c337090223f2480c0a125f523f63ce919a91f3079c0b8819691db198436f86888f131e2492541d583aa1b5246dc627058d22e606d82f304de440c41348a182fa0c2a442c33b066e0b62430c273058e0b143628b8683631b1435d865680b314f402c40298d8a1a7200ec1b11216221447e8861005200748fe80a890c322e40d8890b110a23f443080a123fa228245cc88511fa2404430835506ae396c72888db087639a4222839711d922160d8890b06aa0d6c44284710c062412268c0b103e603220d8c4d1036223f4430844312011346268858d036223f436e88b91e0e026447c886089a3134448048f9816204560f9811509a913460d884d111f923c62d3917689a322e42d38861080307cc1acc44322ed06c633d8401120213442cc8f07013210847a088a11a3e23e445c8359217a0f3447884451202218447686db0ab206c473544019e8222840fc867b06ae0d6406f86bf1202134420b8599215a23c48658401217923d6210946c910b125c25288f51cde22127a0c901117248bc4304f0786aa0d640754eada1f61fac26a4e7986aa0d6c08e84729ccb0d541ad860b08e1205e8da93168f8346543e088169cc302845d64d2b8c4a4db20d8c35506ae06c2676c2730531236e43088f1120200a400e835906b633b473c88db23fa22840548d2b257a23e2695c86101420d641e68e6291b723c4480890b09a21b6c2cc8e6110c200a400e835906b6228405480a12346399446d83cd1a553986480859911e20d6468f88f9079a42f2676c86111e22404217835506ae11244768ced121613442cc90a699db2184014801d06b2049467688a1015223e40508e609cf30d541ab81e511420f148fe8553121612c468f88f89cdf0d5c1ad8137091939ae40c8723018d381618d926a9a5746dc47c4d25839e071c0d44d1f82fe4882687d0951b6e34361d2907c9a0307dca234cf9886e16648bb419d833a0a7a67bce05267533a6304865899bf0cac8b64cd5863249aa2bcc5790af61b525bfd39126bd2d4619781ac95671bb432d4a7f96fe2acc53f831d16a12ace18b8ab299a7334c7a483e31ead334e1f783e51e8132c6197829c99470fa48144c99811a023c2c54c898d961afc32d4777816e1dda627d403279e3d242878f4698531dc422346f98df239dc37c8e6b0df20fbc72949c3a666270a22cc47d08b13046794863f1e591f361798cb1047d1dde1ea841a8e0b189424744af82e212ba31dc43722ed12c621384b08ab310ec93944f18c624d62276c155193913ae02992a08817153c1168751045500e61fa80391fc10dcea3f87b086a7023c20583da81f3322464e403981f20d4c1b980391d590dce3e485271ff10d4e1a980391d5a0e84287846f08d63fec0088ff681f30fcc7f880391d5a0efc1c9835308de3fec7fc8517002211ac7fb401188fe14dc1a7863f0b9603e4008800d06e61ec42ba831f101a1ff427685590bd90d4e1f983ed06a6304465143539fda) (ReplayFast.packedGroup 6 0x456c0cc88a70b4e187411b812d0b5609541ab8857284622a2096c25d025a23ea12ec12d118e083410484f111e6126416f9159110104b60968831113508de22185aa825b0834105808122b604ac18b8831118904ae418812b025a231c7f588d2825b04ac106820b0102456c09688d9041a082c040915b1fd6239a096c12b03fe130c1388199067a083410482371ee60be409685a704be23fc8c0879d0386049c152825b9ef20ba4447412d841a082411b8f7304e20bec17c8199025607fc261833d04b60994096876b0ed2070c15986b884b704ac0ff8199016214342c6863b10d508de1388199025607fc12d823704ba14ec8c0879d041a3c4c0cc821b03fe130c19e81c3024e0aa47e6850d0b1a08c47ec8d8d0a2a0d64037450d8416212212ec20d041602048ad889f0b9e143211bc19904b60974261833d05f204b43b041ff83ea07a444f412d8dd61b9c47f412b906223441388199041a082c040915b11ca08dc45286b702de21440cc833d03fe23ec4348e65125e2ef4058926f0f3a043422087370e46070c0c980c5024e04b40958033100d1ade05088688a770834105808122b6173c29d8619887245fa2e7c8d902de227a1acc4390dd646b405083588a7714ec0b788588a770834105808122b62172286c8ff0dce2a8442f435983ea066445385a7086e504a180c081041a05da15cc19901620cf410682091c2e389415791f8856b169c31d427184e20ad447d88a5033221a4497911b1e9e2ef215ac2710332082c15a885f113e23fc05881e50dce446c221876b1e161c8c40780c90b9e49ca15ac199041607d415a8859114e02c42d3911b08861dac7858723101e03242e793ea856b066418b816f23021e54785878706021abc13180b11fd621aa138c20d041602048ad819911ca2174473911b0ed606ee3f6911682ef183c14c40818102213449c8871120e06642d386e9059e07c40b9834a810321340bb808103e207b41748854810305dc36f884d059e0834105834b0102197c3578663061a239c42e817388760d5a040c84d05d205dc36f884d059e0d2c3ca8231033202040b981bb04e2169c0cc80b1059e0d2c3ce833d06ae08ec0868441085e0b9c0e188791196233409081290a1a233a138c2df11a508ee0cc80b10f2a1e7419e820d04120d5c0868441085e110c3fa81c30c26048416688d5119623344688615117e233a0ddc199041a0824435885b0b4e13c444c88b110ce2174938886c82e705dc36f884d059e0d2c040879d046206640b981b710aa049c60f886505d621b42538863093e129443388bf10d106de1a5879503320cf40ba8357021a0ad43fa4175833202c41a5879d067a223c09381c3183e130c263810d123a24bc490945f117e01b4487417383320cf435b85a710d6223c0588127038502063cc877b02ee21341678199041a082c0db81690616020435985a711ce214c18c817302ea0b7c46982b904ba3c0445e8d80810308341058169061606ec0dc87951e1605dc36f884d0462066419e826504c61fd429d808106b2187c30a8619118208ec13882f91b1a489c3b9884a84e3231445888e8847708346b48f13244e08ec13848c186320b7c462427185f20364138484b806a083a1acc7951e1606e40cc8263041a082c0b4830b10ce238449088c106ad02063ca8f0b03720664131808104ca0834105816906160d64425885d063205cc17c8f13117a36321acc20d041213c43ca8f0b03720664132833d0dbe06ec3fa853b041605a4185835911a6239c447861705620c647898d8d1fb200d4036848286b31e5478581b90332098c106820b02d20c2c1ab8441085e110c1ac88c111ba22fc46f48c186320be46c68fd9018616dc71282551fb50d66106820909e2082c0b4830b121a246447288d106ee0c6417c86171faa3c4c6c684891fb10d5e3cd88150f3a1c8c0cc820b27d6173c8eb4177909a0664106820b10be23fc2d38b2f06ae05a418588d902de05dc44f88f711820964900858d06b223ea1abc84d165e23fc36d81990b4e217c0588923067a08341048357118e13c445882e511e6240c44084c70c2a04a488c4357909a2cbc47f86db0332169c42f80b1124608c419e82e905d6220448181270c2e1ecc1ab84c3098e23bc47d88f3117e129c4754b2f90be07ac17488809247197c330866327110ad63ca8f0b0f3a0cf405881f10e120ad40e148f98dbe513c8cd885891870b44169889291831b6c0cc80990dfd21361068297023a213211cc2ff04720c0245fc44528b922f601a92b2916b0ba414b48b1841a08247f648af965e23ec0f788809143239421c885c8007174c001875e91330834104820b061a0c2c362935290ef163412c45cf8b1a50ea11cc2390b9d213627b850504161684424d3bd04b120fe106820b1b1120c6284820d09ee141410484ff09e220c417082e3124520c6106820909e2142427b850509fe456446d8922885b1b9c2d2913f08591f062a982328ec30bec15782b122311c0e47d8881093223ca30ec8a5062e23922d5c85f10ba0c5c42c44f58b4a503a1a3c1f127d909ae0f884f484d310ec5d2421d879a1f020ccc20d0b56066410e8899066a3d2210ec1991e8222c42d588b5117e1ba410681e7062e0cc414e829901e20b3c7f883468333230c45a883f11320c740f385ab041a2284418879d0e6e)) (q (ReplayFast.packedGroup 6 0x4432229c01d1cd9102e00e90f6826300740984359803a43e2016c01d00590d5e00e850a86a316942cc86db0cc2140c41e86848603007426e8587075107560e981d485f71b6c37f42f783e20d2a17ac31d11d90b9636f8cd4859b169c44a42b988420d4215ac063081504b6284812c856714842eb41db83ea076a13fc08b17a109c609c845284c30ca4a0c425f8b5a1dda038c3b900e104360868c4484bb0434664425b821a2fea11dc10d19fd08e60868cac839b043467d417786361ce20bac1e922bd048e103812282e70d74a03412d8c5609fa092c2050e81020605c93ba80af18849b74023825a02040cc802310d6217c2d3817710d210dc0fa94130b1a50fa011c02300ae05dc0968619125d015e0f8812d0332169c0b99184804723fc01181f303d605d2011c199039a008c040850909ee141427f805702ee23ec38688f70cd605fc0d7930d231650cc481405788760664058808101320954064871d0476165c09280570986131447d82b511ed0496096820d1fad015e0cc85a71e161c2488d8787109e02c40e6812d067a0be417d870700ae0abc11c88c70fea049437388fa847706642d3843b0162032438e8f0b0e12446c0e6812d067a08346608fdb04760be4370870712060abc12f423b887643fa0e6c20b041a02048ad81cd0132066442e80b1025a239c21d926f11b10736106820b0102456c42e812d033209642c688e70b4e10eca2888d8836f3f9401c8e2682eb22040ba88fa824b0664058802301020cf41068209024a10848f9938723f105de01191fd010105d626d8080825b04b4011808123fa06640bb85a702ea22bc0e6823b036e48d4436889312620d5c3ff8831276906de0e68175004602048fe820d0416456c12e88c327da1e643bd825b036e066212ec175004602048fe825b1062234212dc25b094a215212dc1990b4e110c1ab86450ffd08ee0e6817511f622042528902839b0204106860505d60a620dbc8e510d2222c91882f3261d05de011808123fa24bc040820d02ee05d412d888e825b008c04091fd025a0834105915b02ea08ec473892f11fe223c0db81cd04b70bac25289348477008c04091fd025a08ec47d8881094a1c0c481862525e508ee0cc88af0b4e04b4011820d041602048ad81b717b2228498181cd05d648d49f687951e1606642d38bd9021a4f7c105883f04760984786923127ed08ee41f87950dd206642d3833d041a082417982f705ea3c6c7bb87f527ee185c11d41cd841a082c7e882f31f6d06de040820d059e0a643028831025505d6011820d021e22d2095d3e311862352011c12d004621640ba80810256066445385a7113e07c412e918482eb0834105808122b6008c44e8859113e229c0e6889b0dd206642d381f1041208cc16782e924620bdc17a81b68047008c435820d041602048ad885d02de16ac42f8d1f177a1e7439b817501e2065a0bac20d285a0202096c2310601008e0cc8271025a0794058808102560834105915b067a08240ba84f10046096c473892102de131c15987070f2a0ae2159c20d041213c4490812909b6223a12dc20d0332079405880810416456c19e85a70dd246143ca82b31e16446c384825b0e0e05bc47182b50b1a0d6212dc1990b4e083410484f105420cf409082c5059a184c3fa825b041a0bec78982311fb2363494d87732551096e106820b0102456c47081290a75008e106820902ea13c41a0819904e204b40f280b1010204ac37784cb0416456c19e8023004e12b4262817127f2096c2d386e9230a1e743ca81c302420b3430986270fea199447488e10252126c43e88dd03f64c8c9af425b833202c4106820904b60ae6a2783430dca0b3c46d893484b7083410484f1124213140cc833d0f3a070c0908129058a0b944474175833209c409681e5016204ac106820b0102456c19e8209057205d426281710a1a239c46989350cca1b941698617289e1e748de81c3024e0abc12d450d83ca143229dc4db10f914360cc85a7230a020412ec6ef238a0d5a0bac2b904e204b409581750dd209720bac1e501021bbc106820b22b6239c4698935125a05bc37282d30c2e19aca27869f0f3217a441486470aa61f2c0fd817486b346a4210920485730ae412a812d12b50ae604086a30c06020215ac6ef1d150ace0cc85a7021a0d5a138c12d03ca0664058808102561bbc106820b22b6173c47f827104aa1a8c35091f30cbe19ac15988c7056a180c48142b591ee13140cc85a7067a1b843d984db11010ace106820909e222c496188f31206127c440427183ca066410582590b1a23f4050843b0d561b8415c890304bf22c4463425d8332082c47e93bd10ed04b609683170102066447f830105d6240c37082378c1e1a8c0ffc58d11f90736040820d039904b6106820b0102456c09688c5039b0b7c0bb412d841a082c040915b11b204b443e82d111ce06640f285a702e64fb2096c08109b604ae09688ff11f604ac106820b0102456c11b812d010223ec0ff88ff287a06642d3858d22ed04b6096812b04e20834105808122b6066419e861d098607fc375825d04b2163412f889d114e0bdc2d3843723ee2eec309861710e60734454425f83320c5c15a88e684bb0834105808122b604ac30e812d0332097418b88e70b4e16ac12a844306ae215ca1188e884bb04ac106820b0102) (ReplayFast.packedGroup 6 0x133c36a45cf8b9e4bca720cf171eb63d4c78488b91e69024e04983da9c630f946d9490583ce0d2a350c6c70d410d1637283448e8f36bc1d08da88cf31d1c8754549813a15222ebd08b224e394225cc5d70971061e0e78097081506160c381850cf116c685285b1073a2412712c5cd0d8134c63168550827704ec6984e1786ae2c6e3168b1a9c1740c41f88e349be7180ca2d4d8d9b1a3d341d18d709bdf0dfc0164d8d87660e746b64d899c220f9c7ab4d819ec2382c1f68f5294ef38c453b4d519aa239026b3c52d06cd35461f690ee99e721444f24b27964e28d44ff82d31435178e2f18298964f33cc16882d7164d34ee51193e516f134d651b8a1b13ae2e0c5174b638942289a5abcb6316ad34c6230848c9a5727cc57a8b029a3f147429093991edd1a4e2928693114d0c4e1898671174d33fe1698ab8967705c459d46578d961afc32b4cfb8ce219d43324cd5821600b265fc6c5197d332624686328ca7173c3294cc187c6398a65fc58b138932b633b9334988b188c11549ab803e26aa32ac51524f50b8e17183a90ca9307e60f9411075e4fa260fce4b1ca60e9469f4c1581de00b25fdc57b0ce20d5a267c4cf0c5a0d5a491c92317012c6e1be855092732c6c49c8b7897d72c545ad9085143507be0f789448287179c073845f02852e9e33a8356974b19147384b7f82aa053c6af4b639bde053c69a4b579bde34ea597c63f1c6d2cae9aa8ed8964737c46fd83e91be52c767678ec50736356a4e2c62f0c560d5a436c9c510d92af630e85d70979280e30b8a0294f710dc53d45858b0a1b5253dc4392661282637086e31725279e1db83a11a8126ae012814292730b54511492182aa248205dc08d017524c649886450c8641da49acabd05a227da3accccf17d60ebc65f43998eb24c846dd83991b8924c6806863f201124be2a88452925b0374703492396420b5451448fb91f63912490c14f1aa124767588d9c8bbf086404e85df058215e41ab491985ae2d8a487c6ed0d3924360e881c90351241e36286bb0ca9240e13c802c895b173c25648ff80a614e469848fb8c82392247cc0e1005923de47b8e110a1e383a47bc5150a3639da34dc4530d3523ce19f8279114a00b2477c97f134a0b4c4c648c788d2123225dc5d7097504ae095890311020b5446348eb812e00b225bc61d096d234e469929091d34a4414d445b963a282422d48e793ce27da472cb6705a22caa471c891059615042b648e1a4aa1c5246fcb5705a62c8a46ec3590919236ea4184a891b30ea444e4305860a0c1c12c44b5893a2f020eac4b503a9235630e84bc91a7462485c48d1830a060401648cf81260f7a339d4a709b104d61a0813503bd0f461e88673278e107a466c40722cd232e2889100918b1dbc3bf48c38a3a45ba460c19f03bd22f604881de8a130b7c28448b587ba0f6c2c284ba915f22bc0aa814d1d0122be6b3814f1a9901fe28d821080bb01fc02e454780fe151a180c07f060122b603f8b7e8af301fc2bc406b80fe01aa454c07f174d229e03f9452914b01fc9c845e180fe1782450c07f2625192e03f864a8bbf01fc2ef40e780fe039a44fc07f23cd152603f8548899701fc26544ad80fe12b226ec07f09b91b5603f86d483bf01fc0ef43c182de198c1e0489d8b9e195a44dc07f00ba0e32360c5110d8217ca44cc51306bd22562528b7080230e842888010911f14f43f9488b81aa49f243ec035090521c601a805300e900f601e835e90db253c4a5849712a521ae1d7919890d3035407e4867854609b2432c5430721218e5cb885b146d000e179800290bf11fc3db485d8a3e4ff2092c2f30249214e4298a9c90b712642518b8c90b3014c3374857845e0b2a42ac7170cdd1f3e02a87ce90a729ec5414851a58a274c18c89d4836b0a440da4101884e0402176c11705d91f3e23f814d01ae12ac3e885750f8a1f3a427c5cd0a2e1a0c2b985f5103a18dc3b787cc90970a0414592c6907f0a0414192c68333008c0cc883f066221c241fc19900460cbc198884b115a20fc49c484b80460cc4483419980460c540cc886b0db6217c197832510b223e442e87971042166470241998046066421d832f064a229c47f88e701421b7c9f7419980460c540cc884b065e229c47f80a1109b1b7c8d8484b909606642d38023062a48bc2cc9451113d212e197802290931e6c40a85598db616642ac483f8dd2008c18a8199087602848d8483d8c4a195a418c1c901bd201e0f28e608fc304c40af405d80c201723d9c0a11d251dde0c48677064a4dea3aac0c90d5247bc38e474183ee45240d2473f817200b2194c329003a090c93f83568e7305fc680470d814e02941ac41c188ba0704914470382e20c7489486ff0fc2053c8ae46ff82e244a43ee93408003000400680fc8d6f1cfc1b844ff89fe15142a1806500591ad63e581c724511ac60f5806d22e6482a355c335035915863aa80588abf158426f855e8cdf00cc60a45478a8e515200ec01d2791199600e86b0875300741d4463b803a26aa30ec01d0cdd0f5e00e83d68baf007435a444d803a11320bcc01d02f1173e00e94628b5700748dd4597803a4e8a29dc01d25c1143600e93728a1700749ce4509803a4ea2282c01d25f9140e00e930689ef00748974103803a040a082c01d020913c600e921c8997007477544ad803a))) (q (q (ReplayFast.packedGroup 6 0x4961188253004616742cf85cf0c1e04949028b6905d208c411681250b3a094c0118255110e24dc23888370382117c00e8d3107060f642eb4b6984620f24092c60f024924de35f8936824b094c7e38b6902493f1e37791db08f611c434f9179038e042c335866708ce453ca338383089104961188253049a11ec14282550cf6008c227844b078a452c203801d0b8a08b47aa916122de46643a48f91212a203429c85f51fce3f1c844812520a146fe07288a8a37b380c8cc8e3c910f1af444351bb8b2e057a8dbc1911d1d2cc697f940e965b2cb4598861f178546d61c18d308a93152400e51a9999e0eb41d58c04874f0ecc1d383b11b71467611883c8a31f025c1ac518b8bde43aa735c3191cd53fde5738b990b4e3fda8c4ca2714b60c744f151878c7e4ffa8c1c44b11d70dec207840711d545ee0618bde88f314e423c51798046167c8bac4530d3d24be011859f125d45ce2cf802316561a7c35e86bf0bce2c6c00e492f8d3e1b1c497516f8566147c28a909ca2db269c21d8b9aa2c72d745748b9b16522eec51b4b2b8d8e2caa8b0cf55246e349c87585152129457e186830b0d7607143e5515d9bb6365c6d68d871172372a736ce6d16b9456e4ac89bca25f44bc9f644cf8d7a133a8acc5a7281d452e1e4914b0789133e36286cb099d452e1bc844a87a70cf41e951498142031a8a1c5a504d144fe18c91caa25f45e42de403d856600f287cc63f1c1d1ef63de80588a8f17f434885470039411e36286cb0d9e133a467c57d119d3d5e33a8f568e8304448978740897f187425f48df91be2e527f5c3ef07ca411a69dc0530a7243e244fca7505a62a6a44dc89f1a763faa02ec05d03be226c05b802c89ff484418581d109fd44be05380a50262450a45ec08d11793fae44f8feaa257189432d4c1fa5fe473216ac2d516190e661cc8c1f07ea343a729ce531a920eac69f4e53875a0edc7295127a69640f2887cb5d146e0b44594505f827e443a824d04920be0fa483545e38bc6329288fc3f51b6d443e05c93c294e7269416b894691cf239c4f549d193a229cc4ea82d5151d2a5e4eb8a97094a2a6a886c2f72306475a0c3c1d7030d405680a8e3507ea40f2876d0ed20953c3681e8f0d20294426084819f00ba00b2881c1e5129d44065258a55092e296a2c2c58508e1240ea028903061943fea02830d04f20c4401681cf03a2019287cd13d0ab543de45280a8a1eb047c23d4e8b84864f2a726ce4d015134ee1218356994b0a64652829e941b34ec5068d9e8997041c2654e4d811609142c5448181621202679c2491d15328e6519019286a404a50cca7d10a2129455a485190a233cc514831714312ad655a8e4ca05302846a5458588ba12142c24eb587da40a23c0cda3029a3ad216ec2dd0f0243aa1c4d469071143ce8cc8ffea1df428c23f90c48603150c20f420b84160c0286bc1cb03b20592867c1c9223d41fe1bf8064871716dc2af4389a2620e241c5854b05953fae8ef83569fbf4a4423a4ef1a5220a5a5e9c9c5058d2f062c1858709b917de5e9849f178117c62fb84e30be138ee77892f499ab047c66a4b2f965e38ea6d0d167078934ee1d683971b412d8e5b18d3a9f7b141420b4fbb91520a0427993cc9ee738440c88e909c9b41fc5a0831b170120be7b9882f0a2a3faa1fcd0471d823eec72683f91fbd20be4178fbc87f301f41fc50bd81ba09627f5d10f1fd52e3e54b8b8f0dfe2e5a45dc8bb05730ae485e4baf88762eba85ed09707e6394240fc5150a72207a85bc5791755429e01d93fea14b2dcc5b58b5f234a2a1a848c51f21b92d2e2ba92ea953f2a1455a8b4b19e6127c54f4b4b863a2d2a842c5a70b4a299283fcab5151d41f60c88ec49fd73fac875507ba3323d7283bc9bf20b31bcc2bc502b943e125c5134eff839e3bfa780c43714f932fe3658cbe81cb03947804b2b9636114a502c6f114092c8e5918b2b07da0fd4760458587b216062c0858488ef038423b46d18832105c0e481d70da133862778ce09cc70fcc1f28e62a01b21b421d933e9fd7010c7f550098d5e47327fbcb99146a506c5ad4ff18dda1a7a7f6d0671cd2064476e4307860e33ae67582809fd700ec01f8df087c30f8438a4fdba56e247c38a43e1923e0f827ecc31d16693f5610580ed252209040164fd18a0a10727e6c6bd22e13dde4e285aa8817102c1624ba38a022e8a7b9cf55233242527aacf551e8a0fac7064f5784e60c3277fc1c7034913b61d184ec885b10ac2164bbb83da2eea226c0230899212e2ed884a8ce319c477f43d18b5a0f427a9c1990059152610c85489777169c5dd40cd807e033227bd37909ed3d3e13b829699473d3c1f78ca29e9f40b41f190349e9b4a44121936a9e0b0b249bc840a9d632cd418d8b5c87ef0fdc78284d48baf175c7584f4995822b7c18d8a609e373c8c8cc90128b574de42d54f13973a28dc16b8b5c941b0e8c8074a0785ae0b4c5064939940e24e2786c3e920553c2681e901507de40c2780c0e903bd3bfe13d830c9c17382c80a4eeb84f20c2a758d0b721160fac7344cc1998236b2745c7151632452a740c359091d39b618b8b4896c74d3c5b18a1a9a8739b46a183e91a9539b61fa83eb1b993986048824681cf11cc0739134998341bc79b848920b10d5636e835509a9175e2eb91271981392e133924a899f) (ReplayFast.packedGroup 6 0x100c1b483d701420f34544410b807a14ac49785a1049a094c08592c7017e42e4142847492c325544a2831d127913d64f589d5245e28a2085c25302160a7416f8fde89033aec6d5814d13b9042e16f82eb0215118e4cc895909ea26ca085c03d08d614ac49785a12922042c1b18ba319c2130415e82530332163416782310c662dcc36b81011fba261c8334101877211144c38cc10202118c9c0849f178a2ee48e58b6e88c73bbc2318a2513ea291c4f08a4d25fe1202080c9d3093e258485294510202169c5754961935226f44b091a51369274e777846313a6470c47e89ea96e734ac2bc498794fe214455a8803130e127c5988b73150e48bc56a4cc9853a2e8c16f8280925f0af43778253007a1a7c90286c5077e0ee4116892e857b095415e825313051aae29587c90d5515460ee86d308350af615e89a105d60af4227858d04620b3c1748aaf0aa1270e29587c88ca70ec41d98dae8aa3270c6e983b721910af617585510de600f429585a104a6194c14e82bd19c208c45d193cd098209346648fdf067e15e43198475090a0f1a664c57b077224cc0e881d703ba0c442bc92911991194e2a88ba3007a14ac2d093cd0982093412980490332045c142811d021602fc4d68fdd0b9e179e50c9066857b0d0415e85788aa3066401e852b0b3a08c42a886ed0ca5154612988870462066401e82df0aa210842e783c706f2179c846829c8bcf14ac23585e68aa30b7c1298937110e08c4116859d033200f42959089053a15441e3908d88ea167412682530a564dac0769291070245941b189028aa30ee42a8936b08e942261748253046208b401e858d059e11ac142811d22e642124eecf351b5641b44ee8f86a10b2abc99f89f10b4e2cc4a105059921a02a27f3d0690c7e41b2499c933089d3f7605b850508351bfe22886fe97432e8424f8fdd087610a45d94fdd9392109c4d84ba19fba10ec2148ba09fbb26e421389a8983f118c5cf8a15144a198c60f4fd9a0b216827e9c6ef22e93f1e4eb8a332386286a4d0d30313412a964b38a8f156209ac55249ad83320ee44d6844a9e972ac48428b31151d277628f8c5892670ee449943f987f220ba4c3c9dd093e25844c88317130d27764a18945062e24f24d7c19917464a3c7de85ce856745bc1598f4b0a223d1a211c433084610d44d749d393b2274c4ea918d13b93c0605b841c8d2b17342f7c5ef0421151e34a85469b6b11c46da84669d733ae40a68da6953f214453f8ab5153e127c217915a9ddf24fc4a8893d2356251276ac6ef23b619ac0e588a08bcf0a142f34d2b83961f2a57cc31715892bd60d0910893e334ac57a89f113ed2bd66958af515f13ac638a86d09cdb1b843b24e618d221a544534db5a77e11ea6d0cccf233231da698c6af22ed22e675d8ea11d563b5445c8eda9343439c21d8437134130866db91991ae516fe37085be93e3125c25289f0975f25bc4d1898d235625725b4c1f9035644dc73046c18d820f22590c63f06a12c4e01b80411a9929e65898b21062e29e253dc0a50fc3029c0164103814a029c08145498d221a542ff85488997086404e84ca820707dc08187e090a7464c35292ae8b9f29ec2e745e7803a114c2f3446394862554514826b14b107061e481c107890e9e46780a1129504961d683a31fb900f61298255130600f2071c3a701c60eac1db8db481c70e9c84683ad1ba900f6175812517463384129824d01c608c401e93a5004609544298287052626fc231804b017e2ad4253885103f646ea429c12504a609340718231007a214c9d24a758142276e4e6831d132d252e253849b13b5233e253849b1295214e429942f07f321442538ab4807b00f40718125049a094c1fc83c9241220bc467828722bd233e07183f924120f2401e8125105e0934129885388f60a148af482f90a639b45b48fd88e7f263418e895c8adf2eec53a43f985d609544678253049a0494071803d05260a1c4c185290b1a26fc947856f017e10841678ab514fe1b8417488511eaa1cfc8cc83f90b7e169c41748cf807a038c092824d04a609542c68983119d2e3e5be8ab1063a2f52599cb3317022c2c5dd8a5a96d30bc418d885295c72d645cd831d1531233e21082cf285e11ec142915f156a29fc42886e10e7e16fc2d38803088a214c574831b1585200e2d285a7150a421418e8af28e7f206440d87c30f3e21bc39f8eb110a51cfe22283c5150a26641b492f4807b08c40928253004609546708ba3007a0a1c14984630e7e50348cc8da71fa6308475c403d84a6095439f822d237a2b8c7778f2f119e14e4401803c95c748dc8cc8f83230e4142467c63f1e791cfe79c919920991b062228da081c70bac07144ff8a721b02071c12519c22e8c27f82530046095439f82e9024a08c427f80e304a6095416788ce93872d8c4048b9322b22b8a467cce10046260c23d847103fa042c08f8451106e11744e18e672352515c02e88cf0bad270e5b18b69171e48cc21c843713852da683d908a935b02dc20f48eb8706489227fc0e3089d0c2e18581cf09fd1cfe23185d68b9f2ebc4d68427266107567808a7e81c7467422581250462094c1268255174633843798023078a0ddc16f863301c62ffc83b40e386ee1034238847b01c6119c0ea811f11d50f665bd86dd0dce2f5205bc0b70e7d07062bc94150da9)) (q (ReplayFast.packedGroup 6 0x86416085df044a41dc36b83910842111447e9007156a29fc17088511006328424f8b3115a923f60d6892f11fa19148374391878e3f741c848fd8842111447e492f82c62ad453f82e110a210ec16b892f16ad29d638b800d00e924ee11783c887ef29d43078a750a5209541c9928f07ee08bc7aa888d246e46641078f910e961c5c2758c2087ef29d45448255049a14a494789bf19c20e4c11983f705423d5c4c18f55111a466484a8645156a24ec6d34a898c1629d22aec515276e157249dd16102aa24ea53ac065136b15ac32c48e584aa0202458d0a31ba63d7424490c885c722c41714549936a2392104c2090a910c1e04883068b5f16bc8da4a4d8de244aa4eec6751d1523e610688f88287075c0a1476186721d8235bcb2717d51a5e1a786b68d271a5c34942e38c4e0b8a479c20d11e5177e10685de8d631104358470383da1c0a194cf41065109f67de841904fa02da22fc45f1c2d276e11992af078d274e29189c58aca0d5a4dec3bd092126d616b8b16926b24d456e49a98d7e498208dc1cf03ae463a084c11b021200b2226c1f908990b260c382c89333053c0aa8d58931f086411940658216019245cc939087225f2032c29f023a019207fce41117200fc934874b0e5603fc06b80d51fdd262e210920892d31af482349618896107e1de841e8baf40cc321864521a10af60f9935c838343cc78e40978142475a040d28f0bad019604b82bd053e0a64070819900ca33845d18cc3049a02042958049098211ac2d093cd1fb2045c2bd89ad1fba173c0c282730bcd06161408633280a240c1bf88dc8103025c0328255049a0af414f89610532047c5d18cc30de633840cc8185226208cc2b490b7251e0b0c23890b9157a020422585d6830b047c5d180e1033208bc8b482c112d233542bc8185038125a60cc83c523060f224b0c09700ca1bcc12682bd1746330c670829f053203840cc8281258e047c23890b907ee33841198569216e2fec24290fe87ef08bc8b4822a80cb025c15e829f053203840cc8065009211ac08b825512d224dc443858d22ca1a7c36b83f712c208cc10c92af078e122c210898a92c316341dd848b12c1262e4f8933f194221b21fbcaaf06ba24e44be8439117e39a41fb83cb1359019604b82bd033201944b4d3b10ade0072032c097057a0a7c08f824d0b3e167414c80e103324594238929126d644e448181cf03a20e04114806492c34034842495b938a14ea497cca110af0284530481b858e0b1439fc6bd27a1025e0858097053d12f61e283c9088a0e4204bc10b27061cfc2c68199053212f436b86bd10ae08cc1268255043224bc1399301103613641e481c50392130404b8cd490371084222881b156a23f6552895b11f9206e49882e114fe21444018ca10b7e206c3cf93ab1e9124be08593830e7e163495783c7084211144978931198124be497896114ea22fc7a549619cb639c470684891a8d24be44d88bf123740fc31f903a917f25f405089d091372e945974857897a1af4085873f174633840cc856917564a3c2bf889b2602215c1df84d919aa07140e48255012d215e9808299117e13640e38856917f15a40cc83bd244a047c2388abd2171226e35d8199194a477c0e284d9045e0efc1de90f521fd16161179130897b042c14c80e10e7e2e8c6618ce103321f2c26b81c50392111425e8233049a095448d811f1136177c160850906c2025c1e285850d81226e652822b23be2cdc8b444bd974633840cc8569175642dc28183bf251e226c2bd84bd1f7618c485c84708e7f042c14c829f01c2167c2ce86ef23b61a7c0e386c50a7645922b7c565044e08ca27ac377201912063e481ac8217042c1ebc25304aa260a1c6c82f14fe1104170c99912b2262c18b896882170bac01e810b0a560d9c00c87c9057a094c14e84810b422e8c2bd838d05c2447445f438d85be0af401e852b04a6042c3e4836700320a7424084c10b4215ec12693cd19c22e8c4979197002a0b3c1eb91df03a213d4210867308360e3227ac58d0e7e15bc27a88fd12c226a45ea8bcd23962df24b0d38103ca278a47ec967139225e48d5899689eb129c77784f514b227845268a2503ca472a2b7cff722c62ebc36c8fc7270215bc5ac91cb172115be2b788fd23862b4239fc58d0e7e25844c7918927022e3c4d4cb330db626a454788fd15b926a6a0791c30b4e29ba4c7c4f5094e261e52c89e1063a289227ac4a70aae1b8427a85bd25fe30e24b0c961094e276c4b3473f9fee458c57186d90e7e3f1c2b7831d11fa2b422b7ca830ade298a497c2df053a006441f93a6917f3a2c1eb448183321bbc34f8fd3240a19ac8b28475089223ac85c410b85d2042a202c43b08522ed2085c10b084200f449782bd049a094c29585a1080a477c0e284d8880b0bac16f892f021600f426082bd049a094c12a8199090210147ef829c890314ac9e684210982163426c81c908362a7c231cba1183d100e213898e82170ba408543d7803201249eb410b85d6042c15e892f046222fc01e819904aa0934260840506c614ac2d0857b04a608b41eb890306fe43fa1ebc3630a56163416783d7080510161b1846b080a1af47408b3d091d101626b87cb077251e2201c393199212041dc813a87af066453f8851156a200c9c08b310b7e118c542881901661c8c3e180c9080a) (q (ReplayFast.packedGroup 6 0x396a5caca31128e110c5194a0994122e543758b5a99134494644858a98e331c431d4ccf8c8a05544234c9b80aa00d466190eb09121d0c24f947a985305546614b33876a145401a805326ea08543a2843b185120060858253053d1d66400880d0bd91b2634190d886034ddc180856c858b04f416240cf98ee04741288c9b0132352c0678ccf19be1b2419f86cf04aa2ccc693874b0f520a649bf8231248a1d6453f8ab50aae346a690c6c30396037a64dccdf1a96333c04c8c7704aa09446938749101a326c2278cbb8726466264dcccf18ee033c6908d071936341465d868310b934861f78d209a97072c3618d4b01be047436981dd04fe106c2e78cfc9a971b4c0ee86c303961f2c08e8e791265337e66f846d03961b0c3e581d90d9e123c14990d71a9620da66fc39308de36825e0d127200d14fe2948e60820706640814131822204c20b0c1f702220bbc0b0813183ee06641958cdf22a2029c098420b9782082c206853e9deb4014834864120d924ae151892a8587077c18882c30da93bbe14b8eb588de0a6253bca771d693aee46891389d6b40d475a8e329d1f26ac45e4e8b8dd20cdc169861724da0d1a483c665120d3a0604c823504b1133e267848a80cf0034033927a9cb7146c62c42fd856a464a137c2fd04dd1c4e38988709c8f0eb42754e4184a20a621d2c515074a015466148ff818623fa601cc03068d38f61e2840707911c36011870d1dfd38c6a208e1784aa0cd44c146aba882004c3554df9929e288c4f9923114a137be8cf841a883f107c20d46d18842173c1bb86d092234d941fb8dee80531af401446ab92221aaa6e3c6e50c8d19e628d8678896f3b9425b8ec49b5f147c8c541a79ed2024c0d34c118b4a36ba4c0c5a50b4e2bc2418cc110c8a190c7b642c3858646fa08cc119009510464c0841085c733ec17146b18162169c3584411888a0ddc2088831083936ce16b8bd89b5f02cc0f5842705ae4eac6a8d40f0f3a1c8c3e193290191260622283770d7e1b2c4c0410182020f2237dc3bd0df508fe2b9823e9a97182c9414d439cae1a0c71e47898f12466a69cd3dd059917be28f85ee96d7147c1088b5f8e9220342f992790b963fba1cfc39f149d2ce65af8ad5167247ac5b54d1f87de0fa485046a18d7e1a82256c523095a32e265ac543077a32d235ac45d0d6a1f2c362932c998700d492c403d8462095401e4383870612422bfc3ad198500f6085857f0079168624e8aa88aff004c2948293050e0a4430584810c1e004c2d0857f017e0ba41fc81ef133f3af40a68dac8e07267c4ae8947131a1c0c4d340ef83a203ba664c33b066e2c52661c3971b851d7e6cb875f1bb530e661c83a1076e371a660c363009530e685983a31bc930868dc91a723c9307e0248bea97f7275c18e8a1a97d7149c1b34bcd8b4e504a5e2cbf51b792ee66ba814d1d1d2ed65ac8a9917222e0c5cd48ff8b6e23fa5d7c3b7074642c254aca9b152a127c4eb4ba5829a3a425c7c463029a2c8a111c539044518ce69c80391b351776242854b0bba18ca5b9c24504b11a7635f86c70d392dbe3568646967b3ccc1f28f3a966f19b4599c6ef0d392cc61d683ab1ae92cbea008f4288c7350c231490f8cda243a58bcb9d16ba0b4c59441679a3e059a338c0bf0ce12bae6b583b71e8d2af66a88e46954b39c486c83f5212917b628885ec8a2f2a7c7b585171ed92a7e28a85110a1e3dba001c573000519c63388356951320245ae4a03876e0e846b64a019dea3bec1f68dfc93a743ac96090908bdb18fc2f640e583be039418349af81aa1a023a3c747076e0e8c82d41ef9e6e3f5c75e872920dd076e0ed81ee91cf076c47381eb132503be0eb80ef016d24be0f1910291fb0d4c0498f1491cf076c0f78a228e9f1854501468587de352a2f3c1eb07a5177e7188dba8af33ba41fa8df88aa31544826455d823a46ba2a8d09d1fc63efc427909a896f0fa476b44639b7636cc1f68d3e87ef00942308e80872343e470941ef83e607ba1bcd2ff13a90d065008a1c8027094c00941878db21a120bcc179182903160f8924d018905660ad804502b2043c87b41858c7e157208dc9df247e278a080c865078503fe1bc8fd08027004c01e810b04620b3c12a824d05d60b7c17482870c1e11bc2958199098226fc9e680bf06c611a44c18101078e03fc0c2811b06ee123ca5285ce830b2e8c670858d0c6604ec0c284d90392106c2314185a0ee15442e7413b94fe10ec17040ff9fda03fa080c469033214ac2608ce1174612dc4c18363137e163421083b9030a18cc09d8b730dae04020c2c11b091904ee29593cd098241dc0ee893280270fdc0cc892700ca11bc14b85db0026167410489d30465004e12a83f7049a249c032846f052e176c0d681630a5616340cc84c1137e0d8c2bd8187002608cc1dd874f21fe09f4140813b030a40c454f891d183d06160d6897d08b6274421d8fec8027093412a83f7030e249c032846f052e176c4df84690af60d8c67081ad0b1a066410c822f04564abc04e89db004210840c285790dae0d048108da51c6a3adc00990388683058c4be845b117e32845ab88e6830f249c032846906c626fc260846f052e06b40b1852b03323d5c13a818706820eec117874f05961af426b89af0bcd0d06352834100ca4f3467081ad0bb6058c2c681990466) (ReplayFast.packedGroup 6 0x22f2267c073099d12b603984ac82b301cc0ac48b180e623f2072c07301c922b603990f6915301cc57a454780e6151a02ec07300b91606039858081cf01cc073469380e61a4a453c073115901ae039806a914b01cc45448a180e6229a42cc0731149178603985e0906701cc450464b80e6192a26ec07309b91b5603986d483bf01cc0ef4805802609623f0c3b726851ede7ff8f1d253e36723d6c1eb23911d6e0f885a5016635441a34729a0624334458864121911c4679d9199209d11e628a84788da707e48a891f50fc206b2278c1fb09e11b3e19789828d870bac19285488d0f18949bf465d816602c45328af91509182630483a3072e369a304d045075a36a22fdc63f1dcd15c6944914d093e4a622adc60b27cd1526011862710c233b460b82270c1217ec5d34177a4d605dc41980f10f0e392c14d44e18ae21a1a1a0c1a31ed50cfe15187bc83bb322c02c41d38346426a0e5c6411dcd06a601a83b727fd057e29c83b70c7e21f2067c3b711cd01ce03986c31a55027654b92411a5e277a039c0731342113c67e4073813a08c45ff807302be2f7c19f8c6f019e072c0e98c7d0cba31fc12884e1035209fa04ec15f00e6033c1c98bff013a330c1dd88af17be31ac0298c4b00ea1c442ba910510be0164639929318c907662a483411481057e2ad833f17fe057c5fc81dd0da60eec42c415f80e60cfc3ad815f04aa34120afcbff0396156c03980cf03b2057c39486cf0776124404e856b267e014c1c9843b0f591d6e2ad8073019e0e4c04e8e5b02aa053461a455b867e197403980cf07260274684820f0e8a1dc43ad85390a2a156c3db8bf90b6e30223dbc65d072602743ad853900e6033c684820f0e8a1dc428a855b0e961c5c02987b70b6e19bc62a47b7813a014c03980cf067e0e4c3378c428eb70e4c32e8073019e1edc04e465d84aa01ce009833f00e6308c499809d185a19746158539252a20143a692a9182519760398933072602741188c1902aa396c60940739266027402983930062004c53a823117ae030c03987190cba20143a28bdb1a5a1d6c63e4bdb813a014c29c9375252a31fa5ebc933067e29d41188013013a0e4c6828d0318de143c8538c590c7e05346838293188529d6499833f00260274029872907262ffc0ec86d303ba1b3c66183bb0ad6107424890d710da173c53a8d051956146c6144933867e2fe45eb801307e6302242cc41d0b9e1ca619f8d2089c3027429c850f252a20143a6821107ca31b219fcbff09c20cfc1dc83bf0726004c147872918ed13865ff83bf19850cfe0098bff07720efc1c9809d043208cc5ff833f0da6077436181cb09c21ca406782590e2a1f2c4994729813a1ca43dbcd2d180a337c62847299a12027429c821509061d0c3a585750e2e1ca424f87b717e2216461e47299a12027429c84830c7e145462c8bdb181a0a1c3948be689c302745ef805318c230c4625814d0cde319c2704c6198fa31fc287809d0a722ffc142846f18c2320c712863f1906303464d8cf086f3078c9c0837898cb027463082a318c9330e4c7809c96df035407b4a75a2f631ba497c8a10cb524163748904883302dc20c480b90163b92473c053120618fc4734903876e19ba473d13b1195223e0a68033125d020e1798083047d202e83881911ce51b2683786c921b517c640585f08eaf079c617430b8b9a1d5a0c0c181061521d631b876f0b9a1f32421c34f111d18f61fa8d4684cb169c13245c7866209622b8c6a716dd11fe29187c9046250e222cc7c9053d0f761758658871f39c41f981a3219201c485540038a36000a047c08f016e0f72127c03f0dee49f453a874a842f0a8411541a3a1763d941f490950a3615c423790db1bba068c0aa903b051e41bc88a86830e9220349fd846b21a9068e85d83e9212a15c47b283e521920fb4738851b0346093c855846b042e4352127cc591f5611bc86d83b90a9e11ac86a85cb08b1068e01a846f21b6011c28d83930746087c85584ef09e611ac86a90eb0b961d0c3a486370f8a2034421906f0346093c8f180a925463f1403d838f047e11f435282f1250a0a047fc4459806a43ac6618743001a01343e28459071d085e85d83e9212a15c423790db0b963d9401a8055074611fc4818743042d15c685d8ee307da39c41f4909507ca43242b890db24ce11a41c983b921aa377447390aa8ae33b8c2b8814d1bb915c677190bb1eca0f941f68e711c8e0fa484a80470a3600fc68c8d1d0ae243ac3a587490e56203407d85f50be206342e485c70c7a02a40448fc50cf221d468a406fa4fa00340374e47a1760fb4738868304a241ba497c0d50b9a45aa481c5750f8a0dbc1e6845491cf00cc06b847f029a4bb43888c9c91830c9448147cf80463aea3b0c0371c8d0fde00c83f68c5b0e8c3e743078c5a0e0a0c0c1811dd5076e47384d303b507a60f4892e8177016c05d40e981d20c1a17cc1a1019e230215ec1f50579050e0ec814284fb0be43b0420d841a09f2164d37905912bd60228af49207008c48146958a3e1a52240c21f09013d0e8bc86a28f7b1ef49754f41831219dc9e54b85887610a45c24f3387da4682622c6f10cb628146224f1583722a82730c2df0a0d368619d86d90c2e1ae24e2c5691389352e37086db1739078e0f181e503ce251268dd0071c6a064475b4cdf829a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e00287068477001439d4239800a1ae2105c0050ff5073600287f8834300143fa410d86661532066c8f91e090176225892c801f000433740058f4a003c00280cd0dea0174662852d043e0e4c5f9846917e1017602e8bef00ba097400780cd0dea00cc0d08cd70a8631a40e682550416066466e8c8d25821d0c086870b0c9e1dd20e6c6f5004209720d0c05d18d20edc954810d801e053426384c30e961f5c255405d801e033437a852d033e0db41c981cc801f001406686f5001e01740868c3b187e14b40cfc3b9043d01765d3800f801e11441cb400f801e312437b8bdd00ba0eb4629831f02aa08c461b405d801e2f7437b8c4907560c7c02e8155186d017637a88350f461f142e98287186500862928020801f067c37a805d02aa003c1498238801f1bd40d0852500ba067c0aa83ad18f2001426384c3248a1e8c3d3870b0f8a1f542548635001e338c010c543181d003e00280cd09921314263845708aa003c27483cf0476329c6548543077a008465a423b85261bd20d0c05d033e055412b86f5052632ca0cfc257000a301c12d8bf3077a001406686f50332301c12d8bf30a86008465a930517ee0fa4605836f17460dca010c01f0041017612b83a707260eb402e825a820b0664082405d97fa301c06686f500ba022c0448bf717ca15dc14687b904762fa202ec00517e6150c0cc86f50a4a03340228021196a4a1c37d83590e0a103c1804021833246bc0308021008a067c0d0805c874f31e426384c325b6491218fc4c7098612ac26284c70fa21f543e287a708aa138c1af425787561bd412b8bfd17c249143d187c50ba60a345f442578756144c01b835f0f461f148cc86f518ea174c1468c62800b0da4002831f04ae0e9c08788990aea1e8c1f58bfd106a34421f5cab3074e1bdc12b831f06d2043c44c85750f460d7c2898bdb18a50e9e18f86f5000a0e9a1bac3750d320dbc011850286eb1754670837286df14fc34884dc84af1bd41ba85d9019a0fac1b782570046140c1b984f90a82338420986910da90dce2818525197215ec1ab436f86de302c1b7837306e90fae1ba836f0026302c1b9cab306e6315a1bac36f000a0dd21b7c31f000a1bd41b783a7999a2fbc236837318750dbe28c836f000a2f5c37b835f0f4615d457a8c00872f2f5c626436f863e0e5c1b74375819a0954689436d8dea14b410f80cc863f1bd4002846f08d231241b98bfc800b00141b68375063e30ec1b98bee863f0db43e3831f019a1bd429683a71056087c1c98898874f0db41ba810d06e6096a1bac7c7063e001437a846f170e0dbe1d18bee86db001426484c5098e51f42e9845708aa003427383750f621f541b783a106da033461d810d1056314a1b7c0cd0dea131c26184a906da30ec0868c331056314c3228be686db1bd4237828d1929001626484c5098e0e5c1b6845708aa00141d3436d8992131c3e38701063e1e9c1b6836f09be34ca1d3c00d09c62f8c1b7423b8e02174a066c23b07d6033211dc3a70475160635a86bd12510e9e37a857d137e183c37a423b819a309c1fa8d22819b2f7c0668d1d076e3002066c6f519a22f7c1c980cd17d6006c11d864d0c9217e42c0866484772f7c1c98cd1184e03345f5801b002e1bd4296846908de131c11d8071046215b426684cf02c60f7c41b88db1daa0e9c5e389bb15522dc48e18bc2819b2fe437a8cd108de309c23484c518f2313465e80cd1a152fe65fc8c268c9f1bd429283930ada193c32686490b022362494c6bb125105fe0bf868e97bf33445d38bde97f333d41f682531a452fc6a428ce297cf0a1c61b4bdf8dea11a46268c01290a342a0e6c25b290a11a40e64ba78dea11bc6684b87974e2fba44cd297174e301a2e9c5d301b6336a411c3ab113115ee2bd84dc8deb1bd46138823180234a4a478b86904708ec411882b1a392f6e6038373898e130c0a683a306e62e9a5c3c4c709862e1a5ebc82308d6342a5d3c4c9098e51da559c46b104733443d2cc01253e31e237bc03700822f7237ac23b0dea0fd43d28cd108d63134694882319a233d463c86f70e8615d40388ce70992131c600805515652e1e31f83b709511e964118cf519a201c46738d2908ea4a943d24b2f8a4e15142b647a58f4a347246dc1f926161aec3e5473f891a1cfc245482387da1bd23d2c4c709860e843d246f58dea348a3d2c63f11b64a5a3bac577198d147628e8b8710461e9427387748dfb25a491e46f5849a004c12a8d290dea2cbc2958367005e31e437e8d28965f09341f58c69183a00ec59743eb984e0fac67a46f584a6004c37a823b0892101c63c8cd119ce0e5c8cc46f5847614ac1b380170dea113c96c84c08dfb33d437e8c90965f323466386fd8dfa1fba57cc6f11079084e3da874d04251bf637e857695eb1324263805507360dba559c3a306dd2a5e009824304b12a1683a931b1f91181669b8d6b07ea35da072c605110e2aca02fc05f044a039253acf231c020fcc79549d399a62cba2bfc1f1289512ce7cd8074821f343c1d5857e8207043c2598133223a07dc1978103034926e636d91a289271b942498756929734e44e7493392962a5210ac21513a524be4d189c9093626e217fc16f05fd16862d089e291fb383c8db8f3880e701cc49742c380e60b0a105c0730415239e0398e8e8a7f01cc29f48bd80e6) (ReplayFast.packedGroup 6 0x42625592750fb102fe0218b12807f010401f932481770c540cc813706fe02ec08e86d2817702ec1678315026e0dfc20884d90842066417f837d048e160400986110c020a1c149835724ba0de4084809923c609a400b824b017e0b8455a8a7f03161b844538121100619740d3426981320c5445680a9024248441708ab514fe200c32e86e1034f09a42bf8adf0c962a42084c315152e096442892b7171d02ee18a813706fe10440cc837d002604240a093610d4a44c423687cb0d761afc36981a703be02ec4538258834f0c542c084110026024c1ed4109862a04dc0cc837f034e45c435e8413039e05ec0be848f02123bc2209c31523ea29ec0d541a7862a066409b837d06fe004c0d387cb0d761afc3088601023e33541ab8e4d16e5069e18a813703320df42c0841100260c242ec84870f961aec35f8611052e4dac94881a7240e0f6e308829706ae50ac2c5436f88b6104c0ec42ff877213620d3c7e301260f6ca188c9903bd04de39f84d9084247ec236846924ca489412385810822004c1b78315052204dc17f845b12fa07642d28413034e4c2425b8099029e2d8451488111441104e4be89d1117e2d84491922f0a050dbe236846924ca073c0cc9225268e16042088013078a0dbc16789c5240e3bc21b7c23105fd0d0e85e80ea8613136439f83b908e50bfe80a8f691e19091e8ed81c7229e066490286ef0026183c34d9153137a4d320cec7531065006e059825680330efc0178563033a11240178c9f0de20efc293836704621f2441e801b11b2140400c91fb08ea071431d8466833b182c017417f9496125452a402f877e113c1df852706ce006c118801709e21f24415844902fe00bc11a8231077e149c2b685450a8615042668367002e1f244158553048e09240ce8861052e11a4184848b11421b5c17f850308b61d944be42ff9a360c02017c3bf089208c4293856d0a861504623836700321f2401788eb091611a49a2402f84620efc293856d0a8a112423f882b04b20c9418a85c706ce006c00b84f10f9205fc1bc85430a82311c266802f003210842a982ff0d4e1abc1a185e90b920a6c9a282670a7604841b785a10b3622bc107851f0e9220342fa867d16fe40f21b7c37906921a3c3cd917d0d210d0e21083670036005c27882ff0d5e1a9c192831506f20dbc1a18349058e1e6c13388150d1e1704348436f88420d9c00d801709e20bfc35786a7064a0de426980190f9216841b7853b058e0484145859b1dce053c81f436fa68a11a41b7859b16ae22fc209459b86f227544a2864b14490dbe35a85c110321cdc35c89d5145225144038a0e85ff0c9418a837906ce006c00c87c905fe17a41458bd306760d0c2d0836f0d6a169c2cd86b982521ae4543459b8b3628a436d831e8d732d5c09480a113211ad69978a2486871a3c1bc850306861e643ce88290e6e1ad4372864706021acc9678b2c8d6b2c2c4bc8a6f100e2b3217fc37905364d14133853b02420dbc3478691230a1e543cd8787102a16f417f859914e10bfe17f896b23862b3a348cb0914da1e24565468f86f234e449780b107be513c8d8879d0e46028454c87ad13c10f7e37286df17a90dbe1bc85a107be24bc5468b3f014205bc1b743df867a0de42d3868f132e26449e283de8d1f192c5478a830d622752325c0a1245e0dbc0b78b428b432b744b68adb15be298456086e101424e6a1efc615063d0c0649985a1152905fe2b684f902fe1a3c1ef81d1060111fe1df852706ea11fc325865584a6116223fc3bf08fd193601f8d1700e919261f98e708bc310d421989ca8a7f108c5c2899b084e24ba274c4e913910b560d190d8841b021482c408985aa14fa032d38304a2066410693110776011c41585530ad6019432485e10aba0474235801f0116022404384b906f2193c351864d20cd193e58c91df1389193650c8a7f156a21443398803093e36cc59c4649a62215ac10683bb1056173c339861f974217f65cf8a3f085225422fcc43b084e257a106c2510a4e20ac98883bb0462011c14f8299041a17c6045855c8bcf25f422d8441164d03f677090351bae3e9c7fa80330546052c06a80fc8bc308c494640fd81fa1c9c2ead1050ede309491345d393262514252899686770cec19b83391619166e3a78a0b0c3e29222bdc31d22fd15362a6887a8aef37d476183f51dc1153631f81a3177d152e93e874b001a21521bac3750bfa2e8a23fc25308fd0b564fd82d705a914fe5888b408a27432c34190cc858b08941624503926a48e455b44e199f64492218c6db086220a4270864710761acc9f044318db6204c41c8430849f144412744e99346129c4a844e39ea222d226fc6830be2166a26ec4710bc236d2264c4c9075a0eac6f144c9a1360edc6dd44c796622baa262c9e71cba0e8c6a444c3898635141ce8d4089870ecc1d18e58870f0c9c4c1402d8a960e1c1fb802c892310740eb8490895337a474883ed1d0d12664678953093a26ea092c1251b21115e0a6875c80bf00d49fa404b814e012a02dc05b00bd04d60fd813488ab270403f44139b4a408481c862d1d6d0fae7338b2687a7035c32a43a796da40ac24c8894800b00146d04397800a3a2a1b9c0050bcd0dbe00283d284fb001413e436d800a4462199c00523ed0c7e002873484bb00148fc425b800a1cf20e1c0050385)) (q (ReplayFast.packedGroup 6 0x3f607e82310fb236943be8027004a005c1ba83c308d217621bac0fd24124814118877d0fb236942fe860b0a4a17a42a9856d0a820dd43ef89d7143628d42ed81e70fa648f430a8a2c86eb11b41ba45db93ae28cc5178a1b146e079c2ed8d4b17f64d6a2fec3b30746407a2edcd35145e286c51b819108cd0dd63be80fd04621f646d28027004a005c2ec83c306ea1efa2ecc4d308de135c75b86bf029a3c042fe901f0c5a40ba20cc525099a11a426740fd81fa1df4118841907860dd44d087f4883308c46d287d908de3adc0a68425206103f6118877d004e009400b860b0fb21494780841904be4e7c282822f0116004c1c983c30bb2176c6d2846f099e29d475b90e1201a152c07e477d8a4a150c3be802704be18041ab44938c2e124a3dfcca3011650da3bec60b0a86007c43285850f0a14942b6866906d21f6411885530dae1efc3be47f5a02640d41fa8e330f7f022c65146d783b21cf44be845b0b4a02cc97a88410f7e24e440785c10dae135a3f4c4d709b21af49dc45619f46428c87785608fc70cbc12c47df84621f7a3aac6df06921e6c40a8d39221616944f7457f8876251a17bc0b105ee15fc3aa8794883f16b420f47df8c5236923eeca0d07460ecc00c901e8fb308c4a0b47d78f0a22ea389c0350e251f5630b87d28dc71b8c32387e909a91f4e6e38c5b185d1f4630a84928e231c443e883ef23323cd23e8ceb91b4e3cbc72d8f828f8f25544e384a51399148651e852114a50cfe6bd8db1067e363a3e0d2c10e961c5c72d8c9d1f1d14862d285208f7316947799194807f00fc741453b92fa116c45f853b0a051d6e4be89d108b6177e3ad85028a431b842e041a58a4206920b9cdc902e6177a3d2c32d23a5064e05e81928acf159c674465388a244a225ac6530f4905fe431817f10b612d21b7c63f06dd033e6b88e891ec63d7c0678ef68f63286c3c48a108f4f0fe483346698a4e0eeca24410b8f4e180c08586030332199c19a8ff08ccf19a433389068f4f180c62f47a59b560edc834478580260dd23c0d0150eff053c0aa8d5a81f30e8c07c885e8bab0a8c2ea8f028a97146c0a6854b25811df600994368ef3166c8eb44d18b3613423bac31d0b791d6e0f280a105991d567858e8104c51d4e5ad831d1535051e0a380ca84df26dc69392691d8d036606c826e82b7056c0fe473d92fa116c21781d8887f1cf421f844114a11cf64a8843d129d1cee0b7866306d91cd628d94088a1b1434546472792422472392c52318e11a162a18cb88a8f008c2a3467597320b5c5ac43279a7e1a1462e42e3864e2184139937d044e43a433a82e28e0f198c73547059d5a45222c2c2310b091c063078c808df7079405085c687c741247f5906307c6413a37bc11d065e105209ac7f7219e04d237ad19b0fba4642372c709241e098a368c6dd1e2a48b229ac5a70ed2205488d853527d5194619282731cc24ecc162804511a2194427b46b991c24ada2f7c63f0bdd1ad66a3911f1bbd1a9e124829e8d4b0c745db469b83ea07cc4cb46918b9a080a268c44309a10fde213875a82bb04fc83f413382660572039c62300e5080e101884287bf10d45c240ff89de03fa186c6750619017e37483de8087010c02f402b80560fda347cab112ce2ab488b87e50fb62a048d08aaa8cfb26b42274143838e050a338c6d113411976011867081ff13ec07f45e18bc245b2317c62f04a2095483a462f9c8a094c73b462b8ab20bec40780991e16474412c4329a012504a130d14104c218bc31583288a6f14dc3be464b8b4e1f7a2cac09f0b2a211a31dc445241118a60a68eb68beb408c31f90268b93147c28d90d28b8f16644dc45bd816207c4374944f1a721e542a98f0b112e08ca2cdc5a70e3a1c8c785881904ca170410c87c08a8b07c40f58a248a770cf421d85a7059a07c40f58a0f1452289c50f86630db2166430a8332859b169c21d80b105f603243918819059a17043708b808a6b08d443b451184b2201465c450d95620b5c4f044f18db2249225bc97d0a06116c4e88901127112ae2cc86db1941020604088ba892b2cd450882d1161d0c36121830c890f0bac95d447f88fe00d401d8d4688ff44446b9447d8026113a215c93903b210ac22d44678dbe18a44764461995e14342308f0088270724a3542c9997e0b2215dce491c8a144471585e911f6380c14c82671a7a05541db87d3006a21f492d8c590e961d243a282dd0a6a014438b87830ee201dc16d947303e20aec3bc918484471dbc88282a323ba003411143db8a4a15b21bec64526a1093e0a683b7049d0dbe1db88ca800f055432182a305b61dfc3c2876f0e2e001c27543538c824d4212dc25b0ed2098a184c9990f010bfe2de8725229109a615e8e651515069e018850f076a23fa0d2c51b203104de75b88af029a46646cf410188960402090c253202904260f880b30eaa46b205dcf5103f210547b481a4812747ec09b82ff0026042404980bb08da12da05dc3090526104412380bb0d4a0c243e586bd22420484049813705fe004c7864121823a0dba049c0bb09b204dc17f82470b0210441c988b101260d4c0ef8141090e0c2408e829505260dbc0e0410989b204dc2c0841101e20424049835303be121c1844109826e136417f803f00260dfc20886fb189e134c23e8393263a04240a691991b6d) (ReplayFast.packedGroup 6 0x182441584691016455479b83a30a3649f406b9056824b1ec451b4033824204ac30587850a4a15b42a081090fb20094010822f0462369409282c711c6071c8ed828d10c21f7c75b8851006640048058f1d0746152a095c1090c16009401081f9023a260c6928415105647d49329134824b04ac11887d9004a36943058021084217a42a9846f141a04940a9817917322d6c5ec85a715cd05e611880251b4a054c305802108de283426681090046108429285e90aa6127c0bc8b5508da133a0bcc7d30faa1acc5ec8b24825708c43ec80250c1600842f485530fbe049400c8a0c824b286c51a89ff11ae1f52090c60b0a4a15b42a084cd0212008c3ec8025004208c42f4855316c64e8441b88c9099e11b42348d25155e04843ef8a0d02f628d2090d3a1164e24e430484a30942183c8c441098c16009401085250fb204240908607099a15b434986f3106e1bf4192819c824304243ec81db0462182c11781212262154c09285d3025605e449c860f071a248a0bcc1090c161f64118822f024244c401284210bd2154c6d282951d6e05345118a2713fa185c371412b944a2df42528b76824b0094118860b045e048489883bf00261f64095845b024904ae01281090fb2076c118860b045e048489883bf00260c5421085531a72140c092c251202904860848315004a108430587d90aa60e9c99f81db1a7227c2084c295065e094412982310c1608bc0959131062a009421087d90aa604941df844506f20484075845b12fa076445f83cb06620c940848374824b0944129819904621494305812b05161f6401280210bd2133434984cf0dfa11a43c085db1e7e2c743ae81248257009400c828b045e08c440d8331064a0cbc30587d90aa614ec1288231024102d684184ec804b183c0cc80248057070c3b58264804b060405a828b004a08bc118829504a23304205860b016a00ac3ec8325025605e42a9853a825702d40158181052a1f643058231045e44c4095828b004a154c1288359039e07441a285c306d21b5a015c17904be02d414a8181004a0bd40e7836b005648a4192818a86d708c4305822f22620dac23485dd07850dae30581cf091a19a423942f58aa617a43ec860b02f208c4117825f2262369405a82951d6e053417a818105160094128835999820d64488834506fe121460a4345918e0f0a17ac8731102224c249887884e33dfc81e8e5b1e4d097e1188da50302004c12f814d1d6e11bc784425f816a09240bc860b05161f642f4825f14ae278c52d8a27120a1e5c41082f5149e32b43838a1684bf02d4118817905160c5411787d90bd2154c12f86e104e2191c416879f068a28a42cc843084e3184c163874e84bf278452387d11449060605a860b052a14942b685430462181c117828b099a2f4c0bc83150fb20de40c08b2708b6179c4be85031cce0c242de8469144e133c24d8a1e8303182c292856d0a861f6411885e90aa61f7c6d285fd146a286c0bdc7d513fd05e619780b4823706640bc40b5823605ec11780b5004a182c3ec82310a4a060412f8271293604744864271a412008c1c983c306f622a41848a7b026e09c445c425f82f6482408d87d904be0e7c52a894f0f0a10ec1b5439f8046046c0c083cd04be05ec904860b0fb221b4011811b079a182c3ec8553073e0e3452d43cd8c1614941e683c3099a4ddc4b48490879b150c1bb856c873f125c525838d8b3228ea12fc11b030205ec904860b0fb2294499f860b0fb2295c2509489146506060bd9209023602d404c860b0fb2154c3c28181084a097c1e18369071a294452c8a3f12a202cc0f990fc871b0e3451e894f1c7614821c6c38d12aa25242d28841036633e21c6c42d14860dae2cc908f1bae4a7c7b0425f8c161f6429285530ada150c7338a33145628c42168946830305ec90482310302439408e83088303046c0bd9209016a008c0128231078622a42e7830882f705ec08d80b50046009430587d9046214943c2822f0c0206044e283570a86399c5938f770ca20114417871083031f6405a811b03020de4305817b045e1e1404c8553099a097c7ab836b10a20b8455a8a7f05ae0dd616685a086d70e4c01291af0e21097e1bc845b12fa0b342814181849602d20bdc0b50496182c08d817b016a0f0c292856d1cce1f6411885e91e3607041c692c70bb61f7c022828d030105ee118860b0a4a150c2b680131e12046e08d80250c1611a43348023016a011c46e80990fb2154c904933f10da076c16689f0823702d40238025015102d63eb846f08d21e141188259035a1ae407e8a770462009c05a40fd9fda398c40540b58c161f6411889d10b0a08bc3f4811a804f2d5c18483f316fd00960128027016a18044e240b586d61df43ec8025078611a4237839301fa182c11885250aa613e412f822f06ea183c05a82a102f50dd61848919176105ee2128560816b009c0ec842b1272116c28185a506120f642dc80b513a21ee40bd83cb079a23541cf436b8fb203f430582310aa64814904822f0fd21d6a012c0fd0fb21df40138025002e182c11885250aa608bc9bb8f0107d6481490483750832399c23784d909ae1fa40f086bb0dae1cf40ec845b06d60c24a028a4b10a21d5450f44198c160fac11780fd0fb208c43f48b2687d7182c3ec883706eb03f43ec877d004e182c912841907d5))) (q (q (ReplayFast.packedGroup 6 0x2c9c1e6839e878723bc11b83d10786227c18e82cf0b7a4fc21e8ccff15cd0f3611b83c3113e23bc8d993f08787040c593439f91ea237a11bcad116b22c9c0818b2711de2a0c1cf8b35064a08dc9178b16873f332459388ef162a2d6c30b86e10b4e0e7c541816f0552198c5ae82cf283d0aa6058820b06da1db41548708846f2d6c0cc8b590dc223bc1678741150608dc568439f83ca07c4541437ba7260ebc68643758fc236fc1d08dd486cf10841b3920506bd0dae21f8b9486cf004c26084210a560d7c1b38049279a524c400846909b2135c0e381c90d7a106c247853e86cf14ac009836686bf004c4d04359856a459a1a2c03d04a60a5a1a1cedd21923d748628fed07a50cfe28f8734865305bc0e142d3966a2d1c1698b0e85eb34c41aa42c7865a243a161c59f0c190a8e18e832884e30bac493425f9ece38341fa8f4484470b4455f4213825e3dba0eed101248617da0ecc01900d1073e5028627004249420d4c00702f6004c35141a5802636ac79a803503520694834906b07264aa43a287710156073c241846f1de9073e6d5803509ce15546d791c083533cd41c98dab034a41a401a81a9090611bc7f341a98a7208b47c340ab8a1e02ac33c41a5834a08c480241a59b560eec82a8055072600848368c871e6906760bd80072116004c23781808317013c93741818a26419a0bdc0072116036e06d817b183e08ca0bdc0db08de00f423590670462144c0bd8fa91f4a3e842e585ed104a1d3477b92a91af905ee237803d20ce144c237823108d600f4167817b1ec63d7c7ad8d7106de172c3ac417b8b921a8c0bd8053006a444c3a2877121920edc0d48479088e269c37085a705ee2d720bdcdd91baa37442e585ee81b708b4237817b165e11ac4298728800f001c845846f045a036c11785d682f711bc117865881b711ac237828901b5054e30e84ba81b743345b58f5c800f422c7d1846f000e036c129828f0512054c8698f63206e3fec151846b08aa431a0a9c28f0bae0a2454f81530302172c2e6817a8303175c94041539e46054c78b417b88d63fba06dd0c9000f0a3c14a828900ca154c06d80070cd218d4235847f0302062c7918ef71e2e3d6c0aa817a8317147c5af90ea8303368c6be8d951ae224ac6e84007800e368c6be8d951b7e35c46a282a3007601643b987ee800f0604883818b1e463bdc78b8d8d000d062e28f90eb0e961c5c0c58f7d09da3e5a0c5c51f21d61d243c1880d0e961c5c0c5815509da32dc7f4418b8a3e49e47e741818c863df46d185fd203e3c8c88387ef0a3e1d0c62c8575264d036e2a990371bb23ea47fd91070546036c31a86692152077427640db82aa036c2ea417b8546190c43388c505b505e62b9887481b7036c23590c682a7088c40e9278827f338465c413782aa0b6a095c58d013222ea03ec07d241a4c52084c4d70826136207cd03101cf38d41f9903c81af135c26c86bd270902d61f68f58812738547c083f51ef501a680a8013202a382c446857d049a11241ff840700d22eac22786ef0812066425688330cda008427d822f04a64b642f191311b6901a60348e35204240ec7da8f271b4a084c9584069911a382c6cf9017089201a43da874d25523c7a034c3ff080e4ac480740378a2a1b3443e4033887625f2012c8ef0142227c541402392c2113a010c2310c1608bc01b80250066004c1c98021004611b40348da51d6e05341384069877e010c1c991991b6e055407c4023846214943058069004a00cc08480230042133c245848d0d7a1b1436581cf038e075c09f809308960f4420f83d5256e3354161829680d300dc0128033077e004c1c981090fb2182c0108421045e08c42f48553016a0de406b83a7267e21b4307806901ce36940d28bd918b21acc7bc87d32311039e0738035253e03e63e087131f25039e8a291991b4e36c46bd918905a61ef2034c037004a00cc1df83930c160084117855300d2053c0aa914523320cfc1468d5280d300dc0128033077e004c1c9860b004208bc11885531b4a069496b806921d646643a18f7b1696403a06bc033004a02d41df801302121f64305822f0462154c06b828d1036183c073824b1cf2457c29d8f0c81cf11141a140d7804a00cc1df8473088a004c0848231052e03b485c8343004a00cc1df803700860e4c3058021045e092c8cc820f10961d0c3a582a1220a1c5c06b8f9109d601646d840d780660e4c01b9199004a0efc11782311b4a3dec09b8712816b009401983bf021202d40fc811d121a105407340b58066004c08487d9004a182c21082310aa60e9c99f86e910da27c43b28e81024100de07c803701ae009401983bf002608c405a8e792639048637480b10ef102d63028155202900de30780f90066159406b8025077e004c1c9810900461f6430580210a4a0a3401b8601016a0d5c1868850806f035c305802500660efc010822f046211b401b40f9823a035a01bcda51e3e3bb47908f25006e03e206bc2311e4e009401983bf00260e4c1178f451ae602fc06b87ab06be14647b340d7817e1c642758ef8816b3cbc7988f3b1ad200dc28c80b506bd00ce30587d90aa60484095803301ae116c4e8860f0bbe25f206bc1210256182c3c285250ada150408487d9004a0084117823122620b1c471830104ce071c8ed828d10c20fe475e8727024a) (ReplayFast.packedGroup 6 0xf0202ec08100b909a621b8762848f052c93e421da41209fa017c5991449007610e8411143600bc8b889d5048e28a44a280a10f96135c0e39363060e00741348a270c4a01e430192f3080e3d0c128801901d509a631a826907b64b72134c55705aa39c413f8407272900be10e84110dde28a401789d5048f251491789ea805f286c3788a270aae1bbc51492090b320f5c86c802f1bbe0eb484b421d8b02288450e821d0dde1bc45148a2706a218fc258421da2e227541238a29128a28742178581144202cc330821c848f091c224920480570cf415582ad0055096e73282bd05ee09a20d9c42307be01ca0b2c1fb081205920cac46f068902060d98081007a096c32c85230026113c0ca88e484b706cc1af8255032a004c2278253049a3384040803d0a22175c01e858d0466038c10c825b00e506ce23e81b288f3246c322864321b506ce040803d0b3a167c0d986ed08f106ce00989a1032a422c0d986851cce41ea0d9c01313420654040803d0b1a175c11980e3043206cc12dc9a51412328457341958a56020401e80130ca9020601e852900262684227860b0102385c34c825504b61f240ca425b8102004c22789a10042422c12d85b120f50206009844f0a52095404082530c1614a412a8013089e268401e87c90d9e06567f68163013904560ca81b90229125e0fe942b03bd124e010823287e32c644ee83428397072c75b423b867a02c411d432787e20c9c1f98dba87e30c9c1f88c5c89234aa48f080aa85ef07c44b140bf8b4e0bda021c35706861a842c5403f817e010c01f43df87be109c4cd43d98892108c845419983320f620a9c19902a512360cc89108917066433342e383320b8a242c1990ca10b260cc82c888ff0664270447983322272239c1990c9d00b60cc802c88cf066453d446183321b4a047c199011d117e0cc89c488ab066446844538332133a223c19908bd10fe0cc895a8863066425c442d83323c0205bc199016d10ae0cc8b2a884b06644b4441b8332335220cc199097d104e0cc8fd0803b066400e440b833219921d4c199075110260cc859687d706649b24395833214221c3c1990a090d5e0cc8452868706641ab4329873a3552189c14d1a6d0c3e2db864883df4f0456d40ff86720ca2062c0c515f1039e07380ff052240c207fc0e7206211a4118846f068603be6e9814d1db9039e296846908de0e54a36819906ce039c1188291050e26842e7836301de03fc88e8c71035a44742e78199070e04ec0f783130d8e4adc6f741ef828a44740d6830f03aa07ba1cac3950522094c073439586ce0e521ecc37708c10e5623781ad072a11a4073823107b203f404e83e7878e13d42e743d98d7209621cac36701ce135c35e846909b2071c24786bf03920e5430f841b256e0a441b38258870f390c1f9836720e1082631f8036834b0d740d2419b8cda1c020abc947093e2672062c021149901ce0ab8b5900e62e445cd80c5035e2a62062cb591736066c4d180c517260c5430c419b818a2e4c4d18b590412066c1a4c439101108260628b93134618645ac419b859e2d640cc8319168a05f43678d010ca24cf20abcb59018a26845c9917f062a113c4d18e311532028473482552879031e30182c6818b03145cd86ef09ae066c5ac80c715322e640628b9b09b64eb43ab879d0e4610844d180a123ae2b92062cb59018e2a640f380731722031418e919b1466119c3ce85e90f264f6408b8c40818f268c0cd8b9916b2040c51981ed275a30bc3ce87930e461e6439791fd173601cc5c8849f171245c490486bd0842082448580c7037206f404c815701e24c24329848e8413040c519814d16b247f45cd81f9023a13f41978b4506323af20d7c1e717061bd418e83ed2395066e927914714662d640cd80c51735066e30186f113462d64a498421228e493c54c80730142066c167803d0d460c54749879d1995066e3018a3924a620f400c86211b6901ce0cc819b035e2e6c33586ef041237cc8fd8603240a00f40e28659089201cc392420983364e0c519858107ce2e220d7d383033616045c481af249e0f9c51941afa70628cc0628b5883372d644d18b9308721bac0cd8315035e2e6c57183190e722d1433b838726fa2b9404c933d221906be0cd8315172619ac0d78b99094a4e0c519419b934618645c940c5953203140f686df0cf62b8c1a4879d0f66268a062c1ed0dbe19ec57183490f3a1cdc54c83d904122e4c956819b0372053c0a680c5134508261ec867b04122ed21f3c49f17310f660f686df0cf62b8c1a4879d0f262a641ec8b9107ce46421ecc9a10413108410494931731082624f8581171106ce2cf801304a6095401e820908b24e0c01e93ad00d103960728013007a16342d38ca10e1e26344a381b3179a2eeca07897f14e6152451c89850632269a072c013007a1ba436d86e116ba03945ad43d59c7216dc71b43d3824e186c0d085d1056d049609289d687a30a8495743cd8212187a05dc44501750f0e4c791e8834b06740d2439f876e053469d42d38142019a12dc2530a8d08de19e825a83ff268447a81ff05ae28cc47a81ff05ae15fa0ffc9a511ea28d421d8674821b026429a4025846e2c9c1cf810d113e23bc01293f111be24041e84025964e0e7c0868025046e227c47793f1266e4fbc16983d103fe1e921cfcb170786)) (q (ReplayFast.packedGroup 6 0x38fa15bcbcf14ad0ab621389b2827304e409e84671dfd0aae42b896c855307cc382401d9436126c00e8a1e854f263404b8a830b3240a2152c5a522150986238843b080501f60b786db088601f2105c3111bad07a656e84a513d507360a3844e837b32241d441b98b1614bc1a14157928a06f44aa8157127a07340f48951129e16ec3f8879f086e082c4048bbd03720b3c25b82611285082e4a881cd129e10dc0ab893d03d223c449f41b9837a25540ab893d039a07a44a8894f0b761f9c39987e50fb602040dc894d07ae180c163831512863ccc95a41cd828e25540dec1b9129a055c49e81af128906e60ba895502ae24f44a2919b0f2e20843ca8f0b0f3a1cdc3cc877b063a0de44a886db127e169c0e689431e820c943bb891f046a25041338263037206f42cc868d032e1a2c2f480f10d5a0a7c16782b6839b05d44aa8157127a25148cd879710420c74549895082eb051c091415782ae38c44aa415782ea253c4a88437128a055c08e860b10120b3c6724175828e2554927815792a216644a986db023a055c4a78175039a10dc86f4157865e04744a88599128a07e420a81b109fa25344a1918d129218ec0ab41cd92a216644a2894f03b605d421b82690fe20d5418c879f0bd2250c658827312fa1ffa0d8c70d03f21184932920906fe0e14224417592a2253c0ed85ba81e71ba4424944e80fb01f4079817481eb449401081b080fb445c3f3873303e601f407a835a8357198c0b7833903560ab415381c30f1506ae3318339041606ac3c682a5249506ae0f2873a828f183c0a341a1898a0626242830082d323a423a4147a40a4b743778331002611240a392d91e86221c49b816882db14344ea9263139d05a63e584dd038e0e0a0a3c59f002600f4198845880230044795409f828e2e0404f8b790d36265c5be85bb0fd620542ac8adc828f027c091c081287d027e4cb8b7d013e2d0437b8a8f0df62e0433583310e01032e00984452195027e5be809f1702062433b899715ba169c058922f0ab22a3c4078f0b04c608d49ed409f8cee1bbc196860f0d3d00ae22d85a712fa02c419e802b013e05f4065871d0e463c2c40c82650b8206841558639163d032e4be81eb0162116c3d680250026066c315402b83d6169c058833d00562c7c06586390b82206439181470385032e0f581cd06da1c8c0a3402b8b4e02c419e802b0551027e71889d106f2116c4be80b102d205bc0449249046a446c3b58723117e0322002c9d106f2116c2d3897d01620cf41678775144e27f4441887f0356185c002816d066643ec3b4858f0192032c04f81228357116c2d3897d067a289c4fe86170551066e281897d066205f422d832f245e27420bec923140e4f52090c45b0a06169c4be80b1067a00942f3819b23fa07e40be8263024208d40f581f12476248c51389fd005e197c36c8617066505f62d380b10ed63c2c391880f0f5a482c2ac8a5a824305f42f3832508b6140c4be82cf0356026409082fb1245048604c8120833727441bc85e7064a116c28185a712fa02c445f922f01921c743918f0b1032098c11a84cf04b216349f5819b1245133e4be85030162116c2f38379117e032438e8f0b04ca08644e8922f064a0b3c090849304aa2cdc49144bf9dbe0944324447196ca10a44ca40338066116a188c01301024814040825328da524c26c920909ae071435d824d06221e9a1cbd29108e109f6132870926cd095e0188053227a0dba0bfd24b06b6099c9ab41299b4a0e8c80e410d88fe501204bc09701fe505c51b409795d22d744d38073059e0d1c3ce872301fe28dc0818a9d0bc2025a07fc0ff028a05fc5cb8f131156443a07fc0ff05d6269c0398b5d068e1e643bd81eb173a04345948127261e44b457489a700e60d1c3ca86e9066e169c0589231072e095c11a827d0cbe05a49e58b48821b0b7c07fc17f172e269c0398b5d068e1e743cd872301fe04a4574898b021a475a094ca9d134e01cc5ae83470f3a1c8c05085e123ae2ba207fc9a700e62d741a387951e161e740f5832f064a2a745a48ae90162099407f8219024e04a4594913117190f0616f913082ff2d741e08a37097e0b3c8878155078201cc4d3844309a605fc4d38073226208643258ae883271cdc0b7819301fd1306305829e8783269c039844307820b3c54443c1a38e01cc37389a7088607cc48a891316ba45fc18a882f07822ba225fc073134e110c5444427880a109c4e544bb9aea16dc6bb44b980a6240a256c4d91352135a24cc6ab17a1122e522838686af0d5c2c58342876b07e490f402f805e28a211ec0b1015a08f2055c5b7076a02aa1f8c16f16750e861d083f121551216050849888fb000403a43a7874e21b40ee884d13e1108e69b83ed1add0e861db83a11b8110261db8d7687e30e8c6ee43eb878a043c03943df84b6471c0ed42ff884a0faa008cf291e5a3c840088f24847716b42c5416b8ac6188c32d4123816205bc0b586e4816702cc8a1409b8aae01b417f407da22e1f9c41087330fca1e1c3f884430dba0ce4702924b02de2eb43318b5301361a242e681230476095c057807c87b70cc41ebc3d70c0600f435143d78c061bb4245869e817f1ba405f43c18e4213521afc32507e1055e46781568233029c08c42e385ce0b8a1a8c03d04b10c1e16f848482ef0c6c0bb42f78636) (q (ReplayFast.packedGroup 6 0x1654152410b80da2c0a063c0af160901b60ba80ae80b3050403684d30102042c063801b00b210f40b0897b0af6255a0b0c06d03ea006c02c843d28de1fc43cf810b068e1b0c0b08a5d05a20bb44e7416182161b0c00d806d09a6020406391b3157e0b4417689f8821701b41ed807c80b301b41388635003625bc0858a6323660162085c27100da042c03e816113da006c4b7844310120b441718ab882670bac378816b0ace0d7c0e291fa80db01b4099816d12e905be4b8858112e505b600d827112de10cc0b6924f12ad05b62cc81e7054504ce036801b238604cc535814185d60662099c01b00da470c21d81f10b320f6c927914700ca121c455855314ba0b44897406d84e20f6c00d813312f62c1404b81f1230a451c220879d13f21c8c0369149249e29c2099c31507ae2c1418a83d7228e27e49278271062a0f5c04b897b00da006c2208a7101420c5c60180090d86088a088c16f1541006e00d81751611006e00d8a6d065e4e0c4fa801b14da04449278b07023a06c40b641119602006c536867b00fa0cac09980ac80374e0c4fa897702222aec168801b06922c0200dc141270627d40888abb05a24d043ca812712ee07c419b82eb160e129c039801b02db127c57b401b92ee16042088afd15de05c400d4141a70627d40a084a7093a2c1c3438af682834e0c4fa811115760b449a0879d024e0c744bb81f100e636940098977029a0ca40c98acb064a07042378bc082230c744bb81110da22c02088d19b0f3a0c744bb8111160e0b9c31388a300e610d43d94111a70627d416b849f15ee16040a08631091e1bfc57e407d815e002403e8adf022229c40b6807d15be2c244bd918103761e72088cb0912f6110c647407d815e0024088807d12ee29b421c881680fb0af40048663033a110c0d288b3116e298418d807d262e27ac3f287e705de1e1c399882102fe17a489141a58cc606920cec2bd0012198c4ac826882230024331819d12ee25b408881a5863209a20cec0af0012067456d831908721e841678198833b07cc0048663015e09a40b6c31502670bac2ad40af815e04ca004c009159a05d40578ac902da297c08189e9159625ac56084a7158630445628411093e2b1a0b6c96b159605d456791c31581002600483db159d0026565816d159225ac175800914be0666197855a82db051c567816d249e297a0b6cac11596470c4b54133815a2c2a098c1470102480a00bc017003e09043e74115822a02bc174941c822b183c057c0ad094a4e0c4fc40ad815a02bc088c1f512d902be05689770b761fc43cf80af12ae02b48cd896c815f02b44bc89770b761fc43cf87e71042166436e832f12da0b944b580af28b2055c0fb8111289a04c40998297014e23ca057c96d059e0d2a056c0ad020602bc56e8b07088607cc26989f7094627c45738cf910122604a148502815f02bc08a84a513e9045605781e9088607cc2cc838d1012190417a40af820602b60568a6f094a4e0c4e740ad887215ec56d800988721b74154922d001202bc05680a1245604540f991d50fce1eec2cc838d08020bd41fe83fb07561abc2d188c30f461eac28e870b0f8a1c642f583cf00ea127c9a484ae811b299c2088a6480cb27e48e189ce80b30d6c57340198462505c29380190ad60164128831504620eec1df8553065e019404683091cd203e60ab80a101bf0de44ea894b13c10236118852700320efc1dd80590ad609441178065072602340cd83c10fd2403205bc02702ad024651389e314b61e2450b408d9b4a3adc19481570186386c3268e0080cb0d7400380650ce60f32032c049201a06642e74059803215ac118801900260efc293855300ca0084117856504b20a7c14c804901c201640e881c9219e023405b835f19d6024489885ab034a1af406f900c81230a7c14c80e10092004c67585ab0d7a00a406f83df023a29fc0ea8a7d10064b4a02cc52700320eec0328565002609641188021053e0a640b68095077e091422f936b0122106498f824508a6090414c827713563ac414c829f00260d7408e86a3092e01640ce817d01f105b607080491ea6142c0b4c0e906be33aa032c02100c904f62fc896508522a8a02cc67328da187a00cc02100b204f400c9492827b307c118806521c20a7c192805902da05a432b8c1f0c6a08bc15088912262075c09e92870032363420e90e50612374c10787490f060b6c3ee416d846201640b6835b87b6025a0b6cc1f02c60d6c194867b0536099c0b6829e86b7307c14d8267053e058c03980591b4a0f6c6728325012e04940a782530b32357a0b6cce5064a049202cc22f183e19a41188163053e0a6c133825121c23394192833102da0494457820f0e8644141948da5004a053c1508d4f00b23552194c1550c5105b600c816d07660e8c60f8231053e0944870836d041e1d2c395866902c6407c765899906b505b63348231183e0a7c128837f19ca058c2a98da500320ca40a78157014205b2194c3291ab10db6334836c86ff0064261436d803236321adc157003231ec734402b80e6166404b400580560012094c129074638bc1f69024820b04140b14237951e2b745be8b75132e05c405885a7046d0ab620282ac86ab051c04b4339880e03aa188d0dd171642d20cbc68f169a065c39887330fb61f9c8c891d517950b1e82e905307da) (ReplayFast.packedGroup 6 0x7f404080d301a208bc03e802300d20964086827b0486090422f88370836417c02e410d851a03840348ca519d61c5462388e707264d1c8cc83bd0ce2422a069c07d00460a34070865701a61bc409988a481a701f4011828d01a208bc0698115021a157208ac08102ce08443a4880d0e961c5c03483d70c6a329409185c51b5a1edc2f98f8d0ec24142069c023010203442b1806907ae159c12c80e919e60d7c0918abc81a308cc03e8023051a0acc108874b0e2e4abc10c80090cb2043c1e283eb004a169c6d2803504fa1d9c785877b0f2a03440a292cb193a0d1c2fa8b5a81a300941bc93ed0d6d008e068807d00d209dc0108ced0aa6008c0a381cf01a6004c09f40d3826a0de40a3800901a62ad408a8099021504560a38a7f05c2002412c82351cd9034e0b382110e921e0c15080091b5a045404c804528ea0f8c801842102aa0b6406981568047008498f8081004233b411781fd0272011401186a30245008e04088ad28ea075c1f18023089e112c2b483868273020467682590e2a2af409180290d3a0b2c0eb80810046381a091c85114fa2864251856b105d045612c87151579034603e828d00fa0024068813506f2051c32c8233057e0a840348ced024602640228255018e022c08581151b5a4e940aa81c0824733b409a8379028e1964119821902461634009808d1b5a4e9449882bb015a030c4d24123844a14bc12c843f020b091420d40d18012020412d80d1028a14bc32c8233057e089411382a100d233b413b843f020a091412c809901160454085869d06ad045615982110e921e0c49882db200503460fe80810a5e08cc15f822500fa01a421f841b10b22dca03ec069053e008403e8493255e043c1e28163053e183c0919199012e03445fd407d80d20a7c010860f00d20a7c24982c1057e09d41398009022a28140b1812300fa21448cc80d0824736b475e906f274a325c0e0411582c6099c0fe8115078a0f24225840f06ee10340ef92bb226a1bcc23286d4822b058c22789a101c60c24092411183fa2162085ca7f156a0b8409d80b280d30a24145806881a7017c8d840d19d6636940a78d52818f0b041ca406984a201a2059c0b101921b842cd406f87ea394a034c28300de32ec034406f80d2004c0348393007e059c875874b0e561c5c0638eb310e201d4059822f00dd02ce0008e9480df3acc0b3803f21d61d2c38b839300ea1d24406872b00de000405940cb864e3172063c03f02ce43ac3a5872b02c6369469f8d53029e31ec0ab406f807e426c2a58ec680d3094c034919904a601a40399097117616641aa844e80d301a459188bb0892101c58e4069818e00fc0b390eb0e921e0c3a5872b0e8618dc03486b501d60ae445d839b0296091c3538449110a01bc07d80d301a2101c0f280a104ba42b411e8e22818f3b146db9097007e059c87587490f061d2c39587430c6e22ec210806902961a9c442824700de03ec06980d103ca028412e823d1c4102ce77381cb006d02be22789a102f502261bc88bf02fa274404485c708b502b60398d4b179a32844c6409b82723f34165408d905e01f655a82e114fe1ac4428407984b21c54075406d824201a2002c45b02fa02244be86db0cc616f400240659f263e0c7ba8f95109e3dc202ccda501860f5200dc42107cd002600d8009270627aa004c01b00122b444b68adb00b2051c56f8065055607ac21d81ef019602cc5694009803625b456d8059028e0194530800915ba10ec0f7809a80cb006c02c814703de019408e86cf04aa3b92004c27100362b4402c914713d6002424e8ad48013006c4b680590de2051c56d8adf0c4a524c92787cb089229840e386fb00f2002420686d505d611fa032c01b15b601640a38adf270627ac0328add094e2b44036807d15aa16042088ad716422b4a03ec01b270627ac032849f15b901b600d938313d6019456e806d093e2b52036c01b270627ac0328add094e2b4402c814715be2b6c2c0841115ae12c4569406581e2016417588ab0c164aec02b829b003211dc9a2405980360164032831512da2b6c373806d015e0cd41968a6102220022036c05900ca0f6c192807c80cb016403280ad05d601b400d89eb0946249c568406d80b2019405682ef0c164c7a032c01b02ea2b7a02ccad900370164032806d05d2006ca0f80c68037019402c810b00da04544ba801b011a470c535408d820601b6032808d00b201b44f94065811a006c0a3938302ae27e40f88065139e07e408e86f709fa0024509859906324732032c08d2706055c0a3801b031a0192046c08d0246051c4bd801b00b22c2c2538ae918222bcc208849f15f5048e02c808d0246031a046c05900da02344ba801b02164eac3cd88150f2e208416b81ed0876166489785bf0d5e18fc0c3408d803605848e1816d003607b402c808d094e29bc08e832f076a166489f8008811b006c0b081ed00b202345378ae70d9e18ec04c80b315e1023600d816127561e5c410816b0036298c608849f011905b60b0816f02da05c42c086f7093e299a0b8c01b094e29a4570863b18222bb20b7c01b238605820b6c05914de1bdc57f416180b225e416b801b10de1e5c410816102da06bc4ab416d803605ae0fc811d09fa1664172800882c3127c0b741418dd2513c3cd88150f3a1f0c39181f1085e09ac5b092f521c6))))) (q (q (q (ReplayFast.packedGroup 6 0x8e73a91871c39007e128803d00320a4419f828f045a003c87082150e861d24406801f004618cc03e8d7f1bca0e3c2e682030b26217203ec00f0c662fd46f04023801e379c6f18bf51b35007e1488019007a0a3c87082150e8a1dc43a587170e56003c0118095051e0a44116803d011e093c00f40238522006401e828f21c208543a58717067e08b400780231ce20e3c01c836900aa01f47738c390cdd01f63a5872b0e8601f44228e9880fb173410185730b2609244478ea280470a4400c803d051e438410a87450ee21d24406874b0e2e1d0c2ba833f045a008c1f983ed00fa3b9c25c8fa91f3e15c40388f9c80fb003c5fa803880470a44147822d011a0a3c148807d045a04bc011407d801e01f47fd40959ffa2114774408f9f5e12e4773408d9dce12e470f407d801e093c6f6407ba55e0f14012405f87720bf202dc5350011008e1b78dea803f0dbc74d4017904e4302007c023003e092c023800f05be0ba41168287050a01f400b805b014a11d410680ed0bca3d4c41f815d2171016e0118361003209fc5e8808708ea4a444699405240e1b1c223401780fa008c10f84f300b61aac24c91e3002e0a0202dc07d004600f400c8287067e08443a48791050a002402d818d08ea4a4417883b5089e26840c08097064212d202dc02300fa092c10f84f3007a0064143833f04221d0c31b828504fe0de45e891e300f60a0441f82f108ea114402d805f00e6025c315870280bf361c1db81a31f91016e11f88271db2430c6e6824f218100b602f834a803f01f40078351046a00f4011828705be0ba4175822d050a002400f92dd08ea1b3c94888d30482090c046805b19820d8417f802d26d5016e224805a811b006482f85af1faa0d947a6405b81fa0274256867303660da40c08c21154d007e01e8023050e0a14004807d0e2a162404a827b04f24b743678379003e33041b08f53011e03740b48381082605742228014803f1b3c1bc8287050a11d401e92dd059e00240118019256e037422e801f034201cc04b85a700b610842cc862b281e263202dc1091342060200fc03d253a007c03980970d9206042db880b1529007e00f8fed0601007e219843509d100560ee886d0c564cfa007c00900fa008c00c82330432003c2c68081028e0d9c295801328ca270c00a8ce110021204a0b8c45045611a41bc827310a602343a380ac801f008c00c823300fa007c007828d00b6033412584cb04fe006411983dd1b4a00d410787430c6e0024a0b80d105e22f44951807b045613bc29887c9072603847db81851f71038611f8827205903461bc809901f5033601180190466016c957800f051a038400f807d04b203a406882590482369423581311782106c114835f06c2025c35c812880b7008c00c800f051a0f74024801f0466002403e8273044a0b0415f80cd00b60264265885903c203ee098810b200d016e00c83dd04b204fc02d88bc813f027c11b405ba82e04740fe400f803e01f40118da506523adc14f8035041e1d2c38b872b00b6011c6b38393001d016e75b8da5006a083c3a5872b1a3603ea00fc023003208cc004807d022a044409a801f0996016c9c1810d828e116c4be83790c5605f202dc09900124e0c086401f804601f408a8111051a04d400f8049003208cc12c8305048223e4114805b06be047400f812303f60d84090401f803208cc65284fb0a0208ac00f91f1099646ba09ac023003201f408a8111051a0124119800904ce09cc11282c1057e033409c8147026a04fc04c84cb06f2042c6d6893102aa024209fc135028e0064119800904b21c5412288bd087e07e4235836110a602346d6906f126212241634139809200641198225019a04e4265812310b104e60248019046608940668259117a0474091d38303f9044601180190466044410c800902c625f422d85a70e123c2c407829f0c1e15640be411180460a7c2968163003208cc0048273044a0b0415f843f0222051c2308379024602640238d6702160e4c6d6906f192e3af2091c29f08d2058c004825921c21c54122820f09ee1d2c1b18717011a214c6d684ed058d0446011801904660afc14f852d087e0b04112827502c6048c02384670222031a091c29f04b2160c2c386d50c1e1bca08ac02301a7006495d40d1994a33ac27d92a680fb0a0c1458289064a0cc4197807d02c6008c00c865904ce369475b814d00d901f6141828902c60cbc19883250046006414582670efe01f2044c14f1ab501f632c806d88f20242034c5e70009012e6d6919920a2057c7c1402380460a14143847a8047008c08e8069053e0084137874b0e2e124c011804b00fa022413a822500da119c2268080811300fc957810f078a00946d291991d663274807407d80d21302036c0690046012c14f84930582184415f8395087e02945b9402380fa0a34034931f0045017664e8c591f1d008e068855300fa008c146800906f2034c02e806d0132092c12a816704221d0c31b839705e204540a3897d059a116a036c05d01a6034403e802300d2022413d81230486117c0364123828e144467082588113051c1468069194a13ec623851100261c5404490f080bb034c03e8023051a0024040816704221d0c31b805d0132092c1cb82f1021a04566d2929f1f66209c73c9010821b22e44be893908b602c437384d080bb) (ReplayFast.packedGroup 6 0x51ca00bc2510aed000e0018017007a377a00fd28b122d000e11880032332000c00b803d075e4362001c03d0006005c6dd8035001e3f94118822d189e426c7c990eb00a61d0c3a587450c6e44143b787170ee24a6c11082b1055e2ccc00f82510496413c7e092f1210e17c44818ec8803f422c84d8c4f1b7600d466c800f1fca395401f881f1cde33bc2d386e10b7e030405e83331032174406c81c2802f008c0258017051e007c6d6807f0e860a4c12583e90be201f2025c017051e007c6d6807f0e860a4c001800f1b1e36f40bc8d830496008e011801f802e007c02585f1046221ac0d1404b846208b400f803525821d0c00b8293000600f41fa834d006a146c0078201154a38a470e8e75075e14e42e68c93103d007e118801f084200d496087450ee21d0c3b791050c6e005c149828f0a36000c16f82e9007a0b3c007804f0132011408e83791cf2074c054822d0496484478780650676002494d83b7103e39bc6778e5b0b6616d405880c90e3e1c743bd8f0b07a64c3c02587cd04c5013e01e8003003e00fc00781b7002e0a3c01a92c10e864414149851b059e08041168aa521da1a8c84c81790d06173424886950b2215547c887f3044233bc9188908807f0e4c1ec83390731007e11880170526003c00f8003211600d496087450ee21d0c3b78637051e00f4116824b00de154200fc231002e0a3c001908b006a4b043a28771052600f41f986f91a8602aa00bc003002e007c118803f23320fa46e583930892101c087403f803e005c1f78dd2803f000c6db80178006005c01f8231003e068c8cc839318360dea01fc231002e007c1f790c8803f21ac00bc231003e000c28d800f029a005c4458fe2802f0ba400f814d02ae000c01f92c10e961c5c28d8903049e013c028805300ce0ba40f1801f002e0264001803f25821d143b887430ede18dc1168f95190a0a447c1818f04ba01be0079295166613942738f831eea092c3e68f70803f000c7624017802e18f400b83f5046221ac7384017803e000c69f8d53001e363c06a80171b5a0644340401f80de00f400180170462007c00b8003001e412c7f0907d135d01be0018e50803f146c0078ebd1d4e37c47638ba9003e2e2c74e8ebf07da3b0420383e0802f0a440018231045a005c0379198802f00fc9608749101a003c00b8db9178a363a00bc03f25821d143b8800f0106005c22b8fe2802f00fc9608749101a005a041cec71dce0dbc74a4023800600f435a401f8aee0fbc1f98df0802f0edc01a854b04123b9a001c03d045a007c0118003002e092c08e80828117003c6cd8dcd25e2362a041c27f001e11ac8ae407d801e373c6c981791b09005e6d6800f053a01f46ef800f00fe1d0c31b8d971b96020c1258d868007003c00f8023003200f401a800301160a4c125811d042a09fc3a1863703463f2454280168117000c00c800f1ff2115c771407d8a5a011c007827f0116087c1068d2508d2046c9dd84e28007000c95487450ee21d2440687430c6e008c00f822d007a003c03e829304960474046827f076e08247fd8fcb25e2430a03ec03d045a007c01192a90e961c5c001807d001e0a7429687450ee21d0c2ba86370a2a00d417482eb076e15c40568ed3012a067c0478ee0815b05344388fac812b3abc76c92f104963a92047c4210032087c10e801a80fb3af425c8f8a8007008c0018293001e047413f92a90e921e440238099003e0b7c174803d059e1a8c03e8bd1254611ac908843114fe0b84428813b0012166405f8a790646049c1f8837280fb000c149801f25521d2440683b7041241ca001d2a90e8a1dc43a587170e8615d428a80350046007c116800f053a14b403e926704960e4c23485710a96023c04a819f1d523b340018e9e812b003c7558ea100063b6a047cb331d2d01f6007801f053a3af4011803524ce0e4c2a54023803e006401e800f004636b403e8d991bc6146c03f8749101a023c149830b1bc9023e011807d003e006401e8de322ae35240078d99135e357203ec03d0046377c01e801f0046023c1498dad001e18cc03e8de0811f003c00f829d012a00ec011851522aa0fb4047835105e21c546ab89af1b2502560118d46811f003c234875e804700f4011808f00324362047c0350032007c011820f0e8615d431b906f045a003c738803903460e3c8998fab1f8a037402a83a30a7a2fb2011c08f004600f4116801f25521d143b88293011a1d2440687430f8a006417482eb001e1a8c04a80ad076e03341dc8097023a1d4c5fd8209093e3fec9428f06819b0edc9548749101a145401e8209062102b67d3836f21a502565998fac8047023c149801f045a00f4011407d8d0617342f74023a5521d143b8874b0e2e1d0c2ba8515006a0d74351802307e60fb404a83b70ae202b403883b9217e01f43418096815b42bc8c38f98812b05ec8668fa30726461a011c035076e008a047c03d25521d2c38b80950e8a1dc43a185750a2a00d400f880b035a023c1db8571007a0b3c1a88009046a42b41dc807312ba48c45414095812a0fb40078039011e4aa43a287710e961c5c39587430aea145401a801f045a0edc2b880ad029a21c47c48b6e815b3b5c0388ece812b08b470e92a90e961c5c02989031bed023e007801f053a0bac167860f01cd02367c5836f20f101f683291871f09)) (q (ReplayFast.packedGroup 6 0x113c39f818880470dd41ce83b11b85005e35a80018006003c000801700171e1400540178002095400182330002003c00982fd0002003c0098017032a14a40408147021e0fac00f8421279a4a3c20b81b2803f02040a3928f0006093411982190102003c1298297003e0394004401f8226059200bc0010006003c005c2530531000600f80210016007c00b80232332002c01a8001003e005c01c846d006d007e001800f0532094401f80350016059c875874b0f5200e4025801f077a1124203928b10f5012e001800b002e00fc01a816721d61d243c1800f045e012a01fc003002e002c01a816721d61d2c3d4803f0e8a1dc438b800f05320c5401c823309922efc17e893b0842014c945815521ba01dc16e855f090614cca2840538016000c119800f002e2efc01c84c905fa24ec210803502ce43ac3a587a9007e1d143b8871705320c5484d855f09060554299807728a20b7201cc039004200e400b800b060600d4001816721d61d2c38b87a9007e08bc0aa84b2807f406494590428073005c0058303006a313c01c90eb0e961c5c01f9199199e420201bcc4f21d61d0c3b780030466003c7f2909307a209b2005c017000200d4001800f06ba0064237823305320854029874b0e8a1c5c38d8771177e196402a805d006e0bf41dc80072466051c03280c328e201dc4e489cd0016054419286db014605dc4c44065803239c42af8155087601da01bc055002e000c000846f00322efc01a82150e92203482080372085017602a8017000600042378019177e00d410a87450ee21d2c38b800f05320c5419f8039007e157c241853302aa01dc16e843b28a101560018019002e08cc007839305fa2eba029c00108de0146001800f1c81013600782511ddd012e80c8fe51f26014c84f403f89da42c201cc0350006083c3a287710e961c5c3a18575002e410428a90410ae24092015c1cd0055005e00b803525820004001800f00720a64249804b01320114265803f015251d412580212422068c004804d12760f142a782b506b2103436083df009e182c0859060809f17fc1618356809b00ac17e8147015e113c3c78d1e807f000c0078299092608bc01f404b8006003c01c82990926005c01a92c10e921e0c28d8259004200fc7ed90f1034619140aa8c2909060b6c0268531042d00e6128804f0662000414a8017006a4b043a487830006003c124802b00960fd41f980392116014411783c522d2153c15a92af1c9e0a84878854d026d014600b803525821d243c1874b0e2e1d0c28d8003046601941de857300ba0554807901b0d22024a025c001052a000c198804f062a00ac4da8009002e00d496087450ee20154117893b11360144210855f0b32012a02ac04f00020a5400b803525821d243c1800323320152027c251065e000414a8315002e00d496087490f06000c01f8553045e013c210811703b2019c0aa80f880cf0eb402a4065801e3f0c7b88fb100a63eca02ac00f1cae38647168e2700a7190c0aa8cb6809f04ac1d98e68807f0e4c001800f04660bf40874017807e005c0018001001e3bbc0018019001208cc10c835d006a4b043a587170e8615d418a8295065e0cc4128865900a20fcc003838f07da013c02a8c9d23d21ebc0a28371014216a42868889151901463a487830e961c5c71b889b09da055472e83d105b500fe0018001002e003c75a8003003200fc004803525821d143b88315052a0cc402784790abd013e00c80030cb210842cc84790097000c4e685bd170100fe001835d001e00fc0038eb4807f000c00c803525821d143b8800f07e60e2c237829904a2226a00bc0190726000c119800f001b0bf41d04001806a000c007829705360c54249820f0e961cac38b8163002e0ca40ab803f0002008c03a800d009603dc050822f0c5d012e0078003002e0a6c2498001045e3ba2011c0210991000601f8003002e0ca401a800f0536124c107874b0e2e1cac14b8553074a132403a8251004600047698b23080e0d6201fc003002e0ca401a800f041e1d2c3958019007e3ff44348ee8807f000c0b180170652055c01a800f0536124c107874b0e2e0a5c28a83a504a2008c02f8e5f1da60b4c48140238006058c00b832902ae00d4107874b0e2e1cac1db807500023b840618dfa802f000c0b1800f053617a414b80170652008c01f8003065200d4007829b041e1d2c38b872b009611f401080e2809700d4107874b0e2e1cac23e83b30032003c22b8ff2807f1084013c157062a000c1978325066200bc1bc80090b7a278452c8a1501421b7c17b4023802e000c01a820f0e961c5c39583b7065200d423e4017802e008c013803f001e000c1288296807f000c007829b092608bc2bc8ec6804f000c75b8035001e0a6c107874b0e2e006429684ed1da2067c1c740238006003c14b82510006003c00b83b708423adc28d8163006a083c3a28771052e008c194947302ae1664197833101422792011c0031d6e058c01a800f041e1d143b88297062a2d5c32294731852055c0c582dc802f000c007829700460d741f780168047003c00182970046009c00c84be804f000c007829b092608bc76340238006003c14b8251076e000c75b851b02c600d4007820f0e8a1dc43a58717052e0c540138077065e0cc4004802f00460fcc05085bd13c1008e2a98e69061e) (ReplayFast.packedGroup 6 0x1140ad800905d608b417482df0be246bc9518017115a0214043934d00d600a434e813108562c6c0a181b8803b003c14782cf04b208d4174811d009d003e1478147001e05641758009002f000408e837901320b3c2f8804d167a00ea007c14705260a3c14282cf04b208d4116800905d2002c000800f1aee36b43418d78801f00043648393001e384477d82571edd003e00086c90726145c0008fdb000e166450086831a7600c4709400b82ae29649188a288007005c001810300120bac167815716a20264005801d065e003c718803a801f003c0ed401d887610d4039400f82ae07c42a2801d144d002e0018b511c62026400482eb065e040c167800b03b6006c01d400b81320024175832f02060b3c9048001082a055c21080bb088a00ec1a081f10a8a289c5148a1d16422882003c0011e6d000e00782e900120bac167800304a2092c003800b01de00045dc83b100e616dc5d284ba8017113c0a380010842267c5dc800b1aee358c0158573098e00fc9338d78800f000404c82eb06f20b3c0288147009a3cda001c001001e0ba400482df05d608b4167800304b208d4003899f003e03bc4d08147005e008c69b401f84b200045dc800b1aee108c015929d1405002e00083b7029a00ac7484007800200240ab804f0096051c050801f1c05000e00782e905d60c5414182910006001c00580ee800f00045dc8007140610241db84c700e2108a003c001000e00ac6bb400780022ee401580068007000c0ab80a10016275c4f089e30aae037a011c001006a05346f4401f80020cf40ab804b2312261c47e8f730b6a169c918911b145227f43b4867f0c2e08e2007c00f05d2002400f8055004501768f1804704fe19f202ac37905d6014400bc001002d01460ab805100a710e421d8a5080a30264167943f0075008e00f800f05d20bac1678805046a008c027801b01dd013e0ab8df90872013a011c001001e201411a801f05d20b3c210804f00460c4c6f440238002003c16782e9003e201411a8421009e112c1168d7300022ee41ff8393029a3a4473d83ed1d0e38f40388fdb1d0a0a1c97580231dce15d43fe88ca809f00240ab8df9009624044048a248097055c4ea923113c1007e000800f05d20024175822d059e051c00f809904964a8c02583c91e6e011c5e8804d01de04ec46086c72902098409e831d055901361bc8157007610ec4c3404b800202640a3800905d60de416784210076005e00b8d72807f18fc34184df139a02fc5c04017829a005a01dc1570162032487d879b005a28a43158a24803f00040a390e1100a08d400f8f37005e37a469b88f71c1e38446fe8e690b6e0e7a017c001005e00d46bb83f31ae100d60008bb9029a3a4473d81a71d1100be0ab8987014248c44ea401f8002201411a8147088a037400f8d371c06384401d898702ae48c4017401f8002007c01a803b800205342544039800200d62118d76801f0ba4004822d0492094401a800e804f055c4f18a5714b6289c0a08a40801f000414882eb0506000c00d80cf0a2e0c541c980370896009c1ff8039001e2ee46bb8d4d1af235946b18d611ada15cc0df85cd040e14e410d86968073000422583b9080e33da013c291062a1084013803782ae02844ea917f13bd00d6141829104a2000c01a847a800700040018d36806b0004128824905220a0c174822d059e00d400580ce806b00041c983b9088a007c0138bb9001e35e46b28d610b9a13fa007c0010a2e2ee40a68007001e39fc7738e85040a15cc2e6834f0a6d009e00080231aea18fc6bc402380022ee40a685fa803f055c05089d513c20fdc4ec401780023a32007c0011e2239f40978efc801700040058d3707e635da005c00100060fcc7b5800780023c641098e90800700046f48e131bfe04bc70740018002095400340018016007c0018017092624ec011854f00c6008400380990002003c128824b0456002415a82971b5a0c1c46684bd169e132c0de83df009e042a011c01f002e008400583c4803f000c00b8493001e0bf400180170926001c007801f052e011401184cb28e9008e003801f049600046d680170042002c0878c4f04221d0c31b81730056022a00fc251000d005e02880068017000c0268007800e005c00780030015005e0038019002d001e0038013000608cc00782fd0006001c0118081028e00040078ce104a6093414b82991b5a047c29493cd0cba043c1f5801f105e10840d981070859008e00782531d6a0d12003c003046600040078023000e009c1ac840708c5009e00380010195001e0018233004e11bc007829900460d742a7806304560bf402f800701ae19649c1801a804f000c119800f0046153c031822b00be035c01180030466003c17e805f02c6009c243801a804f0004013820a804700040119237021e0f1401b802b0195008e001802308de196419f82110e861dbc0078299065e0c941988009006a0e4c00180011b4a351c6f08ddd1b8200ec1a94035801e000c2378299062a00046d2811708d601a431982a104da376a011d0e1004600d42108027006f000c0008da51bc60df46e240278006003c14d85e902c60a5c0008da50112009a01ac02300060024007829706620cbc18a8163000236941e380b700e6025c07982a68047000c0078297065e058c14d80010726131401184690c16))) (q (q (ReplayFast.packedGroup 6 0xc54000800d00e600249c18003004e251c50d801583fe16f2008c251065e0c941298315000200140a3800d012e00249c18003039e40541bc80730db6169c24a8027128e275c00889fe802720bc4908124801b004c00c8003000200740008003000a004c00c9383064a0cbc00a8289001900560698019028e0e841198015001a009c8c981b504ce01b2009c0052706000c00080310056007c011801300420a7c01a84cd005e1a14943818301720184203803705f22da43f14037a54603aa01ac031000600140158021039e015c019c133194900c6002814700124e0c0018001062a09441248253064a0cbc015801f0046004c018806906720e22018c0c501ea015c0c1840b080e08ea017cc47004216140908ca4803b08cc1d0885308d611a414f401584664abc1d040139b4a0eb400d400d801a08ca002c0010029000e01e82310005000601d802f000a15ac00e8033004200dc0098019053200e413b845f078233b40048035023a00048d78e7925460404042841e80030de404c81471cf2001c0008030807700bc002801d0042004c00c803919da01e201cc039049600d4022802f000a00740108019053204741cb84732546115201cc02f000a00740108013003215a42b2829904b203a467980ea806f08bc002401d800a094400c8013003900d60028021000a006423d4033a82e00be1188004805b0a3c14a8658800b004c00192bb00260012000c00119a500ae00084c6804f0004457402380024ce200fc0011e7d006e0008f1e801f0004794400b80023cf2002c027000a092c36740058006009c125802b04664e0c002839300160f1403d91690a9e003c003801b0c1a4ec40828342803700040018233078a0f241c9807b000a00d4146801e801f0004119800b072601ec1258507001d002e1258233005e0f1c4ed854f001604c400080491e6e008c01a8a97276614b4096834280170004457802d028e006c005402f806604c4000803308423cdc11a8009005e11bc01ac001106233b455a402f88b625f488d876b0fda04340174033800222bca1c802c805f0de422d946f127100b60008f3700122144730810d096d009e015800304664e0c0028393100a009c1e483c500f6153c01684cb014e02940638296805b000418384210132000c119821900120de401688af1cf200bc01881470c1a4ec41ab848b089500c655a8a7f01660b82017c1551b5900b61bc81570162032438e8f0b0e120994354850d144a285418b91b0804f000400288050056000c119821900124e0c02380271c62132c05288af052e055c063845b006612ac0be4027800200144028f370056000c1199383004e0f1c4ed854f060e00b409880238002008c55a402d80020c1c13f8f37115e0a7c7a788510a5a010a013c0011e6e0024210802d08de04c414c8831004e2ad4139810c805b00041bc8099115e055c0589439019221448c489871cc204345bd859a8057000c014c0011e4d009e00082331e6e0d7414c8831004e276c1398ab5246606a2013c05d17a24a8c34e938f27662ad2011c46f106100161988003124e001200ec00104bd0016000800500060a2c1198251003a0f241e2801f856a233467b401d800209441978005052a000c0b188af02ae0a2c18a801d003e066c01180530015008e0008751115e108401b83a6803f00044578e01003600da00ec00508d20024128832f052a000c0b1828b04660c5426980170336035c00080030466058c2698017115e08642108445004e00741e183cb0c8a0d0200ec157016228fc2788a42802f000445781571b4a380475b8f25018618b4791805f1e41004605881aa800b0cbc000800310620c5419282510492005c144938300220de4078934d023e001416287510ade0b241e58e4f08d648cc0a9819703b90016000800913b610840028f2680230004001883104a209241928017270600041448009106208cc10c8315269a047c00882c90796035c210844523d22ecc5b385bd136100460008233255e066c1e2846b0021005e0b18001115e0a6c1338090802b000422789a11eb9003e38a8cf6801700047ae400380060a3c14282cf001605141758007001e00545e78b63023a027418e8017000217c422789a101b6274a00bc0010012096411a92310f8e04c47ed8cf6802b00241758145002a092c0ed8293051e0a1496e801c802b047414782eb028a0a1408f934d000209640048fdb002a04c467b401583b6286400a9211061a1094246400f80060a3c1498007001605141758285028e005c007824b023a457c1fc400f800e04740a382591fb60b5400783b70071003e07f800f0ea5005e0a3800300160024175822d05260a3c14282cf002e092c08e9381000e0076000811d01320b3c2f891af242204ec53f8ab505c20bec1a080bf0c7e2d0c7fd82f31e21005e003811d000209647ed82d5002e00e45008d8907ca069c7044017800200240a382d52702096411a8d81088a003c01c8149013e00b43ca879b1e16005c8f286a4802f2ac402d8966801f00041c8863f016a3dba005c28f059e003c00582eb05d2055c1b58b63001202fc03982b709422942005c28f059e051c0058099023a0bac1748007009a0022005c147001e0a4c14782cf04b208d400482eb05d2002c3648007023a2fec4c385572311003e149828f050a003c00e824b023a) (ReplayFast.packedGroup 3 0xa34162801d105e484420d401da0de191400f400b804a025c14c8ced04ce20bc005864300372d6c5a387891535004e3058003000a073c02b80110065003e008800d00060a7c010801300363adc007804110461eac3968719004e11f46d240138006004414f829704ce003400281472706000430580250a0e09d400e82250026119c08c844c803b00040128147000e026c41740118002003400280092706000c1288253064a004480a8289052a0c5403985a7067a0074012801f08f208bc40d401f80e6269400a8b5a803b0a540398147012e1b6c0e7802d24a212542a986130cc62f2418f401184a6094400190150022)) (q (ReplayFast.packedGroup 2 0x3c2378479134a2d6c00f80590b79003e12883150002000c00480050016034c00c800d00e6134c9c1800f051611a40138233128e286c00a8016801f0cbc192800b003200040028147001a025c001829b07ba11e4133801a8017000c014800f023a00040068013004a003c0088009000a051c001800b0042) (q (ReplayFast.packedGroup 1 0x2c00c80d30012001c007846f08f204743a9400f800e00040a38097053e14b4013848117f5002600080030012002c0698019001a01cc18a825104a6) (ReplayFast.packedGroup 0 0x8005028e003404b93830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29991 : (runProg 6 (evenMask 217) (s29991,get4 s29991 0) p29991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h46 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,Z7634,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4983,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R (R (R Z6015 u46 46) u68 68) u110 110),Z1978,Z1978⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6905 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4078 u96 96),Z7739,(R u1 Z211 1)⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨(R u44 Z2193 44),(R Z6227 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3188,(R Z7041 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4544 u96 96) u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1471,(R (R Z5503 u87 87) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R (R Z6640 u46 46) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7191 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z4836 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1801,(R Z5752 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2738 113),(R Z6782 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,Z7341,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3847,(R (R Z7656 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5007 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u127 Z3045 127),Z6936,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4148 u96 96),Z7769,(R u38 Z262 38)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨(R u44 Z2259 44),Z6438,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3227 u110 110),Z7075,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z512,(R Z4682 u120 120),Z512,Z512⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5607 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),(R (R Z6694 u46 46) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7229 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z4864 u72 72),Z708,Z708⟩,⟨(R u44 Z1826 44),(R Z5825 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6820 u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3620,Z7377,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7685,(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),Z5034,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2049,Z6138,Z2049,Z2049⟩,⟨Z3086,Z6984,Z3086,Z3086⟩⟩,⟨⟨Z364,(R Z4362 u87 87),Z7815,Z364⟩,⟨Z1382,(R (R Z5443 u87 87) u96 96),Z1382,Z1382⟩,⟨Z2401,Z6527,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7129,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4738 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5661 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6722 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z7249 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4895 u72 72) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1865 u108 108),Z5859,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2884 u24 24),(R (R (R Z6852 u46 46) u68 68) u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3682,Z7451,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4008 u72 72) u96 96),(R (R Z7708 u46 46) u110 110),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R (R Z5091 u87 87) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2113 106),(R Z6182 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),Z7009,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1423 90),(R Z5468 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2510 49),Z6570,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7156,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4762 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z1752 106),(R Z5727 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2673 u20 20),(R (R Z6748 u68 68) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3524,(R Z7276 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z4918 u120 120),Z758,Z758⟩,⟨Z1923,(R (R Z5963 u68 68) u82 82),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R (R (R Z6880 u46 46) u68 68) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3741,(R (R Z7593 u46 46) u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3813,Z7640,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4988 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,(R Z6022 u68 68),Z2006,Z2006⟩,⟨(R u90 Z3006 90),(R Z6909 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,Z7747,(R u65 Z226 65)⟩,⟨(R u90 Z1320 90),(R Z5143 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2235,(R (R Z6280 u46 46) u110 110),Z2235,Z2235⟩,⟨(R Z3200 u46 46),(R Z7046 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4551 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1491,(R (R Z5507 u87 87) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R (R Z6658 u46 46) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z7195 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),(R Z4847 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R Z5776 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6790 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R (R Z7349 u46 46) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7660,(R u65 Z30 65)⟩,⟨(R u84 Z953 84),(R Z5011 u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u38 Z2034 38),(R (R Z6088 u46 46) u110 110),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3056 127),(R (R Z6967 u46 46) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4182,Z7781,(R (R Z295 u72 72) u102 102)⟩,⟨Z1349,Z5181,Z1349,Z1349⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6463,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u63 Z3234 63),Z7098,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4694,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1533 90),Z5616,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2572 113),(R (R Z6699 u46 46) u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z7235 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u110 110),(R Z4877 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1830,(R Z5829 u120 120),Z1830,Z1830⟩,⟨(R u63 Z2824 63),(R Z6830 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,Z7382,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7690,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5045,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6147,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3099,Z6991,Z3099,Z3099⟩⟩,⟨⟨(R Z377 u24 24),(R Z4428 u96 96),(R (R Z7827 u46 46) u110 110),(R Z377 u24 24)⟩,⟨Z1390,(R Z5450 u87 87),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6543,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z7135,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4743 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1630 u24 24),Z5671,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6728 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7255 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4901 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5863 u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2917 49),(R Z6856 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3701,Z7486,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z152,(R Z4034 u72 72),Z7715,Z152⟩,⟨Z1247,(R Z5097 u87 87),Z1247,Z1247⟩,⟨(R u106 Z2170 106),(R Z6195 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3152 127),(R (R Z7018 u46 46) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4506,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5472 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2518 49),(R (R Z6588 u46 46) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4767 u72 72),Z618,Z618⟩,⟨Z1765,(R Z5731 u96 96),Z1765,Z1765⟩,⟨(R u84 Z2689 84),(R (R Z6753 u68 68) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3540,(R (R (R Z7289 u46 46) u82 82) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),(R Z4954 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1930 38),(R Z5979 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2965,(R Z6884 u82 82),Z2965,Z2965⟩,⟨Z3760,Z7598,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7644,(R u1 Z15 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4992,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2015,Z6031,Z2015,Z2015⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6915 u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4112 u120 120),Z7753,(R u65 Z237 65)⟩,⟨(R u90 Z1327 90),(R Z5147 u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2240 u108 108),(R (R Z6335 u46 46) u110 110),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3208,(R Z7051 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z498 106),Z4581,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1497,Z5596,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6663,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7201 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z688,(R (R Z4853 u72 72) u96 96),Z688,Z688⟩,⟨Z1817,(R Z5780 u120 120),Z1817,Z1817⟩,⟨(R u38 Z2756 38),(R Z6809 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3602,(R (R Z7358 u46 46) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R (R Z7669 u46 46) u110 110),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5017,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u38 Z2041 38),(R Z6102 u82 82),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3063 127),Z6974,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4322 u87 87),Z7794,(R u15 Z308 15)⟩,⟨Z1356,(R Z5190 u120 120),Z1356,Z1356⟩,⟨(R Z2319 u46 46),Z6482,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3239 63),Z7107,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4714,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5650 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,Z6710,Z2594,Z2594⟩,⟨Z3451,(R Z7239 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z726 15),(R Z4881 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1835 44),Z5833,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6839 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3647,Z7413,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3959,Z7696,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5051 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨Z3115,(R (R Z6997 u46 46) u110 110),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z408 1),Z4454,Z7831,(R u1 Z408 1)⟩,⟨Z1400,(R (R Z5454 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6555 u46 46) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7142,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z582,(R (R Z4748 u72 72) u120 120),Z582,Z582⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5706 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6737 u68 68),Z2645,Z2645⟩,⟨Z3500,(R Z7264 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),Z4908,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z5870 u120 120),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6863 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3725,Z7575,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z163,(R Z4046 u72 72),(R (R Z7728 u46 46) u110 110),Z163⟩,⟨Z1261,(R Z5101 u87 87),Z1261,Z1261⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6208 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z7031 u46 46) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R Z4524 u96 96),Z459,Z459⟩,⟨Z1447,(R Z5486 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6598,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z7178 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4807 u72 72) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,(R Z5741 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R (R Z6757 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,Z7297,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z766 15),(R Z4960 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1937 38),(R Z5994 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6891,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3764,(R (R Z7614 u46 46) u110 110),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7650,(R u65 Z21 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨Z2025,Z6054,Z2025,Z2025⟩,⟨(R u63 Z3030 63),Z6922,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z247,(R Z4130 u87 87),(R (R Z7765 u46 46) u110 110),Z247⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5154 u120 120),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2249 44),Z6418,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3221,Z7065,Z3221,Z3221⟩⟩,⟨⟨(R u90 Z502 90),Z4634,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1504,(R Z5603 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R (R Z6689 u46 46) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R (R (R Z7223 u46 46) u82 82) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4858 u72 72) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1821,(R Z5786 u120 120),Z1821,Z1821⟩,⟨(R u38 Z2767 38),(R Z6815 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3616,(R (R Z7366 u46 46) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R (R Z7674 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨(R u38 Z2045 38),Z6126,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3080,Z6980,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4328 u87 87) u96 96),Z7801,(R u79 Z344 79)⟩,⟨Z1366,(R Z5433 u87 87),Z1366,Z1366⟩,⟨(R Z2343 u110 110),Z6494,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3247 63),Z7118,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4726 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5657 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6718 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7245 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4891 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1845,(R Z5854 u120 120),Z1845,Z1845⟩,⟨Z2880,(R Z6845 u68 68),Z2880,Z2880⟩,⟨Z3666,Z7433,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),(R (R Z7701 u46 46) u110 110),(R u1 Z104 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5055 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2107 u42 42),Z6164,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3121 u108 108),Z7002,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4470 u96 96),(R (R Z7849 u46 46) u110 110),(R u1 Z423 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5460 u87 87) u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6561,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3265 63),Z7150,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z594,(R Z4756 u72 72),Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5714 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R Z6741 u68 68),Z2668,Z2668⟩,⟨Z3517,(R Z7271 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),Z4913,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z5955 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6868 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3732,Z7585,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4070,Z7732,(R Z167 u20 20)⟩,⟨(R u90 Z1267 90),Z5126,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R Z6219 u46 46) u82 82) u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3175,Z7036,Z3175,Z3175⟩⟩,⟨⟨(R Z481 u42 42),(R Z4536 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1464,(R Z5497 u87 87),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6623,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R (R (R Z7184 u46 46) u82 82) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4811 u72 72) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1797,(R Z5748 u96 96),Z1797,Z1797⟩,⟨(R u113 Z2727 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z788 79),(R Z4965 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1947 38),(R Z6002 u68 68),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u106 Z2994 106),Z6898,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3773,(R (R Z7627 u46 46) u110 110),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7635,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4985,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R (R Z6016 u46 46) u68 68) u110 110),Z2001,Z2001⟩,⟨(R u106 Z3003 106),(R Z6906 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4079 u96 96),Z7741,(R u1 Z213 1)⟩,⟨(R u90 Z1315 90),(R Z5138 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2215,(R Z6230 u82 82),Z2215,Z2215⟩,⟨Z3195,(R Z7043 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z486,(R Z4546 u96 96),Z486,Z486⟩,⟨Z1478,(R Z5504 u87 87),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6642,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z7192 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4838 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5764,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6783 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,Z7343,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3848,Z7657,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5008 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z2031 38),Z6074,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3049 127),Z6937,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4168,(R (R Z7778 u46 46) u110 110),(R Z268 u22 22)⟩,⟨Z1343,(R Z5169 u120 120),Z1343,Z1343⟩,⟨(R u44 Z2260 44),Z6444,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3228 u110 110),Z7079,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z513 15),Z4686,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5613,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),(R (R Z6695 u46 46) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z7231 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z714,(R (R Z4865 u72 72) u120 120),Z714,Z714⟩,⟨(R u44 Z1827 44),Z5826,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u63 Z2808 63),(R Z6822 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,(R (R Z7379 u46 46) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7687,(R u1 Z45 1)⟩,⟨(R u86 Z1058 86),Z5035,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,Z6142,Z2050,Z2050⟩,⟨(R u44 Z3087 44),(R (R Z6988 u46 46) u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z366,(R Z4366 u87 87),Z7817,Z366⟩,⟨Z1383,(R Z5444 u87 87),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6534,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7130,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z562,(R Z4739 u72 72),Z562,Z562⟩,⟨(R Z1627 u24 24),(R Z5662 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6723 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R Z7250 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4898 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5860 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2885 u24 24),(R Z6853 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3686,Z7452,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u72 72),Z7710,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5092 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R Z6183 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),(R (R Z7012 u46 46) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),(R Z5469 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2511 49),Z6579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z7167 u46 46) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4764 u72 72),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u106 Z1753 106),(R Z5728 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2682 84),(R (R Z6749 u68 68) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3525,(R Z7277 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z759 15),Z4919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1925 38),(R Z5970 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2956 113),(R Z6881 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,Z7594,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3814,Z7641,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4989,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,(R Z6023 u68 68),Z2007,Z2007⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6910 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4106,(R (R Z7750 u46 46) u110 110),(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),(R Z5144 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2236 u108 108),Z6288,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u46 46),(R Z7047 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4552 u96 96),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1494,(R Z5508 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R (R Z6659 u46 46) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3331,(R (R (R Z7198 u46 46) u82 82) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z669,(R Z4848 u72 72),Z669,Z669⟩,⟨Z1813,Z5777,Z1813,Z1813⟩,⟨Z2750,(R Z6791 u68 68),Z2750,Z2750⟩,⟨Z3595,Z7351,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R (R Z7663 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),Z5013,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2038,Z6090,Z2038,Z2038⟩,⟨(R u127 Z3057 127),Z6971,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z4184,(R (R Z7791 u46 46) u110 110),Z300⟩,⟨Z1350,Z5185,Z1350,Z1350⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6466,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u63 Z3235 63),Z7100,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4696,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1534 86),Z5630,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2573 113),(R (R Z6700 u46 46) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R Z7236 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z721 u110 110),(R Z4878 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u44 Z1832 44),Z5830,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2826 63),(R Z6832 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R Z7392 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3895 u72 72),(R (R Z7693 u46 46) u110 110),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5046,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R Z6154 u46 46) u110 110),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3106,Z6992,Z3106,Z3106⟩⟩,⟨⟨(R Z378 u24 24),Z4430,(R (R Z7828 u46 46) u110 110),(R Z378 u24 24)⟩,⟨Z1392,(R (R Z5451 u87 87) u120 120),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6546,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z7138,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z4745 u72 72),Z579,Z579⟩,⟨(R Z1631 u24 24),Z5686,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6729 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7256 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4902 u72 72) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R (R (R Z6859 u46 46) u68 68) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,Z7488,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4038 u72 72) u120 120),Z7716,Z154⟩,⟨Z1248,(R Z5098 u87 87),Z1248,Z1248⟩,⟨(R u106 Z2171 106),(R Z6198 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3153 127),Z7019,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4514 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5482 u87 87),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2522 49),Z6590,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3274 63),(R Z7173 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4801 u72 72) u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1770,(R Z5738 u96 96),Z1770,Z1770⟩,⟨(R u84 Z2693 84),(R (R Z6754 u68 68) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3542,(R Z7290 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4955 u87 87) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1931 38),(R Z5986 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2966,Z6885,Z2966,Z2966⟩,⟨Z3761,(R (R Z7601 u46 46) u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z7645,(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4997,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2016,(R Z6034 u82 82),Z2016,Z2016⟩,⟨Z3018,(R Z6916 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4114,Z7757,(R u65 Z238 65)⟩,⟨(R u90 Z1330 90),Z5149,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,Z6346,Z2241,Z2241⟩,⟨Z3210,(R Z7052 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u90 Z499 90),Z4585,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1499,Z5597,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6667,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7216 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z692,(R (R Z4855 u72 72) u96 96),Z692,Z692⟩,⟨Z1818,(R Z5783 u120 120),Z1818,Z1818⟩,⟨(R u38 Z2761 38),(R Z6810 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3613,Z7360,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7670,(R u1 Z37 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5018 u120 120),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u38 Z2042 38),Z6119,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3068,Z6975,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4325 u87 87) u96 96),Z7795,(R u15 Z309 15)⟩,⟨Z1357,(R Z5191 u120 120),Z1357,Z1357⟩,⟨Z2338,Z6483,Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z7108,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4716,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),Z5652,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),Z6712,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7240 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R Z4882 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1836 44),(R Z5835 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2860,(R Z6840 u68 68),Z2860,Z2860⟩,⟨Z3649,Z7424,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3963 u120 120),Z7697,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5052,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2096,Z6159,Z2096,Z2096⟩,⟨(R Z3118 u108 108),Z6998,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4458 u120 120),Z7832,(R u1 Z411 1)⟩,⟨Z1401,(R (R Z5456 u87 87) u96 96),Z1401,Z1401⟩,⟨Z2454,(R (R Z6556 u46 46) u110 110),Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z7143,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4749 u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6738 u68 68),Z2647,Z2647⟩,⟨Z3501,(R Z7265 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),Z4909,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z5871,Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R (R (R Z6865 u46 46) u68 68) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,Z7578,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4050,(R (R Z7729 u46 46) u110 110),(R Z164 u20 20)⟩,⟨(R u90 Z1262 90),(R Z5116 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6210 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z7032 u46 46) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z460,(R Z4530 u96 96),Z460,Z460⟩,⟨Z1452,(R Z5487 u87 87),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6606,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7179 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4808 u72 72) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,(R Z5742 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R (R (R (R Z6760 u46 46) u68 68) u82 82) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z7321,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z767 15),(R Z4962 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1940 38),(R Z5995 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6893,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3765,Z7615,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7651,(R u65 Z22 65)⟩,⟨Z934,(R Z5002 u96 96),Z934,Z934⟩,⟨Z2027,Z6062,Z2027,Z2027⟩,⟨(R u63 Z3031 63),Z6923,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z249,Z4138,Z7766,Z249⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5155,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2250 44),Z6422,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3224 u110 110),Z7066,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z503 106),Z4636,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1510,(R Z5604 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R (R Z6690 u46 46) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z7224 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z696 u46 46),(R Z4860 u72 72),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1822,(R Z5787 u120 120),Z1822,Z1822⟩,⟨(R Z2775 u22 22),(R Z6816 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,Z7368,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R (R Z7682 u46 46) u110 110),(R u1 Z41 1)⟩,⟨(R Z1044 u22 22),Z5031,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2046 38),Z6131,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3082,Z6981,Z3082,Z3082⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4330 u87 87),(R (R Z7812 u46 46) u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1367,(R (R Z5440 u87 87) u120 120),Z1367,Z1367⟩,⟨(R Z2344 u110 110),Z6506,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3248 127),Z7121,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4732,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5658 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6719 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z7246 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R Z4892 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1847,Z5855,Z1847,Z1847⟩,⟨(R Z2881 u24 24),(R Z6846 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3672,Z7445,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u72 72),Z7702,(R u65 Z126 65)⟩,⟨Z1141,Z5056,Z1141,Z1141⟩,⟨(R Z2108 u42 42),Z6166,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3122 u108 108),(R (R Z7005 u46 46) u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),(R (R Z7850 u46 46) u110 110),(R u1 Z426 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6562,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3266 63),Z7152,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z603,(R (R Z4757 u72 72) u96 96),Z603,Z603⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),(R (R (R Z6744 u46 46) u68 68) u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3519,(R Z7272 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z753 79),Z4915,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R Z5958 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z6870 u46 46) u68 68) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4072,Z7734,Z194⟩,⟨(R u90 Z1268 90),Z5128,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R Z6220 u46 46) u82 82) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3177,(R Z7037 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4538 u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1465,(R Z5498 u87 87),Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6631,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7186 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4812 u72 72) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1798,(R Z5749 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2731 113),(R Z6769 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7333,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z791 79),Z4979,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6003 u68 68),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u90 Z2995 90),Z6899,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3774,(R (R Z7629 u46 46) u110 110),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,Z7636,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4986,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R Z6018 u68 68),Z2002,Z2002⟩,⟨(R u90 Z3004 90),(R Z6907 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4080 u96 96),(R (R Z7744 u46 46) u110 110),(R u65 Z221 65)⟩,⟨(R u90 Z1317 90),(R Z5140 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2229,Z6253,Z2229,Z2229⟩,⟨(R Z3198 u46 46),(R Z7044 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4548 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1479,(R Z5505 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6646,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7193 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4839 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z5765 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6785 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3586,Z7345,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3849,Z7658,(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R (R Z5009 u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z2032 38),Z6078,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3050 127),Z6960,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4174,Z7779,(R u86 Z281 86)⟩,⟨Z1344,Z5170,Z1344,Z1344⟩,⟨(R u44 Z2261 44),Z6446,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3229 u110 110),Z7080,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z517 15),Z4688,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5614 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2569 113),(R (R Z6696 u46 46) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R Z7232 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z718,(R Z4866 u72 72),Z718,Z718⟩,⟨Z1828,Z5827,Z1828,Z1828⟩,⟨(R u63 Z2814 63),(R (R (R Z6825 u46 46) u68 68) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,Z7380,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z7688,(R u65 Z66 65)⟩,⟨(R u86 Z1059 86),Z5043,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2061,Z6143,Z2061,Z2061⟩,⟨(R u44 Z3091 44),Z6989,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4422,(R (R Z7819 u46 46) u110 110),(R Z374 u24 24)⟩,⟨Z1388,(R Z5446 u87 87),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6535,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7133 u46 46) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R (R Z4740 u72 72) u96 96),Z565,Z565⟩,⟨(R Z1628 u24 24),(R Z5669 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6724 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R (R Z7253 u46 46) u82 82) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z4899 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5861 u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2912,(R Z6854 u68 68),Z2912,Z2912⟩,⟨Z3697,(R (R Z7483 u46 46) u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4018 u72 72),Z7711,(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),(R Z5094 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6186 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),Z7014,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4498,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),(R (R Z5470 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2514 49),(R (R Z6586 u46 46) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z7168 u46 46) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4765 u72 72) u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u106 Z1758 106),(R (R Z5729 u96 96) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2683 84),(R (R Z6751 u68 68) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3536,(R (R (R Z7287 u46 46) u82 82) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),Z4920,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1927 38),(R Z5971 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2958 113),(R Z6882 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,Z7595,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,Z7642,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4990,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,(R Z6026 u68 68),Z2009,Z2009⟩,⟨(R u90 Z3009 90),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4108,Z7751,(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),(R (R Z5145 u96 96) u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2237 u108 108),Z6311,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3202 u46 46),(R (R (R Z7049 u46 46) u82 82) u110 110),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z496,Z4574,Z496,Z496⟩,⟨Z1495,(R Z5587 u96 96),Z1495,Z1495⟩,⟨Z2541,(R (R Z6660 u46 46) u110 110),Z2541,Z2541⟩,⟨Z3335,(R Z7199 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z671,(R (R Z4849 u72 72) u96 96),Z671,Z671⟩,⟨Z1814,Z5778,Z1814,Z1814⟩,⟨Z2753,(R Z6807 u68 68),Z2753,Z2753⟩,⟨Z3596,Z7352,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7665,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5015,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2039,Z6094,Z2039,Z2039⟩,⟨(R u127 Z3061 127),Z6972,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4186,(R (R Z7792 u46 46) u110 110),(R u15 Z302 15)⟩,⟨Z1351,Z5188,Z1351,Z1351⟩,⟨Z2295,Z6467,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R (R Z7103 u46 46) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4698 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1535 86),(R Z5640 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2575 113),Z6702,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z7237 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z722 u110 110),(R Z4879 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u44 Z1833 44),Z5831,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u127 Z2846 127),(R (R (R Z6835 u46 46) u68 68) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R (R Z7393 u46 46) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z3915 u87 87),Z7694,Z88⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5048 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z6155 u46 46) u110 110),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3108,Z6993,Z3108,Z3108⟩⟩,⟨⟨(R Z379 u24 24),Z4438,(R (R Z7829 u46 46) u110 110),(R Z379 u24 24)⟩,⟨Z1393,(R Z5452 u87 87),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z7139,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4746 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7258 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),(R Z4903 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),(R Z5866 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2921 49),(R Z6861 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,Z7567,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,(R Z4042 u72 72),Z7717,Z159⟩,⟨(R Z1259 u26 26),(R (R Z5099 u87 87) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2172 106),(R Z6202 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3154 127),Z7020,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4516 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1436 90),(R Z5483 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2524 49),Z6591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z7176 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1786,(R Z5739 u96 96),Z1786,Z1786⟩,⟨(R Z2694 u120 120),(R (R Z6755 u68 68) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3543,(R Z7291 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z764 15),(R Z4956 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1934 38),(R Z5990 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2986 u42 42),Z6888,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3762,(R (R Z7608 u46 46) u110 110),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R Z7648 u46 46) u110 110),(R u65 Z19 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4999 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2019,Z6042,Z2019,Z2019⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4116,(R (R Z7763 u46 46) u110 110),(R u65 Z239 65)⟩,⟨(R u90 Z1333 90),Z5151,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2247 44),Z6411,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3214,Z7058,Z3214,Z3214⟩⟩,⟨⟨(R u106 Z500 106),Z4587,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,(R Z5598 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6668,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,(R Z7217 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z693 u46 46),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1819,Z5784,Z1819,Z1819⟩,⟨Z2764,(R Z6811 u68 68),Z2764,Z2764⟩,⟨Z3614,Z7361,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7671,(R u1 Z38 1)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨(R u38 Z2043 38),Z6122,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3071,(R (R Z6978 u46 46) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4326 u87 87) u96 96),Z7796,(R u15 Z320 15)⟩,⟨Z1361,Z5192,Z1361,Z1361⟩,⟨Z2340,Z6487,Z2340,Z2340⟩,⟨(R u63 Z3242 63),Z7111,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4722 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1546 86),(R Z5653 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2596 49),(R Z6713 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z7241 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z4889 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1837,(R Z5836 u120 120),Z1837,Z1837⟩,⟨Z2870,(R Z6841 u68 68),Z2870,Z2870⟩,⟨Z3651,(R (R Z7430 u46 46) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u72 72),Z7698,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5053,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2104 u42 42),Z6162,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3119,Z6999,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R (R Z7837 u46 46) u110 110),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5458 u87 87) u96 96),Z1404,Z1404⟩,⟨(R Z2478 u46 46),Z6558,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3263 127),Z7145,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4750 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R Z6739 u68 68),Z2652,Z2652⟩,⟨Z3505,(R (R (R Z7268 u46 46) u82 82) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),(R Z4910 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,(R Z5872 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R Z6866 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3729,Z7579,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4052,Z7730,(R Z165 u20 20)⟩,⟨(R u90 Z1264 90),Z5117,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6211 u82 82),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z7033 u46 46) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,(R Z4532 u96 96),Z470,Z470⟩,⟨Z1455,(R Z5495 u87 87),Z1455,Z1455⟩,⟨(R u113 Z2528 113),(R (R Z6615 u46 46) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7180 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4809 u72 72) u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1791,(R Z5745 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2713 49),(R (R Z6761 u68 68) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3559,Z7322,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4963 u87 87) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1943 38),(R Z5998 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6894,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3767,Z7616,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,Z7652,(R u65 Z23 65)⟩,⟨Z937,(R Z5004 u96 96),Z937,Z937⟩,⟨Z2028,Z6063,Z2028,Z2028⟩,⟨(R u63 Z3036 63),(R (R Z6928 u46 46) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4142,Z7767,(R u38 Z256 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5156,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2251 44),Z6426,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3225,Z7072,Z3225,Z3225⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4638 u120 120),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1516,(R (R Z5605 u96 96) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R (R Z6691 u46 46) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7227 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z697 u46 46),(R Z4862 u72 72),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u44 Z1823 44),Z5788,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u86 Z2788 86),(R Z6818 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3618,Z7369,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R Z7683 u46 46) u110 110),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z5032,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2047,Z6134,Z2047,Z2047⟩,⟨(R u44 Z3083 44),Z6982,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z354,(R Z4350 u87 87),(R (R Z7813 u46 46) u110 110),Z354⟩,⟨Z1371,(R Z5441 u87 87),Z1371,Z1371⟩,⟨(R Z2345 u110 110),(R (R Z6519 u46 46) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3249 127),(R (R Z7124 u46 46) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5659 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6720 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7247 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z735 15),(R Z4893 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1850,(R Z5857 u120 120),Z1850,Z1850⟩,⟨(R Z2882 u24 24),(R Z6847 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3675,(R (R Z7449 u46 46) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),Z7703,(R u65 Z127 65)⟩,⟨Z1142,(R Z5089 u87 87),Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R Z6174 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3123 u108 108),Z7006,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4474,Z7852,(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2505 u108 108),Z6563,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z7154 u46 46) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4758 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1712,(R Z5716 u96 96),Z1712,Z1712⟩,⟨(R Z2671 u20 20),(R Z6745 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3521,(R (R (R Z7274 u46 46) u82 82) u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),Z4916,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z5959 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z6878 u46 46) u68 68) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3735,Z7588,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,(R (R Z7737 u46 46) u110 110),(R u1 Z200 1)⟩,⟨(R u90 Z1271 90),Z5134,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2189,(R Z6222 u82 82),Z2189,Z2189⟩,⟨Z3182,(R Z7038 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4540 u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1466,(R (R Z5500 u87 87) u120 120),Z1466,Z1466⟩,⟨(R u113 Z2532 113),(R (R Z6638 u46 46) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R Z7189 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4827 u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,(R (R Z5750 u96 96) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2732 113),(R Z6772 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,Z7336,Z3579,Z3579⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4980 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6007 u68 68),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u106 Z2997 106),(R Z6901 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3793,Z7630,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R (R Z7639 u46 46) u110 110),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4987,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R Z6019 u68 68),Z2004,Z2004⟩,⟨(R u106 Z3005 106),(R Z6908 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4098,Z7746,(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),(R Z5142 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2230,(R (R Z6278 u46 46) u110 110),Z2230,Z2230⟩,⟨Z3199,(R Z7045 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u90 Z491 90),(R Z4550 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,(R (R Z5506 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6650,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z7194 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R Z4843 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1811,Z5775,Z1811,Z1811⟩,⟨(R u113 Z2744 113),(R (R (R Z6789 u46 46) u68 68) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7346,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7659,(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5010 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z2033 38),(R (R Z6087 u46 46) u110 110),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3051 127),Z6961,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4178 u120 120),Z7780,(R u86 Z290 86)⟩,⟨Z1345,Z5171,Z1345,Z1345⟩,⟨(R u44 Z2262 44),Z6459,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3232 63),Z7097,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1532 90),Z5615,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2570 113),(R (R Z6698 u46 46) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R (R Z7234 u46 46) u82 82) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R Z719 u110 110),(R Z4867 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u44 Z1829 44),Z5828,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u63 Z2815 63),(R Z6829 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7381,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7689,(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R Z5044 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6146,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3093,Z6990,Z3093,Z3093⟩⟩,⟨⟨(R Z376 u24 24),(R Z4426 u96 96),Z7822,(R Z376 u24 24)⟩,⟨Z1389,(R Z5448 u87 87),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7134,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,(R Z4741 u72 72),Z573,Z573⟩,⟨Z1629,Z5670,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R (R (R Z6727 u46 46) u68 68) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7254 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R Z4900 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5862,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2914 49),(R Z6855 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3699,(R (R Z7485 u46 46) u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z146,(R Z4026 u72 72),(R (R Z7714 u46 46) u110 110),Z146⟩,⟨Z1235,(R Z5096 u87 87),Z1235,Z1235⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z7015,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4502 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5471 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),(R (R Z6587 u46 46) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z7169 u46 46) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4766 u72 72),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1761 u102 102),(R Z5730 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2688 84),(R (R Z6752 u68 68) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3539,(R (R (R Z7288 u46 46) u82 82) u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),(R Z4953 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1928 38),(R Z5978 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2961,(R Z6883 u68 68),Z2961,Z2961⟩,⟨Z3759,Z7596,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z7643,(R u1 Z12 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4991 u96 96),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2010,Z6030,Z2010,Z2010⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6914 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4110 u120 120),Z7752,(R u65 Z233 65)⟩,⟨(R u90 Z1326 90),(R Z5146 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u108 108),Z6318,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3203 u46 46),(R Z7050 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4578 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1496,Z5588,Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6662,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,(R Z7200 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z677,(R (R Z4851 u72 72) u96 96),Z677,Z677⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨Z2755,(R Z6808 u68 68),Z2755,Z2755⟩,⟨Z3598,Z7353,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7667,Z35⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5016,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2040,Z6098,Z2040,Z2040⟩,⟨(R u127 Z3062 127),Z6973,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4318 u87 87),(R (R Z7793 u46 46) u110 110),(R u15 Z305 15)⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨(R Z2318 u46 46),(R (R Z6479 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3238 63),Z7105,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4710 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5648,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2593 u82 82),Z6706,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3434,(R Z7238 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4880 u72 72) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1834,(R Z5832 u120 120),Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R Z6836 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z7397,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3931 u96 96),Z7695,(R u1 Z89 1)⟩,⟨(R u86 Z1110 86),Z5049,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R Z6156 u46 46) u110 110),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3112,Z6994,Z3112,Z3112⟩⟩,⟨⟨Z406,Z4446,Z7830,Z406⟩,⟨Z1394,(R Z5453 u87 87),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6554 u46 46) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7141 u46 46) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4747 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5704,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6732 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7262 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R Z4906 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5869 u120 120),Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z6862 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3724,Z7571,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4044 u72 72),(R (R Z7727 u46 46) u110 110),(R Z162 u20 20)⟩,⟨(R Z1260 u26 26),(R Z5100 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2182 106),(R Z6206 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),Z7021,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R Z4522 u96 96),Z455,Z455⟩,⟨(R u84 Z1440 84),(R (R Z5485 u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7177 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4803 u72 72) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1787,(R (R Z5740 u96 96) u120 120),Z1787,Z1787⟩,⟨Z2700,(R (R Z6756 u68 68) u82 82),Z2700,Z2700⟩,⟨Z3553,(R Z7292 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),(R Z4958 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1936 38),(R Z5991 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2987 u26 26),Z6889,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3763,Z7612,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7649,(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5000,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨(R u63 Z3025 63),Z6921,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,Z4120,(R (R Z7764 u46 46) u110 110),Z244⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5153,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2248 44),Z6414,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3216,(R (R Z7064 u46 46) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4626,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1503,(R Z5600 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6670,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7220 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4857 u72 72) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u44 Z1820 44),Z5785,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u38 Z2765 38),(R (R (R Z6814 u46 46) u68 68) u110 110),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3615,Z7363,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7672,(R u1 Z39 1)⟩,⟨Z1037,Z5020,Z1037,Z1037⟩,⟨(R u38 Z2044 38),Z6123,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3073,Z6979,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4327 u87 87) u96 96),(R (R Z7799 u46 46) u110 110),(R u79 Z341 79)⟩,⟨Z1364,(R (R Z5432 u87 87) u96 96),Z1364,Z1364⟩,⟨(R Z2342 u110 110),Z6490,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3244 63),(R (R Z7114 u46 46) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4724 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R (R Z7244 u46 46) u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z4890 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 Z1838 44),Z5837,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2871,(R (R (R Z6844 u46 46) u68 68) u110 110),Z2871,Z2871⟩,⟨Z3661,Z7431,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u72 72),Z7699,(R u1 Z102 1)⟩,⟨(R u86 Z1122 86),(R Z5054 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2105 u42 42),Z6163,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3120 u108 108),Z7000,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4464,Z7842,(R u1 Z415 1)⟩,⟨Z1413,(R (R Z5459 u87 87) u96 96),Z1413,Z1413⟩,⟨(R (R Z2501 u108 108) u110 110),Z6559,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3264,(R (R Z7148 u46 46) u110 110),Z3264,Z3264⟩⟩,⟨⟨Z586,(R (R Z4753 u72 72) u87 87),Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5713 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z6740 u68 68),Z2664,Z2664⟩,⟨Z3506,(R Z7270 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),Z4911,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,(R Z5954 u68 68),Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R Z6867 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3730,(R (R Z7584 u46 46) u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4062 u87 87),Z7731,(R Z166 u20 20)⟩,⟨(R u90 Z1265 90),Z5125,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R Z6218 u46 46) u82 82) u110 110),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3166 127),Z7034,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4534 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1456,(R (R Z5496 u87 87) u120 120),Z1456,Z1456⟩,⟨(R u113 Z2529 113),(R (R Z6616 u46 46) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7181 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R (R Z5747 u96 96) u120 120),Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z7329,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z785 79),(R Z4964 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5999 u68 68),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6897 u46 46) u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3769,(R (R Z7619 u46 46) u110 110),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,Z7653,(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R Z5006 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6931,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,(R Z4146 u96 96),Z7768,Z258⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5166,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2252 44),(R (R Z6436 u46 46) u110 110),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3226 u110 110),Z7073,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4678,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5606 u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z6692 u46 46) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z7228 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z702,(R Z4863 u72 72),Z702,Z702⟩,⟨Z1824,Z5824,Z1824,Z1824⟩,⟨(R u86 Z2797 86),(R Z6819 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3619,Z7376,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7684 u46 46) u110 110),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),(R Z5033 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2048,Z6135,Z2048,Z2048⟩,⟨(R u44 Z3085 44),Z6983,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z360,(R (R Z4358 u87 87) u120 120),(R (R Z7814 u46 46) u110 110),Z360⟩,⟨Z1381,(R Z5442 u87 87),Z1381,Z1381⟩,⟨Z2347,Z6522,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7128,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4736 u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5660 u96 96) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6721 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7248 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z738 15),(R Z4894 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1856,Z5858,Z1856,Z1856⟩,⟨(R Z2883 u24 24),(R Z6849 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3680,Z7450,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4006 u72 72) u96 96),Z7705,(R u65 Z128 65)⟩,⟨Z1145,(R Z5090 u87 87),Z1145,Z1145⟩,⟨(R u106 Z2112 106),(R Z6176 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,Z7007,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4482,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5463 u87 87) u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2509 49),Z6566,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7155,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4760 u72 72),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1736 u42 42),(R Z5726 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2672 u20 20),(R Z6746 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3522,(R Z7275 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z757 79),Z4917,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R (R Z5962 u68 68) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z6879 u46 46) u68 68) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3739,Z7589,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4077 u96 96),Z7738,(R u1 Z201 1)⟩,⟨Z1277,(R Z5135 u120 120),Z1277,Z1277⟩,⟨(R u44 Z2191 44),(R Z6226 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3186,(R Z7040 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4542 u96 96) u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1470,(R Z5501 u87 87),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R (R Z6639 u46 46) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R Z7190 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z648 79),(R Z4828 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1800,(R (R Z5751 u96 96) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2733 113),(R Z6776 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3581,(R (R Z7339 u46 46) u110 110),Z3581,Z3581⟩⟩,⟨⟨Z811,Z4981,Z811,Z811⟩,⟨Z1977,(R (R (R Z6014 u46 46) u68 68) u110 110),Z1977,Z1977⟩,⟨(R u90 Z2998 90),(R Z6904 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3794,Z7633,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29991 ok29991)
