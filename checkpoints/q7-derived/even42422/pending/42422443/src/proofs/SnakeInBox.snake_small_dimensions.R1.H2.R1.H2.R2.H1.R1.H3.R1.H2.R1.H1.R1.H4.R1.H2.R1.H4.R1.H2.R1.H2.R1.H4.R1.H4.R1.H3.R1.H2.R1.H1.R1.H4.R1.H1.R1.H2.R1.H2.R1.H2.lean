import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s30099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 1062947375842721842) (lf 57349)) (node (lf 810742502202319010) (lf 810733698323546136) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663171) (lf 8855364995867386429492) (lf 1663171) (lf 1663171)) (node (lf 140753663541484) (lf 990907379560972370) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342520455) (lf 756694358065217564) (lf 8707854110164899299410) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 131949449314328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 119854821228608) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250203) (lf 90169885884436) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 98966985769012) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 1080949679992782876) (lf 33538661720085) (lf 33538661720085)) (node (lf 778331) (lf 860288693830090772) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 9002812838871671652388) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 138551552344184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94300641405253634983526424) (lf 819749698234925100) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7315742795) (lf 16375513183) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 11946033202) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3375481) (lf 909834881834975292) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1134999473395925016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1908935) (lf 9297996782744185028662) (lf 1908935) (lf 1908935)) (node (lf 16846315731) (lf 7231790284410349322248) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 981874339434151964) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 774704903452196892) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055068520594) (lf 131949449314388) (lf 133055068520594) (lf 133055068520594)) (node (lf 114852675792889672658288700) (lf 111060607123476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496389) (lf 102265520832570) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 774711502937882664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892515) (lf 860288694903832612) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 945846087204864036) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 756683906530738192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102816351084699) (lf 9298086849239174463532) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584194667) (lf 105015708975160) (lf 7584194667) (lf 7584194667)) (node (lf 3506497) (lf 13556596796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1062970465587003452) (lf 11074084997)) (node (lf 101716168335525) (lf 1080962874132037656) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053955576127045770) (lf 1080966172667019322) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187076642734132) (lf 107761266884616) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94568470102148) (lf 981877088682983464) (lf 94568470102148) (lf 94568470102148)) (node (lf 92487031319405306755432466) (lf 810733702887145500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278171) (lf 108864469721158) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609204256988) (lf 7453367392674450538516) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 98966046916740) (lf 10939727936) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669479) (lf 9297996775047603634216) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 105014769451050) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 120957419880486) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 9297969740255699828752) (lf 1269903) (lf 1269903)) (node (lf 68723570860061) (lf 837765192497971246) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 127556167467068) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 129755660517446) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 89620666875928) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 32438747504683) (lf 5771886616) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 113255335444544) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077753) (lf 74772159889416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 85767678853148) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020317460381850) (lf 891787499385962504) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 765702101975515172) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598996) (lf 13087211604) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 92367030501416) (lf 35737953558569) (lf 35737953558569)) (node (lf 15503777959) (lf 13153894463) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 8707773021182350671910) (lf 3326251) (lf 3326251))) (node (node (lf 352291) (lf 927820693713305616) (lf 352291) (lf 352291)) (node (lf 516151) (lf 6863008549512073887796) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 945864779774967878) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 134155183489116) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 101160438956088) (lf 155655)) (node (lf 1368103) (lf 85767544340504) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 98964100251700) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986913395) (lf 1062964973599031378) (lf 7986913395) (lf 7986913395))) (node (node (lf 756683911430455428) (lf 878297595318222876) (lf 9003074085033454960744) (lf 756683911430455428)) (node (lf 59926403964965) (lf 756690503600504860) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 1080977167783460942) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 9002749779680795328532) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 107214464286772) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 981870488727535644) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810593) (lf 909832138022010900) (lf 1810593) (lf 1810593)) (node (lf 3178761) (lf 1044925280483246116) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 819734300642705424) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416630964) (lf 837764094462738476) (lf 12416630964) (lf 12416630964)) (node (lf 7181262891) (lf 97862910705714) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 134152364916786) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1062957271447273532) (lf 1335443)) (node (lf 8486322024707295297670) (lf 94562295316504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613961) (lf 1080963973643763766) (lf 1613961) (lf 1613961)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 89620667629596) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 774704905868115996) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 1135026961187029078) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067245805) (lf 127553281785876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801155093) (lf 102265521111098) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 6715425583125804515368) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 909832139095752740) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9003001990056021557284) (lf 3408153) (lf 3408153))) (node (node (lf 221207) (lf 756683910288834576) (lf 221207) (lf 221207)) (node (lf 1126004372998078618) (lf 1080958476085805100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584194605) (lf 105015709139000) (lf 7584194605) (lf 7584194605)) (node (lf 3195205) (lf 15570108476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 878287698908119056) (lf 909834882237677636) (lf 1613957)) (node (lf 128105521160359) (lf 1080963973643681816) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241787979) (lf 927843785873408058) (lf 6241787979) (lf 6241787979)) (node (lf 16443654324) (lf 120955406614536) (lf 16443654324) (lf 16443654324))) (node (node (lf 3154255887) (lf 783720904101576748) (lf 3154255887) (lf 3154255887)) (node (lf 102816485367955) (lf 819740899860201500) (lf 102816485367955) (lf 102816485367955)) (node (lf 104575551798932480008470554) (lf 127556167467103) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056863) (lf 9002893894868871446548) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 113262784577614) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 1080956277062369320) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986815079) (lf 105014769614890) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 7453286337776762372134) (lf 3195173) (lf 3195173))) (node (node (lf 855771900466610318) (lf 9297978747454954586128) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 35738221912093) (lf 837765196256067630) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584210991) (lf 909834889686761540) (lf 7584210991) (lf 7584210991)) (node (lf 3244369) (lf 129755928952906) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 107213926793240) (lf 8707773038774536716358) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 138546787123224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 113257751363648) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259417144) (lf 882780299124572168) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 1134992876326354972) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369947) (lf 990896930509520904) (lf 8389369947) (lf 8389369947)) (node (lf 1153058960071049406) (lf 107763145932836) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6107144219) (lf 131954482479190) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136297) (lf 1080956277599633448) (lf 66524279136297) (lf 66524279136297)) (node (lf 66528037642281) (lf 13557555274) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 11408998442) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 1080943082922999824) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 837768491032854580) (lf 1564847) (lf 1564847)) (node (lf 62129856946281) (lf 1062958376529264710) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539291) (lf 9002839868166017318962) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 8117450199120411656248) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 774711497837576216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 98964100268084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332403) (lf 1062970471157170268) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885902347) (lf 89620667170844) (lf 2885902347) (lf 2885902347)) (node (lf 1351139265865949220) (lf 8855193845887406506012) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 63227757748243) (lf 1135020364117229646) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926889558125) (lf 7453250299084138692628) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 981884785264377910) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 6641602578033813061672) (lf 134702322573477) (lf 134702322573477)) (node (lf 827459) (lf 1044916484390510612) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 882795692287361060) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020239958042) (lf 79170474541072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1531963) (lf 927836086473326636) (lf 1531963) (lf 1531963)) (node (lf 15906726059) (lf 909832140035276850) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 12348686392) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 945866977925742652) (lf 1409359877)) (node (lf 57727112241189) (lf 810743593928343576) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 100063611879478) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 747672308961034248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279621) (lf 774711505823563816) (lf 10537279621) (lf 10537279621)) (node (lf 1071961176664260774) (lf 7600842270470639566876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 1135039055815180400) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224719069) (lf 7453286327881157722132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840614172431630340) (lf 113260637044800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258007) (lf 6863008542915004121128) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315726437) (lf 1044940127917113380) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 6862999522521609830416) (lf 188431) (lf 188431)) (node (lf 35738222026797) (lf 1135001672419835948) (lf 35738222026797) (lf 35738222026797)) (node (lf 132507057873069) (lf 1062954527768805432) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 111063828348996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 990899676335702084) (lf 1105927)) (node (lf 128104447385737) (lf 927843783054671896) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315628107) (lf 1080966172667183162) (lf 7315628107) (lf 7315628107)) (node (lf 8121147479) (lf 801715504489578504) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 94568939257900) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 837755298235498524) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 860280996443275272) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 1098959680724140052) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1135020366734786638) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 927833887987056680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 1044940128319766570) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 1044926379994873894) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 837748703581650960) (lf 2214797329) (lf 2214797329)) (node (lf 68723570810925) (lf 927837186387722286) (lf 68723570810925) (lf 68723570810925)) (node (lf 110620845065368920025317422) (lf 990899682979577924) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342675) (lf 15838576720) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541129293831) (lf 10939269144) (lf 1062960569982255178) (lf 22541129293831)) (node (lf 102815948431499) (lf 5772050456) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 131948912214080) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615675) (lf 9002893888271801679880) (lf 8389615675) (lf 8389615675))) (node (node (lf 1225023081257508878) (lf 981880387217866798) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 64324987412517) (lf 927827293198991388) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 1062924286098661384) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 115459727441956) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 1080983770423492698) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023605) (lf 6862999537914772619308) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282196226605860044840) (lf 778320) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195187) (lf 120957688315946) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414894044227608610) (lf 1134986279256768528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705601568) (lf 9297996781644673400884) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13577380161132323242064) (lf 945866978798223434) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195235) (lf 8117450195821876772914) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 990893079265935416) (lf 1597573)) (node (lf 127005338443943) (lf 927833887449874456) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165191) (lf 1135006070466347060) (lf 13893165191) (lf 13893165191)) (node (lf 16443662547) (lf 1099005865245966440) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171595) (lf 89620667334684) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 6641602571436743295004) (lf 15906218149) (lf 15906218149)) (node (lf 102158438020456222074355730) (lf 131948912230484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329235005) (lf 97866467393556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 107214866481210) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 7600833269868454576168) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 860280998322323492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 8707745998485074772004) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 6641530507245635469328) (lf 14832345243) (lf 14832345243)) (node (lf 32439015923739) (lf 1080958476085624876) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 1044940128856637490) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 129754720993336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 120952453726268) (lf 4630683653)) (node (lf 31338833158153) (lf 819754091852234776) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181262859) (lf 927843783054721082) (lf 7181262859) (lf 7181262859)) (node (lf 68727329169461) (lf 9002776794681489833992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907479498884) (lf 878304193193394216) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 63225878470707) (lf 810733699129049116) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 105015306608690) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606975724) (lf 7748461254658811691028) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626117) (lf 13086933056) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 9297978760649094119464) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 12819185706) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 107763280150566) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 810727103535677456) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 9297969756748374245422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135039063399415980) (lf 108864469516348) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260743) (lf 127556503011396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 89619862028304) (lf 8707809066472044118084) (lf 4765048839)) (node (lf 1044928033423917192) (lf 102262634922008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315628101) (lf 8855419042361449857082) (lf 7315628101) (lf 7315628101)) (node (lf 16577781943) (lf 8117369107938839773192) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 94568939438124) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 837755300651417628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126020867820241098) (lf 105012487749640) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105591) (lf 91270471270436) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 119859854393428) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953558581) (lf 1080956277062533160) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040911047) (lf 11946156082) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 8707745999584586399782) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 981863889644290064) (lf 1319069) (lf 1319069)) (node (lf 95509714816837451367415836) (lf 981880382318870574) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16175194287) (lf 1062957277017636932) (lf 16175194287) (lf 16175194287)) (node (lf 3473751) (lf 129756465823826) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740061028098481635332) (lf 10939727896) (lf 1062964968028782672) (lf 9740061028098481635332)) (node (lf 129205167022219) (lf 119852807929880) (lf 129205167022219) (lf 129205167022219)) (node (lf 130855776862350) (lf 131948912230464) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715081) (lf 107214061633582) (lf 10805715081) (lf 10805715081)) (node (lf 64325524332597) (lf 1080949679992766492) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853149) (lf 860277698713649172) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 134151425392676) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 131954482544752) (lf 14698111123) (lf 14698111123)) (node (lf 35737953443865) (lf 810742498980167724) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175145129) (lf 14764728412) (lf 16175145129) (lf 16175145129)) (node (lf 3326259) (lf 8707746001783609655338) (lf 3326259) (lf 3326259))) (node (node (lf 99517413531813) (lf 1134986279257047056) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1080962874132135988) (lf 614467) (lf 614467)) (node (lf 141303419347177) (lf 1062960569982378058) (lf 141303419347177) (lf 141303419347177)) (node (lf 3211625) (lf 8117459203021131530290) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 8707854092572713254962) (lf 90117)) (node (lf 774711505958748292) (lf 837755296490422296) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1728707) (lf 927840487338524724) (lf 1728707) (lf 1728707)) (node (lf 140753663541480) (lf 990907373118521426) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731907717) (lf 878294296783290396) (lf 9003002015344788996178) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 1135039055815114776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 131949449314368) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 6567779561946705330196) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 107214463828020) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299813) (lf 85769960734748) (lf 64325524299813) (lf 64325524299813)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 828752495416639524) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 837764092986343468) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315742763) (lf 860288695843356722) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 115460666966066) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3424633) (lf 107757508788284) (lf 1204363)) (node (lf 8486322024707362447522) (lf 810742494416699416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630345) (lf 927841584031465526) (lf 1630345) (lf 1630345)) (node (lf 16846315699) (lf 7748299118475156291592) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 981891931620196380) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 774704903586414620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672121417788) (lf 9932767252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 981886984287633466) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 9297933724652820332584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990891) (lf 105014366797860) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1062939679261327396) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 756683907872915472) (lf 270363) (lf 270363)) (node (lf 138001260109995) (lf 1080958476085788716) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389501035) (lf 882810542673657912) (lf 8389501035) (lf 8389501035)) (node (lf 3522881) (lf 655420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 1098999263142838332) (lf 13221568645)) (node (lf 92919941079177) (lf 98964099989528) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173196812426) (lf 102262634971194) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664576181) (lf 111059801817096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 94568470151300) (lf 92369916461096) (lf 94568470151300) (lf 94568470151300)) (node (lf 102816619602099) (lf 9297969746852769595420) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694859) (lf 12818571344) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 7748515297854340235284) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 13087211584) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 927833887450071080) (lf 135802102669463) (lf 135802102669463)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 127554489745446) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 819734301314039824) (lf 1564827) (lf 1564827)) (node (lf 35738221977645) (lf 7600896323561772761134) (lf 35738221977645) (lf 35738221977645)) (node (lf 7584211051) (lf 134153237332028) (lf 7584211051) (lf 7584211051)) (node (lf 3359055) (lf 13556645962) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 107212852920344) (lf 9003056050843736145988) (lf 11208351879)) (node (lf 25841543503883) (lf 119852807749656) (lf 25841543503883) (lf 25841543503883)) (node (lf 44535523139599) (lf 113255469662272) (lf 44535523139599) (lf 44535523139599)) (node (lf 13872528070710259515496) (lf 1044909887320457224) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 837765199141748782) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 981870486714056732) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 97867541135396) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598984) (lf 138551552344148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 1134999473396301864) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076870068535266164902) (lf 13154902084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375405) (lf 1062940778772955174) (lf 3375405) (lf 3375405))) (node (node (lf 417827) (lf 927820693847523344) (lf 417827) (lf 417827)) (node (lf 516143) (lf 819754092523339828) (lf 516143) (lf 516143)) (node (lf 16040714415) (lf 990900782491205702) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 129757942218856) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 1098979471933276216) (lf 155659)) (node (lf 30239724216359) (lf 85767678558232) (lf 30239724216359) (lf 30239724216359)) (node (lf 13222035588) (lf 1135006070466052148) (lf 13222035588) (lf 13222035588)) (node (lf 8255348851) (lf 1062964968028889170) (lf 8255348851) (lf 8255348851))) (node (node (lf 1138699) (lf 810737553593761820) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 7600815248872875294748) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757764691) (lf 113257751412814) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727732084845) (lf 91269397528596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 1135006073083625524) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 9298140883638609985564) (lf 101716973740181) (lf 101716973740181)) (node (lf 17181671584) (lf 909808494965243924) (lf 17181671584) (lf 17181671584)) (node (lf 3211529) (lf 1062939679261163556) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962132) (lf 837748699420622864) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101717040857256) (lf 8855274919476792344620) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 12348522552) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1098986069003108412) (lf 1597587)) (node (lf 1384489) (lf 94563637493784) (lf 1384489) (lf 1384489)) (node (lf 15637979273) (lf 100063611715638) (lf 15637979273) (lf 15637979273)) (node (lf 68727597867123) (lf 738665109706276872) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537279627) (lf 107212853674012) (lf 10537279627) (lf 10537279627)) (node (lf 131403384971431) (lf 9297933718055750565916) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 131949449314390) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 129752305074196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801187861) (lf 107214866939962) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 810740296198815784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 945860936114782244) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8707908128071660404772) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 9297915697060171284496) (lf 221199) (lf 221199)) (node (lf 1126004372998013082) (lf 8855419034664868462636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389500973) (lf 945860937456959544) (lf 8389500973) (lf 8389500973)) (node (lf 3227973) (lf 15838576700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 756694357259911184) (lf 7748542345840383574084) (lf 11074183301)) (node (lf 128104447402121) (lf 100063611633688) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315529803) (lf 9298086856935755857978) (lf 7315529803) (lf 7315529803)) (node (lf 138554908754100) (lf 127552476479496) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5301739535) (lf 810742501865848876) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 819740902141902876) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 129755190755423) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 113262784593998) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 92367030321192) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274567) (lf 945860936517435434) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 891803990382575654) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 837748699823554576) (lf 2214830105) (lf 2214830105)) (node (lf 68723839311917) (lf 95663149285422) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449960527) (lf 909834883244310596) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 14093533264) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 95668450738200) (lf 1062958370958999622) (lf 13356032135)) (node (lf 102816082665643) (lf 113255469662232) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 1135020364117164096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710125199416) (lf 7748515291257270468616) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 44531361898505) (lf 95668451049518) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 927827290783072284) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869853) (lf 1044940126038065160) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 108862657576996) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107127819) (lf 13087211606) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136281) (lf 1134999473396580392) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044900) (lf 13556768842) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 107763548586026) (lf 3457327) (lf 3457327))) (node (node (lf 1466531) (lf 1134986279256752144) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 837768492375031860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129722695761) (lf 1062958370959122502) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 891810587452342322) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 8707746009480191049784) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 810740295393411096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 981883682867068980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 1062970465587028060) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033385995) (lf 107212853215260) (lf 5033385995) (lf 5033385995)) (node (lf 11611234469) (lf 756690507358601244) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020456222141603906) (lf 1080977168320561230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889558077) (lf 7748398204264028389396) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161207443) (lf 100066497855542) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 6715389554328785485864) (lf 134702322573461) (lf 134702322573461)) (node (lf 876647) (lf 1062954525352886292) (lf 876647) (lf 876647)) (node (lf 3457291) (lf 7748515306650433257508) (lf 3457291) (lf 3457291))) (node (node (lf 10478164998020038606868) (lf 1080943082922508304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064487979) (lf 94563637657644) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943819) (lf 105015306485810) (lf 16040943819) (lf 16040943819)) (node (lf 3309885) (lf 115461069619256) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 990902974870536252) (lf 2483101701)) (node (lf 31338833174537) (lf 819750793317302296) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107553867) (lf 1080963973643943990) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867061) (lf 93467615510536) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11611021445) (lf 783718705078321192) (lf 11611021445) (lf 11611021445)) (node (lf 1071961176664260750) (lf 783712102706954268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 105013293342740) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224653533) (lf 9002812830075578630164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 113262784528448) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 819747495453573160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 1062954526426628132) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 97867675353126) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 810727102059282448) (lf 778263) (lf 778263)) (node (lf 35738222026781) (lf 810743594733699118) (lf 35738222026781) (lf 35738222026781)) (node (lf 139104127639725) (lf 1098983324787834936) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162439) (lf 13153992772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 837759150552727568) (lf 1062957271447371844) (lf 1006706695)) (node (lf 128105521160329) (lf 102260219002904) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241787973) (lf 102262635135034) (lf 6241787973) (lf 6241787973)) (node (lf 8121147447) (lf 7231925392399170682888) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 107213926957100) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 837755298369716252) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 12818907144) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 8117513229723985657876) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 927833890268758056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 1062954526829281322) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1062940778772791334) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 9297996761853464100880) (lf 4362346521) (lf 4362346521)) (node (lf 68723570810909) (lf 927837186521940014) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 16375513168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271621) (lf 13086752792) (lf 1098989367538090058) (lf 13745036271621)) (node (lf 129205167038635) (lf 131948912214040) (lf 129205167038635) (lf 129205167038635)) (node (lf 130855776895174) (lf 8053751872) (lf 130855776895174) (lf 130855776895174)) (node (lf 8255135803) (lf 909801896888844296) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728584) (lf 1080959579020197934) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 9298086840443081441308) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556701) (lf 1098953083654234120) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 120957285662756) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 119859854639194) (lf 12550643867) (lf 12550643867)) (node (lf 31339638497305) (lf 810742495222071340) (lf 31339638497305) (lf 31339638497305)) (node (lf 13282196226605860028456) (lf 14094426194) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227955) (lf 127554758180906) (lf 3227955) (lf 3227955))) (node (node (lf 88255274378863047984037892) (lf 981863891657768976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705568800) (lf 927840484519837748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13577380161132323209296) (lf 990902975072010314) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3309923) (lf 8707746006181656166450) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1062950674377605176) (lf 1138823)) (node (lf 100616656707719) (lf 92364614205464) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 837769590544482358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662515) (lf 1099008064269221996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 107212853379100) (lf 1269899) (lf 1269899)) (node (lf 129753983303844) (lf 6862963500321660567580) (lf 129753983303844) (lf 129753983303844)) (node (lf 133605361344659) (lf 8053768276) (lf 133605361344659) (lf 133605361344659)) (node (lf 68726792364093) (lf 101165002326036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 927848738104918074) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 774711500521963560) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 12819136548) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 9002893903664964468772) (lf 3490065) (lf 3490065))) (node (node (lf 10805813397) (lf 702640712344371216) (lf 10805813397) (lf 10805813397)) (node (lf 94905178124558541550665754) (lf 94566053576748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 134152767569976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 129749620490300) (lf 4630814725)) (node (lf 57728185999397) (lf 98960341893144) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 102260219052090) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389300) (lf 97865662087176) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771571773572) (lf 92369916002344) (lf 85771571773572) (lf 85771571773572)) (node (lf 92484965266054652776169490) (lf 810733700471226396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248672278) (lf 105015709261880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975708) (lf 9002839851673342902292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 119857706909760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 837761893963087912) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 11409285162) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 108862791794726) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 8043591143241168617488) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 819750793988456494) (lf 68723570860085) (lf 68723570860085)) (node (lf 131957302050988) (lf 111057050353724) (lf 131957302050988) (lf 131957302050988)) (node (lf 3293511) (lf 129755526299716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 107212048072720) (lf 9002956971651933814852) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1135009369000722456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285802479684) (lf 981886981401952314) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 135805928259766) (lf 8707664918298619166728) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13892722831) (lf 981879287706239020) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 9297996768450533867548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 990912328639266970) (lf 882810539452432392) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105583) (lf 747687702123823140) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 131948912214051) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 92367030485032) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040911015) (lf 12819300408) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8117459196424061763622) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 1080943082922835984) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 1080959575597416494) (lf 1564735) (lf 1564735)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 134154512400466) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061028098951421958) (lf 13087211544) (lf 1098993765584617552) (lf 9740061028098951421958)) (node (lf 6862972516324592599178) (lf 131948912230424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071970524325265550) (lf 8053768256) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 1135002774548742190) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339638464533) (lf 85769960718364) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105585) (lf 6789203550022498926628) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 1135039058432458864) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023593) (lf 9297969755648862617644) (lf 66524816023593) (lf 66524816023593)) (node (lf 131957033582760) (lf 15570821224) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359031) (lf 101167015591986) (lf 3359031) (lf 3359031))) (node (node (lf 95119098552453) (lf 756690501989793816) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 98964100087860) (lf 680003) (lf 680003)) (node (lf 1153054011731837160) (lf 1098989372571549770) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3260777) (lf 909824986633027634) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 882806686598266936) (lf 155653)) (node (lf 810740302977712260) (lf 85766202163224) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 981883680853753908) (lf 1613893) (lf 1613893)) (node (lf 140753663525096) (lf 1044950575089516626) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11342520453) (lf 774708756574732316) (lf 9003074072938827055186) (lf 11342520453)) (node (lf 1417261) (lf 6346436651858344083484) (lf 1417261) (lf 1417261)) (node (lf 1513271052884099088) (lf 1135039055815114816) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846119099) (lf 7231862348601457147924) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 981883685752750132) (lf 3422740499) (lf 3422740499)) (node (lf 64325524299797) (lf 1134992876326535196) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9002839860469435924516) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 756683904919994384) (lf 33537051025429) (lf 33537051025429)) (node (lf 101717040857256) (lf 7600896322462261133356) (lf 101717040857256) (lf 101717040857256)) (node (lf 8255266891) (lf 97860763222066) (lf 8255266891) (lf 8255266891)) (node (lf 3326265) (lf 120958225186866) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3449251) (lf 945863679390810172) (lf 1335435)) (node (lf 8486285992611741450374) (lf 819749693805658136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637995657) (lf 100061195796534) (lf 15637995657) (lf 15637995657)) (node (lf 16309182643) (lf 8707529810309797806088) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 1080953531236483100) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 8043555121041219354652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 1080983764853276758) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852565098911132447113276) (lf 115458653700116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190542357) (lf 981891933633462330) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 783718699776720936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925315) (lf 882810541331480612) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 8117513238520078680100) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 756683908007133200) (lf 270351) (lf 270351)) (node (lf 855786745484361882) (lf 94566053740588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389533805) (lf 891817741928415288) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 14093533244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3539327) (lf 8707755023276515573828) (lf 1220741)) (node (lf 128104447402149) (lf 837769590141796376) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478159274122) (lf 1135009369000771642) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913441010) (lf 9127460872) (lf 16913441010) (lf 16913441010))) (node (node (lf 1171471) (lf 107213658980392) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 6863008536317934354460) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033349713947) (lf 115461539487826) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056887) (lf 8117450179329202356244) (lf 1056887) (lf 1056887))) (node (node (lf 98966516703364) (lf 138549404860480) (lf 98966516703364) (lf 98966516703364)) (node (lf 100617327796375) (lf 92364614402088) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 891817740988891178) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 129753513033766) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 819734302656217104) (lf 1237135) (lf 1237135)) (node (lf 35738221977629) (lf 837765193840148526) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584211047) (lf 891820491177246788) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 120959835799626) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 107213658325016) (lf 9003074065242245660740) (lf 13355835527)) (node (lf 58827026571307) (lf 131948912050200) (lf 58827026571307) (lf 58827026571307)) (node (lf 61028331806791) (lf 981897974504865856) (lf 61028331806791) (lf 61028331806791)) (node (lf 13872528070710259515448) (lf 1062924286098374664) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 95668450885678) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 1080949679992602652) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869909) (lf 945860934235734024) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 101166076067876) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 119857706909782) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 981877085797302312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1908841) (lf 13154115652) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 97867943788586) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 927820696129224720) (lf 1351843) (lf 1351843)) (node (lf 1564859) (lf 819754093865517108) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 1044943978019749958) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473755) (lf 134156257230956) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 882806687403638840) (lf 548875)) (node (lf 30239724199943) (lf 1080949679992307736) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 981883680853770292) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885804043) (lf 819744752848519196) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 756690504942682140) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026200147) (lf 981897974504931406) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727732084797) (lf 93468420816916) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1080949680529866780) (lf 134702591025331) (lf 134702591025331)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 1098968476816998436) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875818004) (lf 79169132363792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416630952) (lf 837764096744439852) (lf 12416630952) (lf 12416630952)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 107764488110136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 108857020432444) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1080958476085461016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908873) (lf 1135007169977516086) (lf 1908873) (lf 1908873)) (node (lf 66528306159701) (lf 7231862342004387381256) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11611021451) (lf 1134996726765027356) (lf 11611021451) (lf 11611021451)) (node (lf 131403384971407) (lf 6641611578635998052380) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1135039055815114838) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067180253) (lf 134150351650836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83417800140907063963435012) (lf 1135009371618508858) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 810740297540993064) (lf 30239992635415) (lf 30239992635415)) (node (lf 1597603) (lf 945846088077295652) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 9003074047650059616292) (lf 3490073) (lf 3490073))) (node (node (lf 516123) (lf 774698306382430224) (lf 516123) (lf 516123)) (node (lf 9224227823600260169882) (lf 1080958476622889004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 110016824881924623630630956) (lf 990896933730746424) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 16375513148) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 8707773037675025088580) (lf 13221666949)) (node (lf 101716168319113) (lf 1135007169977434136) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241738821) (lf 102260353433658) (lf 6241738821) (lf 6241738821)) (node (lf 16913440948) (lf 129751499767816) (lf 16913440948) (lf 16913440948))) (node (node (lf 3154239499) (lf 819749701120606252) (lf 3154239499) (lf 3154239499)) (node (lf 133602810945683) (lf 837755296893321244) (lf 133602810945683) (lf 133602810945683)) (node (lf 104576584825608357357895706) (lf 860268901815189512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 9002920916466635718676) (lf 1007727) (lf 1007727))) (node (node (lf 5838659603) (lf 1080977173353726030) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 1134999473396121640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 945849386612178986) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 909818389160493094) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 837748701165731856) (lf 2214830097) (lf 2214830097)) (node (lf 68723839311901) (lf 981880382318706734) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927759) (lf 945863686705791044) (lf 7449927759) (lf 7449927759)) (node (lf 3195219) (lf 14764703824) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 98966985670680) (lf 945866977925791818) (lf 1122313)) (node (lf 96218878664843) (lf 1080977167783411736) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 5772050496) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 8117450172732132589576) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 107214061338670) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299827) (lf 927827290917290012) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 1044909887320743944) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 111061680865316) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 138549404860502) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542185) (lf 783720897457799212) (lf 35737953542185) (lf 35737953542185)) (node (lf 13282160193960349040680) (lf 655423) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 111062083518506) (lf 3506479) (lf 3506479))) (node (node (lf 1351717) (lf 981863889644470288) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 8855274923874838855732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13577380161132323242088) (lf 1098987173548294214) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3514795) (lf 1098976173398392882) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 9002893914660080746552) (lf 1204357)) (node (lf 100617059377319) (lf 819747494782369816) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 1080962874669400116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 1098999268176199772) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 927831143905607708) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 9297915703657241051164) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 1135020364117508174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366109) (lf 8117333085738890510356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 6862963506918730334248) (lf 101716973625493) (lf 101716973625493)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 8117450188125295378468) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020239958036) (lf 79172890460176) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064487963) (lf 94563771875372) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787)) (node (lf 3326269) (lf 120958627840056) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 1062960569982206012) (lf 4630585349)) (node (lf 57728185999399) (lf 95661806960664) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181295691) (lf 1080963974181027894) (lf 7181295691) (lf 7181295691)) (node (lf 66528306044981) (lf 7231889363602151653384) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11611119761) (lf 819747502097350696) (lf 11611119761) (lf 11611119761)) (node (lf 1071961176664227982) (lf 8855220867485170778140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 105014769737770) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664527069) (lf 828743699323617300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371656237060) (lf 13086916672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 819747496795750440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 1098983323445657636) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 101166210285606) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 7600869285471334072336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 810743596075876398) (lf 68723839311931) (lf 68723839311931)) (node (lf 139104396091565) (lf 107764957872188) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 115461874925636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 89619861864464) (lf 1098986069003206724) (lf 2617319431)) (node (lf 828755251310133384) (lf 981886979388424216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315529797) (lf 1135009369000935482) (lf 7315529797) (lf 7315529797)) (node (lf 7986667575) (lf 7453286321284087955464) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 94568939421740) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 8043618171436002656284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733373595) (lf 860285394489851912) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 9002956945263654748180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 100065692762246) (lf 10939449428) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 92364748783656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 1098983323848310826) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 7453367402570055188518) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 927820693310537744) (lf 4362346513) (lf 4362346513)) (node (lf 68723570745373) (lf 8043708253324154880046) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194343) (lf 1044942878508122180) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 120960372670546) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541666230281) (lf 13086916632) (lf 9002956974950468698186) (lf 22541666230281)) (node (lf 102816082649227) (lf 8053751832) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813011087502) (lf 138546787287104) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980599027) (lf 8707773004689676255240) (lf 16980599027) (lf 16980599027))) (node (node (lf 1225023081257508872) (lf 1080971124630487086) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 33538930286629) (lf 85767679016988) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389369885) (lf 1098983321566609416) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 127554355527716) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119913) (lf 810742496564248620) (lf 66524279119913) (lf 66524279119913)) (node (lf 16175145191) (lf 14093639762) (lf 16175145191) (lf 16175145191)) (node (lf 3277107) (lf 129753781469226) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414891845003001860) (lf 9298140877041540218896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 98961684168756) (lf 565315) (lf 565315)) (node (lf 13577380161132188991568) (lf 1044946171204460618) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342691) (lf 7453376416366379712562) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 9002956965054864048184) (lf 1204359)) (node (lf 127005875314855) (lf 1080956277062172696) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630405) (lf 837769591886659638) (lf 1630405) (lf 1630405)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400971) (lf 89620667351068) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 774704902110019612) (lf 1433647) (lf 1433647)) (node (lf 133055538421954) (lf 138546787303508) (lf 133055538421954) (lf 133055538421954)) (node (lf 114852675792889672658419804) (lf 9932603412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 102265520816186) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 774711500656181288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990887) (lf 11006631972) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 909817290051633188) (lf 3522833) (lf 3522833))) (node (node (lf 14832378013) (lf 702640712478588944) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550600218) (lf 1135001672419377196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224444023324234301610) (lf 1062947375842844722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 13153894460) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122437) (lf 3383707) (lf 134148203872316) (lf 1122437)) (node (lf 57727112224777) (lf 927840484519739416) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 102260353269818) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434528969722038816768052) (lf 101164197019656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 94567664795780) (lf 107213658521640) (lf 94567664795780) (lf 94567664795780)) (node (lf 92487031319406406334308386) (lf 810733700605444124) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 12818571324) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606910172) (lf 81369229656084) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 119859854393408) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 837761895305265192) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693605) (lf 860285396771553322) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 111061815083046) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 8855247882485865283600) (lf 1564833) (lf 1564833)) (node (lf 33539064438813) (lf 7600878309163263246382) (lf 33539064438813) (lf 33539064438813)) (node (lf 138554371817644) (lf 6375997500) (lf 138554371817644) (lf 138554371817644)) (node (lf 3342663) (lf 134153572876356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 107212048367632) (lf 8707854102468317904964) (lf 10134560903)) (node (lf 1044936279962452104) (lf 113254932676632) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1495254456089575492) (lf 1080966173204283450) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 66528440393833) (lf 9002812823478508863496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222795) (lf 94568939716652) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 927827290380304412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820241050) (lf 882780300131205128) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105535) (lf 7453232293481722200100) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 131948912214083) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 1134999473396285480) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577781959) (lf 1564732) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 909818389563260966) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 79172890787856) (lf 303139) (lf 303139)) (node (lf 532543) (lf 95665565368366) (lf 532543) (lf 532543)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 127558113624156) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740061028098951421956) (lf 138549404860440) (lf 1062970465587003472) (lf 9740061028098951421956)) (node (lf 8633913991695816810658) (lf 8053768216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 138546787303488) (lf 7583965263) (lf 7583965263)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 1134992876326518812) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353181) (lf 12819005460) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 801730897652367396) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1135039060579942512) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023577) (lf 6863008545114027376684) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925227) (lf 15839256684) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 11945869362) (lf 3424567) (lf 3424567))) (node (node (lf 99517145063557) (lf 774704900767711256) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 1135006070465888308) (lf 1614019) (lf 1614019)) (node (lf 1153054011731837160) (lf 120959097602128) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309929) (lf 945853783786258482) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 909828284765143096) (lf 286725)) (node (lf 810742502000967812) (lf 927827290380009496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5704818693) (lf 1080962874132299828) (lf 5704818693) (lf 5704818693)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771))) (node (node (lf 11342585993) (lf 783715955829489692) (lf 9003074078436385194076) (lf 11342585993)) (node (lf 33538124898341) (lf 6862945485923151052828) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 113255469711438) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 7748371182666264117268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 98966986227764) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 8855419025868775440412) (lf 64324987297813) (lf 64324987297813)) (node (lf 2105565) (lf 891817739512496148) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 90165322678308) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477269) (lf 810727101253746704) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717040857256) (lf 837764094328520748) (lf 101717040857256) (lf 101717040857256)) (node (lf 8255266859) (lf 105015306321970) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 129754318340146) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3506553) (lf 990899676335603772) (lf 1597579)) (node (lf 8486322021408760414342) (lf 837764092583575576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1908933) (lf 100061330014262) (lf 1908933) (lf 1908933)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 1080971123422527516) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 8855211860285916020764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 119854821228630) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792886373586534460) (lf 120956211920916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29138736029701) (lf 1080971125435793466) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098979476296204436) (lf 783718702192640040) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1925283) (lf 891817740586237988) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 9002956954059747770404) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 8855193839290336739344) (lf 778273) (lf 778273)) (node (lf 1126004372998078634) (lf 1135001672419541036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68727060930605) (lf 909832140437930040) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 14764703804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 89619861536784) (lf 9002902928456405270596) (lf 1351813)) (node (lf 101716168335497) (lf 100059853537304) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432453) (lf 927843783591706682) (lf 5436432453) (lf 5436432453)) (node (lf 138554908754100) (lf 115457848393736) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1140973579) (lf 1134999476013858856) (lf 1140973579) (lf 1140973579)) (node (lf 133602945179827) (lf 819740899725983772) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961290) (lf 120959097626716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056879) (lf 8707745989688981749780) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 138551552344128) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 92364748619816) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449944167) (lf 909832139498405930) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 134151559610406) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 819734305072136208) (lf 1564815) (lf 1564815)) (node (lf 68723839311925) (lf 8043618181331607306286) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584211023) (lf 891820484734795844) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 127556905664586) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 94568939094040) (lf 7748542346939895201862) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 8053587992) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523106831) (lf 1080977167783411776) (lf 44535523106831) (lf 44535523106831)) (node (lf 13872496543863466164280) (lf 7453367386077380771848) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 107214061174830) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 85769960554524) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 945830694914506760) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 11006345252) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 119859854393430) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 9298140890235679752232) (lf 31339772715033) (lf 31339772715033)) (node (lf 66528037642343) (lf 13289119814) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 101166478721066) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 79170609250320) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 819754096281436212) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 828760191998033970) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7748515317645549535288) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 85769960259608) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 1080962874132316212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679219) (lf 1044956066809110620) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033287691) (lf 837759151358033948) (lf 5033287691) (lf 5033287691)) (node (lf 1351139265865949226) (lf 756690505076899868) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 50033618214931) (lf 113257751429198) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732019261) (lf 7231889370199221420052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161191059) (lf 100066497396790) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9298239962830412316700) (lf 99517816152213) (lf 99517816152213)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7453367401470543560740) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 927820693310210064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416614568) (lf 9297996777246626889772) (lf 12416614568) (lf 12416614568)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091)) (node (lf 3178813) (lf 111063023042616) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1089541) (lf 3375485) (lf 111056043720764) (lf 1089541)) (node (lf 22542605918217) (lf 94566053412888) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556637982856) (lf 1080963973643927606) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727597867109) (lf 91268592222216) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11611119755) (lf 1135014318951071772) (lf 11611119755) (lf 11611119755)) (node (lf 855780147877691534) (lf 783712101364776988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 138546787582038) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719085) (lf 7231925398996240449556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371656237074) (lf 1135014320964337722) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424633258023) (lf 810740299956912168) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089999768120737954) (lf 990896932388569124) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3375389) (lf 93469628776486) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 783705505637187600) (lf 778267) (lf 778267)) (node (lf 35738222026805) (lf 9298239971626505338924) (lf 35738222026805) (lf 35738222026805)) (node (lf 139104396091627) (lf 1044940129259290680) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 108864805060676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 783715955024183312) (lf 9002920942854914785348) (lf 13221798021)) (node (lf 128105521160357) (lf 102258876825624) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315480645) (lf 981886979388637242) (lf 7315480645) (lf 7315480645)) (node (lf 2023543) (lf 134149546344456) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 837764099630121004) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 7600896313666168111132) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 860277697908342792) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 1062930883168305172) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 113262784872526) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 927833887852838952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 990896932791222314) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 91264834306086) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 837748701299949584) (lf 4362346525) (lf 4362346525)) (node (lf 33538661785629) (lf 95665565204526) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449731119) (lf 945863680263340100) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 15570108496) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 102265520603160) (lf 990902974870585418) (lf 13745036271623)) (node (lf 129204361732267) (lf 1135020364117164056) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 119852807913536) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 8707745983091911983112) (lf 8389615707) (lf 8389615707))) (node (node (lf 1225023080250851336) (lf 95668451065902) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 29140480991253) (lf 8043708243428550230044) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369941) (lf 1062954524547579912) (lf 8389369941) (lf 8389369941)) (node (lf 8658067521) (lf 11006509092) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 138551552344150) (lf 10537361555) (lf 10537361555)) (node (lf 35737953542169) (lf 783720898799976492) (lf 35737953542169) (lf 35737953542169)) (node (lf 13282196222757368004648) (lf 1564752) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 11409162282) (lf 3162419) (lf 3162419))) (node (node (lf 88253503491431971867082756) (lf 79172890968080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241696) (lf 837768494790950964) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577312605488510992464) (lf 111063492853834) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162467) (lf 882803388868755506) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 909828285167910968) (lf 1335429)) (node (lf 96218610196615) (lf 92363272028184) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503843527) (lf 9298239976024551850036) (lf 15503843527) (lf 15503843527)) (node (lf 16846332147) (lf 1062977068226936936) (lf 16846332147) (lf 16846332147))) (node (node (lf 9814001136677396004875) (lf 927848736091652124) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 15906218155) (lf 6420241642551826022428) (lf 15906218155) (lf 15906218155)) (node (lf 102158438020455122562727954) (lf 119852807929940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366077) (lf 8707628896098669903892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 102265520652346) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 774711499179786280) (lf 134702591025317) (lf 134702591025317)) (node (lf 942187) (lf 1098983322371915796) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 8560172045895129923620) (lf 3408145) (lf 3408145))) (node (node (lf 10537361557) (lf 1134986279256260624) (lf 10537361557) (lf 10537361557)) (node (lf 33539064422427) (lf 981879282807078956) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846250187) (lf 990896933328093234) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 115454224498748) (lf 2483200005)) (node (lf 57727112241161) (lf 95663149137944) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214667) (lf 1135007169977974838) (lf 5302214667) (lf 5302214667)) (node (lf 66528305913909) (lf 8707628889501600137224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11611119749) (lf 837761900606865448) (lf 11611119749) (lf 11611119749)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1564767) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445872513900345131228) (lf 7231952420594004721684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626131) (lf 10939449408) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 819747499211669544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258149) (lf 12819152934) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 11140562982) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 810727103401459728) (lf 1319067) (lf 1319067)) (node (lf 33539064504365) (lf 810743598491795502) (lf 33539064504365) (lf 33539064504365)) (node (lf 138554573168874) (lf 107758515421244) (lf 138554573168874) (lf 138554573168874)) (node (lf 3227975) (lf 120959433146436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 107212047908880) (lf 8117513256112264724548) (lf 4764803079)) (node (lf 1044936279962468516) (lf 1080966172666970136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315628113) (lf 981886979388653626) (lf 7315628113) (lf 7315628113)) (node (lf 16577880247) (lf 7748434226463977652232) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 107213927120940) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 8855274910680699322396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139035) (lf 860288693024784392) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 9003001981259928535060) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 13086933076) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 981877083783987240) (lf 1515577) (lf 1515577)) (node (lf 15638257831) (lf 12819251250) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 882796791798988838) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 79170474868752) (lf 10805813393) (lf 10805813393)) (node (lf 95509714830349899919687708) (lf 95663283666990) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16175194319) (lf 1044942872669577284) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 127557442535506) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061023700435124228) (lf 131954482479128) (lf 8707854105766852788298) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 138546787287064) (lf 129205167055019) (lf 129205167055019)) (node (lf 130855776895118) (lf 119852807929920) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980599019) (lf 1062924286098538504) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956873) (lf 95668451344430) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 981870486714220572) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 1098953083654496264) (lf 16980353243) (lf 16980353243)) (node (lf 17249050865) (lf 129753378816036) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119897) (lf 8855247897879028072492) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257833) (lf 14765514844) (lf 15638257833) (lf 15638257833)) (node (lf 3309875) (lf 7453367404769078444074) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414894044026257412) (lf 1080943083460100112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 98961818386484) (lf 581699) (lf 581699)) (node (lf 132507192107241) (lf 1062960575552520266) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178857) (lf 7748524321546269409330) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 8707854095871248138296) (lf 1335431)) (node (lf 100617059360903) (lf 92367030124568) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 837769594302578742) (lf 15637995717) (lf 15637995717)) (node (lf 16577880243) (lf 81372987424776) (lf 16577880243) (lf 16577880243))) (node (node (lf 1663115) (lf 107212853395484) (lf 1663115) (lf 1663115)) (node (lf 25841409253391) (lf 7600833263271384809500) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860928987282) (lf 1080983764853276756) (lf 119860928987282) (lf 119860928987282)) (node (lf 114852675792889672658419772) (lf 107762072190996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46730922074131) (lf 107214866645050) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296319140) (lf 8043555127638289121320) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 8707773020082839044132) (lf 3178773) (lf 3178773))) (node (node (lf 14832345237) (lf 6346436645261274316816) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124557991190806554) (lf 927836086876094508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1941613) (lf 1098983324385181746) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 13288128572) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1098993765584617532) (lf 10000343173)) (node (lf 57728185999369) (lf 98961684070424) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 981886979388473402) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676543674628493180980) (lf 9127297032) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 94568470151306) (lf 92364614205475) (lf 94568470151306) (lf 94568470151306)) (node (lf 92487031301390908245950482) (lf 8855247889082935050268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 107764958093380) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 1098959680723976212) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966516703378) (lf 131954482479168) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107859607) (lf 837761897721184296) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564549) (lf 860288695306485802) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 11140726822) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 810727105817378832) (lf 1269911) (lf 1269911)) (node (lf 68723570860077) (lf 819750795330633774) (lf 68723570860077) (lf 68723570860077)) (node (lf 138554573168812) (lf 115455096930364) (lf 138554573168812) (lf 138554573168812)) (node (lf 3391821) (lf 13288210502) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 1134996725959720976) (lf 9003002007648207601732) (lf 11208302727)) (node (lf 1400875) (lf 5637668888) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 70926621122665) (lf 882780298319200264) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 1135001675037114412) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 85767544635420) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 891817738707189768) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056439) (lf 93469494558756) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 131954482479188) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136309) (lf 1080956277062549544) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577781927) (lf 778300) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 7748542329347709157414) (lf 3260715) (lf 3260715))) (node (node (lf 319523) (lf 1134986279256588304) (lf 319523) (lf 319523)) (node (lf 516155) (lf 1135002771931168814) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 945864786217418822) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 129757136912476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 138551552344088) (lf 1099008059235991632) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 138546787303448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 1080983764853276736) (lf 5436465169) (lf 5436465169)) (node (lf 16846315707) (lf 9003074032256896827400) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 837768497676632116) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864341) (lf 981870486714236956) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297944732) (lf 860285395295158292) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 801730898994544676) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 138549404860536) (lf 14698373275) (lf 14698373275)) (node (lf 66524279021593) (lf 819749694476828716) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449976939) (lf 16376127604) (lf 7449976939) (lf 7449976939)) (node (lf 3473719) (lf 107764085456946) (lf 3473719) (lf 3473719))) (node (node (lf 99517413499013) (lf 783712100156669976) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 927840484922605620) (lf 1630403) (lf 1630403)) (node (lf 132507124990184) (lf 134153237332048) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342697) (lf 990889780731052082) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p30099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f28d4cef909723ba28d3c5d90c0546960928c08a34703ec03182248e572094395473d8e7a06d28d0c0390811467e099919da27210223edc7ed0fb51df6412877ca33709ac1d251998442004410251978c7a465620487af1035464e0808b36a3231c9440d518f8b5e14ba8c6c17d0289462e0358561083546260f5867b0cea0b728c3c0e101ba00b2204c3f50811461600c80c28043147c01082249e0b05ec78244a1880612828c1c3e901b241aa8c0c1e50aae030c0088226a0af12c482b517f82fa03540e447398f4a1ce28bec16d0ce61224265517b8cf60e9a8bcc5d50ba614ba411c825104545de8bb9179142e0d9450a517986fa0dac599517786fe0da41bd8a4690cb45dc432837d117945de1bf837b10e545d66388c79091231fa8b9c5570af543f6297857b221a43f28b8c76f0f4d45be76b905f095e420a59bc3f5007204c489c8408894318942504a4b966e292a573cb8d15ce2b641d88aa8a07f1bdc2da86b8a0573afc81f84af205545b67de8ead095e3f6a250c119094145ae5338a59076228ba8b4c6f721fa457429748c5918a250c1bc887a988710042cd852e971b310c5cd83b31719459e02382990185459628f8021044d0ea61f283a89857010402f80888ec31e5c3b04b3798560de41b18b3698572d2c1b38c2a8817013c2054a4b9496287c1b08a66a2c7043c2515161803a02228afc05f044d45762af855b0dd10afe0f182be98870ef41e48c4295f72bec62983b318e5456e201810f0941456633d83a8a1fb1bdc87e5157880612828aac5b30a5d454e2a580570ade01e4827c7fd0e1f1fac3875047a08e413c23090548f67079c2ab82228ed31ecc3b4515181920a9a1d5c3e50755453e1f2867b075545362cd80a90501452e37586330d410ad61f482b4840f07941888206a29314d42b75147856245162f085dd0a5d450e29a840897cf07941208351045128e68528a3922862f8c1be8be6a2870d8c1b58bfa947342945218a3906ca28ea8a0c3e50c2e186c1d3513f83c2025413447af8fd61eba89ec04f04091c963f58724a277011c10351398f621c9e3cb87269cfb013c0614e799cf239f42568e6ca26f146c28e86869cef158473b51358256063a899c0db08ed44c62e483e301920a92897c6ef07dd1b0605a80af0d82018c016512783ca0c6c893512d8ede1c7a895c1db22151dbe415876ea253079418a912780960812892d1250a8214f483251259e3214e478d51239dd208bc79c44a58232129219ac3e10669448638587a8a23f0ffc03280e50835447619c8e76a23700b485782d306a144661499117808e030a88ac09f087d444e0ba8171087d444641e87688e6320cc398510f8f661f0a886c6770cea14ba885c0d901f5080e7778f3f045e3912061c1e5040502fe05f8013018508960f38224a153027c2204e7783ce42a2739cfd1089e3f0a734ce691cee113c7395109835603c2883c1690999428607290a0a20b027c22151038b1e16ea880c045218600b287fc67302da0e6a87ec5d30dd143ee1f286850dd143e6312811905b143de30a8648a1eb0bcc25c8101026543ce29b81f4a1e308bc877c1f321db01dc875c7490e1720b438550e98bb21802873c303051a07da872c183097e1a2427f50e383ba1d1c3d387f703ea102431b856ea1c308f40f950df83ba0c0c14381f6a1bb02e40cb819b03911eae3d58803903e200a86dc30321b31a5c31f47038e06206431f50d78a52102a86ac5f90bee1ba2869c4b1020604ca868c133219f1d34391c8070e4543360a586512197058c33490c98e5a1fb441350c78bae1802835c5d9056941a61f081490ca60cdc33486058ef620f441041458cf2137209fc145002a04fa2ffc401218d11a62ab8249067e019c11344678bfe1b6c302446388ce118c234906a88cf41c42339068a18f166c0548440a18b14bc2f286170dd1144e289856ca187042c08481c8a1831dbc4158814a16f0a647dd50a18bc611da159c3e9056542462f1847a8d83065c0cd80af0392042484846bf8d7e1b5c360509183ce02ec0168197033642423acc1eb06264282383c7070eb11eee3f587ba8f6720f440446ff8dfe1eca003c007000a0bb485b50bf8f6620ac3fb47c1901e1f0285ec3fd08151d6e415875aa17711447db47858e0e1e127bbc5830b023dda3e7c7030f9d42e62a584128ff315bc380c7010ff142de1c9860f05811dd638187748f6b1c043da4755905a1d52157c3e9055d1d4e4158752a16b1dcc3aec81f0eb942ce0f28206a16315342b74719901e1c62857c15302a200b2856c679215705d426e50a980d6089a1f8c3dd07e1429e185810d05b10d6e1ad837106b20db459b435ba14e30ac1ad8b4aa14f0d7c1ba8b32a14b4294853837706be291a853d0a518560d7453350a586e20d641b78a4aa1470edc61d50a1821a186c16c509f82e205d4221509d8966129c80e509986720e220f9c1dd03e53fa60f3851d05a208a2780cf011fd2426478682e31fd93c1636e86d704e20eaa780cf0505f20b8417a8f00a12f425c17c82f51df1426e36e86d702e60ea284cc2e705fa3bf2805cee705e23df27f4d00b1e0b3c1417683031df53c1678282e91fd1425e77283031f35402e7818fe705e2402a84acfab0bd63ea2849c0632123019c0e4508f8092102a846c0450285422e145828d1dbd) (ReplayFast.packedGroup 6 0x20242f8524f8db21b7c35e524d821a492e0228140a3f71bbc1da91fa906705cc4199227034204348c35249848a449a923c433248b173c23552438cfe0ea4920c61f0dd148fe2e782a4a47b012c859523b8ade48e63808748a44f05cc913523783aa2fea91ac683075548ce33c84f70d7948c606485c90e3947b64df80cb17f62b040e680f10e2a1c5c38c87c30e621e7c9168c1923da2fbc1d9922f07e21b1c05f846b0b6a11447d551ed839a2fec06580f10e321e7c9168c190e2a1f0c8f686c70b82173c8fd8bb707922de48f9c26b23e607048a7522f82ce0ecc0c8522d879a1bbc1f851b1a36203c2898cbfb0dea073406485c923fe48a438e83b3079a1c542cf8bef1832444433d86f922621ae412f922ba2821922914c0c901e1489e13591f30dc20eaa912c6710739488e37d850aa443164413e52178bb20364301921701f5487e377921d87e21a8c90dc8070f3548660ea91faa42f092c83547298df21ca290ac0b516f147b633d91eca4270abc15a85dd050147b623584310866304c27b91eca42306ac8fd520f8ea21ec2906c67308661332905c3ef241346cc0b15207a15e0d4a902c68509c1480e2bc8602a40302cc056802ca3ff03248fd51fd808a02ea8fdc3f123f3471407851f781ae03ea8fac0d923e709ac15951f1810e44aa8f7c5a50dda13d40b4866f08661a8c8e684cc8e671ccc3958160a3db05fc26f473d8e621cf28f5c6a323d31ce441c51e78af2119a8f2c16d0ce60e728f1c16d0999478620b852ea3bf017c11251dd81b611e430191db884a03ea884d1090321472e5fd91cb165d47662ab8224a3af052c0b1472983b213f4285415f8e52057a8eac17509bd474e2e3846aa3a319bc26651cf884603ea8e6c797106d472e521838f06f23e422fac125031d17be2fa86c70bdd47260e791c78dea0fc28e2c71b0f41470e06c82b2a383010410251bf81b246ba8dec80d0be546ee01e91b9813e0302409c7a310251ca63988728a36f0de45fd51b586f20faa8d9c72d0f4146c63e18714a35f176415951ad8bc60aca8d5c5cf054d466e3e787aca32f19bc265517d846e3bd28b4c7af0e811d863b08742a2a3012c1025147883610ba8a1c05b00ba0722897c00f0e81446e0da87f28e3b03c42f8871d1025441e2eb8478a1eb006c04450f38a7e465a878c5d70bf5438e337880ea1bf175c30150dd9dd214fc77c50db895a3a7a85cc5d9056141a608c862505b52f9e40386a69497079c8b446c1808a1b02462c53f21c5219602290dc908b2f9c112484387ce446a420c3e9228d20fe01990f0907b150486d483b86d641a2419c3e5233520c6280917c905b00d48a1482b90ca2312412c3e322a1207e8bb8a4a90330f74897480f8a02441a3f6c3f721711fae2a090de8fcf077487947a5807243d215dc1e3057507be0ee81ee87e70f741f942a587c60a92133c1e104cd09a60f08268881f0fdc207441587ee105219bc3e1066d084e0ef82128423077c10842a787c60a9a199c3e1066507d60ee81f483e307740f841f783ba07da160c1e305810af60f182bc87df0f741f743ed87ba0fb21f5c3dd07d512561fd849488230fdc208441387ee104a249c3fb092512661fd84988993140426444cd8a021332235c50508d5131e28084c68e771e9439d47a38f4a1e8a3c1c7a50f051c763d2871c836b1fb40da47378fda1cda3e3c7ed0f8d1e5e3f687e68e371fb438d472d8fda1cb23cac7970f291d463cb87508e231e5c38847798f2e1de2007c7eb001d025e4078096901b203c40647c5901e1f123b5c80f0ed51d9e40787668faf20943eb4807906620c23f0c8330fc11efe41987be8f1320cc3c4476590661d923f7c83d0fdd1c1641e87048fbf20f43ef47d3907a1f4a3e1c83d0f851e1e41e87868ef720f43bd4805900e20623c8c8070f211f2640f87c88ba320b42e8474590561d1237ec82b0df91f2e41587ca8dab211436a47f5907e1b523f9c8430da91fc642086d48fdf20ec36a45d1900a174228cc7f10a311d163f785188e871fd428c47418fe614620dac74303691cfe3a081b48e771d140da47138e7e06d2382c73b0369025e3898096801f1c1400746fd8dfa003a873c1dd0a72439a1cfc3df073d0e6e1ef839a873b0f7c1ce44cb8a02132a25dc503097512f628184bc892f0fec24b5181848a46028bdc3e522f530ae1218c2aa2bf079c8af508f87fa423a205c3fd0815310e0f48c42a2b30f948ac51638806458a88ec561223944ee0f2913aa27f162489f51138802444a88ac4012229129631284a4a20b100488250ff87be43fa854c4012151435e02490d6a0d70fa483550ad89f642b2158c3e9056108160f2820484030794100427b83d209ea13fc1e904fd09f60f4827ca317100484744458802111221fc401087d10f6200843ca14f07ac853434f87ce0d3a1a9c3e706a50d561f38354893b100c24e43ad87ca0eb21d3c3e5074d0e961f283a4844f079c113422383ce088a114c1e704510a060f4828085ab07ac16a42d983d60b6224fc403093d08860f38220869b0f9c1a6435187ce0d4216ec1eb05b90b5e0f582d685b707ac16d428383d20a0a20dc3ff0835110620084408887100422144a38806128a84fc401213d45961ff918aa29b07a48a6452d8a5a459289ec1e5227943e60f590f888d3079c234404d809a)) (q (ReplayFast.packedGroup 6 0x152c1fb86ff0e8a1fb42c4858308be11046fb4bef97de15ba98dc5830e894c6600890bca62f090489453158a3a0b72989c7010f994c463e787b8a47714dc91d87e6a61f141406981b4931326241b2898ca61b455c6ca530b87ce0fa4984c56100d608a2983c3e707d210f421f93058a36006c11453038b1e4412980c01b01754bfe89881f6a5fb152c20752fb899e44125ddc3e707d22eec1b58a34a5f31864322483b8dd620ea97bc3e507ce4bd608c862505b94bce2c785b69007200c2d640038006001413490b505814bc6641836b18514bbe1f283e9149e28d41308a28a5db0f941f492cea5d70f9c5c0cb9b06c62e02974c3e507d24882973c36506c64b9609891910c794b8e30d82d6a5c30a6489d52df87662fc296ec39305814b6e1f38388a5b3186432452d7833e423296ac6b50c994b4e30c86b50c954b4655c8ab7076a2b0a967c09d04f54b362a592cb80ae1052964c0370262433c0fa52c78a964522962c613020e1252961c10f0281010e02190bca5834b041b0836714754b06509836316554afe1f383e900be088295ec5c90be14aee1ef86710fdd4ae637a9218a48307a40f382b08c47188c92052b78ce21a8a601c02d230e300a0f7c03703dd4ad637d92b383b6142a958c5910b6d49160699244a3c310ec8f052af8db21b942fe52ad8ca2052c25e52ab80f243ac0fa52a981aa035c01651c5a38a0fca953c1670ce20e6a952c65906a94a8e32a814f066d4a860a5865109754a7e27a8c12a53b1e243fa529b856e4a663148324a52f08e477a52958a861022609c3c118254a4e71e8f97047a3b92948d0af005a0b141a85101813a07a4880528f813a0302946c36b0292194c19b41178ca21992089c11702260722945c01100360302944c1d3078e1bbc1b783eea50f1bbc33784e924394a1627c850aa50705cc1d552818cfe1a0c297527f8bc6039423c5143829e450a8f2c3b104c2479293ec30f247949ee04e87678b2209fa3b1c5c90762098414787630ece44443cf82a5034a471a93cc17322b149de30d8648a4eb0734376926290131fbc4045109839a1c6c39b91088f03053c32a81b50f020cd2938c0e1043e0ad2932d25101e1490e02a8212a35b178c8d652158cde1a8a399c7330329483e36f865722b61372904c10d05a947ae8c382b4a36f100c20084daa35b039415a51438caa0cd287ecc1102c530660bc81c894871b6436d8a42982b47a40c84c1382ce19c48f5819098231cac3894c09a3d21a8205cc0450171300e13682b297f71e5c3c64bef8e0214624dfc21505620abc37289be9487085415a89bf838a0d4a3dfc0e523591cf614b90e888bb052c39e415d82ba11743df890783b2488a3dfc15d120e1efc52189be8f7f1efc60a4907982a11740ae87bf137e302405a8c030d1216fc2d284ef208111760ae845d137e241c521cc0317f60f2c90a4909885a180a483c45d137e0574484890717de036c5214c038e5230625f7cd5d03ae03ec05580b10332450c01681c902a20e2451c8f8a9487057460184f9182610cc88a8fa088bb1174241847f182a300c2eb8a42965f1bbc90483f29487290c37d86030af210b4597838f241e46dc71e4bb78d0609cc1d54b7987ca490a560d143011105769328bfb158224244838bb702ba305437b81db18220f241d98b7917de16d41f2867b08ce479c30086b90dca175487e861b085a456492bc1c101f530469388ac082bb49945fd845d0dea11f460181db01b630245218c11029603ec9328ac117f6073c0ae92570e5649ce3ce83f2a4af021c92b5271948604fc604926f824a3a720aec1cf00da021c5978a4306f204940ae5265976e26fc22e848308fe305460186fb0bae02fc8d2c5b50c012ede5fd8ac118320f345db84f51f4d2ede5608bfb039e48b43d08737079a138c0ca91a51485106620c84748f7f120c22ec45d0f7e075c48489071ade3e8c9328b7917f60f2c1d88c1917de05cc33d83a9229e02ac0588bb704fe036407d81c922860444016526d807e49ae0868140a4cb117405a87bea39705fc1d447bfa4ca11740ed86f90a1613dc3df80db01f6021c8e552699ce63eca933c5230c914996560926518314976138925ca4cb3e8c1e68bfaa46f010485951b1a36211aa86bcecf20fe12e4258905320f2435c24e5227824a0632907c075148547b61f881910c3f1cdc3d0445d9212241c5fd845d16f235bc7d183c907960ec45608c1917de05cc33d914f22b202745db827f23da176437b90e90c061ba430f8555231d47b622e8b7917f63e8c1e48ac107622fbc0b983cb1832453c5db8c150b5216ec7e85131a41e10225dbc591227620ce7e8828d1ddd11764df913117f624244838fa3016e07643948c19076a2fbc22e8bb71066489c27c80e50f7f304c601911523d911763948c190dde07647d1923724521c5c3df9263182a1bec28584e3033e3a8c604864d1fa61a5c25c845ca4c7169491852618df6480a92fc6f70b6a43a2898cac117f63e8c1e683b318322fbc8988bb704d6453c0e0817f02f60acc60985dd0bc6111460191ed88663f0a898c9bf15822fec7d183cd18321be48988c150b6a18042eb91ed18054976167802ca4b7097c912c167244949660368162a4af2cbc1bc8a4282e305bc0b8802ca4ab05dc0e4522587824892929c61922b5494638c873e9013) (ReplayFast.packedGroup 6 0xfd401d8cd903ea1d1c3a787490dfe1dbc38787af0e02337c41684b9095a33bc6d491490ada197432f862d0e8a170c08280572556104c20a807708fa10d406592a108d60af63e287d8820b0d5c69b930b07b633046c38d071a8a0c2c2c38d8f1b721b541c9878305820af408283369b534c2c2a58d6699df18a49858cef0a96377c97b831e99df45242b686611b4a015c209847d1b51337e8b4862907ce0fa4669805f19de08a428e8dee99b300ec1fa81dd07ca0f9c1f4822b047a088411192bf23624ccc00d851b19aa0a0c3078cd119b21d1c37f87450b12337a66cc3e507d20a0c66887eb19b137be1938dff063d053669b908f1a36122c2d18def029a1ffc3a881f503e200ec14292e91a860a1c6da4def87ce08ac11d823d257e0e3466b414d829a10da674c6451777148c2db4437a11e358a0a6cd37211e346c8b4848b0b464c2c01d81f50e9e1d343d78791081205346f68d871a8a10dc6838313264a363c6dc8de307260a1c27884ef07b110de25784b51bbe378c30c9306829b34dc8478d1b0076122c2d181f50e9e1ebc20487470dfe0fd40ee83e707d2152c6fb856d0bce2eec08e84af096a37bc1ab8cef029a014402b822919ea33a428d81b18d6a16da0a6c6f1082610542e3847d0ca2045c41387db0f8e12ec0d8814d08d610dc0074def8bce34dc847916909160f9c1f4931d0a3616dc193831d0d6a4bdc7004bbb9a6e423c24585a31a3637dc2a5803b03ea1d3c38787470dfe45a42cf8bbb19fa37bc677831919e937be1f383e92662017c114851d1bfe0c7c9928def08a635da6f7c3e707d2017c114851b261637bc6fe4dff87ca0f9c08682dc9bfb37fc9928dfc9bdf1b9c0e3844d08f242a46f7533199ea4c94674844d04ba337a5ddc6f100ae4aac03b8413082a074424085c70ed24af41be8bbaa57b052c08b8825a19205823b4d2bd0ed22092996c36118614ca62c790a8a64f067c09e532587ce0fa418c86b50c8a147498ec2230452017c12e53078d6a1912960c4cf09392ca69608b28a32712e48c95169a5b645a26fbc03b1bee07d2955c05700f145a66ad8e0587ce28e26f4c66102b936c601b815b04724aaa6cac3e507ce0e4c5f48be106ca05726c3c29725d1338e29186468b470b7c99c85a31a4a4ca46c545a38b460b7c99c8d1f19c64b6c6904ce385c2348a2d1c2df19c6168c17482e325b63682677c247257d168e99c8d9f1b32168c115823d257e33522d1ccef0076168c0f94cef850a4ba469e82871b0d168e3a787af0812192432686190d6a36542538d968917122c2d18d1b19c70b7c99c82f11aad168e6b1848b0b464cbc6bd8ce31a6600ec6f48cef257e091c1158db103ea19846fbc7490e024b1a6f4c03b0a96183c0f183f500ae08f499293270dfe1d142048413096612b422f84351c2238246fb84cf260d338e6bd8ce31a3534d63dd93310881338e30783e507ce0fa469a822b047a088411192bf19c6006c28d8583050633422d1c48b0b4634c46cc803b25ee46c4702822b2639168e1fa930b22d2349c6c78de903ba00ec97b91b11bbe08ac30684ad03ea1d1c3a7874d0f5e2014416863f2666168c3a251699aae4bdc8d8822b22d234cc704803b263b12b498ad13103e945a68d8822b25ee152c1fa83e507ce0fa469a8d2b0c1a12b498a82290a36147416e8023021a0a0c67c8d19007207842c1916908114c561fa83e507ce0fa4028801b003a017c16e8ccf0a4620b414187a71a32078498e51b187ca0f9c1f482210446007498a4d35807607742a583f503ea23143a787490f5e1c0420492c70ada18b42d0874489174c2c1f283e707d24cb499b933b05be355c245801d00be0b7428e861b044637746f68cf51a6a386c1158035236207d2245d33b1aae122c6b1533d80ae056c03c448b87ca0f9c1f482290a3a0b74086822104564bdc16f930b267e122c6938ddf267a341a99fcd331c12344c99ec03b0fce3396257913089170f941f383e90452147416e80230a8a146c110822b05be346c1fa81dd00761f9c3a3874f0e9246c437f87af0e02113c204856d1ad216842208ce50e8a117c245840ea677355c99cc3e507ce0fa416ac2d705aa147400e8228a5c70f941f38ddd25c6362a99bc3e507ce37546988e191c2e366401d92f70c360b5c1898e0505be343c6e084af051a4bfa996d32d1af54cd604e8282a663117c209532da65a346c6b18d7d089e35a499193310b0634e2998c44f1ad2338c303861319c94cae380856c99cb0f9c1f4933119ca11649958ce8a6630f9c1f4805f0452146c6b9845925f635da671c44f00760fd499981e307ca14643a187b50ea2337c11587e703e60b8c14282892662453469f824719a1337e98583e707d2088411192bf00a2006c28d8cdf19c6110422f87eca6674c2c1f383e90a8a152c114805f19bd4cc637183e50dce0f9c1f482852662146c2ce8229003609ea998c3e507d20a14144827d1a714cbe9858d66a65b01b4985842ea657133c04f84a30886007428d8228a36300d422a844f23614ca61748db4a64f00cc1f387b10ea21f9c16f82e30712356a8d8c54b00ae1d1c3a787490dfe1c3c38087ed00f201dc2b681d1019617a48d853258066152c02b83e70e121d1c3fb80790fce15bc16f8377071236c2991c3e507d24c862cd80a905054c7e8ab8e0ca63b))) (q (q (ReplayFast.packedGroup 6 0x6c05e4105802a008c05d408f820a33f40478d6325ee16842578d728b43014401d822d05f64c5222fc0fd08bd023e6b181050b42023a65bc3e70719023e67e8cb7060e023a65bc3e507ce35fc6ad861b061a0b5a047c03b25ee33640fb8d73196e023a66cc28525da34e41438d5c811f1834258810307f601440ef83db0e8e1d3c3a687cb0e4a201424a849721a604c431e863f0ca2052c33784ed02d2072c3758669219a209c02a8797036a1bf404784cc903b12c430690d8820b16846b183e707ca482418582df00a200ec082881d0ea207d41168d5a820b0f9c1f2920906160b7c6ff85230c0e04343ac92f7056e011466c8ce51a02041431f8d0f1a821a649938d4e9a1f343c2168dc09a1f00ec89887ea820b00ec0288105045a4c52680c3e507d24cd2672c04519ca383425393271c29339602284ad09664c9c7004cd987ce0f94904830b05be1d6497b8cd91afe12b46b94cd980764c54028822d045e335a38ec5a50e39168602881df07ca0f9c118854d1ac60fd401d8ce50eb237fc08692090c0e148c16f87e70e8e1d3c3a487450f5e1c0402280510a9a1b8c36e84090ada16842f3813d033e1aec2db8cd899eb198431e4ce599fa358c67a803b00a208c43f392f719ca35ca67ac3e507ce0b7c18382d70c3635fa66ac54b00ae15b403b848108251eee02b87ba999b17ac2b647ed80ee413c2b647bb88c2104a001c39300051d862a5856c882b18648ab410587ce36cc3ac8d8280a334dc847810500a2358c1f383e90aae08a400e8011027a067c6bb84531add01460288265082a358a22fc1030ec110561f383e90f6609242ab8229003a08ac122841519fa00ec2a182fb03ea1d3c3d78409095e117c3b0c3e507ce4bdc16e861b1c19117e1f38760882b0f9c1f487b30496092411582452616349c6678cf9006a056c955870d0e46105422f8131095e34ac97b8761863a28e222fc2df05ca4ce468f44158202040c68f92f71a55014613283e707d2155c11480510f6608ac1258245261610546b1853f08be349c6678cf9006a056c25c92ab2242102222fc76108be056c67e47618a7e00ec17e81f50e9e1c3c03c845f999a12e422f441584ca10546b1445f8a7e117c667441587ce0fa42ab8229003a00443d9822b0492091420a87608f0700ec89881f28dab00d436a47618916346a36ac409224201da245c53f08bf0bf421bc03b2629105631484ad02820c7c97b8d7284cb0f9c1f487b30492356a082d08f1a6e04143c182650482356a132c78304ca35ec24584372616079c1f383e90442088c8cc91b100a2006c28d8545082a336c66b8cd522521b546668cf500721fb220ac3e507d20f9c111851b0442006c14181e723320b7c2a2805123621e0c132828509164c2c20a8dc51b46362c6a183f722521b540f18d031bba36d4080860f072612441608dc91a6a1dda20ac3e907ce088c28d82210036151428e801d00a246c40f391990f0609941428d7b09164c2c01a84150ec21fb422f86130f760fa41f382230442147400e86d5263d117e0f183f507ca0fa41f382230a36088400d828303ce466416f854500a24c2c68084090f4e1bfc3b7874508be1b5468b8d551b86040496e445f87ca0fa41418da51a7e104c2c4845f0882369a680c3e907ce088c110851d003a343c68084af0f77455c6d547418f761d02687c1e307ea0f941f483e70446146c110801b0506151428e801d0daa345c6aa8dc3096a12bc1c98e151c1a124425184cf1bf51fb6142876107ce0e3431483208ec3078c1fa83e507d20a0c16f8315224e369469f8db31b42183c1c984911b4e1104221845f0fda1ef437f87790f4e0b042048107096636ac2678dac892316243b0913e882b00d498583f507ca0fa41f382230a36088400d82830a8a147400e805123621e0c2458d8f1b0634f489486d503c233fc6cf84b908121e9c37f8413082a117c2208d910b1202543a286fd09224c323c1c3e70f06207a683c3e7103d33ae11f80350f621ea4388870100f20dac8a4478384ca07e470242659af6122c6b187830482356c9858ceb0f06341c687822b0b0e09925e4c36b06fa2dfa132c03507ea0f941f383e91ace34e42a592ab03c2056c67e8cef1afe28e4330830f22924bac6ab8d5d0e02183c1c9851904ca2f22687c03526161e0c120822b0096356c67e933d1acd341e21b8cd299d710dc675803519a533be18d90b299d74c2c3c1822b048233ac6ad878304561c443ff87090ede161c21b932f258e381416f831b062234e46698cfd1aba355c0ad839302024bbc1b282ba99d71c443d8840907ca356c6758ded0cc212cc25c8de31a0e067c5738db899d71c446ad87ff258e19846bf4cdf9472356a66cce1b09663842660c51b0b791e0e1f383e904420044061458787ca0f9c1f4827d260a09ea245c5871baa14fc29d8e191c2e1b542458d510e270a5497446d583ce0f9c1f48241062e4662245c5871baa14fc70c930b1bca10dc67580350a1e36bc36a93391b32122c6e046d59b5e33ac1f283e705be0c4418d8d991b82343c1c9815b0202293c52282c106c21ddc2d1c70f2555161e29a8d6289170b846ca443784864afa082d08f020a10d621a85370a6a349221acdd50a8634c2082c1051af50cde3be8712829b146c2db41059a6e423c68d81dd22d2122c2d1814d086e) (ReplayFast.packedGroup 6 0x4a9a8c8c1d9250945a60e7922c905b0fd44164e1980823862896c29724f5448606d9106a1c34384890892d076622b2890c3b5079a223a870c917128a0f0444850d9899e110a868d0c3028543362a985550dd1429e30d830d0c910cd632983349fd313e44834e1b813a02641594e1984a2030a70bc6e50dc2189c8bc4e158b1614ba032c0650391384610d83529c1b08fc94b4e0983ae035c0e44e05861606826d7c051046208b46d74e0181b607226ffc1d302c137f60f383ff0ac244326fdc1cf03aa074c4c14a05940a37ec5fa812314bd37ee0958125147528165028ab902522b7a6f7c201049e4b842334ded8bb614ba6f2c61b0c89378e05384d50885377e04e82809bbb073c9174dd98c1e0afa6eac2970179374618682d89b9b04041778b369b9300dc86881f49b8b44e40994dc3822e37063e988209b730bec0fa4db5862e09041024db3862e19226d6c031267936ae19c90a69b53090c8e04da7847a07d26d2c03908121e9c3b78101057e4a3459b4da3862247026d0c5230b79367e04e827e9b371c443de4d9983c214c498d4d9786de36560b091b307dd088619c8220907f015441f413b821a04ea6c9c4611ad108462a68055046e08426c8c53721c1363e29b81f29b17184c19582be9b0f164414043fb87f612b44164d838b2216e26b7c61b021a0c4c16d4d038a86340a6b4c0590aa2104a6b3c37f21991c0e38187ac81a314fc59b40cf819e034437e4d55904619a26a9c35106a60b1c10e852e9aa3034c91f4cef809633ba6a7c6f50b8e07542408d4b87e646f43cf4d49821e127a629c60f020210243d387b10f5a1dbc3938c52894b100c2524d47860e07d26a2c58f0879350e27a8483039a1bb41e6921123d93506342817f075534fe377866f243934f60f381e504ad34de08991569a6b0ce47f482d89a6701641084d2f884e0972695c67909b134a62c885ba9a4f163c2204d2584fe146c1124d238b36110a68fc17509c134662a5805708251eee2a587ba9a2715349214d0f8a9615ba684c33905b1340e01d81f69a0309c40bd83a499ff041c17482c1057607da287c03707260404134875f0eb61dd43a382c10a1e07da67dc31324ed331e02281431987008c0604cb586324b6a629c80514b30b043d283c10c7d1e46379861187de33e433244cb8d161a443f78439904219a21edc02301790cbe2a0860f03ea0afc15dc76f0e8d0ae6011828284cf073c8f6420d807a03020c3c1070c26125a048c0911ab9025e98787f28123346c0478d6319f60c741928d570c52025c0488cfc8017002c16040cd8b1e16f2048c03b0a860b7c066874d0f221d1c3b7875b00a2040425a820d050e0e4c15d82c10a2e181c1338269053e024415c864506ae0b7c34483d908aa04940c38cc314b10ae6322835705be1a241ec8125030e296466386b5199508361069323041e361c6be420f889e35a2106c4b5095e352c6a786190c8a1ad46a9844f2582351a066c1f7050a0a1c066409785be150c01d8cfd19fe025c0fb8285019b4bb469c409782020b7c1fa805103be0f6c1f383e90e8e1d3c3928133030e06140c4832f076630945e5832d0572083c10687450dfa15f421c80cd1a02025c65a873e865f1dbc1ab82df00a2077c1f283db07ce0fa460e8bc518760b04196832f041a0f3430986110dfa31540668c530de619944138797036a132c66384f7189d33fe080835705be150c01d805107ca0f9c143839303ee307461d874f065e1c94099818719ca314a67dc3e51a06342467f82e917d60e4c67d4d098a8600ec1f2830117d62fd41d892fe9a07340c67f84b91b3e12d46cb864d0d6a366c22a8d929a07340c67d84af097212d46898d09089e343a68bc3b516e5344e6c38d551a964b4c6a74d0f9c364b647044d099a124c8c68092671bf534266aa92d91a9533ee67d93231b0e34242278d129a070ba41c983e507ce2f84028832b25b6356a67cc7a310511d0e16087790e851e3e3b7878e99cb1bcc33288290f460fca52cc05107ca0f6c19681b50f42293c52c8cdb8de60fca66cc3cd171d33462cf829a971b465431f4a338a461912389c101007204c489682be8e0f0d5c18f451183aa47ea22fc7070f6110d60ad8a1483df145415f408f811e346c0f78d6308aa35ba0f7c2d703de35fa16bc3e507ce186c18882d683df358c0f78d7c84c70a4c97641ef83de1c4c97b83e522ce0a64970927d05be0c241318cfb1a9634fc6a080390972040c21a90d30262056c66882511aa219845c644358206183425c871f0f96125c25f93031a8e111c6a442639ab6357497082df0532459c1fa83e519fa35cc01c84b90c1a040c13182511af619845c6863d232204ca131ccfd00a2077c1f383e919a601540ad813125de1c7c97386fd144a098c519442582b62cda0f7c1ef0a7e358a0f7c08f25ee0f941f381ef1afe186c16e82d706220c4c07e8d2b19f212bc01c85350a76143c288805103be0f941f3861b05ae0b7c1888d231a6234cc6c38d19086a1c7c3e58497097e4c0c69480950dfa015402c8ccf084a349a21ac13303124c1c69741ef856e349497183111bb9023e97b82b700a207b404784350a86150429e8dcd25c637746ec82df061a0c4c30d8d871b4636d46818d43045a00dc22f828703de1d3c3928cd909564c1c6e84cd98262056c2168cda8b43)) (q (ReplayFast.packedGroup 6 0x5056847842e8d971b2c403869ca8274ff401654118dc24f748bc540f820a4232a06c42d04a91ade27b86b6a817502ca0689dd06ee2632a06c36f06e22652a05c15d13660df44c3461f8c3e4fd24e3c65306ca4b1a4c4c9c713120df41b589c2938f27744ca8363138d50260db850aa80f06dc27f850aa18b1b9c37086db0dca0a6c35c81e90c8637b42ca90c48873122421c54058e6e064aa01c017004a02ea980c011260150061e68194a7ff293c1b28a44a7fb1b9c98dc11126354e8637086db27414fee37a83eea7f30d441238354a7c702949f153f78a42149c2f253f58de60fba28fc3ff0a3d4fce087813ca7e3495c9c886e703b603ec700908f01ae4fbe21793ed8ab2106a28fc4010a3e4fae06d8474957f2afc5fc8c4107722b929f4ca3514c229745278a6327cf0f8c9ed44398ca210e495052c78de64b1a9f2c6e107524f8a978c03321dd2926524836514c930d661a92f0a5cf1bcc9734e119c224a429f1c59505054bfe97f8bf8a7c3049463853df990a2b941e08c4098bb211412d439b873631729eec643207d210e7088842a7b719449be53d983d614bc1699200a7af0ebc1e283c715b54e460dc93909b2b052c6ca538d8aa6156c12c4c5b82d2059c62d5017a0364034227901697db187c0c54abfa71a2afc1d98beca71b0f141d78ad68a3f147c9c653d58dce1b8436d93caa7a7164c22053d18dce4f3e04d8099039149d604d9274a79b02940e453cba2ba08a29e4c5530ab6096a9e3c229002242ca9e2c1970181495e0db9256a7870b0c8ac81bf06a14f062c990a8a77f4a2c11453bd858e08a412b53bb808a4ee606093b7804604f29a0c56526814ed627e92b4a7370df49cd53b3828e0d529d8c0db010e03ea9d7c0d501814eb62ca827ca4271f6c3d040e1803603849095361824a4d82399c12509e21cca9b0c1cb0dc21b6c1b59360a75717649bb4825904a19a29d4c47d086641c29ccc63127314e9e165927aa5c7190c313527d8292194c97146058c0a49f29d2c1cf078a0fba9d1c6b50b794dfe375863126fd4e8627e86bca73f147429185e4a6fb14148da867326f94c160e5930507dd4e760dc850aa6c34d849cc539b824a074c1e684f310324c163ce87a10e561cdc98253998292194c9a4539786de05723c7c78f07b1472e37086db0d752dc616591ca95372a6c54c83b316e12a6e1e283af15354e563238f00a7270d441a78153044905ee0bd827ea723071407d538f8b7a479a9acc4f326b14e3629285e4a26b059c1dc9134a71704949a453898b1616e29c3c173270b0b0c1d45383810e096a9c0c1e703d60d3a982d30502c14dfe95d8671078220bc350537d8fc21fd29bdc5530af54de601990ed1b214dde2c585ba9bdb177c6f6537585960ea29b9c6eb0c6219929b8c019004e03029b7c6e726db430c09e536b86de36529b4c3d3153943268648dfe9b2b074c6ca5367862e1ae26cac123078a36529b2c04502792f2637086db0d712e065e48b8090d307ac20186250a5d219e43388690a5d49d60cc80c08d8b0b1c1a844398fa610e2335c1e903ce49d2333c66b0d8a199a9b1c6510cd14d8631486b8a6bf0ed433886310d414d7607381c8a6b7028413f4aad8252049455653598d4247a68f4818ea6af052c90553558c7205729a9c0110036075c0605351a64a09629a7c06d081a10ba99fc823100e18cc99f4a23a69e0df41b88a22a69f28a41bb8b72a347477c8d1534d824a064a9a5c4fb23a94d264128664a68f021c12c414f829e12ea9a2d2bf24254d0e9a29343157d4d160918125180d4d0e0948af8a68301b412c4d9b9b3601da99fc69f0d96199299ec2c306494cee24484ba986b0df41b18c34a6730d9493e533785864cce8ac9331837e0d5219ac14906694cbe26f84d902f2455a993c4f709bd4c968b2842ea63f152c91d529780ae4a5c3b043a18742072298ec65306d619a2608cc1102c14c6e08a81c897cf2f9c3cd5315a192058a987c17f02ee128a986c03b03e9200e37086db0d791d2e401874a9a671544699530b839e30561e68818832b05a460a92148327064c0d18194a60b06a40c7511fa2ca447c15752ff94ca0ddc64152ef86fe2992905c1d324154bae04f80bca5d301ac11252dd80ce4b7295fc0dd257d4b9e0e992c69867052c0a48c32a5c71cac3be8823066a05841798664a237194c0a4911aa383117c8e052dd867e089a969c365144938b60188e2ca58f0fbc6aacd550f394afe04e82aea54f15342b642d9821a0b6294bd04f00ed4a160a48dfe8e67072c399527d8ca619a293dc1730751202e411880aa4eb036415752479a2e2e3e92383c7075e2e3a923cb8307762e7291fc0d903ae03ea917c09d017948b60cf8cc6a4530eac941817b0181345e5bd8d1716e1487601e80bca423183c08082c0a41b0c241d44dd982023762904c8210cc947fe00e82dc8d83079c36048c587ea231267fc61319fd109629a84248a1f0bac287449187f21242601d24118051e062818780908714a44214cf58a6633d2666c53119992076182881c865f0bc419747698b921da26fbc5351bed36c617d8db0a3f7120c93a51ed83aa47fa70ac5531c29369e29b8da69b7300dc6dc51c18a6a46828dec0d3248d46d60b6920ca367075491451b183a246d2708c1531c2136460198d909a2708dc68951998782) (q (ReplayFast.packedGroup 6 0x3e347cc844f1f1d2a9637280ad1d720d4c16f80e9103e2a9275cc317061a4f9414d4eb79d6e3aec2568eb8a1174314130911727220b7c07486e5211643745528353103d43b611c8e2ea1bb422c862826127222f263728bc915df0c34577508b84c2405c9c892570bb2422c74b50c5a02e495c9c8908b211e17dc2eb93eea1171b9c80ece0925150aae08184af166d00862ad829b05560084862501784c24dec9f85015864e50bc18f500f864e3d4619c83249e7719ac8e64e759cd2111c22a8e749e5714ec29a8f2a9e1314dc29e854320c13b4e2238f609d2f156c1124e639e46113c78e4e579fca12e47554e31806a43ca715d0dd0a82150c7de4e279c4e12e4257901c9c4f4054258900e9c4718343078e569c4338ac7108e23095a389a715ce2b097212bc73d4e2b9ce212c47354cc3895e3c9a557c22f155d320677b8eed08963bba637c60f0c7d316602293f2972b31647258b951c51316662c917d1db1316611e822f1e85313e725823b1c51308e611916c987f3a84753844d1d3d308e25884b91f692f3606d8bc183b603ea5cbc01519852e5611e82311c5d2e2e306863e97132e247318e2b046238c25c4cb891e1208dc76d4b89845e08f47a84b819e263a142588f1a954b3e6479a8e3d1dca08bc5524b079e6a38f41178ee485133f441448f6e95e33dcc7d482871de92bbe1aa838c95cb00a40f5813d06492b8e2238eec83031b9c9b78325064e4ff41c682c306760602525c6e70dc21b940108a4a95ab1b8436d86b9159f190c8bc4ab587662a7a558c5db220a4faa557c055152d2a9602a853d152f00cc87681f494ab07aca094a27807212e48794a0380ae015479d4763861a1ae239fc0371c41154e29d912484c3098491391e688c7154c2314261a3e2098239ac3df26f9098604382608e67112c22a8fb08aa7422c7ba82871ded118e7b48fab05123b9a21cc6e10db61ccc35c426184c2489c9d042a7970228a2130d39124ae147c2a993c90db6489c37386e103b6142c27b80fb1c024f4427180c501ae17949f8908f0b2a15941d5826103f24312130d3ed273e12749e485e50b2a44542e086e5277603040fe825504124f541a882b704c22b9c56a8b07152e118c93486f127d211f40a58c6284c34e7c24e85c1054e1cfc55a8261152d0a9e153873508722b643b18aa88e67190c6f64553a722495c28f838306ae1b6c91386e70dc2076c28593d11c02138c27b93d3273e423c9f8849d0aca154c12785e5218a16541d58bc90c521ccc55a8b07152e295493447338b821ccc5738a271405295637885c127d211f4630936118451cce2e08aa50dea0fb43d087990f3e1f1c3c3880d14aa073c1338af103521cca552c5c115c52a7e0b38266952f2b943788aae87372e049698a2e854f073c1cd86f307e2099c3cc816902ce44441534a27839e2b9c51383c907661bcc1be8b871712049495e4a5595622a7c5528a55152d2ac637a85a90be211f45778acf23ca2ac2571c735039e0fac3d0873715e21bcc6ee826702d2316252ac47d23791cd652a8b0c8737073c62d942b04ce1cbc36186f50f0e0e6a333c1d306fa50ca2f6c6f30cce0fca130c6f127d2072c130816903221cbc39a8787101a43fc2f685a917051cfe6338c7f22ea4f842198eca84c331bc5e68b97187e049413085a91d2d118e39f86f127d2072c231473f972e0ef461f44638de2118c5b68b83172a4f9c5c8446382d214041de85a9178230e423185ed07c6203439f4aaf8b82471c5578acd15c64f9c5704b0797322b946338c7f188245d421983bd20612ad66348c8318e632047698c7b08fa122483c47338de61ccc21cc43914a92a9e3738113093d10e621c876313fa2a8c0e9837d0ca24b1a3b1cb8b03a627fc2d4876294ab1bcc1ee8b07156a2a9c5808ad70a0219cc8f2865125391cce133816902ce313c52a837d0e652e2e2d48d5295ab2e2c5018a2707920ecc1be8b8508fa405a501c6f307ba10e41d88a9f154a4f6c55144398de6280c5698ad515a20df421c4b8b97162a9c1d88ad6a86f005c01280c09da7320c2d48b9a9d8b3b4c2568ec4a7c329949f08ae4a5c71b8437292e2a86b07e42dd54338dea0fca913d1f1244d0cce3298332a8633f0c7d9844d1f990cbe080832ea71b1bd42f85227a71a17dc2eb85d50dce489c0439257272238248479146a44f4e342da85f7010e489c9c881fd0182076c9e850dba1b63a92a17c10d02794e362c5937703f2021c9c685e5285b076c9d8522784b209741c1928b27a9471e4488ded15b9450e0e592269017202c2f650338dea17b26a9c6f50bda204c8e34b8b87920ecc5c54bc787064e046a94181830207220bdd17b02f64562513c3c90766289a153c2a7178d409e9e880c095972b2c8a18b02a043409c22984492041409e8198447204d47a62748cf8961319c40b391e90d45283e0e981cf141d2bc63cb873728562bc456c91b5161150ae62d8190a85309ac14d5427810e09529d2c10f0c4d473637086db0d72190c8a24be7878e2f9c9d24cf98dde0ed48da91cd256d2f9e27a8be68ccf33e4333542580b2084a98ac14b262a045a2fac4f30be9496e3c3925aa847169495b542187720eec574541f89f24752a0ec03d0175506e04e829aa8330a6412c5417a73e19227f3ccf9022d3c0e2c585b69d6b3ad47f382ef1e05) (ReplayFast.packedGroup 6 0x12c4a09542b8a0e17eaa09c0451a0936fe22a8e129b7736ec97d8dbe9aeb4bec6ba541189724ff26fac4cf088e37d29fec5010a06325a8cdc4ad0812466c24953f79c2637e497d8e0a89271404281860d092536de0cf8d05103a36da9f9c09f00594fc604c809f08ed4bf6282850325f936e611d8db8a7df043c01653e98ea236429f3c613057d1d9e14a8766a1df00cc06080bb050a03a48774ceb8a9a01543d38ceb0ea6490a027c04f21654f8634b85390b594f762d8852e9acf074403a8d668ec71bec8df873d21d244ac70d87630b2216f2691c0a91a454f6e37d85d70a1606ec23c43db802a0f6a9e8c017004a02f29e4d093045103762ec906b01ba0ac29aac63126a91876310861d0dd13c4e2548f129e4b12b479250bfa17e1d8206ec0dd05014e9e2ab8226a743167c874536f8c2e18543744fe783aa1bcc7f383f2a6cf19bc273869ca6c304dc09c9186a357034c8d5473da37e1bec39e534b8b6a119a9a2c1f9064d4cde0fc825ca38b08544df829504ad03ce0ea8075238a03ca993c6fb0c051b460a586510de60fcc3ce872b0fae208c6ff92a1096219922f9c6d10be54776012844295cb175c37b81d723b9126e06d91db224101f624d84e080f701f4000807a917b22f4572823b046a3b62974c55d0dd14b767ca8f990d2a3e6a969d241005a461c02f82b4a19f0eec1e38c3aa08707541f846398c72139c82141f5806e07d4867812ca57328cc2dc52638c321272851cfb31f9a12d47514b87a146498c5ba83af170d498e1e183b117d5428e5c990a317e93a9e9b38fb71fc212e47535245896a3ed28cac481257122f67cb88bd1dc93f5e7eb8fb9095e3aa26aacd5507e545d67db8fd5095e3a9a898c597087944be2108478a1b71b8436b85fc9aa315d48864d4f84163cda3e3d0951f451db637086d70c0104d66a892450f8e1db2097c543095e040c9644005826a00140974bff980e2fd44db8d4f17fd40de28d857a950f0ed4543426187fe0982813ca89169a0f0459d4b0f876a2c3a79dc4b91a05207629c881c9e57150c7954c59833e31622a9c59f0aa53c8e33c93268d8b195c362433586d60cd25b8c68516e1369e0198da69d9f19fc9d34eb98cf24d2a5e4c56125d11d0e0f1874295df120c9314763807a1d8a572cf43045a3bd2525c6b5064d22f61188f348ec71ca4060455b86f20dec53a42618ab214ba010ca4b085a22f4010808300fe0984372855b15ca207c4159381069e4a448ba809d0ec6027c640846322fa08ec1168f4295cb292c45e842900422b3a3b1c6db117a1b8435e855b149610b4233842308520084041807f0536027407b80f9016a436c18e8a550806100428f93eb285213dc3b14acf9f323e4422a8f8c8ab7292c45e802100fe09840f3855b1d2e177457286430a5e10044158ace95cb1b8436d88bd0d712b3e7cc8f9108963e3a45ec8bd0d6a1b6c95948bd917a09848b348bd804222f4193831f021a292c04180b5027922f6525802101060984372937715ca1ad485e88bd103e20ac9c08ace917b3e4445e8f9495cb4ddc1308a4b08c20084041831f064e04349da813c917b114c7c644618082030a010c261149600842ec8e890dc21b9423085b5207e44c414d8aef013a06fc75c446188c2008452588b9885a119a230c02108c21ad495a4461949603e407b826100420e3437086db0d76020c06193b509ee2b949b88aa7232a45e20c0c4611f61022e22984491f61008601085db0302292c401842327d613dc8824021949601fc0c0880325a644c413086e5085210b4045838d00422f2499b81b9038a05449d084f7154e1d8c28f93f724011d8e3b1828504c20b7c79d88bd0e664d8481b88b9110522f645e907920a63c8c9b78ece917b3eac45e92dd088e3f22545c96912e212244af48bd951622e645e83b311711d8e2c9843c8117060440184f7268a4e7c24e876327ee147c1308a4b0106076c9d09027084610b421492d322620e345e490af0676022c04f8c8103ba3c24897873324d144be7558fe31f0e3eec7ba8fc11e8a3f247ec803902020fd42a580590b12184c897534584c2292c04181db03024e8481386e5071a4cdc9a252dd9eb23c641189060a04f156c96e9026a68b03649a250379e0e3af4811903726df12bc68152e39dde340c7d95195858e4b8a8b6c4471f39436e01f936e9d13017c74b4e87978a2f2c1d98ab299873a1c6618e889d0f12b425c8e868c8314fc01c84b9232a1902611cc2321b645b29d6d32f1f514d9e9b38ead09663a7a9b3c4b7096a3ef29b0ceef1f9e08c479f532f9dce08c479b4181949609848b380f901ee00f436d850b0e5213dc1c686b526de0604192833b27a14b4e37086db06321ae28c6d32f1a4e008c8ab918ca57b049494ec433152312247654a8b952211f454552278ab6088a52bc3b314ad204e4099432a1bb4374a1951e59c7a3e5c11b8f34a39b14dc02b8a96a38f0494982517d962e28441be8b20a2eb1b8436d83110d7144c637086db26cd1d8e37086db0b2a4eb43b1817aa0673f8c726823d1ded204e4099032a1bb204c9c650c597262a841d98b86a117005c5725017a31a349a7a8c4b3094e39ea681cd030a8600ec8984aa59ea20e32525c2610dc2405c2e985d70bb2422c2da80ad27ba40fc85492572722292c8478eb9154a0794a08882b1d77))))) (q (q (q (ReplayFast.packedGroup 6 0x46dc26e861922ae00a46f641b38da614040d381b30d92140c2ae938b14f110e634084990e5200bc280850309ee1ad44b3896508723034095813f178d1a0624c8a7d09e61a0427b855c8d0313cc53e8499005e142c0db81bb037a11dc23c936f0802105c2ae867908761374297802922ad1576280850318ee0df453c44f3893200bc280850309e631dc49c893709ee1124572843b0a16185429781bb0aba11e2279c6d314fa1b2401786290cca20a43d181a707e5126628184990a0232a48c88b0514fa00bc31486d3034e06cc3648a7f024a4d241be8c7c893300bc53e86450c2a186430b86071bca193416f86290da61b3c28086c90a061a048c884f309de1edc2eb8f031602169434e8e0b1b3a20d408388230932282c33287d106d61de49f347b7a3221b4c36485030dd243ec1f38ad315c22b249af8365106a208c9b944f3805e191430a86190c2e181c6f2864d05be140428184f30dd2331465c810709321f443bc82c1078232f2279c6810bae3c0c0178a7d0c8a186432686290d9e06bc0d386c90a061edc9cd84f307822dc461e47b7805e18a48478a7a8d03423c01786450c2a185c2918b030bae1ba40e387b726061a02581c5010a0600bc6528ce90b4a376c22391051bf129ee36781af034e1b242818a6114f60f342d28b0326b12fde30b861921552f1e68a8455211e34125a3c17f0d0a0ea2581ce0b095e376a53ec02f0a02140c6538a7d23222c0c2788125168e13dc2858d0d036e494c0a24b478a062c0c53e86290d9e06bc0d386c9195e13cc1e68c7a95cb19e427b86e9037a142a4f7c3cd09e51f3e29586448f9b1f343e748258f9a1edc37484d30f9f36fc6e947b7997e1154665468188ee1a042eb8f030f6d13ce2798c090be91f3622984571bb51f2630c861b0c0e140428183e700a2331465c8cb3020e126465a87d119761de48528d8a8f7b10043e647b79bf2111c6ed4681889611546e5467d82f200b22efc1c108de138228cd1dd0a5d124e20b85df08f1057e0bf9204805f00bc6c085010a06057c65393fd14f218c4654872915fe049428c837d18ed112637c868082bf057c249908f0892372c2298df28893111c2248dd28927057c6c0849309ee1edc33e908f02be00bc6eb8dcb0842112c2398ddb0bae3c0a3dbcd810926057c28187bd083a1eda3dec47327d6175c4f3848319311ede0178d8108422b946fa8dd68d0313dca048f228cfb114c25684470972342a2bec67d0d0214ba207c5d708ed057e20787bd005e3604280850302be1bec37c87c90afa1edc6538cab195e10ec27785a50b6e384a3dbc5030c6229fc3db8c7c8f931b4c28081a70a06325c64d8c6d14e2326464e843b06fa16942db92c70d32384a0afc02f0da6069c364850302be326c6368a7106fa35520afc40f0a16076495987bd005e3604281857d0f9227bc581848309e232ac707857902bd1f2628581b90a02140c31886370f9229e43dc8a7e8f93100428085030a320d5c1bf836b06fa24dc5fb8c77184e2d1c21d86c5178e1964297457d896e15f42138e0e8f7b103c6c085050a02140c6468c8f190e18c464886f90f7319e435d47b786fa14622bec4b9096e374a28cc6d3034e06cc3648824890b036c23c440f805e360424284cf15ca1464249840f224215e43db850313ce326c5aa857d14e11ede26785190af22b94249912109c6140c27b84f90f6e057c3188b6314fe15f603a837f0af9057e0d781a70366140c5818a7d16c204940c6807502bd124e282850309ee321c64786311921103e6c0802f090a133c28c842d084e2b9421885050a0610ec93f840f1b9e339c6f0803500ae10443de875108aa382c881912d053236ec6a687eb1a59103e6c0802f090a133c5728519085a109c3e4840f0f721f3c24984ad1ac91f266e387c919c1103e2828503081e1044286800100ae466c66e451995ca14142818de71c0e14642148dd70a7e12b48cd84930002332228cce0715ca379c2828503085e33b428c805709263326988841095cb1074211842119da375c70387c9806a14fc8cd4485805e360428285010a0632349fe8509194e29e43188637195230343948aff024a1214652848313da036c01084790842332468887b5a1864d92242c5030a02141464685e70bae1ed4210930309091ed628185010a0a32342eb8507220e028c3da84428f6f27c431889ee8f6b163c300462d814e110a2bec6d3034e06cc36490ca8ad7004c9db4519809a109c70384b11a211216280850328563292017c485005e11546b24485883a00bc22a8485211e115c6e94485805e1154242908f1b8d121601785eb0896360422a85330a0a0fdc2a592fd0f721edc37f87b5100a1f3c3e487f7090a15ac0748519211e373c6e5809f1b6d1466299908f1b96133c97d84a527fa15f46c6862d03c614623e6c58f0a5d00be8478d65005e36042998ae5095a466c24980350f9a33c43da92fd084637aa572cae5088e37e2572c4530862382c70993f7099e148c8b194111a2900be6c0802f08a6111c6b5829915ca163c6ba8d7895cb14cc572919a9a3b1be435d4ae580763472017cd8108a6111c6b585330b1e4c0c2dd85bd15ca00bc8cd8df125f635e26f8c4f71c052b968dc809f21522b9405e4d0b9be637c462c8d0aa877146c2dd5439833e0302a09c2ff19e936de6db84930176) (ReplayFast.packedGroup 6 0x10cc42b847f126a24e4244906c8be31c544a3445b88b617c401380190d8f241c05d445b90ae17c438a89471bea138c1ef8deb1266032c282845b1126059c64d872f0e0a24e40a5887288b719c427186fb1bd624cc23f80cb1be624f449a8433236a1f943ef87c10f8a20bc23586c72742116a34ec6511271116e200840308b61a74408c4ad20d91c5601380190e5202ea2f8cdeb126624fc2e3885709020ff42008df10e2a37d46fc88110be216944a38fb11c0613f45fb4e03804e006405d4df98902032c38d80f08e2b1204065871501e237d60e888729be713e46ed47158b8e1c5438d87c31022474c22785f09be31bc44a14deb8bc60ffc20080e508f5379e0df81b9034137862eb847290eb21d448392b51092218c0e888931156227c1be86d09bb705d48db4dd789de13944bb4875913613140b9891f0a4a21d495a80b512be235c2dd89350b520ec47d54875898a05cc48f81c110b624d443a83ff08021ca4483847512c6257c4a483b5232921d61ff84010192032c6eb44c5926a46dc4ac87291bd6258c377887503a60f746f385010802100c2748ddb10b6241c4af85a5090648c4840907711da131421992651292178c6f04deb920e2092189d1590cf60c4c35d4de78296255a6f0c3ff0802031423d84331291376e4b18525016a235c2de83cb0b5641026ebc949212223b20b7c16f026e06826e0c65106fa4a846e086649ba70f346474dcf991e4f5c96f4dcb8d661ab43744dc785860e3a6dfc6f7198136ee82a8ed1095e41ea6dbc3b5256d2cce1b7835d166536762c5858d0dd136369e7935c96570ddc59547838a861e0a673c5d919cd361e15492551b0d362e5a58b3f076a2daa6c0c64319d135e68a2852f0b220aca1d0c345074135d69a18a0d025629026b5c319071d317e0b881d7039202ac8574b0f8b1616448e14ad7a7be2c3c56b83cd18bd2c3e1d98b0e9acb359478c84471e3d359622a844b1e1d35368d693d31a99355609b83249a9b17fc1584d2d9e123cac78c85311e2d34561e98c448c970c6c3254d1184fe09ec686c5990751342e38092a6814316440504d059bca0c72678c04103f20222676c0db01aa1102673c6f70c05338670d80c099bb04dc05d4ccb815e15aa0c2c18501fe04ca15ac6d90dca180a13ec5b50535002e1c9800b04d102866c3827d01420ad221bc543086d33265e487bf22c933162eb93ec997f036415a4cbd81b6103a65dc591052e377a5f1c36917c50af6328814b0902171c065846b057a12ea2b7c60f05ce15ba002d19d0009134e2cb84d3088532e611387b300c60aca2d1c5a30e9d32ce65982ef06023fb2659cebf05d23aca657c215056932ae34293849953032c3d0871b01d90cde0a483370669329e0e69230994b13d46098c9b0b3e1cbc92d829a993b0ecc8e44c9b82ce0f040c8419589da065264bc987010e284a647d2d127ae50845664c8d84c60242641c52309451c76376871c98fb13c489a4c7b83f250a263bc60d02064b92636cf671ef60e4c7c54c578b524e3261ec1d70341069661a8a8081eb00fc9f740ef81de069407a45f38de21e743cf8823101a17cc334473b87c2052439d4c27837e0ea2606c6ef02d213b41334c098cae0d4c1aa82c7071d2fde22790ba978f39f42174b718cfe4dd2582c2f31df12c0e3769422960314d436a4affa44e1ecc3014aeda21e46f2572c27b01424f32570c22d045e38f2569d0ed1e692b26866857a89a3134424e4a7f9c4e3ada53ec489254129ee08393e68577041c15d93e694f3163c2214a7183a61b42535c5270b7927be0f281eb07371f3c18f42a787360a9a4f3c53b0a6a14fc844499da06e16da4b3c37b25dd25965408379190525562d485ab194524de29385b6904b14942db47cd87d21bec2ec86e88f930b141a647b78dc20ea2369c6f3029643249b146cf86c2082c79a456f8a9a0cac11a856f0fee1d4c3b7821300120afa364c04b01851a0614a80c28cfb1bbc1b888190f3a4cfc3cd4611820612c42efc60d092d06ce0ba81d909f206820d7c7e10fa9069e8bc8602805f141401781b30a02140c646402f8c2200bc0d3872917ee19120d3c611036600bc0d386f90cf2142c0db84dd0c3206bc8c687cc835f186485e801522ad069e0d9802f0c521b3c28281af034e1b2428185de8c2306cc01786290d9e14140d781a70d92140c27c84f70bbf32445768c8714d627bc631455d89ee05120bec17d0cf910e601e93f2836706cc37c84390c8a00ba21cc1b3005e18a430d84390df21b4c28081a70d92140c6548c77194e177c2ae86108bbf140428183cd076a2bfc84d8c5689331a8490d93f4887306cc36b86db005e186421c849909ba070423c86fb0df24bcc20e87cc8933141c0d9443988e6177c23b41b38872138c0d9802f0c521b4c36785010d92140c64b84f7193a126464c85a50d3a20d44118a71193619941be8c6c89e7108486f4499805e175c28181b30a02325c21c84f70c8a185c30c861526de070c270908f104a00bc322852319d216f42eb936f0f92047414c8090887306cc9fe92b3036610e428189e68873142c0db91b7036606f40dd802f0a06120c4aa8c990bae4f6c9b791e108ed06ce280850314fa126439481b315fe13dc9598ae1133a282c241837d1602175c27941b394fa00bc31486810dc210e428581b70366)) (q (ReplayFast.packedGroup 6 0x167c0d186f3039e37746098737127a254c47e85050b9e1fca26bc1831c0509ae0138019030602ec0e1846507be034c292826b0b7a16dc95a84e309ae0a6437485c103461bcc0e78ddd194a1cdc49e896f0a061fca135c1c32812135c37484e30fd2034c45c851f04d647c40e78ddd1056187a45cc8b924ad21ee2b492c688cb169c232485da07e50d419347e98766068a39cc1d32865119637c802700321ca423289468ce71bcc1be91c688cb21ec271885d0ce614041ef80d307fe100420187391bd609ac37987e9129a10cc8da896915161e5c328906720da11943f947e98e721ca401380190ec602ea39cc87b09c61ca442e88f911ea222422d88e9236a1fa439c892b9bba068a47cc87b09c61ca442e83df01a624ac453891908b6225c2e788f926f924ae271885d01a6068c1d986f302da099c0d148f98de6068a43dc4e30e52217406983ff08021bc443d855111f217042e38473129115462a880d291f30f7c013801907fe10049be894927d602ea43dc0d30de2138c394885d0ce614041ef887b123222ac3f987971062227a455c3ff080217042e38473112d21ee0d18729004e006405d83ff08024fac271885d1bba1cbc3ef91b51062252a42ec7291146059c4ac80d309e2068c37983b304cd17d60e8873a829f12240a745518ca2255a22ecdb70345034e4a1845b129e258429484010806154495a845d12d6034c6f9872912e61914219848920ea12e40cf8eca81a7250c4b0896b10f6116c4a7802b0032100420188ab027a049406985a7253a25ca069c94310f622ac0e58551256a1004201898109fe057c49583c102ce034a22ec5510802100c42e897302be169c6f9892b130222ac1e081670346073c069c94308b6253c3b188f901a60f8c282896110f625ac22e85f490bb250c22d894f12c20ff42008403086629f482545519286116c4a7885d08fe009c00c840108062bbc548855120d92bbe4a1845b129e217423f802707fa006420090490aa310cc2a889729523250c4b085290056006425684af12d612244b985a71fd219144bcc13d1da1250e01380191286260439480bb128626042d3897312f225841ff840108064fac4a7847d086641b453ec48912d5250e4bc89610a520ff41ff840108061a242d28645104a250c9f5894f08fa41fc82984ad20f1250e29486890c8a258441289790b4a250c013801910ba02ec2418df3033e435a4a1c0270032250c37c8729128f4acc05d49438a5219144bc896107fa100c4c0882509de1694840905d095a421a49fc021197d234e1ff840111a524f6328896e92730dcc1bf815c926b1bec300493385860c8248cc651113d025e2e780969207073c37a940091cf184c08348d381b611ea449c3b5034521ce2418ca690af08bc71d418f839e05a40c747e58a864c323aac32b14f61dc43aa852c820f041c3e2c393058242d489f473d82e60e9234ecdd31b9d17c601091c28b730b0c1a7834d0dbe309a2a8cdf3017514b62a8942487430ffc20093ea83470e840d18947005600641ff84010806169c49e893527d61ca4439813d127224cc95e8892874317c40d1c1a30742224c6f9893d0d1214b449f85a50b7224fc376826b11ce0ffc20093eb15de215a2dcc825127e10049d489328a5b0e8444989351be624f434485290802100c22d8933086624e44a18645091218c483a41a38742224c6f9893d034613a449a852d08b624cc21991d10fc61f5c439893914fa250a296c3a1112624d46f9893d0d120ffc2008403127e20942d293a912664fac49c88570912120c83c43a192861a241d0882508b624cc2968935080610040af891904d6239c2e7850509ea1a749bf43a184d6239c1ff840108060e841e0891902be14b4499845b127e47ec9f588568a5b24f427a81830d1209ac473843321c61f943e291bd08fe11f442b893f09fe4ad21d0c1830d12009c00c83a1127e1bec05d92b508ce18040138019017613fc370840108061384216925688b70ffc2008de0874309ac47383ff080247ec42b83a127d624ca1d0c26b11ce172437684f50802100c28291ef127a057c296891884d737ac1d085b91266224c4a38505152224fc2e386ed04d6116c48c84f50a5b2c0c41792bb0d3a250a22dc26b0b720e844a38a91127e37ac49988930802100c0af91ef127909ae548845b074216e439e8903128e224c06c83c107aa246446991f504d60abc37083a7058614b47818c7a9523116c3b1c5d90ec51cf61d085b91126251c1e993710b72116c4a38deb12661cf4412893f0b4a11f481d45b98742224c6f589330056006420084030b4e24f4219893510e604f449c81251521169e27b87048743116c05a8deb08b624cc06c852511a6326c1d089470b4e176465785bd230a16ac69543a18a4a16e42dd845b01b2326c0eb83e9004e14941d045b988b6036464d81d707d2009c29285b90743460c8df8281074249e22dccdeb1266234c2dc893e9937116c29285a7230614b49c7845b0b4e460c29681d70dee485a2d3c8d31bd624cc292893f0b4e16ec2dcc5a908023ae449e84331f91169e6f58933127e234c29284010806251c2dc85a71f563f241df8c9b123134ae46980270a4a100420184631f920a0464dc15f086624f23e0c6e505611c56227906e8e0b10042018d2a88b737ac499845b1232100c200815f127a) (ReplayFast.packedGroup 6 0x24dc14d455183d607946598f0c87ff05fc1ff452983d607a48bd45258d4e1b0c35243ad859e0eb228fd2730a0b194c0a4872b0efa208c0b083350cca047494d44c98a862aba125c5570496457a25dc3a9074a16646cf448d81b603ea23dc19f08bb027c8fe445b8e521912045d43101163f142238fb68807388c72e86131cf510061e08bfc87ff07ac0f4868507590ff61fe83c7078a2bf21fecc0b079a2aea189c6f51a9509ae241847d131d06a60439336834714fc204414f8caa053a0afc5c915da4e32083ceef1bee3eca069cae115a500ae0fc8254804f122425d81a9232d006613580d30a5200ac1fe801907fe100420181a3020e11ec22d845d0c8a009c0af8df3125e246c3189047088e0c4c257813d1d99009e22e81a3020e14a4322802709fe0ff420186a0804f009c00c84c888bb1544083802700321ca422e447b88f6041c0d18529080212342d385250a3e1924394906f0d6a1412292c3fd0802100c29245a788f6068c29483fd0802100c322851f0a4b2044824451f880241ca23dc1a304d6034c294802b07fa0064200840308f6057c2d38df30c8a24bc318905520f612bc4bc447b820e116c0d180d30a5211ec322851f0c62009c00c84c907fa100c27f819f1b75147e4bb843312a511ee135810708b6149428f84fd020e14a40138019018216d423d85050c91149649284331235147e0138019020e132695a86c6891b041c0d184e309e221d223dc67b207d0e8632983650cc90c4e200840320ea111c83d41078626100c200826b020e249c0af81a301a614a41fe8a8b0e5219144be88250c62421483d845520b50c4e0d1810708061004135892702be25c427280d3114e05a4189894d08662a2c4b484c90fc61f5c950887686270e847014107834609ac294852507fa1004201831308f61544382892509ca147c33991751f8a3f542dd8cbb0c9233ec24682851f4e3dc416f81071f0911ee18981a304d6034c2948645104a11ec497455183460ff420185510b9d0c4e18987e90c3e154635a85508c3f1fa430f83128fd30c4c201840102be068c29483fd0c8a13fc350c19f18450c4e201840102be068c29483130c8a375c339431387fa068c294852508061a8432483130a3e45d42dd829719f645ea189c4030802057c27284f111461be40ec817306260682350c67b1a3919ce1fe84031fc23f542568fb68c3f0ff40d184030b9f308c015801909fa04f22a8c3fd080215447d88fc908aa39ca2a8c3fd0aa23eec2238fd08aa30ff42008733089e3eca28fc3fd08023f7c5fb8fc4898b19ec261c6f90d7111ee31885a51fc90f7e36f86ba834709ac0698551123e0f7c4b184c512be1bc40d1851f080610040af895908f6226c23288d7098617042e491f311d9130e0d183dd0985147e23e84830a3d130e28083fd0802100c7e18fcb1f66130c22788088a3f25241d0885a898b09ac48f83df12c619ec29486f7098a16d481f86bd0c9213f4282c6f7004e006405d84d780421802262c0d303461bcc201840104d6247c0af895911ae1314232889a898b0f7c4b1847b84d6247c0b984fd098911960b484eb0792099a1efc1a308061004135891f02be25642a880d30dd614a4344864507be119423d845b129210cc44d84d710b611fc7e144d787ba116c4a484030802057c4ac84e90cde14043b188ed0b9e1fbc4179215079602d446b447b913619bc344850107fa1004412895f034611ec42d80b511ae0f2c814903b088e40d223dc3dd09060754918880911da171c6f5894888cb09ac48f85290d1219141ef84030802057c4ac84e9004e00640c184ff01764ad44af890303450f7e2d2895f0d12100c200815f004e00641ef818309fe117695a80ba87bf100c200815f12b216944af845b129210cc2d588d7113602d442d847f20e61a5c817426b81a60f7c135847b0dd6135c44d85511be62564274845d0b3e16944af86fb08b625249be85cf21d223b222ec47b09ae09ac06986eb08ca226c6f9895909d2149422e85050b6e116c0d18cf9129114161fe88932051117644d8df312b213a4338850523c61f7c417845c8a0b226c6f98959088e10cc4a4845b104a224c81d44d788f613bc06986310a521194322802b07fa0064201850509ae376c09e916e89af147c282847b09de034c375867104d60f7c6f9889f0a06135c3f785c107fe100428384731156225c45385cf11121d8c30188490aca15e44318d671105147e28280d304d637cc48c450588f613bc06986310a5211943228fe1080611ec06986310a52119432283fd09fe067c449902a89af1bac417935f034511ee232896f04d622bc069896308f6135c4bb883109121f8c3eb92a110fd135e232826b1be622ba23dc4e31bb6375a135c4d7078219c4232818304d613fc23d85290c8a034c01380190a0a02ec49592b50e6e257c41b8b028a0b1bac1fe84030c62420c82f86a1095e501441b426b84d619c426bc1a30fd211944b1847b01a619cc43f447b89ea13c44b1426b88ca034c1ff84010806147c13586df0dca138426c81c109c6135c3f4847b0a09147e20084030dae141c26c426b8802100c13591b709c21b8426b84e30fd2234c23280d30a0b147c28286eb12561cdc41b86a1160618c44af450588ca0f7c069893d12a625f428286f10b8e1fd4398892a8a3f234c1ef87630c02))) (q (q (ReplayFast.packedGroup 6 0x3cdc6af8ee7045a0fb43d087990416074c43340f38662009400380f311be233c426861f0dde07548218d5f053d03ce2188655099a03cc496885f0ce611fc4a885d708e61bec210860281e743841da80f31fd2140a32ac1e50933079c1c8cf371dce4eb41178e3f085645b47d14331800e03bc1f181eb03ce07a446388b1116e0e44377865510963cdc6af8f691efa03240ea849905420e643d08799036a4aec0a383310c9e0d5445a46558dde079405a8881039e329230fc65511a1140e223852b0052005c49188530d4221bc85e84a3123a248403a84891cd503ce07786ef076a214c06480f310dd099e2288e6c804b001c1338503004a224445d80b503ca079c0f4861e804b07940f381e9004a43841c880b50c3f0a6c26686a11fd21c1c3f48eed045e390a012c1e5004a149c0f485a703b60a6c7d08441126e33b435245a783ca07a414d8fa12606500c7f489368a07099c00388d111be221446783b503ce22c446c81e50a42140c28cc57b2759140e00c852b0052149c29086fb23222354251851911b61224818429f8f421e64105c0ef07c607ac0f381e91e6e3da47be820b05420a7c1cc88cd257606d432793b28723231c1da88b684cf099c003818321c20e4446888cf0dde45a433887990f0e489407783e311ba187c15088d90a0619443f7439184ce001c1c884cd83ca07a42d34391830643840f281e7072222dca0181db099a126c9d6439187221a9c361c1cb10e11a9e0f28ca50a1f1bac4a0439183060e4427192b528050e463778a9e84cf001c0c190e1125a0e44266850f01b6076c13386a5a39e4482133c167128a25ec37a82668a1f217c46386a11c7e01d443e44cd8a4e42a47d0439189c60e4448a8945039e143c4a888c7128a07ac00f81e503ce005c26681b90376076c1aa80890dca44bc5c4450f839e231c26681db10be21f48d88075195113360f5896d118e03bc14e85210a161b6437d939312fe25ec1ab865110f50e4646380ef03ce353a003c0ef03d607a41ff83a7074a1a94336816502e61a9c4a288c7122a25d445683610416001c1c884eb09990e463f1877d254625b2003c6a7118e1a9448a81eb03d20e940b988ad072203bc105894503d607940f381e90d9e3cdc76c8f2f1e660f1489f8589012a143c003890a8d4f07ac0f483a502e61a941c880ef03ca079c35386c30d8e082c38e8891078e222c38286cf1db23cbc799913f0b12025428780078ebe1d6c74587750e8e0c640038f468e0b00641e380ef07fe082c295852703ce14843f4851907fe0e4429581eb005207940f381e91ec23b747988f490a7a160c38284a31ebd1fa69818f3c800f001c3f547cf802e42f238ec0ef03d607a41d281730d4e1b0c35286c704160ffc1e6893b09da0ffc0f384ff1e811c1e00c852b0a4e148428c47058c26000c67f46c7921e0f3444646c391760f3444046a781de1b0c353820b0d8e22c2361c1eb03d20e940b986a507fe243c4888c0d11191a9e0f581e9074a05cc1ff86a70d861b1e0f581e9074a05cc1ff88bb1182220437781cf031d1b0e0f581e9074a05cc36188910dde0d841f6879d0efa4a8c44e46c38032079c0f481eb074a07041d386e10cda0ffc29585270a421b0c27a86c7127614647a6843308ee24c2363c1cf243d1b0e0f283ff03d607a41d2817319a21a9e46888db181a2212352c1eb03ce07a41d383a50dbe4cc2350c01f002e0222342c22f1c7d19ce0f581e90cd73e041c98f6e8cab0ed446745cf8b9e22141d988ce8b9f0ec41e4888e8aa3240448583b511fd14a633884e90866478a24cc3b5208503ce1bc80f2835f06bc418418b89061c72077c0ef0cd6079c0f490b9280607940f48729126e0a6c9e840ef81de23240f281e908c603bc29385bb01de062c4438a6b276a4f420c5c0ef030650da077c8e503ca062c44381cf01de23ec37783cd031e23c41ff8ca511c503be13e80ee831f07940f4829b0b3e06520c5c0ef0316138c483418b8bde238c07780b5109e23940ea890709fa23ac47d86ef076a19c443588f706fa18c424c40ef831603bc394888681df062c29488e301de239447986f503d607940e78167031e0ecc192831f023a0d5c5f683ee831f062c29488e311ca23841e281cf11e61bd434283ef0f421cdc63e88ea831703bc47288fb0b9e221c1e6818f11c219543d087990e6e1e1c33988f107fe238c8cc818b023a0bcc2a8467391ca19543cd8807079a13b4337914b11ed063e47d88e50b9e221c1e681cf01de07ac0f28673182a1e8439b8325023a062c47183ff11e213b40c7418b91ca0f340e78167031519ce07781eb03ca1c1a2e7c0ef03d6079433983570b9e1a16472836f10d519ce47d85ef11c619c447283b511e61bd42d2886b11d6074c40c879b100e13bc35140ef81de1f3a332c52b0c8d1956472928910d517be0f581e90e7903be077888703d607a48bd88e302ce23cc33288e50dea21ac47281cf0caa062c398879b07de0df447b40ef91e6199447286f5016a213c82187a10f3e1c6c406867303ca079c0f4829b0b3e120c2f7934101dd19ce47288f3109e1bd4821879f101a07940f381e911660a6c997859f090617ba332c62911ca07ac0f4917b11c60ecc44388f710d623941be80b5109e3f9c4774655824a23aa13ec1e503d209f230fc1e71e6d173e18f88e08b4f) (ReplayFast.packedGroup 6 0x38c016475f813a37523a0c24f225115ce30c83190c91000600080090261104e3a08412892f040c24b457181364f12286c5730a1a15c22acc55925d106be2448dc0829f06bc0a740198032317a3a1c0191af11c7600c91548e0f00648f540f5803203d221cc019087115f600c857c82fb00640be41a78032069a382c01925a505c600c81708da300649b046cf8032481a363c0191aa11b0e00c93dc8d83006452a46a780322b52352c01924b91a8e00c8e108d4300649ec469f803237b2339c0191c2d19c600c8e148cdb0064601466580324aa232ac019252118ce00c91008c3f00648a245f580324a022f7c0192401173e00c918e8b4f00648bc455180322102297c0190d8114ae00c910c8a4b0064857402d803200b2290c0190a5d147e1e6930b2436149228ccb051dc51446080860f0e85143e0288d31046a3482281c6e10c0514063778db689a308cc67543918de60e42266c09d27c90cc62958330875b05dc1d644998c421342248c5371b7110c60ea943282f305443e4407d82f201f2017c02f1ae103be00c829d01de461a1ffc3e122350fb61e08b0887c70d7c93e439b807623121cbc4051ce90e56558848487230df46ca433786fa4b9a198c65710850cb611e9378853f186469b41e183c21242144c3e10f0109f611e91cc84170ebca10418f8de64ce2079c7bf223d034e36f8354812f034c76c8ee5046638a2014c2891ddd007e0a590fc802f01d40764007802e1ca40034017a806005c448801f03d607a4003917b002e223c37c81e50b9e0ebc196888a803f00a42b2801701de07940f49437003e224414d88a50b3e172414f8d528053005c4489403002e00a444081e503ce22f400b835710c2074c44c88a90da22272014c1e503ce4d1a00bd403286e001c37c81eb03d245ec0f2829b25661ad400b8337012d005e00381e5286e07a414d86f925661ad413e82850d1200a400b820b01e63eb42a0818f0c1e07c43a688050c7e04f48458e9d024a21b213ed437000e07ac0f4917b04fa0cc404b433783ca422a198c0070df207940f4832d85364acc35a908a85d314842bd427d803e08ac0f281e70a4214620b6c6f92465059628581b906a9025e04b8917078a23fa04bc3b30772240200fc27d000f001c14281e503d229ac231400783d607a400f809711be001c30f83cd074a05cc442400782ca025c46f801f000e14ac293852105d2219c1c188cd11ba0d5c37781e503a605b440c42e9812e14ac17488ca82cb025c0f581e5065a0e6c4654097803e001c04b81651a790cb629581eb03ca0b7c9ca41658af21332079c1e51dcd025e295809701e6242c0b288ad078a0ba60c786471f59059648585ef125a0ebc17440f3812e03cc2f78165078e15420b2c0f3099a02d404b81e503d20a6c2cf816505d3063c3328fac831f07ac0f2900a82cb21440ea92871fd22412079c6ef012e0d5c0f280f302ca073c0c782e9120a0ffc65288fe85d307940f4829b03d6402c377859f17cd059604b80f3111614ac32382e9115103ce1e383cd1115025e1ab81e503d20a6c07783e303d60e0c07983310dde0f3414f833721c22184454888d07fe0e9c1d281490ca64c0c450866d02ca140404b832d11290cde0f28331079a0a7c1da86ef0bde21bc486851f12510cc60f2891510fa25fc0e986f30a3d0cb6a018cbd126d03ce0f280f3122a21f44bf81d30de64fd40b6c5050f3903ce0f281e90536167c37780f3053e20643ce879b065a201c34f816d0d450cb60f581e503d219b433883a710de2434282892882db13a4079829f02da0ffc2f788a0853f07540e98847016a21820b6c1eb03ca18a419280f30dde05b4196888d122618c414f432d90321e7439581eb03ca18a4192811d065a4a1443c432d90321e7439581eb03ca18a4192811d0c620a7c9428860853f03bc00b80b5217a216406485111f3a111c2d3416d823a21bc486892927322472079c1e503d20a6c2cf930b0f421e6c39b880709ea07ac0f281930a4a047494c401f800e2514468801f01e6245c1ff85ef12762244438894103961bac0c740f3928a143c4a280f3127613a414f890f02da14040f281e90536167c90a8839065a2244361818e865b03bc05a8855019217d4438429f83d6079414f8901128a14ac4a0864705d318cc7d6429f87060e6a105c1eb1ef903ce4a0887101e607440e58855016a2242079c9450dd607940798855016a329444840f381d2500c7f484cc804b00bc6de401f83ca07a4468829b000e08ac0f581e7003e3b647978f33053e0ba448b83ff0fd244fc3ad87470f9e1f9479c401f83ca07a414d8945003e215405a893721c222441ff84f5260624ec65e8931086613fc7e2401f928a03bc1f181eb0192007c012891707760e4c1cb89011ab227bc1c188711282243c0e88336804b03a4012401f81d2007c012c5ef2805007e0f481e51dbe07ac7b282e9120234ec0f38917072a13344f7801f00da15e412c401f81de03241f1838310e2243c0e8832d24a203b2003c01f03ca07a400b8007004a03cc45d88d1122e082c87080b5053e0cc41c98edf045e0224719433183d6007c0f280171dc6022442b429f83d6079c0f48f2f07263cca105c1e5093222ea079c025000e07940f3833101e6082c05a90e10721082e19880070a56079429381e70a42237c467861f0dde)) (q (ReplayFast.packedGroup 6 0xa1491489248adb2bc48df807f12723b9c29b8fa3128a179c79b93ad0a9a15b43fb86ff084644847cf93291b263e824bbc3cf15720f2c5614975877a2ae24b9c0ab016204524b8c3b107922ada08ac3e70a4a00b40e4811506a901f60168d2700f918b60be862c86cf2d341b38c2c86c72d141b18b3492df1bcc55a4817902e4a4a4b6cb6b14422d345ae8b6312d70df45384939928a24841428e97105636fc30146c1a6de19121bac0db08350db649c86c106da0dd453346c18d8205724b4d15709c11b061bf837b147519ce360802d022619ca4b1c921103e0e344a94961888e3e3a4afca971dd125668918e4092af0b1444249539f223e3c436c4471f190d6e1ad886c928b2514233495180621fb24a7c3531b8e0d524a4c537006625224a6c52507191fb611b87ec929714743224949847a4a5a408c031102125162108944928f3d8c7698f58928b448421382851242445c44485ff08c5250e8b88a7a92833d5c2278f5c924f3bbc7d1828d1fa124964928927159a0efc574493d80ae01547a5493b800e00b2498c3e70a42236c3119392925f284c50b8371143d21b6436815d06f62f8a496cf671f320a2c7c548a59dce3ea471f823d114924ae7738fa9047a38fa494c5550cb5249e1d883cb15b5248649091e725c20a142bc88f70b7a174c993492587920f541de8c44924734e41458d7c9243423ca1680870af24d4248fce9d060e3eb2452cee71f5238fc7cf853700664a5a264c2851f463b9c79b8e3f1f3a01542a184c90daa0b7c22984471f4e3e8496a922d013e163c86c8c228497092c452487b87aa21ea48ecfa31f3a111c7d0491b9a720a1c68d4919a6de188c19249179dca0a1c7b349159dde0a1c7b743cf87860f3c1e88ae8922716bc29588ec89af1bdc26b49118dee069a487c5350a623eea486cc5d04b9242e46d8350920b236c1aa48fd91fa0952481c07f23ed2406378866882572ab44ff812b1461154e29f85430aa63cb247fd36f0c8d23f62ab93c891f736742dd4571808a15c2097c15b025d167636f859d11b523e69e780c082ab006c0aa48f78dee008430145038dae140a47ad3431aea29ca479c25d278e096a478d15d279123be2c381bb26b6146c9e448ed91b61ba2113c063044d23ae1b18b3891d3457411348e58dd2457446d822691c712d443748e190de12e48b748df8b1a19fc29048dd808e48ba46dc6590cae14822cbc5970dd1236625c84b720b9235e2c8852082ab008c0aa48d5961e16f2469c1bd038e03ea468c0350a6a4a5a33ac5bd0cea1482467c1370cc923368029007088e4022465cc7f188230a40a78c788adf1984299856e9193158c295485b8cb6372a341c3ab0d06216a463c09d1a212316616836b14d10d1e10480510c460d1c460cd9d0a41137626e85210dbe1b942ce48b5a04222d481148bb84ee216e003885a90cb01242ec8e1b10c922e60ce819903911c1600380d90e0a1d0a432c0bd247e0302382c5d9237e495c5bc8cba8173027443280b88497176470d803d0e0a0fa40038cbb1b0e05dc292811104960ea436b8602916f2a941c74865813a21940cd80670c6522d68109039089a40ba459c6af26dd17d600385f4915f012491748ada6de1482455c33926111fb602a854d0fd919c69cf8670915319fc1d448a5807a017c6cf809d0a36229413d45f58bea0eaa453d3cf01792296003802d045205dc16784ba912f043401645198d2a1a6c7d64129912e1462091c1230252261c0958982825304940948998824726444db81231335228e17d82ff1df1228617d8eee913f0f9416493cf005909e61678279005913662be84d8913b1b643728600913704440aa48998a360a0a0d2cc351492069244bc307196522562a080371a8d11162cb8444912715f426f489186020c0c756488f911e3e2c1808e9a911f0bd41718f7c911b05dc016488b83f216f2444d269110f1ccc7e484471f7522160a8811a90f70f245fe483b9a8212922edc1c12226427c2ed847885e304643128d08857f12e401b81a30f5a20143d3876f0202183c43d82f110760afa441c23d086d2206306849490ff08fc6d6487d8a6642c243dc5431b9921e629f91a090ef0bcc6ec47a589721e9489c81a290eb008c0a04871807e4342437c86f10e23b542598ec290e3129c2548ec890df3b1476b40e581ca441a351c3071e7513761c186a28883110421f859709b921b61ad8b28902f3834627463d8a66205c31e486b9b8a4a523f4c60d0fd1219e52f8a77076a294a431c033247521864ca837b1319205e3fc881690bf183c1958dd92182504a42dcb710a412166149913a90af0a4c10048498a7e212242ac51d0c91214e194838a90a305ac144484fa38214b2426ca1506b2285a425c03f027521261799192800b00e400242f18a820bc4637484786f64cb23e7c1d30f9d210e29185ba908300442d0483981b6476c23c48378dee469241ac4f72565143e6d7850e804f20dc3cb88350fae009a418c01321e920be01e8ac09057468c9a98224904b183c29c86970b0618fc40a875b0ede002a40cc24f1cf9204617f815b18ed125608184af09291fa62a1803b095a2e323f1c5d724051f3e0a58d968f933e047e982f11ddd1e1e2d290dc80d33ab474c82f11d010196034806482ff05fc65547818152166c13f40d3a70e0b0c29280d28eeb) (q (ReplayFast.packedGroup 6 0x339c30188f7056a24442ea8b112726445c30d9097022e2c72153c147054e1bdc0d78ce70c0623dc2ea88f3122a48dc12b42a7828e18d41258a1116422c4c1258635162e074c37988f716220fcc1f1879c828f1d8c1538147084e076c2b281af0c6a092c2bc842d12062c5c5088b2123b22c7458d939106fa0d3436984a11bca389a153c24b054e051c31a85790b9d088e9c8825d0d8a4b820a3c22308ce0ad40a3820900a2079c0d7862f010e087410d939104ba243497082c71057169c993462f88ce051c660882a8447051c233820900a2088c043939124ae330480e8228844733041114147835e4e0c31a824b162e28445918b2110ca092c0d78635162e0df40e982b50bce03a479a83f31f2e1e743958823028e0d4c3178b12828f051c92c93908c5f0df40e981490742058c0b0862f12a12456114805f11e5228e12b923704b514a6104805100be495c84941af835e0a1e0ed87630df6240c143824704924ec48479324850f082402891a323b2140c8ae41af850e15e40d7448d96f624545b94129823a04a20d7c38f050e06bc2bc838d049618d445883ad87ce008437b85751226135a0d7c63504960eb41c18b2316421bac5088b170df62c6c58e8631273606bc5429191163d0eb6143857907190a1e4a2828711ee25a41c74287929e25141d68529091a2514451863504962c8c4a783ad0a522c4454283d32306179c07482868a5318d4125838316422c5c5088b23150a4e6c58d43ad929e25144b983ad091b37bc12c43ad8c6a092c5918b110c6a092c0eb848d163222c48c1939108ce140c15a80fb016244b499483550cca0adc1d68119162a347c1dd8b1f0a522fec87f4973928a253c31a824b070622c40eb9391056a03ec0588355058a19924a7c945129e25a447b838492d3096423388f725c10f161e293691739253e0ed8945091a03ec06b838d04b2119c660840b228d25164a288f7010e0e3a33ec3c70cf925164a2808700da18d41258b2116461bac50884670b3e0ad41ab8b1703a64ad427183f30f3a1e6c395880702c614040a3894f16292516043838c91cf3bfc7908f1d1dc2239c783493d8dee1af249ccf4f1e0e08bc73046859dce1a1479b49098c32046a21fc0070a55029e053843e8ed7424c11246358c6a08ac3b589390bb21754415876b0c6a24249c8894512731bdc1f386030c0215d4003891292131d8c115863512123a24010842d071e24f2484c6f7121118d631a85d912724e442ea876b045620ac4a249638c320c924a2c5d50ba61b941158355181207ac29049398c6a175c2ec85d30dc21b943b5822b1d124ad40ed842d08ce020c03f80f7215224e45cb84ff1b4249d44b44939800e25ca46ac0ab016200b231ac635126922162258e668c6b092c382932712721dac1f392570456445c2b285f90b7a368446a8a6b225a163c6ce858d084e4ad40ed80fb0d820eac31a8b9712d213fa31ac64f232202c40cf849d0cca22144bd82c514fe2e1c31a4939885a4c9a451d16708cd1f3e84b8f8b11463a723bfc7cf17491dae3b5822b103e0e341158575222e076c3b1842d23462c1a3b5c9390456092c5148b7f071a2e6c49e82091cee4a34890877f17221dac8d5876316d924e6115824b12720e343b186fb15fe24f41159117085a2c1a49ec22b222e22f249cc37906c22892490c3c11705246e5e4842e922f0ecc66c4915879a2a62452c40d255904e609b81390059219637986ef17610f161e383c5155520e625c84b120491f3e5178125155118d65158ba5066e2e4a093c16d24c5045e379836f03a60fac3ce88230fae1f3c08b92ad26c64d5c0938635252d08b60288839046608b4667483980a2335c1178d208e0b1c145cd8379145d1c161bd837f1451173e58b8b2114222c745388b1a8adb1d2c0fb44c98412088c215c05122b9092e1428921222e092a20fc5330fd90ef661d83bd15bd092e125894509921bdc003892111a6107c21585f70aea1c14489912d122d10ae20f828504964e444a284c911a6495c80e86f7000e24848d381a7127244b46048916883f092c469894509921bdc0038921050a03a47738e3f085617dc2ba8705083e173c415936f0c463cdc49e8fad045e15048058a968857092c26486f71242179c07491a7050f22947d4424b8496132437b8007128a2484215891b050e17dc2ba8913122d0a1e21484c9128a092c21586f70c06175c9948287122910ae12580f9128a15b42fb842b10724ca448e47058bf2460c2ab87048993251443289630bf20a142ba8705225a132448a85bd0b1e109c143c97d050e2b8c774497d9ed6111c7b6497b871e0cf432283248993251443289630bf215d4382892101d23e8c20f912126523e8422384271f39107e71f8ee7083e2f24264822f1e6d245e40f838d122d258e432824b128a10ac07b80f9007a17dc2fc807f0aea20e4994891d1236001c1428da10b7a16346ce9229124a006432d486592c6001c4a2828512f644b406c918310ca10bc2b08da10e8525ee4b188d32722495c281894512420a142f380e9237e2bc41d588a5124a075c0588e091982123420d8979a17a10ba452cee71c7e229429b803317921fb479b496392c6092e07c8945050a44b4125918292c701fc8df89390ada01fc15a850301ee03e401e8007128a25e44b9842908464484994896292f3) (ReplayFast.packedGroup 6 0x158c2298f94802b00641f3832900b6005403f80f901ee02d4438838f06da3e5c7c68e9b0a6a00e40038f8b0bde044c98d88fb1f263dec20482eb1285005602d8015003101867d183011ddd017e4978e80802b00f4044805f000e20c42928015050a0f9c1c7836d18120d343398f8d05b61b7c980803d0112017c030856325063a6c7ca8857096a22f43c18ee4803306c402d836900fe001c1b68f9101ee0f9c01e80190bb721b48dc8f8e83630e3c02dc5db00b601fc0d8894d103e001c07c80f71ab6430c01e88d5027925361c685db8362001c02d80f701f201fc01e83e700324db21cac039233d0d2603e85be8363016c07b80f900fe0b7c1a482850362176c00385ef02260e5440f8f8d11f6340c7729167159d0e5600385ef015a00f432a82c502f21b9432c831d23be0a4c8e141b180b60d2405680f701f201fc01e838d07ce001c4a685ef183206c41ca888892cb348c44441b1871a016c1a4807f000e17bc162803d015a25348b3832503624a94604871d0c8906c602d807d12ca16dc0d889618d5e4aca1cad11508460e521a4c05b00fe26344c78349103e3e447c6803d237225821a4c5db01f200f41a48007172e10e44444349800e01f48b38327063a0b1401693cf069223742df498f80b601fc4c680f900fa001c1c683e7007a2e5c47c843906760d0c44491670b7e2374192498d81ee03e401e80ab131a176c003802d02e207240888461063926361c683e7000e0062437c57d0dd1176e1f3881f1ab5018601e819703362b0202dc03d0112016c0ec930080bb3a747ce8fad0e0e3df202dc03d0112016c02f805d10de263440f803d0112016c02e80611062356c7c681c91f22111c05d85db1f1d26361f3835303921b642858199260121be01e8089071a4c0401e808900b601741f381c900c2158c2ed808a8e5b430c0a0418f831e21bc25b872c8b271be4326437386e62cca21ec5930879260e74f84a71d4926060d886b519c525fe773897d8f063e722cbd39f26dd164e2c9859692f725ec75342d385a60d524bdc4cf184525ce267849e92d325a4241847d136925a64de847f180124be1828ef89143228475146a39f663bbc7e986a31d450db61b6892f12d225c61be939692d32cac5a54967850a17b248fc91f1dcd04a675183071fa501a6094806892cb146c58791de91db0f9c476436186f20d8452649519a9a24d24a7cb471a45251626986e8880310041b348e1928a28744708b48928b259c4b2493b9d4612dc7e949359a462d1c99049159f5a3a74486c4b91f3924268ab8c2286c7045c1b14905967a2d141da8b5c91f73e3474d84af1f2523de0108f0291e72b4457e83b515bd23be81b85ba91d7341419348e38d3e11e2470c37d16d119b6938866c91bb1abc47d48b1a26e10aa434cfb31f023f4c3838ea290cb0c94431c4a11845161e292834c802b00548b040b98b0e02e213cc1e904f1217e11e8862908f0bfc42f483787924862408c4b1102120961768824804f139c013415f88fa057a3a1c0070e850f3e41b8a9a878b0f3c1e24837878625c23d2c2a911dd19c62fb86708e0f00e43d243a18de60e8233fd2410e0d1546003855087c719fc1f1483585262372417c61b1ba11d8e37c88348e0b00ec94a46a7810a020449d46a58b5e001c290442b841210aa350c1eb0d4919569c086548c5f001c35345ed9d363e3477286a31f3516868508bc88ac706740cc882e8a4f001c36185a70ac5135e163831c89370dfc4ee4369807a168404441158e0a45f2073c0e70229088e31785ec828f039c1114117908e30941b48c72810740f481184b91d7901f608b86fb03b64ad403e85b509fa135c9a58837084e431c04180fb24ae4e4406b813f0a4e17bc2d38147050f186c484414780fa045c2da876d207d020e08b807d085a4d2a03ec1db1206051c99385d727da505408b814708ce4c9c2eb850303b6240c95a86fb010602d405684ff000e01f40d3414783b6240c3b192b5022e15e42ba849b085a468c07d92572722035405a80b309fe051c49a876d0d42174c9e984e1050e21a462c84cd25f221920a3c11701664e4446981db000e1b0c2be81468d43045c49a889d0ba61a841aa486585360c84102482788b23f323d5c351270214923bdc90b03ce0d32396c4ab11c6416a139c273053518be317845308ae404a369cb5b168a0df450d43d398ea0f4c56f46cf84822412339d3810d9d18de1bb8c7286df0dc41b78a748c6b1eac2d6462fa036403422c90188a4f149c85488888bdb407c808845520310f8e16583a686c70d8c50d43ad87c60eb22e7cb3b16620d9459f436786ce29a2200c8eb14410a1e1c68117050e15e48f3808728310f8e81383cd07662d021d6ca95150e2a22153c2c90749092e2008be884471b9c339420b841634520d7d32116e2310a0c7d16f11c2415c4374147a2fe01f208bc6350496045c0a3857922f9051e08b85790c6a092c0c78b1314222c840d78b1703a622c408b8565028e0eb488b8b111dca17b431b84270f063e320c7c24b0c6a284459081af162e074c08b85650292063c4e3882710421cb43bd8161066a047415b82eb1622445c18e4117828e092c08b88f7144628bc9cb8b9a822f06bc08b8d3d054e051c2338911010e088a08bc2a7028e18d41258a111642092c0d78635162e22c437b85e701d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3edc7ee8ef31fc23d042038230875b2e5412c8285020a246c1d6838d26ca4cf248dc97f1f5a3e7425691571f4924261858b46867f0cfc237c26119d10cfe4b1891b067e076c9d89324867f258c13089370b3e28ec4848297177602dc05781d9048208ac1048051050a0d5c1c4909904360cfc39e81711b1a0724217846f14d625fc1d78a1094d7022c534c99509f212746114909947609044b1826106ae426409f80690b3e2eec0828909142128ee53f896392c61efc994808892c7098495849459f6a3ef42548fb68bcb141c4a24089811210ba24ccccb23f911c6418897e84c311c41c7800708e21be41c683e7085e0984354896284c329ac21780070df2098451d86bb082e19e4898808a84c316cc46d83e70df214243568dcb0bca12642ac8261058e29a2535c42f052e29aa4c0c1b1071912ae255917488e30a6412c820900a20a5c00386f90b662a1c53f8389213208741a0852b0dd21dd4217846d08e211245428981011512ae2559244950f1efc9924a85800e1be45348a3b0a122a9a53fca67085d29f601a80391c3929ee7748fb9047a39024b1c64312c529e6192883b1845291e35486af0c86291a297c20900a214ba533ca6717910b5619c82d482170114846813b02160e921dccbf518760ee456f4893a2b6352428e889294ef4c242174a6b999229aa52dc04b262e296a53ac241223929ae2a8851d01e50e9e1e9820b074e063a534c71d0a56189a533c3832611298e6808a2e8f83085412c445f88be344a169c7c105a52986104805094b70ac42a882af0dca1b84077810d274928fe7778fcf047a391251ac0ef05651a7643a81410a4a04341aa42d38aa20abc0e282d301dd092e6a08d010885082e1258c8f0d3a082a49cc9391469092e34e824b191d1dd651f86e881bf037c3ba4a5594f211ca1efc6d907bd293e6fd90dc9493405c6a24a4788561c722f2c6ad1b9615642f24a11936e301c2418a10893312642d984f711da11c455349b3930e26cc53889b890eb004c43a4a3f88561792405c6f1101624024cdc9d713360ecc4e64a3d89fe35044184a11936e2fd45da8c0703aa284251dc0070a561aea464c007119128d681187831e0d28be292835494472aec2758c0491931aec37088c88be717cc39c4a179e0e340c81148b1916208924daca17136a288a515cab315be2be4575815f15ed28a690992ac944b13c42778a9494473c4c78d4a2189de13c42728b0a942f3ca47928f14942b3d4473584a91ce10ebe8678c75075e3152310c3b318990e9e6a084a5074e0e94310930e9427291c5278a63029e2982508c5c921b927fe2528d4120d126d625984a71e4d258e2ac871c907720ec97a4951894a258c251493197422e441da8b84914f057451e837d17e50dde5d98bcf06ee28d2446c19b114d06760ce81991b1915f62be84e086b324c4446837106b230c2498c88d184a0d7c63948f3874a0eb21b2c365158922360ae8bf506ca2f92436c52b0d7118be37b862f0c0120463308533102109de53a8a5f06e228fa032c2770df601f430186e70baa175c217841b26020764032890684ef15e444688f30bee207c1b686fb000e09dc85c916707ce17dc37d807d000e15d448989310b62163c05f886d011523ce2ba888d0bee1bec03e8007136a459c479828512a21b0a479c07d017e3fa498189528937126c479488d8af22b3c4ff86fb000e223429d49ff8df6001c12a89ff06da223640f889d111a18024ffc6fb0c02431c2e990a91d7527be5ad89a3168a3f9c5aa49c79996265409f819b0a151a567d68fab0d2a3e9a4dece451dde3f3c4418fb284ef44b413b8cba936b08ac8b38b0692a33e346ad8f911dca1e0c229861d26de254c53f847b1f2902a605489508da71b4c3b04995833e47f2446c34f058e169a1d1c3bf079630e213bc27711da236c1d1834e8cc720843314861911a29a41df8a4e8e974c0411246d3a7d21ffa336c0b7015e19ca2add3cf01750dfe369855b14be0dfc639449b90c20de424d46358bb219b2297c1370a5d14ee0238204880314ec31a840886cf1d2c0f9436186ce0d84200498f889a3f223b5c42b0ed523ae0cf80be90db067c475486ba12e21ac4368fac931b11e407191d8929b3bbc72282391f21250e2f5850c925f236c1a948f3930a26a41be89a080cb066403248bd886e38a2447c557197122361e583b114b5213646d834e8b4316848b2437386e62132438d09323b121be06c935a90db0bf477342dba6360b6a435d0971f150ff634f847284eb0e9c1d4827511190f4e1fe83d317e9215e6c08856906320c44798c75078230ea42bc61f0c8a16cc0d8483191e60f341d98c548bb7330c5c0459d88fa120c4f045638a0e21bc27f438b9b3a16da118c2310a9a18c491d43698dfe35a20d8c6af0d5223b2089c5e327d902268509164802b10b400a407f82fa138202dcd6319fa35fc3838d56802b10a400a40198dca167200ac05b06da006407b80f900fe00541c58d5b1f2e3e3429a8089050a02d44388e9b0072001c7c585ef01fa044c98d88fb1f263dec204861305d61e9c681876f1dca0b0442b8c6c8113016c1b68019002a0e2c7c880f701f201fc01e82011dca176c0038f8d0076356c0c1817111aa072407e810902264c6c74d88fb111e21aa00cc05b06da00541c58f911f1a00f46ad88310176) (ReplayFast.packedGroup 6 0x147432b9392805714bc05780f500550dde16e83768bdb19ac7d143778532212c1f185ed06ee21ac0cf8f8b1f363e5434c8c171382120c7c843778b3e001c435815d06da502c10a862d06ee120c37887690d470824a06825686ef0ddc0ae45ed8d460a142f646a38f9e0574142940b0c5a120c84786a2842b0db410a8a3890e7108412d484b8e520f8a405c81722e6025a10ac215137e290c36f86e50b2223b239ac4270852097230fc6710c3d1c7650a8e7886a7270c4ea89d91396194c39a42ed80964342136cf8b1f360bb47bd4215937e0854136829504aa0d4c042852487c70b741f1864f05320c9a327c56b23f9191e611837e87c70f8c14c813f0c8e0b74142813f0bdb423c2f6464785ba167ca05836d0c9e191c338c6711d5a0bdc7d6467185f20bfc74e464f937e471410a82952819191e0ae862d0de2191c439837786ee0df4518464795720df4500462d97f20df452043e387c60a6416e8327063e04349b243e385320f8a30fcf8b1f360c1474d43e3a11e28e409f82dd12cd0ae655f8a1102ba0f8c15c86f1090621cc5278bb28b3b0f9c19e8d9c8b2f12a47d144bd92763f32254cfd30d323f3221cc439090611fc649443993ee11f44f243d39e0a00b219fc6510296370c25e432f80620cba19dc42904b10b7684780a285732af45008a711571094e185926a82eb35240ba889282ab393c72484a91c8d053e21380a281df274c4f889c9029e27d2069c04d0147034c05182530029028e0518f0301dd044677587831f5d03be0698015048e0a5c158824d022203bc1c4833b07ce028c5dd81550c8e0214040822b010e001c19f828513fe0ae40b881d9036602bc52a8d8c857304141e941559096043405786a68223028c5dd80ef0c8e034c00a824d022201a41238087067e0a142cf83570b2e1a8c5088c231d4e4b042398968822303bc0698015010a021c0038389281e02bc29293f90db2271a077c0a319d2034c00a8383048e09340518bbb0b3a0c942cb80ef14f20a140698015045609344bf80a317760e0c07780910102021c003833f02220b243538439015e28f4045411197760b74418811102aa20c423981b3260503be2c880ef05720b722cec0d3002a021c1184597852e0ac227dcfb90f063bd223cc4af1de10fb67518fcb04e312bc7d9417d82fa15f2118cccb01e90556994819d011503d60428cdd0d4d03be13882c90d4d028e051833f01a60a142cf8087000e1ca400a824d048e0214040829707fa02ec08280ef0892026c66580df093e453c07a86b5011503d648e91cb0d46308c271859d14560fb457d40df81be10e423a40ef800e187c95f80ef05a602ec464838881471be419f80d3010e1ca40038015049a091c0428081014608c414b80bb020a0ff44d882b10136055404585091b19028e0408085010e001c2d9847308f218b40dd80a301be041498190ad09f603d40d0456385920e221fec007020a10e2043c08700290cfe21180d285b71be495942318b660f9c46d81b1046109860fc825881a7034c13082db0b6e4bcc2c8925711a602d491a833f0416247219fc99d126e3c0c9798bbb029a0cfa1f1c9b3136d0b6e069826107c607642db899d049216442c68bbb000e4a0c05780b70b2e0e241f3852507fa142c36c869d06aa06840e082da87fb16dc1c48bbb0b1a4bcca0f849d000e10841fe8ce9133a093c2b28357033e158c19e806918462ffa2cbd2f3133a093c5dd83831252022c2b1c507033e02441c543e399d2267478192f317760534127822b050a04144d8936522ae0f8c1e9c91b18460f4a1f1c007067f0e0c494856301150c0e142878315c50986394826085d31a741c4426181a616cc13082e90df210842bd937b071a15541f388ed1b9619e428581bb08f2351404542a1a6f62602130c0d3049e092411586f90b661a242b282850b3e0d5c2bb8297000e1c74295830303b602b405991f112724ec4693876324ae4e4446992b301f6165c33884e3018a19946e586230c3a23b4327811b0712047416f83e314562474130833f15f63a1c150880b07db31444b78c7087c7247401788e7141a0fb461988cb07ba074c6ff8c110e561e741f986f307c5283623e8a0d0b92202c6348a0f1025239e47387e99fa63ecc3f48fca941b2ef45e18bd5029e2f4a1f1cc5b16190c0e0698577000e1c7414b82490df20a141f183030d6a186c203c61502ca0e22181c0d3049e15dc003852b0df21aec14285b3052e1c741f1810525ae13dc98182490712101c24f8c230605266e2ce8a3b13d10c0e181891d157e120c4cd43e3820a15dc003852b049e092437c864307060f8c35d84f726ca4c0c53c8a0c947711fc6444a0d860624744cd848315f231441d98c7087db0fb450649b1a6ca02424ccc6511015258e1688a6292730a5c92b914e860724e418192e29193190c1668d5488df3e8c181cfd306063bba203c8db05a24cca1f6ca5714c90eb64e089b709de261c4cc89c11362048c0e586eb07d90e169e48258855f12e47d940ef81de0aba1bac0571eb50cfe76c8d031e7109867b587831dbd08c66e588c881a711bc069416f87ce0e12069c26101a605340ed8903085e0dd407d40d3867e0a6412c8261126e2eec1c78b9504b20a141d680af016e05bc11880d3071905be0ec897f123629a40b7423185be25b448284ef14d2)) (q (ReplayFast.packedGroup 6 0x82402885911b3a0d04447415f80fe02fa088c42f00fe21040a340e380fe16fa04dc07f108650ec1ab8007071a0e3c1f3802b0c521ad46b586a90f7a23748ea834112a22e5461f84ab13dd02167e78eef04763e4203fd08f000e044404d807f01c6057c04280ef8e5204fa042c0070222026c03f808501c6057c10a86b50c92147430c83e91166178c52484d90c361ca47ca80ef11f6288a0afc5b30b6a50d40d840e3802a01fc088808507d2026c35786a90b6616d431480071592038c42b836d0c92186430d877b02a2423c14c8817249623ec4f740e3a11e026c03f86b5002a1aa435785b5010a0fa45648111103e038c142815f11d2479414c818082bf00540088205102e0602071c1e70c860a5c2a84085800e026c03f82990222057c07185b303621abc35a86490c360212071c09b000e01fc2d9815f0d521abc14c8111037e21f430d86150aee06c451c85b50b3e10b412a826504521dd44598011003a038c2e08141126a092c7c580ef0e520ae20dfc25d04ae02042158228836316cc0f3864310fa095a0afc07f02220a6404d8007211e16d400a880b0d6a0a140c0815f06da3b947ca8f8d0f06129c96c8f9282bf16cc46d81b1002a16d440586b50b3e079c32193c302f22134497869f1ade06fc20a90a90aba30fc255815e8303207c7728f951f1a1e0c25384b51f26494c74d41659dde3e8c1808ea2822301fc2da82dc81df3dec7c582eb1d3502169ce877a80ff01fc674809a80ff026c03f80850af217e42fb864d1bca1b0407783e907ce1ecc073c42d00c9021604d864d01ce01fc04d81f904ba021412b8081056a140c322894b1bca0c743e6822919960cc2073c09b01ce1932077c40b009a0c72073c07f0136039c205804d1a09039e03f8015075901fe04d82310136059432683170c8a185c30a838325f215e411585b1050a01fc37d93270f9a241c28587e3081e06dc854826116e210a461f84ab08e101fe003809b02ca193418b86450c2e18541c182df25f215e411583570b6218a4142859f09c61bec99387cd0fc61704854840f04c201b404080850846010c03f84ff1d9e24741f680e708fe03bc0888c9518d63f9c6484111822207541da86ef1892311c98a8a508223284c6318c6903a21bac98a40ef990e31847f38c8a81cf039c08880ef0dd60d4c10d83b512d6262a088c28502220c0c0c089e087db0fb4971440f848e4f5498c87e884630c64326416582ca193404d41658136001c0b285750bf217dc3618cb726dd046e97c811a82cb005404d830d0b62001c37d9327056a069c2eb85d90c3242a41c681651fd23b3c057840f016e28ba0b2c5030df605945a39407075105961c693270baa176437d8007034e0ad411884ff02ca103e5e488b1263210ba118c0070afa06fc3a58c088137026c2da802a8437273c4f689f123d2278a04dc09b0056001c10d842d056a140c37d93270f9a069c00a85d503f2020411893bd063d08c610d802b002a026c44b81f9085a4c9c2eb86e7000e1bec0d384292652022c284840f04620c92207c081059a226c9e786a68437026c01585b10436222c8b343fd871a019210dc09b04360c94193802b000e0ff42bc85750d860b1c1c643fd8136086c19283270056001c37d93270a06069c37385d9058e0e3413087e926324f2a10dc64f0056067c48340e793e627744fc89d123d2279204dc09b071e0a6401585790136001c15a8503043602042148085048e108c29386fb07121f343f189632652247410580af03b2039a10dc02b0af2026c12c8389264e086c6629414813700ac04d80150b62001c84780650412014437d83ad0aea17dc361862307fa019c4858297111d0ff603285b1000e4e9c8ec88db06a2071414b91ae875b0ad428187cd1191026e14c809a828f3314993409b805615e4142859f04ba1cd40428503052e051c09f941d02760ff404c809b02ba103c1d583ad04162334453847f0106285a0a3c5790a060ad412e80850102001c05786fb264e1f340ec87e3028d232e7ea84ad1fc105960b2838c882f105c47148c9885e2f2403248bb8e1e002403c43d3859e0f4a44fc13f074d224e1f38892904b4074420466b846a19aa1fed30107f9079e0f38a468f4b01f447b4419851620921dbc3b7171d038e07184188b2b07043d242ad8b2a0ab244bc383002907ae0f5889683d307a446b44dd83ca137215fc2f3057d14161b5850490bb16cc42e441387ee104a449c6f712251a0e0f5889e8a2322ec341434783d60d1a165c2f30a2109d6165827490fb15dc290413b8f9e04ec780484b91be4a0a41dc577085e158412c47e994ee09621e8c3b115a10f0e21187e8876f0f0c1db83d118891fa6210825c8f731fa4777417b8b2205ec910402b80561da62df866d8e5202fa0afcb2516ae2d645a7815f16890f3e1e78be912ea2dca232c6f909ee1ee21f1cabb16ea301c5fa8c050dea1192156c2ad26b50dde02283db028107c639485be82ab13f42df402b85ba0ddc16f83e3050a00ac0aa881f22ce0a5c193831f009a067c41d8ee51f1a3e5484e8d0282ab00ac1bb82df07c60a1419483e722ce0c9c18f8015026e0134297819f032e0b0c16380970cda483c8b1891b0db21b7c1ef8e2b120a2b244da815503e225b43a384ef0ea63f746898f4080570f8c1bb802b268919ae330887c81eb) (ReplayFast.packedGroup 6 0x2eac31c8bae829f02a403480d3816a04fa054c00700d20114054829703ce075c9dc40a980d2001c11480d3049201a4115830b062a0a6c05480b5015a0a1416f8007008a03a40ed80fb01ae1994087814f0a3605f411890bd09aa10840aa84ff0e3a26d4877883f14420dd20a7d12b016a495c0a740d380d2001c0c780d304c2075c0f3426180d201141c1818f01a601f42df8021062a01f4a1d825919c24efa069c07d01a5063e034818f000e08a60f381d72775079e022939101f6233c47c418f80d20c5414d9257016a0c54185838304c244ac28d814f84524cd45a3915909fd020e03e814e80d3020c127807d031e079c2dd85bf1a524ddc16d84650df213f4213858b07061674034848d122a0f8a0f3cbcd03ce02c40d99115217a22220f3c0830aee08c40ed9391031e092412788f9009209cc0f389151d3a3b9c7d68307081d09ce12784d5049208ac07482df084221940aa4231800e1be4436418fa3e215dc124824f045601f40c78389029e02cc05a828524ae076c48180e9053608c499a85990986082c79b8e3f1dce3eb402a835284630a6c00382730d4222a4290418f800e076c48185ef016a15dc124824f00fa0b7c19282c9059a0464290818f029e495c14d859b0b32138426184fe831f02d416d8427031e20c42074229a4ae02cc00381db22564acc07d93350dae035c33283a907a6158a0aac215140608c44af408384521ca40aa83890452075c07d923f2722495c041825900fa02d42df80b102aa0ce41678069065e15f41d28d1684530b7411481550106096492b90990712456403483cf065d0b76041822902aa09640598389043a01f437c90bd0146157a114c1550106096484c807d045216fc14bc07d05b908a60aa808304520a5c0f3832f865208ac7be8e3f1d3a3eb41978ee6852f02cc14d82590f82495c2668935226645944bc422987120556114872901061114114815507060a5a0aac38302a90a5e03e908f014650ec130c1db22560e120aac1db02aa4c6c5cb80d90a520a6a114c445010644ac130825907064e4492b88250452147428d81db052e06cc70280b10a0e1a0c34388f0852f4e4447c80490fd109861c1807d04c2495c354829717760534114834323fd1aa614d81db0a534e4413080b3070a14a4341851b26691a165d1847d173d09f67e78eef1c8a09f47df444581060c920aac6f923121ae2041c0830532495c023807d088a055461e4445a7221a12041c40b2722495c04181f9008e11140eb8e010d4f06cc336d115111111168dc8888810709041159257088a1afc61e866d009e020a336d257187a1afc07482930816227c3364445808e090411584450d4e42ca041c22b03ce020a353c0e9016a0a4c27f840b1a82082c7ce8e9d078a12e47d64445a722011c22287290d0b076c47c408380fa1a1404190951aea3a72222d39124ae02b420581db0df213dc70086b9088a2222342c0e9078919b675383c48c2f1a6428c8fe48c2b3f7c34b8fe08bab24845ce42138a9a084a1c2d257070916c612082008b17210ca1d885a8afb4d6c6868ae48abf001c436455d800e2d1c44c857c8aa7398c788455180ae0d4a293c4051111136e74e8fa5095e3e7223cc4791dd1136647e825c859f001c2318665118e0b3c96744d58aa64492246c1e700d245ec1e7436587920ec41b2447188fa3212215c9e70856418c29c9060885714c42999064878b38fc79b80551f3a38fc5808fa8834f0e5c0d341e7878a079a207cee71f3a1a1421b40c1808e03020bdc17b1b05079e0f3848c880f0d341a8855f23450fb617f8de8814f135405343ad8a7e1c0a1a9c54125e10d0e0038b71229e2edc0a6852086831cac3eb91d7269e4ab2181cfbb1fca3e1c3838eaa8573269c2d289aa856b3ef47b58f7f08323eea150cfa71fc23f7c7c284191ee1099e36390da84cb114c7dd424b910a39ba11dce5b08b239620d3ce6f04ce399a0c0cfbd086e3be2083cfcf020e3efa0a3c6b50055026e04d8147048e01fc0d3823b25721abc35a90a70a1606f40c084070c91060695c83830c86060211dc02b034f01fc33681a683cf21ec4bb4181a876196c46e4147849606040a3807f03cd08c650186d4830308ec1258319028e08c404d83830c861aa4357800704ca146c2c580070301099643e8521085609620c0c0910301092e0a3802a8477051c0714231862e00aa10dc1d303aa26420a3c09b0af208c4217821b00fe08ec12c90b30022051a11dc06b198908c6930809a8437026c2bc83830436096499385790bb2103a10dc09b034e1bdc2bc8007062e0c2428186bb085e244430182b50c4e331400e84f7093d069e37d81a6842b22f472041a780fe368404d8579000e069a0d8c0bf008a22320cec44109b5044625984a71fb5026e00a819d03620444003809b206e0a8204dc09b071d079e4218648813706c40ce811100fe0c5c1ed809b017d06c6088802a833b044407141539b421912088c01500fe04442fb842f10823312088c1530222001c37b86030aea224c1c34153802a044400381530aea17dc449838c82a7044437b8007085e339c488860314ce0e3460481531989044600a81108303246432d88c08223044421081810222057c1c683e70bee17e403f85bd0b22163c6ce90b908e60d0c04588410339060608885f90bee060403f85bc8303))) (q (q (ReplayFast.packedGroup 6 0x8dc02a832d1b1e1d242418d0a80c70824028930100c6019c45c4111932a332c47540e1838a0d4411340998132038405f410b8d2a185c30a40e1808a038404c80bc81c3042c070809919de0c3c0cf8197120e102c04f88c7000e05d408888b500560a8415a8459131d038600380990216066c0b781970da204dc0cf830f19de01140708633005a28d404f86e50dc217842ee84df1a92189c29040e1a12603843db867e82170ddc04cc18d03f208ac04c8293053205bc022810b06ae1d04120824d044608b409f926b24964b0c0cd833f05da430c06287290c9a044415082b10316328c60383bb0a323eaa0c5c21b1796297c63a89d70b9207440c5421b84361bd41f987a10e360cbc1e289b7078e27aa197c48301e10ac65e28c5518a230ec4e685c90436062a116c18d03f208b2111c18d021609040fc829305320ac452d410b821606340fc940e8217042c0c681f9041f1ca4326410b844606340fc80990532042c7c58fab1f5a083c7be82e7065e067c35f8fa70a32270460b8bfd1772120c37a91ec865f0114149818d0216083c1978fad1f163df41738f6903f2026408e8143021e3e941a784ad009a3e721a7cbeb136e2fd46038abb07321bd482181d517d90cbe0fc82ec841f06340fc924c821706340fc804524d606340fc8293041e1cf4085420f841e06340fc8299065e2fac5fa83b50766302c55d819f0d7d0cbe0c681f9008a0cbc105819f067e4b0c088432f831a07e414c86bf045b067c11642ed85da0e92158c2b1257e19344ca88028447063414989bf0f7e07e414c804524d604fc9618ccb033e065c394833f088222d451c864d069e3e6a0c6c007065e0c54187822306c20a4c14c804508ba15ac0c64363a2e640dc4264361808a02bc29785868447088c24c434f9ece3e647bd8f8d1f2612b420c4223865e0c548938299033e1afc026822325ba0d8c27786151f4d088e1b08222865f44f414c838f06da503c0cf8222859b38cc11f8f72841f09b417082f91f1102661668099065e15e429d80150a5e083a197c29908cd0266a0781f9002a0b34149829923fa4c0404c820f235e476474b86fb0bf90b3614c8741255e001c0228263862a0e241c782410d39083e2058064838f1b6436f86e5069d063600c87aa82df01346b1818d1a3605bc0e3847b04c60a641078d7c838f0cbc0c68d1b038e06f4131813f03f20982131c32f277505be026818d1a3605bc131808f1ac60b341fe829906e50ff636e86e30d7616fc1b9cd5d1afe355c6bb8d391afa12cc20c432f837a1b740cf850a831b1b740de818d18b2142a0c6c6dd037a142c0b7804d06e607b4047819f031a067c19781ed009a023c166816f0dc6070c1f493bb01460a6c26193230aba13fa1b9d2db065f07b4026808f02de0f9c18f8cde859b1b9c36e86030af2014410483e7085a109c1fe416f82de33bc18d80d302de33bc14c831b03ca1b7432682cd0e5208b608292d682df08b423a816f0a1e01441f38d5b002a346c6bd8cd322ee0dcc2a6885e82df0c640b7422d88ea0f9c3ac86e307ca1b741f4842d084e32d4197822d206e4cd46ad8d391aae35741c985ce88eb32d43518050852f423c04d40f981f203dc3da8a61052d0bb61f281b7038205cc1764473861e012c93543bf81b209821dbc3b7077e2ff45bd83b117e10efe3449247077e0f2c5f442ad88e60ab423a4451a0b241942588ec6888b01a41c74413810e21ca07ac2c701e9103e35a8da1260d0f8e193831f008a067ca1741f58b1a19d2037c00900de07d21efc4b910f108e618a813e825f08e417d812e80f708f4248815b21d601ea15ecd0f0ec2346496682bd25550f4e29b823d0da50e16055876686eb053c051436f899e348a1b3c24d00290d56126806880bf247c448805e86a701f4213809a869f43dc374427784ee0d3c1b78636869f05741be8bf486871ac43558ac8867f02dc85e40ed83aa03b2197c3e7196a132403242e98cb612744ab42dd8a7a0d9a167c85511590b3635f86bd10aa14aa164ceb1089e3aba154c6f1067d04464a2811111950a5e12b801484eb396c72886971cb908660378412820f02147c888a1020d085e003916725c2011c15482971976164404e867b042e24fc05e4217842e086413a85208553011c1548e1b0b7e01f405e42a98bb24e2214bc04725c217c41ed93ab14690a560e9865106fa339213fc5c708fa1e1a139c37d0be506b6328866f09124a843ea87d70fc21fc40d6919684d32a8455489fd153a25ac5514261802a03ea123c0a30b7d08a69c0834f0c3614820f3c58304d10736994808a833b414c824845120a1063e22c8714831b15ac192417d8ace18ea0aac247002902e615480b881bb0bcc90840ab852a02ac06e8e7d029f01f404d40dd852a34a2055c2951a5209041278591052a41ac06e81c10156140c90640ab80fa0a54027809a815307340c6408384fe09ec2cc927a80d301a403e8045000e02a40aa82490156020c66385bf033e0f7c17440ab82aa4e4492b824900d202a40038045029e331c41281d70156067c91f81eb11aa3804463810f08820e2400c835482ab02a4034807d02aa053c66385bf033e0b6a0aac0a9000e01a4022814f198e15c40eb80ab033e4e4491f80fb104a380433281eb021e15f425d819d21661afc03e8463248e1afc3e38b771746) (ReplayFast.packedGroup 6 0x140be800f012a03743bb87af07bd0256002808d0c1e014c0be82df04760f04383400f80b60c5c002808d02fa0c5413080dd0eee05ec46c8451012a12340be80030062001408081e300b641341fc800f00aa015c7ac82412089025618a831700b61144046817d11b2016c246904d012a06120bdc17d011a001413080dd0ede016c18b842b00a6000c16f817a84c3014c002805b072606160678f7882f7011c307803102021c7c40a81330c7e060c1ea801f1ef205ec85b91b882cf20049f0408d80b60c5c7f2840b062e3ef418b84551fa5014e18b8fad00b63eac205817d121a0014001817d05be3e74012c0250a72183c018839907be289c348868b0f4e014c3d44003800a0d9c02d817d062e000c73f8e65011a38dc1c980dd0eee1ebc1ef840b1cdd023602d836700060c2418b8315011a102c1e2408d8306007a001c3671c7e0b7c0be808d000a183c34b823b00060d9c0b381830312102c0c28e6c847700e425c8398830b007c71a83fd069e399c267826082cf023434b800506ce05f416f87070816033c71a83fd01ff0e4c220408d86ce0c5c727401f808e0a4c947400386ce0c2418b83150806059c07f8e7b06ce0c5c6798cf702fa001408082df06ae08ec16087790fa24b14001845d1c71000e08082c10ee61d743bb87250516160c00181e7026204cc0c2808d0396007a11dc00506ce0c5c1c980cf1c7103fe18a831706ce03fc0b3c40b1c4103fe34b8539062e0d9c1848403000a05f416f84190c7e206c3d783df06ce033c2058e34819f0c5c22e400586ce016c0be8309062e0b7c067824f0546001413a84271f12394c01c84b90732445c28b8403050a100422781670bce08ec72a4005819e109c00283091efd00160be8309062e3e2415180cf05be0d5c00280ff084236146c484b9006214e420487a70dfe15947f5805708224b2c2e685150a9e289c265839881ff05f418483171f1212e401882a30a7210243d387cb000a220437f80cf049e0b7c34b83990a2e145407f92cb1fee445c1428401089e11642f38ff51ff208ee81b92fa81ff1084067400586120c5c7c4817d097200c4151853908121eb4402800504761a5c40e818908aa0b7c18483171f1205f425c83990c0e0a8c7ff8ffd2582113c7fd400582fa00c415180cf0aca0c2418b8f8905be0d5c11d853909720e5407f800508121ec439390d30f2a1a5c32083990ca24a8428b860b0faa1f4c3c48821120219a420086f305160e7c1eb42a380b60c247c3423b86123df20b3c23b1ca5033e18480cf00b6059c151840b1fe2115c7f742a388b211547ff4167a002400c20584531fe5033e067830908163dfa067c309062e3e240be84b900b6279c01c82df07be1e9c3d887ad0f961c9c40280cf1f0605262468526819f040c5c585df21ca434a029c7071092072c3b780dd02ce21dc307810103c612e401c83f5019e0e742c1874500a60eb42a383fe80a7014c04686fc819f194c1f081490202078c01c83f50f161e343c4877d104606d43fa8da5263a033c2a385e90afe0a8c2e844418f1e0372120c2410b41029625c80a4886720e481543ad8e7620a498e43a9839e336a0bdc419069e4132052c53f0202183c52c405b8532016c126846080b70a6418b83a91cfa05ec0158299062e0ea473e8241014a08ac40c805b02fa0c242f38e4f1c6638fc71d8e2f1c960e4c2a6853301ba4cac3b843a9862e459c0bd809a870b183c1cc405b8816026c1c2818308160c2418b831522ce016c1aa4399875a068a1c2d167053201b418b80bf02f7234c1aa40ab8dee1aea052c24f03f20c241c280ab014a05ec910850307510b2603e85ba82fb0c540be8eab22ce0c5c18a840b013633f41aa41e18af6028ca1d417d88160e6418b83151d5a1104219830905be05f4127846b059211d42c183930c1e14e4005880127c2179c2bd854503c23a8223ace91089e3a3a0bec399062e0c54756844108660c241b482c908ba183c34b853905be11d47608e8f1eee0e4c00581e1100220540be93e088eb113c750400b8eb61dbc005446b849e4462005c60f00151176149883525da0d5488c4399862e0c5475684410612102c22e846b08ea12341cc4261a22a027c02391b9017607e406d81db04c10e66184845d08d6102c18b83151d5a11041cc8c2308310e662058ead1d1e3a4c2568398891b4bec29192c088eb3a9c20c8e9508b23a3a235c31506123a621ccc3991d311176149859b129e377a220c3151d3910ce22091190865110618b83150866093467e8069106910ce18a8e9d05163a321fece5f051638d21e2ce251cb639fc3838e6e8777097c6a0439988323a321bbc80510790dce19c882e86d33f1c2258fce86c300dc44a92c911761d3a1a8c0bb283602fa1a7c3050202183c3e2432f83661272196c3bf2345063e22a818e836305bc0d842b58df20ad2153c6fb218d085e14c821682ef05dc15342ed845a1d7a06fc1fd09b900f601e80de81a30bfc06842b58cf21ada158c5b502d902a60658169086602a439787c30fbe11ac366880e85431154229844720ed08de945841a845b076c89683bf23e244b2113c6651781088e35a896084370d4c47741a9800e16cc03f81a90f4a02d4059887d116640520cbc69f2265063601981f3107e1d1c2408368831742fc68c4175807a4baa033c5370066)) (q (ReplayFast.packedGroup 6 0x7e440f81e503fe0054162822683d739340ad8eaa83cf092410d41c7866a0e8415b862901a1070e3218520837b01fc14d41a183b60efa0c7c07f21d1061603f91e682ef08ac00a817682fb08ac00a417b800a44f20bbc17704562e540bd800b23c905ee11f82331e8505e630c8db282ef2e54023822b172a38bc725823523ca0014102416f831e41c4226907c81a303441924167a4fe1e0415641378bae49fc4c640f7848a45ca06fc07d06c6207a06dc2df25c21f3a06cc2f505c20bdc74140d7810e2f3206ac5930a15034e4f585a513d1033ea0d941c81430284023800f03ca19940e281c1050e36ca007c00f03ca011c332810d019e034c0fc840b038a03640dd8407103e2b3a069c1e5008e19940678137275d033e069913a801f000c00780a18006001407b844480ef3f3c7c88fd307da3a8a027cfcf0a963efa00cc28500ee028402781e5008e199406b80f701b6036406a80e9019e037c7d58fa31c7e0064984842f0896462c7d0404f848a445a00ccfab1f52425400c804f08aa3e7200cc1791f1608fc02381e50caa006432c841b23163e7c4688f9c81bf0a1403b80a102f203640f280470cca033c06b80f701b603540e2817b018609140b3821d0d8a037c20d918b085d059e03b8285030a33bc0be80d903ca011c33280a1019e05e40b3817b02ee03dc0b78e4d1eea3aac7c3815b07264ffc8b54185814205f403b8285008e05e40f2866502f60c8409b93ba82fb028403b8285008e036406b817903ca1994067816702f6030c12280f701aa081c0f58119058a05bc7268fe31fca3f644088eaa82f703dc06d8201009e09149924179800a16c20b3c1671f31033e0e08859118e0b142ca40a180ee0a1406c80d50382033c89d8d11000a0284496416785163d9a050c077008e0a1489d800503ca19940bc807d034a02842d48faa814301dc0238285014244ec00281e50cca05e406c81c1019e035468883a519de03dc0b78e4d1f0e3d1475581671ee905be03e85a90349028603b8047050a03dc06180a1084e05bc07b80cf050a01dc89d81e5008e19940e080d5018602842bb80d9026e34441d291b9123a08c4492416f819e0a1403b913b01a3001419040cf800601dc0f280470cca046406a80d703d60a1410380f701b607140dd81c1019e034488b8355227605e43418427184605bc61e84f90cd905be14291b9050a24744a983bd06ca2b9a068c0a1178d033e03b8047050a081c07b8421222e0286001835504b501de001828501ee01f4231886f00ee40dc050825500d2429c142846301b20354067827a81430364142846301aa028413d828501b2033e0e084ba81430364142846310de03542ca878104f6035c13c8049111101de142846301b21e04640809101ee01dc726828d1c7d024629e85371fc501de142846310de146c07b80d901aa06ec0e080cf01a201dc02a8f45065a165412e8d110706426203bc463019e03447e8803301aa036407b80d7050a0284074807701221c22068c0f7051a3e8c1468033050a21bc28d80d901aa06ec0e080e90bd61fb44a48d111f3e3cdc19688ab04b9033e7f1828d1f5102861158d251729024637f828508c603643c0888901223f243dd8095883a3f02048c28501b21e04146844b1f41023e1b4906080a30c1c1b040038006102c048808f1ab6000c028820907ce0cec1c6408f811e35ec048c4270005023e1ab8051041215940478d5701220b5c0504091811e355c0b78cfd25ee35cc02882350a9a35fc33082ff0c1a12c431e408f8122023c028856506ae082404a80a184ae341a04ac3e7063628e2048c09500a1023e028832b011e024204ac56f1afd024667e8051046a15941ab8094811f010c001c05107ca06f40e183e71ac602440018d5b011e033c6ab816f02fa0cac67e8d3905ca02840bd8d7f1aba0e4c5f08c1b03f22df449183c907962b1461086b50341028600a816f19fa01440018d5b011e355c1958091046a159404ac20907ce096c21a8cd28007358c96d8003019d02466bd8d5d014201441f283e702de05f4047809119fa34e46ab809505d60e4c6ad832b18362f840fc8b3106f6307a050cd5d00a208241f286e701a202846bd808f00a20f941f38d391aae05bc1c9809119fa025470c8d5b19a60cac0ad8a4481a30f941f4816f259e023c04889231af601441f283e7012a34e46ab80d11ab505f60b78c8c812b093c04a417b8972211a0b3c15b06560e4c52240d186560e4c5be40cf82de024204ac3e7000a0e1a046c6251b55016e330823f1a1d014e0ad80d0801f012c00281e5038e098a006c24f00170e3c002c0cf00b6000c0058fba80070234029817d000600c400282df097214fc629400b800a0234307805302fa0b7c34b80cf04760014029817d011a003c127800b0bce003488c8f6a801b14e414583930b0603743b9875d03ce00342bd85450595002e0468053000a0b7c04a828b0b06002c0b3409585be05f4002808d00a61a5c30780cf04760252067c427001d02560678f6a801f0014046805302fa0b7c007809502f61a5c29c860f05160e4c2c180dd00161dcc40088150eba16b431d81e70ace0034165417b819e102c0be808d05be00143078053001e1a5c11d8f6a81ff1a5c14580fe812b0254029808d001e1a5c002860f02fa0b7c11d409588163ee2007c40b011a) (q (ReplayFast.packedGroup 6 0x2de1358a6d08fe264a031c7530ede07bc921402d8c1e0bcc513401b86ae07e40fd82430ce628e2009c013030a00b2009c0b7002600b400d872906ae038407a807d02a2026406882c700c5054603e8257064e0c7c1a281b082373a8c7228fd31f9e3efc0ad80310a66454a07ac357076e3eb47d483ed0cc23a740ae923d10d503860b9801b005a0d5c00987290a06119c9c388a3043a36840f485f48037004c233850306ae28e4016872900361b6c2ec85d3111606fa05bc013264e241c2e980132746119a016c357005a004c1b6881f01ea018e003882a805b176400dd3270027001c39483570af2005421380650336207c1b68013005a07fc00d821f0c6a05c40a882c50235006e009807d084e0d5c2bc807f002a01942ab801b044900b62bc835706da004c40f819b002a109c032855700fa001c05b84d7063a1b0c162941b005a006e0318264802715e41ab836d103e005421380650aae001c00985d90ba603d429040138af20d5c08a836d103e005421380650aae004c11280110036030c07082c304f6118c2fc834681c315e400a8357084e01942ab8013044a0044061836d03360c72009c579002a0d5c40f842700ca155c00986d90cae18043a18013038215e440f86570db20d5c1b6819b002a109c03285572322116c17484a30c8d004e2bc881f002a0d5c21380650aae004c15980e10df61f343b682418aae0d1a009c579103e109c1b6801304824e1c8a68888802715e400a835706da207c0cd842700ca155c00386d70b320a1c49982810026030c19182630a41066e0cd857906ae0db400a842700ca14bc37d857906ae0db400a842700ca155c40f87290d92045419085f7068e0b5c18f432188c61db430090e9270e4f8c19043af82964cea1d6c35301cd061603e8184874b08b48e140518a6608f402843a39f9e08fc72243a1969e2d0c5a98a1912d62d420a1c04b0636192c3948142825f3e447228ea31f6604bc7e542f5879e0bd212ac06904a90d3e09f81d7069d046e08d80d0873f00cc39f419d82de0672138cfcb1d4620cc13892e285eb3b9c7ce8e9d05ea3e921cec0070b4d099e133893c872b3a04755828d1d3906b67c38ef705de3aaa017c02f03590e4e0178808871700bc93241b5805e06d21c3c02f0fe50d9601787ee86c73aac25a8fde85eb12bc21b426585ea3f441328fde85eb0bd47d984571f6d0bd622a882685c30bd417082f71dde3e042398ea286c3013404d43338956260c8ba4287850e1482189c07d048d0b262c782c925d50ad603f840e853f01fc88142918b7616f42ba86f70d4a17dc14f428f8a7e068c87987a90a2a1fe207dc01503ae03ea12fc22b129a459c7e841a1875e2fd45f583b51815062e0fc829a82c70ccc3758604818b03145e540e78842109c09b80e6818b0d8c5ee80a1135e07543798a37018a2c941f980750f3a1cac8eb8bd6818b02844d78163014226bc0ea8bdd0de60d8c06283f30f3a208c3eb872b045628dc2f38bd7052a4ab49b191d70a66062a0b1c47f014226bc0ea8bdd0de60d8c06283f30f421c6c0b185d717a2032c0784163a4c203165ee8bcb06c206845b780a117962f745ed86f1135e10c43cd879f0eca20340b182b518ae16a410d92190b820a441478bd1018a07b412f8477220600a215ac0a1135e120c5ed41a1946e2f745ed8bcb06fa02844d781a10ad22c9415a872917be199c3ce807f03aa1bc424185a50cfa2ed40fc901b0a0a0e0c5df42b595660d8c51b836517be2f6c5e580a1135e10c43d0807f17ba0ad418984c50c520a545eb42b5814226bc5ed848317962f7488484eb17b22f5c15a83698c520a520d0cbdb179602844d784310f3a208c5ee86f103410d965e58bdb0142350c4d7436397962f741b0c37d146d0c4e5e58bc51d0e0ed43948bde82c70f2c1e48bdf0e522aca050c0a117ba02841b4807d02c628dc1bc8bdb0e721e7441186f50ad206869b18bd6814302840d0416381420d9459240fb80fa16fc00cc01901f5028e86283c907a102868f880a3146e0da45ee837d00fa2f6c37a81d3045603a4050847d07e60d8c3ce814b0e561f5c6ff8163255a00c41b040a1946e0da45ee837d062601f45ed86f503a608ac0508b6f0b520fcc86e879d0b82171c3eb8bd106c6229424240a19f22021c0ed890301f62f34059807d0141028e5ee822b070d028685e842f0146106c050883a870f28dc1b4837d00fa2f6c37a81d307e61e74411936306c50c4e043856506d228dc0e9807d17b62f345e885c708fa0c4c51b836906fa2f721bdc6ed253d0d3e022834e86d32f2c1b2c08722550d8e5aa91f117ad0d8668c80571b350d566d380330b4506a612c8a6704b9029e0e080a71bc6148c4714003800606a21a7c0030e590d0e0018444859f000c167433b80060d0a034c00300d10cd600184d8865b000c2ad432580061792190c0030ed50c5e0018870862b000c1c54309800610f216bc0030d810b2e00188fe8583000c47c42ad80061562151c0031b950a7e001861c850f000c9b742798006433213ac003053d098e001862284c3000c422424180064352119c0030dd1072600181c88463000c47242278746312c1d88c6a84032494100421b83aa032c8fc8430840309a448b85d481bf07e400a80ad052600140ff81e5103e149410080df069a3324205842e8403) (ReplayFast.packedGroup 6 0x33bc43a90f70035015618c80ee807f10b47e7803f002a07f41268f3f1f2215bc7c0830f04e100fe01f84231f7e10b40278fcf08523ecc1fa801504563bbc009839b02aa094c04d86ff0ea63cfc7c08fd11ad234cc307844f0269004e02a840501aa00fc7c880850e52067c00982650b7e0bb405a81bc810b015420280d501f2193a02ac055010a101406a8fcf1dde03cc06e842e81e739142a184051f223cfc03284d1105a03cc394819f1f9a09942598ce91fa503ce022856b21dd0156722805500ae3cfc7df80dd84ba2f2420280d501ba03cc045804526520bb43df40f3880a035412e8bc901ba0214088819f008a3e8c92b822d015a50bc47940dd880a149c132912b08f503560428f911d46228408340a58a4e12341324025804a03cc7e9402580aa3f3c3a08f91006a068c3d387b10ea61c4403c802506560d741b58f8121e60c3c30382d8804b00947e740899e7e3ecc72280350652068c3d38753004b14b42108fbe80033ecc7228565085e1034044882d00021e9c3d887ad0ede1f2c393880502823a8c06a8629032e138c0c38f8110d2183c179802d10920374052823b004a197c0e58c12830f20b43d887110f4e1f2c3a98357006a15941fa82b714ea061c79f81771f96077c13480550422040c308888116021bf403c80c903a221420cbc565085e103404480011f66391441687a70f96050475180d50f621c443a98357006a3f340cb82b714ea061c79f81771f9609a402a82110c2222045808079019213040e88288832f3f347518fb31f02183c179821f0475061e00290f914ea0ca46898f3e81ab3ecc7e981791f9600141ab85350aca36cc85386071f02125406a92d51f46119c1758c0705560aa40ae40d5800a499c85381e501aa0e3c1c481b90d9d0506044800104721ca40cf819704c902267d980891d46012c0798fd3096612b47e681091f95046600292c28213043c24f84f9027903ce18d80ef81de1932044c5651f6612e42578fd31f9605e420a8f9102320872000cfb31c8a00d47c88565074620b43d887270e220224751815b00f2089400040898aca10bc7c88e451f6620b42688f3f0ac201ac3d387cb074600d4135804b04f63f4c67792531f9633ec87b8f81030e12fc0a0802302120984079808904de110a13dc661051e0be47d1427184da49b4751426d87da3e42135cfb304d63a8c16f84371dde00147c8826d1fa60c447c08101084a391400a81fd00c7018c79f426d8cc20a3a135c2df1f6614d420484370f5a3bbc402830f06363e047e9860f000a33d47c8426988be20b20b1c42d1f663f2c257811d1dde018421b822b040645cc1a982711f45014e7e98fcb085a39147d9853f00a60034777830706ae183425781030aca10dc3dc8e31166e08ac117807504060afc8b98f8102c601f419c89c480a73ecc7e584af020639140298f90820f3bbc7d981071fa6047412890a3095e3f2c30c930725822222128c4371f65041e7e78f911f66047433084b9020e108c4de42479f020b941ab822b1c8a00c40ad824704ba3bbc1288fb30fca1d3c387842104af4aac7df425186ae34bc123c0631e7e0914205821c846f10747df421d9f9e39140ad8f8105ca040408e8fb3084a2124104c4af21463f4c7e5861925824c1c29340639f020b94080822b06560824722803102b60154031870900f108267c0822b04123bbc021832b05ca3ecc3f282470e8d08261288fcf1f0208242b78fd2841315941ab820904b6095c1008f81065608ac0218fb3109e08da100c20100863ecc2578fcb0c324be498386490e5207e410e42478ea614b411bc4231f7d080608e82010086428a100c24d1f2209447e782431e7e3e0411b8fcd0656047412381f91f460624100872904d22b1c2dc80a284033e8c0fc82431e7e09347c88f81065609ac2dc834d1bce0802135cf9104d630dc526837d118909ae7d181f91f9a3e4434d8fd1158e004c95c4247849a3e441288fcf04863cfc7c082371f2208a642a835924ce43dc1144237823a3f4c25e884680ef0944126811d00ed089617b8fa280ef49dc03b421f8d323e8a0fec0871855065e1b080db80fa423c12340ad8d66021c39480070d5a02b428d85230b66163c0cb80db046e505206dc6b30d6a1ab405684650a4612742d9851b03b6021c03e8729084e15ec115822d2722495c9dd82c1246a036c02383e305e902b60ed808700fa001c2dd81fd211e10bc13c857b0a42442c0599257015a0a64198833483fb076c04382ad179a04ae481841a80071acc35686b50d1209e40018427207e17dc2d786a5085a0a4430382631c7a3e347cd8f9304da00d4256839880071ad401587290d661ab413c857b044a0e942b2859f0256000c2cf86b30aca1ab413c857b044a0e9409584270d6a292c42e81fd2372254a095c13f04d63a6c47a821f0b9204ac0504003a7760a64001426b827e281474d42258aca1ad42cf85c10e5200ac010813f1d36281447a821f9026074c50781cf1332282a014d28f005108768dd888883ff19349aa8eac83df011c16441359b3204d20e0c365241106fe6508c7106fa29ca0cdc03b14f900de01c80371c5906167d08f9d089e3eaa0a8c6f30dde32c2066c07f0199051e6038bf9148225ac60740f58fb60e1a071c6fb21e1028e05183bc81c3051c0714049809202fc05d807f2835))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc018800f090e35b46d3827d06aa1d1c3a7874903a2047c0ab86ff0e1e1c0437e82bd018e024c1c540139f9e003c00d8e45021e01347778a3f0066018c7c880131f6610747df802905fa198498f4063808a01547e98fcf009a3bbc29b801b147e003c087800b1c8a35b49618253027a0b7c7d18f810e52369c307874d100a018c31d86970d261a346d387490e02217c28685470a920e4a031c63112d9013e00d8e451f9e3bbc6d387490e021d3c38787470dfe14dc01981dd147e003c2438d6d1f7e013c13e83f71a1e34643b08745057a197432f85cb0b0216141c9404d801e012c08c91270016003c7c88085009a018a042cfd30096003c20e8fb3096604247e6404da24e3f4c173860f03c63f3c330801b074614cc025800f021e39147df804f07ee016c5f787fb100a18ec7d184a90d2e25cc7e88fc30d0216247b74029882a3f4a005c00b1d4600a4026803f9f9e006c00089bd01aa015423740298052006c722800b1d46109c7d98035010a449c8a88fd305be0c3c01f8fa31f023f4434b8384810b3e447d9801b1dde253406e848b1fa500fe14c86c88053006c722800b1d46109c7d98035001e15cc3a08fd31dde1c143d8875100523e8c23787eb086e340c7b78203050a44b411680b88053006c7228fb3006a3f448738fa28017006c722803f02b63e44005801b1c8a00fc0ad8f91010a3bbc2138fb300c210dc10180291dde249c68140858036391401f815b1f22056400784871f9e03bc77780a31f7e013c07980851b4e09f442f87470dfe4b3468c92a101961f6438c80f0810b0474042812881e7006c21740ef82f60002051c0a31f02006c77782ef083a26f2051c4a1001d00fe007801b1c8a00c401f872301463bbc08e80ef025204c4080806281df003c051803f0e46006c722803100ee04c407e8414814700fc391801b1c8a00c400780a30c32192416f8311026204047c040a3823a014c0078fd31f662124031c4a11f01014e7e9801b083a05ec2138f911f9e0e8c330811a807f006c72280310f5a018c01f87930e4a028c16f813102023e041888fd30816014a051c00f227a014c96c8fd280c71eb43a6801b1c8a3bbc0518fd301de01dc6d3806281df1c147d940a39dde1eb43a6801b1c8a00c444a8a3f084e014a01fc7ad0e1a006c7228031007e3f4c029841d02f63efc7c8887f00c5014e0d18fb2807f1c34007861902f200fc02980d50113192432293070c5e0cea029c00f02f23e4400d8e45084e10747e7887f1f7d00fe7e69167222e14ec88c8fa31fa20a1416f83110d3606242f683d88053053c8b9402581120092007cfcb0036391401f8fd30c1a003c77780330a8200a47518129020612c402987470e9e1d343e58725100a125c0998b8b097e060c276868909fe3f32029c0291d46003c777803f1fa6006c44a8053147d00a600d8e45001e3bbc01f80291f9e028c2378da6814700a47e7803f1fa63f2c00d8e450e9e1ebc02683fb1f6500a600d800f1dde00fc7e98fcb084e3ecc25680ef0f9200a410184368053006c7e5803f1fa6003c21380ef014611a41248fb3095a1f240228eef0f72340c344828503ce00a407d81b081473ecc25680a31ddd03be7e5803f1fa6109c7d984ad001e109c7d98eef1fa6006c022825301473e444a6848a801f00fc7e98fcb003603bc751840b1f6612b40008fcf01e6167c3a08f910132003c7d19257272202840e4834f053a075c18780df0976028c86240f381de3a8c00d840b1f9600fc7e98fb3095a00047e787411f223f4404c92e122ce0a6410b825f24ae08b41878245097602247c085ed1e7e0cac60e40ef807e03bc029c42700a503be00d80419f9e102c000403f9f96010401f80ef01e63a8c257840b1f6503ce026801b1f2203cc0008fce81e733ec7c091270456492479f84211f7e1d541708fa281df00fc7c880411f96006c7228eef129a03bc75180f3084e3ecc67d8543094e3e047e682e308423efc02b8a9701d20442079c01b1c8a3bbc019894d1f223f3c0098fb3083a3efc67d8f8105c61f9c98f80f306a903be00d8e451dde00cc01f894d1f2204740ad812f084e3f3c248874f0e1e4aac11b403f80823f2c02a8ea3095e00fa020c01b008208ac07780551d46002c51f842702c503be020822b1f96006c7228f91129a0e8c89384271d463ecc0ad80ef062249da077c22b224e3a8c7c88f8105ca184c3898329022d010602080ef1d4503ce1b582ba81df013406ec0551f223ecc06a80dd086e3bbc924831b0451037616f80ee81ab3ecc00d8fcf0002004a020c04105be192430d8f8105d63e8a042c40b00ef047477788a105de3e448538f8080833f2c081801b1c8a00c40208f9102b604c4390870b00ee3f3c21292ab046e3eca03bc01b0842095c7224063884e3f3a020c02d007f423c7d9402d8036101421b8eef000200147e7824f1659006e00d802d02fa00541268eef08523ecc01f8165086d00fe2148fb300363a8c25c8208805b10a47c8801b1d463ecc2168fcf007e3e040208fd30cc200b2020cf9100363a8c01f842d1f66004c7e78041002a3ecc01c822b040209aa020c041040a36a4031403f80363a8c2168fb3002600fc7e98da3062201da01fcfb300363a8c2168fcf007209b425c817d04d5006e043801508523ecc216803f1fa601547c880130636) (ReplayFast.packedGroup 6 0x13405a805500d2024c567405583161922026c003085a00042138021110e42a42919115009a1d8c322404d804200044439115099e01f42838509232200649dd8c230d09000e213842d000e029404d82b500fe015407085790aea17e403281f5046601346d082630cae000c1ad9181063d013603f8055000e15d40fa85f9046615e404d86a503d2223c120834b22ce02fc0d88323009a060c1db805c814b00042138887215211ec88a8523014a13dc322897b133502960008427110e4f0404f889d0649022e132808b00fe014c881406f8aea15e421080e701ca441c03781c5071e0e340028c0918860a6c052406f8af22f2403740a98a460b4414140a5814a01f405f40a5804a0d4c21382a70d4d026e010809a814701f4532847d14b9024e2ff818b027e25ec13b4021a11e024c04380d700fa00840a6842f03b604aa010c0a301b60b6c06d80ad014a02a405580b900420a8c19e93bb01a102e60438342815b021c052803281571ca406d40a9a11e0dd2052c22300fa33a2049c093010e01f40528069084e0782052c4270126088c189409381460d240498087045a01f4074828501464b8405480a50db215542bd82cb045602cc12a92570b6e4bcc05a9235226604ec10591650156423c09f8e9d119a23d423e88a6815740b481e8e610aa23c1a054c0a300fa3c0a052c07d014602942838314814b024c051822d014a163c67180b5084e04fc1d388b4814b028c03e85b68127024c051c0ad05b5024e03e85bf00fa024c05980b519d24052049c1f922cd02364a5857a81132eb45d48a2d173225ac5d1406392aa2e8c4aa85a5174d012e025872900c613bc4b64063811a012c0448b5d14362d144d181d300260dfc7f48b590b4a120c03190dd0b8617140e98cdb0f3a1f5c39588bf16aa09cc14a91d7255a14cc3158218811b02345ae84e516cd023627784e916ad022603e896d09de2d6450d8b4506fe074c13f8087179a2d3a025c04b144a2a3427a8b5c8097022427584f109c62d5c3b18a1b000e19e437c8b550026052c0468b4f0892142c5a2843b036e06ec379936b028a012c59684870942070c950915901561f7459e8b590f463272046c9a308fe032c0098b4506fe1bcc41b806316360ac45ac4089951a004c4fd8a8f12d62a22012c025033e02168478264804b009414b40778d0612ea038c87f209e1d82037c579026d018e23e821a80c30a840b74025816a009202dc6f502a100ee01d839e80ab17dc9bb40538af20eb2028c07100dd00be273802e809f0794167404d800e212a025c51d082d01061138930807f071413a403380d20e32009c00100262da4241847d1352035c5a940139696230c03e86fb135200cc549872916d600fc59380411642012c6c583c702e605745db8ecf000211fc5a985d700fe004c2fd404b80fa26a40ea872916d61bbc1f887a10f2e1c6c37d81d92322488c5ad8b6509c619bc69f91b30896131c2448b6080831ca45b581d50b560f2c943919116c900fe0198a930e522dac5a5807d1352075401f8b210b560f2c9438fe916c900fe37d807d031d00ce0198b6b09ea01f45a583cd0dde26a482187a10e6e2d6c9a68a1e806700cc5908b4b00fa26a4020803f16a6012c27184f716b62d940548125143d012e0198b210b6a230c133403f80fa26a402085b501c6497c59391b30e2e1cc401f84e309ee2d6c5b281692286287a020c5b500fa26a423f82a716a500fe21093da8067060c03e8285017d00b60438018805316941bd402580fa07c200dd2ff12e229041b88a80802715d4290400f84f215ea005ce9d1d6a0bec1728efc8003003c0008c590036003c751800b00263e4425082468027423c75180131dde002c1158fb300c21f943a787af004a0f7c7e940259f66003c0008619260e3f4422792c11f85004e005801b049e0102000c00108160004132808b053207ba000c0010016006c72280251f22097445085790842109c00980571f7d0096000800b045600947d990a302ca00b2012c0251fa600047518fcd214e01dc7c08fa3020206242138eef1d46002c1158fcf0a6e10740148dc8804b0094005822b00023a8c77788950e921c043a386ff0a820c1c7e684b700363914018800f090e35b40198fbf084e3f3c0278051263e4b3468c87610c16182432f92a10b8e03d2019c41d004b00047518eef060e3f3425b800b04560942000cfcd0016003c00d80250002097412c8055011a3f4c7c087c90c1e013c20e8fb3096600fa000c0251f9e003c087801b1c8a000420e8fbf00663f4c29984a122ae3e04303804b1f22198402d82e70ff620142cb863a8097012c08c4033821e0132012c00b0af2003c0878fcd006603dc0128fd3009b18640a140259e7e109c7d9800b0aca08ac00d8e4509660092019c01b1c8a10847df80570016109c2bc800f00260b7c96c846e80273ecc7778543001608ac00d8e45152e099404580e9053d002e007800b0026109c7d98033009a3f3425992531fa501360198c59001d00ce00984271f66002c0078ea3214612e47e986190111004e00580131d4600cc0268fd3097210747d9404d801e186420e8fb321464c1c05240338026002c01480331d46002c7e98053055d00ce00580130052006c751800f02f23e44250908f043900a675181651f9e3bbc29b81dd003628fc7228fbf00ae)) (q (ReplayFast.packedGroup 6 0x3a72066cd3505a9006600c80cc8127006404940498032012207bc01906a102a600c80a880e70064039402b803200aa07ac019243903ce00c8768816f006405b40f180320a7a067c019019d034e00c80d2800f001c09c40ef8032044204cc019013103b600c817481d7006415c40e9803210e2073c019065900f6003803c81cb006442040e38032126a070c0191069037e00c92ea81bb006409140d9803222ba06bc019245d035600c847a818b006467840c3800e05c205fc01907b502f600c81048177006405d40b9803202fa05ac019136d02ce00c89c0816300644dc40a38032261a050c019133d021e00c89a4810b00644d0407d8032265a03bc01913b501a600c8984808300644fc4033803227c2014c01913bd00864dd801980521ca40eb802100fe0004043807d016a02c49c89257179a44ac4818019014201dc044847d008203145d040298052021c8478763004201fc0008bcd222a221a014c029004201fc0424029805201f4050803315ae01a402a800f010e0084002892a80d3021c010800523e2003c0d49414806700840508087006601a418680c280670084050838d0586030a014c02909c6008403f8357010e03a401980b901424c2c1e682df000a1e8471f8737032604742d2851f1e1618a42a08aaf017a22dc7a94029817200cc05080b301ae1694000847d0dda00840518b9103960f54014819518723194484926f18c102ce019800108fa02e405080b301ae028c0e580291872021c0ed939112061a0c061cb4709fd02e605c8001010e2f3423e8adc817302e4043800108fa2f3450340b980660084050800506ae169427181d328661e6c40385010f3a1df427f80b915b22d1c15b82c3159502e60e994330f36201c280879d0dda02e42828631158e05fc56840b98dda50cc67286cb0f3500ce0198001010e11f45e68af2806700cc06a80d718d500ce0508033010e000423e8bcd14dd0286010864d017100ce010808701420ecc27f80c3168e0c3401940c38002021c23e8bcd1895028601081cf09c60d5c9fd87a10f321cdc8888ddd269a06440d584ff014231542e483bb054902ae7d4823f1c7d008684780d9010e01f401080f7085e01ac5e680aa8043021c8478021001e10ba010c0d9008e104c10280d90826008484780470186037c56740d981b2021c06dc00f04b9036606c81db010e495c1df8bc9062e021ca0a40d981b2509c0438bcd00fa000402a847d07410366043809681ab000403e8470819b2384241849a80b30cac02c82128197019402a409b808a50e2045c0030115023616f864c80eb439c04d874d0a2e0dda027c07524ce013a032c00308cd014e2df800380ba02343948da100a60e74001932680a7019403e85d71bc2014c30186f70199019602e807f0196330406a8423083a0194035841a81ab1bec27940cb800e01fc37b85af083a032c2eb842300ca01ac6fe87e30461032e20e807f22ca108c032400b8016036474d830105d63bea064c4331d39026e14686970135031e0078258818b16947d540bd810e01a2056c5310a260b72019c2c3006502ae2b0841a8127024c00d40a989062622053d25309420c7a052c483155d026e29e856c80eb1ac43264037806e3a12039c439016e11f4241837d13a9015e7348397049500b652f8a530766282200bcc71194229cc1be800100ea327c0168a73002e27a40ea8ca119b61e7441187d70e561e8437983dd12b6257464c92a102964ab414a91d726c6123c02b853300e603ac3b081b50fee05ac37e4075994229cc25f8c99005a005c4f481d519b61e7441187d70e561bcc950814b255a0a549b181610a6618449898760805b01d4016808880eb02d403a402d80ea075c010802c80eb06fc6388a7319322be40e5807501120f241f5879d104632843798087009a4d8c2068565282901d65398c9915f2072c0108285194201d4651809b076631441b484c48137328432886f314e60fbc19b879d0aca423c1a0407594e60e4460386510de6052c0e580e909ea4c2c1e693050f3a482c19b8791023a04843eb877d1046159431481c7083e4ab41a08c2f07a6102c8078eda802f026c00b8af913d201d41bc81d50e522cbc651401786f2005c38c879f0752328200bc9e903aa005c062807501da032c644927f081a0de464c804d1941005e06480168137052c64c408d80fa057a045c02100ba1da203fc021052d01be34481fe80bb008403f4055943a2d645a4801312d62d7a026c1d31452336a007c42d00062f3400084270006013402a8887013e01bc210927f001e017404586490c9a186c3948935017602fc0fd829a8117109c001804d00aa0004443806f001e01742bb8421000e029c23d927f011628cc882808d036602fa046c001110e022c6f289350315022e39480bf035e062a02ec33b0119003e2138003009a01540008887013e134c037842100ba022c283800e80bb0004443847b013e059c1ed80bd008e118c044848300ba26b2045c421084e000c02680070002015444380a70aee11ec04f806f24fe10b4284808b01360a6c49a81af188602a41c483348137000412781f9159e057431680938906502a045c61f049e017a02ec97b1846320c882405580a60084070404d84ca00840454003884e000c0e6826480070004213842d000601f40108887222a42a42ff8523206e) (ReplayFast.packedGroup 6 0x118c142802501b200a2012c005008a009405392c28053003400f828500c600141ca800d122a0a348d4400581320014142913a800b00c401480050056010a018c02900620014020804381c224b2020c01f050a054a018c01f0c9900a6014800f006100ce70f823f1d5100c600680310516011c142908f01be03847b5844f1ed900c6018800d1d3a3e7c019842900863e72019cfa90a6238fc05585a900e100c62118031084202ac0014031801a0a2c2118047050a108400180d7059900a600f80f8802f00342d48016803f1ca414280b880271ca400f80130082033c025401f8e52016406780288027007c394801300b6074c1be83f30f3a1cac8eb8033019e013a00fc729012a033c03e4013a11e01b439480c1001a0004132888908aa13e40cf809f08863a7c2918a33093a003c7de8fb51f722044004c0f3159d000e004801b00050026205800d0132006c00980f30002024402a8089085e01ac2b0807b015a3e347208e9f0062056c00f8fbd0cc20bfc4a187fd0ffe4594392870f0f0a01e41c08009065204b406e818300d1007e7208f8d01323a7c0ad80470036081c89d8f9d05163dac00f809d0e52020c061851110c1004e079825b01ea39f407f842f081a004c071804c81ff03cc12d80fd819e015207ac0f304b60154000840b01ea17ac02e800c81eb3ee402e80ac81e700d4002801b227502b6006804388aa000201ac035000201fc006908f008500d603f800d0002115403f800d211e03f401b80f301ea00d403f800d000217ac696835703ee1d2438084551c82358453d80ad0a1a333437585490a8e3e743478697038103d603f908f001a000422a80fd1d3e0c047ce40f3a11e01fc006807b80f60002075c5a50019021e4a381011281019627b8d230e521ad405c809f010d0066032801881270194049407380ca01ca00bc065002d0156032805480c70194031408980ca022202dc06500b503a60328146816f019405b40e780ca255206ac06501d5034e03280e8818b01940d240bb80ca45ca057c06518cd01de0328076812b0194541405980ca3212027c0651959012e0328cb0807301fc696817703e61d1c3a9878304b213ec72080391e7100fe045800c805b17ac006401b80ca0a6400d8017001e1f1c149804b007e006c314804f005a03cc61d8311000a07e41bf8c6c809f0a4c025803f00360a6404c8729015e0cfc0d981a1146600140fc844306fe3aea01fd141007e1912016cafb005a0a543108af4807f48ac188917a8037012c14c801b024e4be200dc01b0132102c199401b80ca0a64006804b008e0264847800f0002013c1b380150102031401f8fd711f617ac00d404f80ca012c007908f0526011c14c8099012a10bc01f80bb11f636d40028389009e083c915805908da2afc0c240bb80ca006c0fc88e0807f142430c832f007e039a04ac00f0123000400685eb00f711547dc405980ca0b4ca0b404b8096102c0c18299001a0a4c04c81b300b2245461184a5000211547de8f6b1d3e03fc7bf405980ca012c3948299001a005c06780d280970a64023908f01762222021c4551dd100d61468f9c801b00347268035008600047dd84471f920354132400d80b2003402540598816012e007806d206600d407b80ef04ba012c7ef4025804a01460228099050a4a3c2314035806a043a01cc8531a2500d675580511dee042475580391f76014477b80351c9a220c1b184af02923f6201cc40b006a3bdc213903301223f8c7558e4d006200e43f387470e9e1d2400086ff0e1e1c0466a809480733bdc01c8eab060e06b48538fe4807300e4028c0351c9a102c00640399d5600d47268f9902b63bdc17d800f1fc60244248807b020636c40288fc10306107401a8e4d1f7602f40884035885a005475584291f7600d401c8ef700b21c142938265095e027c07a836f1fb1016677b8fe3002a08ac75587b10ea204243f3403584563eec755842d1fc6243c08b8fe5007209341218f991e8a108c0008fc100b21d5c3d78035081101662a6803900b214b47c38329062243e47ec84af08121e9c3d486ff0e0235a4953914909020d7c1b58c96822f0f7c3d887a90ea21c0400a822b112a3bdc12682431f3219ac7a241118e9e1ebc755882d1cae12bc20a8fd8821f003c7f1410986023eaa006c00d006b3eec2938099008e3aac72b80bb095e1ca497c8fd8801b3eec01a806d0212149c1328099008e038404f8eab03d602ec2698fab1f32060c3948199075600340028fe30c9a20b47f283030f620c14834872721a63f62084cfbb0a4e099402380e1013e02ec26981991f560eac023852701761ca44334065801e0192083c057020208bc6b240f7804a011404c80f681eb0a6c07a40bb813e02ea07cc28500a5032e7c684291c7900be12e88170195009e3758651075e00bc01393670fa617a4331404988160122079c13f01f1016611a80588007000c07940f1800603c201fc1b9007d0416117818c81ff0c1407f402f8dd600ba081c23d06a900ae001802a81830174029406980d24fc4060825c81bb178c9ea40878176011c14d4085a01e1eca037c13f01ba01ba034d3f1041901360348085009a021a080c94708aa112c7aa40fd804a02f49b240ad847a364491c80ac81f735942a940cf8906000201dc0b900fe033a01bc19b007600da07cca050772))) (q (q (ReplayFast.packedGroup 4 0x9e079825c8013003c013908f000e00d4003842f01160f0c0128008804f001c847842f0036011c07280bf01c2044c51a4013800a022c00980eb0111009600c8000804703540064021800e0972005c31d0016005200fc5db1122032200ac15d01d200040ae84830162005c06080170166169405a80a309de4d5400a80270a0e00848c8806e802f423c00b801f0002001c049800f0011005e00b801f80ba007a00bc72901721ca401280170092008a00bc6f90d7219dc00b910480471be401286b900461ca405e801b01de000407d84d505be034419391890672225c1c18087020e015c0528054804b008c03288890e520122011c0170df2142c0dd801f0d7a493c007843f000e124c184908f00c20a14217819d034e023c6fe801b1aca019c043401f8e5202e200bc16d01e2112200ac64d26aa421a003c001003e00540408017084601b401280cb000e00f405b80d306fa01cc057847f00ed001e00d8023017a024c003831d058a02a40624025803e006c045803b01ee0a6c21481b312c9007e00b808b085203b43998fba802f115401f4005850a007c02980050b560032002c00500260142002c017004a423c00f92f9000a0e5400684db051a11e2012c00508c60274142802500a2026c0858012804b0094006801f211e308c0734025800a) (ReplayFast.packedGroup 3 0x31a008c01505e249dc00f810d24d60044066400d803200141158001002a1e0c01883011d3d00060068007005e0c2c03f81ed061a13540028035010a108400080ad12b239047d7802b1e7100d6017800d071a0ce4016400d83da00bc03f830d061600d400380370456092416f8863000a07b44bf80051a0607b426a8007001a3ce410a8181107e033c03a4035804e00ba018c00512f900be017800703da036a017c00703da008c04b80bb102d00b60bb8023800a03f4050801700ba008a015c10500a9009e00380f28033003c000800701e600ac7cb8099004e0062015c001011600b400780f3013200ba014c1f90029)) (q (ReplayFast.packedGroup 2 0x3c00c800100160024338400b80020d5c012802900410006013801b0001002600b808c80033b9400c81ed001200040054009801e009a000d08f0012003c000800d005e07b400a8011005900560078019000a00340008015005e001c0f6803700be00e4110801d06e50036000802f03da003400881ed000e) (q (ReplayFast.packedGroup 1 0x440118009000200347cb856900150006000801280230004044400d80020452005c0010efd000e0078027001e001c12e822b000500260198e9a8003) (ReplayFast.packedGroup 0 0x7800701e6001c0018019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30099 : (runProg 6 (evenMask 217) (s30099,get4 s30099 0) p30099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h70 h88 h94 h96 h100 h102 h104 h108 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R Z7616 u104 104),(R u1 Z3 1)⟩,⟨(R Z912 u114 114),(R Z4907 u76 76),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5563,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6658,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z177 100),Z4122,Z7838,(R u100 Z177 100)⟩,⟨Z1074,(R (R Z5054 u76 76) u124 124),Z1074,Z1074⟩,⟨Z2040,(R (R Z5745 u96 96) u124 124),Z2040,Z2040⟩,⟨(R u127 Z3164 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4378 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R Z5180 u107 107),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6122,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z7226,Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4732 u124 124),Z669,Z669⟩,⟨Z1418,(R Z5350 u124 124),Z1418,Z1418⟩,⟨(R u49 Z2706 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R Z7689 u94 94),(R u65 Z27 65)⟩,⟨Z964,(R Z4936 u76 76),Z964,Z964⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5597,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2955 113),Z6738,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5081 u106 106),Z1142,Z1142⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5850 u106 106) u124 124),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3200,(R (R Z7087 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z470,(R Z4490 u107 107),Z470,Z470⟩,⟨(R Z1337 u94 94),(R Z5206 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2533 113),Z6186,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R Z7272 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u94 94),(R Z4773 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1490,Z5396,Z1490,Z1490⟩,⟨(R u38 Z2756 38),(R Z6450 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3618,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7728 u94 94),(R u65 Z64 65)⟩,⟨Z998,(R Z4976 u76 76),Z998,Z998⟩,⟨(R Z1920 u102 102),(R Z5660 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2991,(R (R Z6796 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4234,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1260,(R Z5113 u124 124),Z1260,Z1260⟩,⟨Z2302,Z5919,Z2302,Z2302⟩,⟨(R Z3229 u94 94),Z7129,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4546 u96 96) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨(R u49 Z2550 49),(R Z6306 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R (R Z7316 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),Z4825,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,(R Z5443 u96 96),Z1510,Z1510⟩,⟨Z2806,(R Z6522 u94 94),Z2806,Z2806⟩,⟨Z3675,(R (R Z7537 u24 24) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u76 76),Z7766,(R u65 Z118 65)⟩,⟨Z1025,(R (R (R Z5006 u76 76) u96 96) u107 107),Z1025,Z1025⟩,⟨Z1978,(R (R Z5725 u96 96) u106 106),Z1978,Z1978⟩,⟨Z3086,(R (R Z6832 u94 94) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4314,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R (R Z5142 u96 96) u107 107),Z1289,Z1289⟩,⟨(R Z2347 u111 111),Z5995,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),(R Z7195 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4668 u106 106) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1399,(R (R Z5301 u107 107) u124 124),Z1399,Z1399⟩,⟨(R u113 Z2636 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7375,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5509,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),Z6579,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R (R Z7563 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R (R Z7636 u94 94) u104 104),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4914 u76 76) u106 106),Z917,Z917⟩,⟨(R Z1736 u36 36),(R (R Z5570 u106 106) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2914 49),Z6666,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z188 u76 76),Z4132,Z7852,(R Z188 u76 76)⟩,⟨Z1083,(R Z5062 u96 96),Z1083,Z1083⟩,⟨Z2084,(R Z5820 u106 106),Z2084,Z2084⟩,⟨Z3177,Z7052,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4416 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5185 u124 124),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6138,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3351,(R Z7245 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4738 u76 76),Z690,Z690⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5357 u107 107),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2719 49),(R Z6407 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z7500 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7695 u94 94),(R u65 Z31 65)⟩,⟨Z969,(R (R Z4941 u76 76) u96 96),Z969,Z969⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5605 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2965,(R (R Z6750 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4182 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z5086 u124 124),Z1167,Z1167⟩,⟨Z2142,(R Z5856 u107 107),Z2142,Z2142⟩,⟨Z3208,(R (R Z7092 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z475,(R Z4506 u124 124),Z475,Z475⟩,⟨Z1341,Z5222,Z1341,Z1341⟩,⟨(R u113 Z2537 113),Z6202,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,Z7289,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z731 15),(R Z4782 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1496 u94 94),(R Z5405 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u38 Z2769 38),(R Z6466 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3633,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3980,(R Z7741 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1005,(R Z4988 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1926 38),(R Z5685 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R Z6802 u24 24) u88 88),(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4254,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1267,(R Z5121 u107 107),Z1267,Z1267⟩,⟨Z2317,Z5943,Z2317,Z2317⟩,⟨(R u63 Z3235 63),Z7136,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4624 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,(R Z5265 u96 96),Z1383,Z1383⟩,⟨(R u49 Z2596 49),(R Z6322 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z7324,Z3489,Z3489⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4837,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1514,(R Z5452 u124 124),Z1514,Z1514⟩,⟨(R u63 Z2815 63),Z6538,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3691,(R (R Z7544 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u76 76),Z7774,(R u65 Z129 65)⟩,⟨Z1048,(R (R Z5011 u76 76) u96 96),Z1048,Z1048⟩,⟨Z1990,(R (R Z5730 u96 96) u124 124),Z1990,Z1990⟩,⟨(R Z3096 u44 44),(R Z6841 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,Z4340,Z353,Z353⟩,⟨Z1293,(R Z5147 u96 96),Z1293,Z1293⟩,⟨(R u38 Z2356 38),Z6014,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7205 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4684 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1403,(R Z5310 u124 124),Z1403,Z1403⟩,⟨Z2665,(R (R Z6370 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3536,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2860,Z6594,Z2860,Z2860⟩,⟨Z3741,Z7577,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,Z7648,(R u65 Z19 65)⟩,⟨Z940,(R Z4921 u76 76),Z940,Z940⟩,⟨(R Z1787 u36 36),(R (R Z5575 u107 107) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2930 49),Z6694,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4146 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1102 u6 6) u24 24),Z5070,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2099,(R Z5827 u107 107),Z2099,Z2099⟩,⟨Z3188,Z7074,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5194,Z1323,Z1323⟩,⟨(R u49 Z2512 49),Z6159,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3359,(R Z7250 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4744 u76 76) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1447,(R Z5365 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2733 113),Z6418,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7706 u94 94),(R u1 Z37 1)⟩,⟨Z974,(R Z4952 u76 76),Z974,Z974⟩,⟨Z1871,(R (R Z5636 u106 106) u124 124),Z1871,Z1871⟩,⟨Z2977,(R Z6768 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z284 70),Z4190,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1177 u88 88),Z5094,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,(R Z5872 u124 124),Z2146,Z2146⟩,⟨Z3215,Z7099,Z3215,Z3215⟩⟩,⟨⟨Z483,(R Z4522 u96 96),Z483,Z483⟩,⟨Z1357,Z5235,Z1357,Z1357⟩,⟨(R u49 Z2542 49),Z6222,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7299,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),Z4814,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1502,(R Z5417 u124 124),Z1502,Z1502⟩,⟨Z2783,Z6486,Z2783,Z2783⟩,⟨Z3641,(R (R Z7523 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3994,(R Z7750 u104 104),Z88⟩,⟨Z1012,(R Z4994 u76 76),Z1012,Z1012⟩,⟨(R u38 Z1932 38),(R Z5690 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3024 63),(R Z6807 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4270 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R Z5131 u106 106),Z1274,Z1274⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z7157 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4646,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,(R Z5286 u107 107),Z1390,Z1390⟩,⟨(R u49 Z2610 49),Z6338,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7350 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),(R Z4847 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1518,(R Z5481 u106 106),Z1518,Z1518⟩,⟨Z2829,Z6554,Z2829,Z2829⟩,⟨Z3706,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4078 u76 76) u96 96),(R Z7801 u104 104),Z147⟩,⟨Z1057,(R (R (R Z5036 u76 76) u106 106) u107 107),Z1057,Z1057⟩,⟨Z2022,(R (R Z5735 u96 96) u106 106),Z2022,Z2022⟩,⟨(R u63 Z3128 63),Z6847,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4350,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1297,(R Z5170 u124 124),Z1297,Z1297⟩,⟨(R u38 Z2366 38),Z6023,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4700,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1407,Z5328,Z1407,Z1407⟩,⟨(R Z2672 u36 36),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3555,(R (R Z7407 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨Z886,(R Z4893 u107 107),Z886,Z886⟩,⟨(R Z1630 u24 24),Z5531,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2883 u24 24),Z6607,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3767,Z7593,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R Z7669 u104 104),(R u65 Z23 65)⟩,⟨Z950,(R Z4929 u76 76),Z950,Z950⟩,⟨(R u100 Z1798 100),(R Z5586 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2946 113),Z6706,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4162 u106 106),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1121 70),Z5074,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2109,(R (R Z5840 u106 106) u107 107),Z2109,Z2109⟩,⟨Z3196,(R (R Z7082 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4472 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z5200,Z1330,Z1330⟩,⟨(R u49 Z2524 49),Z6174,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z7255,Z3395,Z3395⟩⟩,⟨⟨(R u70 Z706 70),Z4754,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1464,(R Z5370 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2744 113),Z6438,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R (R Z7510 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R Z7714 u94 94) u104 104),(R u1 Z44 1)⟩,⟨Z984,(R Z4966 u76 76),Z984,Z984⟩,⟨(R u38 Z1881 38),(R Z5655 u96 96),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2984,Z6792,Z2984,Z2984⟩⟩,⟨⟨(R u70 Z294 70),Z4208,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1248,(R Z5104 u96 96),Z1248,Z1248⟩,⟨Z2156,Z5903,Z2156,Z2156⟩,⟨(R Z3225 u94 94),Z7112,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z502,(R (R Z4532 u96 96) u107 107),Z502,Z502⟩,⟨Z1369,Z5246,Z1369,Z1369⟩,⟨(R u49 Z2546 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7310 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R Z4820 u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,Z5430,Z1506,Z1506⟩,⟨(R Z2801 u114 114),(R Z6498 u94 94),(R Z2801 u114 114),(R Z2801 u114 114)⟩,⟨Z3647,(R (R Z7528 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4022 u106 106),Z7757,(R u1 Z104 1)⟩,⟨(R Z1019 u88 88),(R (R Z5000 u76 76) u124 124),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z1941 38),Z5699,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3062 127),Z6814,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4290 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R Z5136 u124 124),Z1285,Z1285⟩,⟨(R Z2342 u111 111),(R Z5986 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3249 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,(R Z4656 u106 106),Z576,Z576⟩,⟨Z1395,(R Z5295 u106 106),Z1395,Z1395⟩,⟨(R u113 Z2632 113),(R (R Z6351 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7360,Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4854 u96 96),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1525,(R Z5489 u106 106),Z1525,Z1525⟩,⟨(R u127 Z2841 127),Z6562,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3721,(R (R Z7555 u24 24) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4114 u76 76) u124 124),(R Z7821 u104 104),(R Z165 u36 36)⟩,⟨Z1069,(R (R Z5042 u76 76) u107 107),Z1069,Z1069⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5740 u96 96) u107 107),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4364 u124 124),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1301,(R Z5175 u106 106),Z1301,Z1301⟩,⟨(R u112 Z2378 112),Z6102,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7214 u24 24) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1411,(R Z5338 u124 124),Z1411,Z1411⟩,⟨(R u100 Z2692 100),(R (R Z6387 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3561,Z7451,Z3561,Z3561⟩⟩,⟨⟨Z901,(R Z4903 u124 124),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5539 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2896,Z6623,Z2896,Z2896⟩,⟨Z3794,Z7601,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7628,(R u1 Z4 1)⟩,⟨(R Z913 u114 114),(R Z4909 u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6659,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z180 100),Z4124,Z7839,(R u100 Z180 100)⟩,⟨Z1075,(R Z5055 u76 76),Z1075,Z1075⟩,⟨(R u38 Z2046 38),(R (R Z5750 u96 96) u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3165 127),Z7040,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4380 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1306,(R (R Z5181 u107 107) u124 124),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7227 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨Z1422,(R Z5352 u96 96),Z1422,Z1422⟩,⟨(R u49 Z2707 49),Z6402,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R Z7495 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7690 u94 94) u104 104),(R u65 Z28 65)⟩,⟨Z965,(R Z4938 u76 76),Z965,Z965⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5600 u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2956 113),Z6742,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R Z5082 u107 107),Z1148,Z1148⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3201,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨Z1338,Z5207,Z1338,Z1338⟩,⟨(R u113 Z2534 113),(R Z6190 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7276 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R Z4777 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1491,(R Z5400 u106 106),Z1491,Z1491⟩,⟨(R u38 Z2761 38),Z6454,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3619,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7729 u94 94),(R u65 Z65 65)⟩,⟨Z999,(R (R Z4977 u76 76) u124 124),Z999,Z999⟩,⟨(R Z1922 u102 102),(R (R Z5661 u96 96) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2998,(R (R Z6798 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z4246 u124 124),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1262,Z5114,Z1262,Z1262⟩,⟨Z2312,(R Z5927 u104 104),Z2312,Z2312⟩,⟨(R u63 Z3232 63),Z7131,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4548 u96 96) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1377,(R Z5260 u96 96),Z1377,Z1377⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z7317 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z4827 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1511,Z5446,Z1511,Z1511⟩,⟨(R u63 Z2808 63),(R Z6530 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3680,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u76 76),Z7767,(R u65 Z126 65)⟩,⟨Z1026,(R (R Z5007 u76 76) u96 96),Z1026,Z1026⟩,⟨Z1981,(R (R Z5726 u96 96) u107 107),Z1981,Z1981⟩,⟨(R Z3092 u44 44),(R Z6836 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4322,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R Z5143 u96 96),Z1290,Z1290⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4672 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,(R Z5302 u107 107),Z1400,Z1400⟩,⟨Z2645,(R (R Z6362 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3527,(R Z7381 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4877 u107 107),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2852 127),Z6586,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,(R (R Z7564 u24 24) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7642 u94 94),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4915 u76 76) u107 107),Z922,Z922⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5571 u106 106),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2917 49),Z6667,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z194,Z4134,Z194,Z194⟩,⟨Z1085,Z5065,Z1085,Z1085⟩,⟨Z2086,(R (R Z5821 u106 106) u124 124),Z2086,Z2086⟩,⟨Z3182,(R (R Z7054 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),Z4418,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6139,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3352,(R Z7246 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z692 u6 6),(R Z4739 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1444 u76 76) u124 124),Z5360,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7696 u94 94),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4945 u76 76) u106 106),Z970,Z970⟩,⟨(R u100 Z1860 100),(R (R Z5606 u96 96) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2966,(R Z6753 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u70 Z275 70),(R Z4184 u124 124),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1168,Z5087,Z1168,Z1168⟩,⟨Z2143,(R (R Z5860 u107 107) u124 124),Z2143,Z2143⟩,⟨Z3209,(R (R Z7093 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z478,(R Z4508 u124 124),Z478,Z478⟩,⟨Z1343,(R Z5224 u96 96),Z1343,Z1343⟩,⟨(R u113 Z2538 113),Z6210,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7290,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),Z4783,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1497 u94 94),Z5409,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u38 Z2773 38),Z6470,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3635,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,Z7742,(R u65 Z69 65)⟩,⟨Z1006,(R (R Z4989 u76 76) u124 124),Z1006,Z1006⟩,⟨(R u38 Z1927 38),Z5686,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z6803 u24 24) u88 88),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),Z4258,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,(R Z5125 u124 124),Z1268,Z1268⟩,⟨Z2318,Z5947,Z2318,Z2318⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4628 u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1387,(R (R Z5266 u96 96) u124 124),Z1387,Z1387⟩,⟨(R u49 Z2597 49),Z6326,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7344 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R Z4838 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1515,(R (R Z5457 u96 96) u106 106),Z1515,Z1515⟩,⟨(R u63 Z2820 63),Z6539,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u76 76),(R Z7780 u104 104),(R u65 Z130 65)⟩,⟨Z1051,(R (R Z5030 u76 76) u107 107),Z1051,Z1051⟩,⟨Z2001,(R Z5731 u96 96),Z2001,Z2001⟩,⟨(R Z3097 u44 44),Z6842,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z360,(R Z4342 u106 106),Z360,Z360⟩,⟨Z1294,(R Z5165 u106 106),Z1294,Z1294⟩,⟨(R u38 Z2357 38),Z6018,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4688 u107 107) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1404,(R Z5312 u124 124),Z1404,Z1404⟩,⟨(R Z2668 u36 36),(R (R Z6371 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,(R (R Z7401 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5525 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2871,Z6595,Z2871,Z2871⟩,⟨Z3756,(R Z7579 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,Z7650,(R u65 Z20 65)⟩,⟨Z941,(R Z4923 u76 76),Z941,Z941⟩,⟨(R Z1788 u36 36),(R Z5579 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),Z6695,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4148 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u70 Z1108 70),(R Z5071 u124 124),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2104,(R Z5835 u124 124),Z2104,Z2104⟩,⟨Z3190,Z7076,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z447 65),(R Z4462 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,Z5195,Z1324,Z1324⟩,⟨(R u49 Z2514 49),Z6162,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3366,Z7251,Z3366,Z3366⟩⟩,⟨⟨(R Z696 u6 6),(R Z4748 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1452,(R (R Z5366 u96 96) u106 106),Z1452,Z1452⟩,⟨(R u113 Z2738 113),(R Z6422 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3603,(R (R Z7506 u24 24) u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7708 u94 94),(R u1 Z38 1)⟩,⟨Z978,(R Z4953 u76 76),Z978,Z978⟩,⟨(R u38 Z1873 38),(R Z5640 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2978,(R (R Z6779 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z285 70),Z4194,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1179 u88 88),(R Z5095 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,Z5883,Z2153,Z2153⟩,⟨Z3217,Z7106,Z3217,Z3217⟩⟩,⟨⟨Z484,(R Z4524 u96 96),Z484,Z484⟩,⟨Z1363,(R Z5236 u96 96),Z1363,Z1363⟩,⟨(R u49 Z2543 49),Z6226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R (R Z7307 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),(R Z4815 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1503,(R Z5420 u96 96),Z1503,Z1503⟩,⟨Z2788,Z6490,Z2788,Z2788⟩,⟨Z3642,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R Z7752 u104 104),(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4995 u76 76) u106 106),Z1016,Z1016⟩,⟨(R u38 Z1935 38),(R (R Z5691 u106 106) u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z3025 63),Z6808,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4272 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R Z5132 u107 107),Z1277,Z1277⟩,⟨Z2329,(R (R Z5974 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z7159,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R Z5290 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2621 113),Z6342,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z7351 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z4848,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1519,(R Z5482 u107 107),Z1519,Z1519⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4080 u76 76) u96 96),(R Z7802 u104 104),Z152⟩,⟨Z1058,(R (R Z5039 u76 76) u106 106),Z1058,Z1058⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3140 63),(R Z6856 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4358,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1298,Z5171,Z1298,Z1298⟩,⟨Z2367,Z6025,Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R (R Z7211 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4704 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1408,(R Z5329 u96 96),Z1408,Z1408⟩,⟨(R Z2673 u36 36),(R (R Z6378 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3557,(R (R Z7408 u24 24) u88 88),Z3557,Z3557⟩⟩,⟨⟨Z887,(R Z4896 u124 124),Z887,Z887⟩,⟨(R Z1631 u24 24),(R Z5534 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2884 u24 24),Z6615,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3773,Z7595,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7671 u104 104),(R u65 Z24 65)⟩,⟨Z951,(R (R Z4930 u76 76) u106 106),Z951,Z951⟩,⟨(R Z1817 u107 107),(R Z5587 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2947 113),Z6710,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4164 u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5076,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2128,(R (R (R Z5841 u106 106) u107 107) u124 124),Z2128,Z2128⟩,⟨Z3197,(R (R Z7083 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z455,Z4484,Z455,Z455⟩,⟨Z1334,(R Z5201 u106 106),Z1334,Z1334⟩,⟨(R u113 Z2530 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7256,Z3397,Z3397⟩⟩,⟨⟨(R u70 Z708 70),(R Z4761 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1470,(R (R Z5371 u96 96) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z7511 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7716 u94 94) u104 104),(R u1 Z45 1)⟩,⟨Z985,(R (R Z4968 u76 76) u96 96),Z985,Z985⟩,⟨Z1911,(R (R Z5656 u96 96) u106 106),Z1911,Z1911⟩,⟨Z2987,(R (R Z6793 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4210 u96 96),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1256,(R Z5108 u106 106),Z1256,Z1256⟩,⟨(R Z2212 u44 44),Z5907,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3226 u94 94),Z7117,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4534 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1370,(R Z5247 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2547 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7311 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),Z4821,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,(R Z5432 u96 96),Z1507,Z1507⟩,⟨(R (R Z2802 u102 102) u114 114),(R Z6503 u94 94),(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩,⟨Z3649,(R (R Z7529 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4024 u106 106),Z7758,(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z5001 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1945 38),(R Z5700 u124 124),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6816,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,Z5137,Z1286,Z1286⟩,⟨(R Z2343 u111 111),Z5990,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3250 127),(R Z7177 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4661 u106 106),Z579,Z579⟩,⟨Z1396,(R (R Z5296 u106 106) u124 124),Z1396,Z1396⟩,⟨(R u113 Z2633 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7366,Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4856 u96 96),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1553,(R Z5491 u106 106),Z1553,Z1553⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,(R (R Z7556 u24 24) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4116 u76 76) u124 124),(R Z7822 u104 104),(R Z166 u36 36)⟩,⟨Z1070,(R (R Z5044 u76 76) u107 107),Z1070,Z1070⟩,⟨(R Z2029 u111 111),(R (R (R Z5741 u96 96) u107 107) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4366,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1302,(R (R Z5176 u106 106) u124 124),Z1302,Z1302⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7215,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4726,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1412,Z5339,Z1412,Z1412⟩,⟨(R (R Z2695 u114 114) u124 124),(R (R Z6390 u24 24) u88 88),(R (R Z2695 u114 114) u124 124),(R (R Z2695 u114 114) u124 124)⟩,⟨Z3572,(R (R Z7489 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z902,(R Z4904 u76 76),Z902,Z902⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5540 u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2906 u104 104),Z6626,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3797,(R Z7605 u104 104),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R Z7633 u94 94),(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R (R Z4910 u76 76) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R Z5567 u106 106),Z1712,Z1712⟩,⟨(R (R Z2911 u88 88) u104 104),Z6662,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z183 100),Z4126,Z7842,(R u100 Z183 100)⟩,⟨Z1076,Z5057,Z1076,Z1076⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5751 u96 96),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u127 Z3166 127),Z7043,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4402,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,(R Z5182 u107 107),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7237,Z3325,Z3325⟩⟩,⟨⟨Z677,(R Z4734 u76 76),Z677,Z677⟩,⟨(R (R Z1441 u76 76) u96 96),Z5355,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2717 49),(R Z6405 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3587,(R (R Z7497 u24 24) u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7691 u94 94),(R u65 Z29 65)⟩,⟨Z966,(R Z4939 u76 76),Z966,Z966⟩,⟨(R u100 Z1854 100),(R (R Z5601 u96 96) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2958 113),Z6746,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4178,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5083,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2135 u107 107),(R Z5854 u107 107),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3202,(R (R Z7089 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z472,Z4496,Z472,Z472⟩,⟨(R Z1339 u94 94),(R Z5215 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2535 113),Z6194,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7279,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R Z4778 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1494 u94 94),(R (R Z5401 u106 106) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u38 Z2767 38),Z6458,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3620,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3886,Z7739,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,(R Z4979 u76 76),Z1000,Z1000⟩,⟨Z1923,(R Z5662 u96 96),Z1923,Z1923⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z6799 u24 24) u88 88) u104 104),(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z300,(R Z4248 u124 124),Z300,Z300⟩,⟨Z1264,Z5115,Z1264,Z1264⟩,⟨Z2313,Z5931,Z2313,Z2313⟩,⟨(R u63 Z3233 63),Z7133,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4550 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5261 u96 96) u106 106),Z1381,Z1381⟩,⟨Z2594,Z6314,Z2594,Z2594⟩,⟨Z3467,(R (R Z7318 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R Z4831 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1512,(R Z5447 u106 106),Z1512,Z1512⟩,⟨(R u63 Z2811 63),Z6534,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R (R Z7542 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u76 76),Z7768,(R u65 Z127 65)⟩,⟨Z1027,(R (R Z5009 u76 76) u96 96),Z1027,Z1027⟩,⟨Z1983,(R Z5727 u96 96),Z1983,Z1983⟩,⟨(R Z3094 u44 44),(R Z6837 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4326 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5145 u96 96),Z1291,Z1291⟩,⟨(R u38 Z2353 38),Z6006,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3257 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4674 u107 107),Z618,Z618⟩,⟨Z1401,(R Z5305 u124 124),Z1401,Z1401⟩,⟨Z2647,(R (R Z6363 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3528,(R (R Z7398 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4881 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,Z6590,Z2855,Z2855⟩,⟨Z3738,(R (R Z7566 u24 24) u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7645 u104 104),(R u1 Z14 1)⟩,⟨Z934,(R Z4918 u76 76),Z934,Z934⟩,⟨Z1765,(R Z5572 u107 107),Z1765,Z1765⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,(R Z5066 u106 106),Z1094,Z1094⟩,⟨Z2089,(R Z5823 u107 107),Z2089,Z2089⟩,⟨Z3184,(R (R Z7068 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,(R Z5190 u124 124),Z1318,Z1318⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R Z7247 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4740 u76 76) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5361 u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R (R Z7502 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7698 u94 94) u104 104),(R u65 Z34 65)⟩,⟨Z972,(R Z4949 u76 76),Z972,Z972⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5607 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2968,Z6754,Z2968,Z2968⟩⟩,⟨⟨(R u70 Z276 70),Z4186,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1171,Z5088,Z1171,Z1171⟩,⟨Z2144,(R Z5861 u107 107),Z2144,Z2144⟩,⟨Z3211,(R (R Z7094 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z480,Z4510,Z480,Z480⟩,⟨Z1355,(R Z5228 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2539 113),Z6211,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3437,Z7292,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z733 15),(R Z4792 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1499,(R Z5415 u124 124),Z1499,Z1499⟩,⟨Z2775,Z6478,Z2775,Z2775⟩,⟨Z3637,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,Z7746,(R u65 Z70 65)⟩,⟨Z1010,(R Z4990 u76 76),Z1010,Z1010⟩,⟨(R u38 Z1929 38),(R (R Z5687 u106 106) u107 107),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R Z6804 u24 24) u88 88),(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4262,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1271,(R Z5127 u96 96),Z1271,Z1271⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨(R u63 Z3238 63),Z7151,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4640,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1388,(R Z5267 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2598 49),Z6327,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7345 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R Z4842 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1516,(R Z5459 u96 96),Z1516,Z1516⟩,⟨(R u63 Z2823 63),Z6546,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3699,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u76 76),(R Z7797 u104 104),Z141⟩,⟨Z1052,(R Z5033 u76 76),Z1052,Z1052⟩,⟨Z2015,(R (R (R Z5732 u96 96) u106 106) u107 107),Z2015,Z2015⟩,⟨Z3124,Z6844,Z3124,Z3124⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4344 u106 106),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1295,(R Z5166 u107 107),Z1295,Z1295⟩,⟨Z2358,Z6019,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4690 u107 107),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1405,(R Z5316 u96 96),Z1405,Z1405⟩,⟨(R Z2670 u36 36),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,(R (R Z7403 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z864,(R Z4889 u107 107),Z864,Z864⟩,⟨(R Z1628 u24 24),Z5529,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2881 u24 24),Z6598,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3763,(R Z7587 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,Z7651,(R u65 Z21 65)⟩,⟨Z948,(R Z4924 u76 76),Z948,Z948⟩,⟨(R Z1789 u36 36),(R Z5584 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2940 113),Z6698,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1109,Z5072,Z1109,Z1109⟩,⟨Z2107,(R Z5837 u124 124),Z2107,Z2107⟩,⟨Z3194,Z7078,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1328,Z5196,Z1328,Z1328⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z7253,Z3392,Z3392⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4749 u76 76) u124 124),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1453,(R (R Z5367 u96 96) u107 107),Z1453,Z1453⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3604,(R (R Z7508 u24 24) u88 88),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7710 u94 94),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4955 u76 76) u96 96),Z979,Z979⟩,⟨(R u38 Z1874 38),(R Z5650 u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2980,Z6783,Z2980,Z2980⟩⟩,⟨⟨(R u70 Z287 70),Z4202,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1180 u88 88),Z5099,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,Z5895,Z2154,Z2154⟩,⟨Z3220,(R Z7107 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z485,(R (R Z4528 u96 96) u106 106),Z485,Z485⟩,⟨Z1364,(R Z5240 u106 106),Z1364,Z1364⟩,⟨(R u49 Z2544 49),Z6230,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R (R Z7308 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),Z4818,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1504,(R Z5424 u106 106),Z1504,Z1504⟩,⟨Z2794,(R Z6494 u94 94),Z2794,Z2794⟩,⟨Z3644,(R (R Z7525 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u96 96),(R Z7753 u104 104),(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),(R Z4997 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1936 38),(R Z5692 u106 106),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3037 63),Z6810,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4286 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,Z5133,Z1282,Z1282⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z7162,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4650 u106 106) u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1393,(R (R Z5292 u106 106) u107 107),Z1393,Z1393⟩,⟨(R u113 Z2622 113),Z6346,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7354,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R Z4851 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1520,Z5483,Z1520,Z1520⟩,⟨(R u127 Z2837 127),Z6558,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,(R (R Z7553 u24 24) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4096 u76 76) u106 106),Z7807,Z158⟩,⟨Z1063,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1063,Z1063⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5737 u96 96) u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3151 127),Z6861,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4360,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1299,(R (R Z5172 u106 106) u107 107),Z1299,Z1299⟩,⟨(R u38 Z2368 38),Z6026,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3273 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1409,(R Z5333 u106 106),Z1409,Z1409⟩,⟨(R u100 Z2679 100),(R (R Z6379 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3559,(R (R Z7409 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z888,Z4897,Z888,Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5535 u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2885 u24 24),Z6619,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3774,Z7597,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,Z7677,(R u65 Z25 65)⟩,⟨Z952,(R Z4934 u76 76),Z952,Z952⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5591 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2952 113),Z6731,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4166 u107 107),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1129,(R Z5077 u96 96),Z1129,Z1129⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5842 u106 106) u107 107),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3198,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z459,(R Z4486 u106 106),Z459,Z459⟩,⟨(R Z1335 u94 94),(R Z5202 u107 107),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z7265 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u70 Z712 70),(R Z4762 u107 107),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1471,(R Z5372 u96 96),Z1471,Z1471⟩,⟨Z2750,Z6443,Z2750,Z2750⟩,⟨Z3616,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R (R Z7717 u94 94) u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,(R Z4971 u76 76),Z986,Z986⟩,⟨(R Z1918 u102 102),(R (R Z5657 u96 96) u107 107),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2989,(R (R Z6794 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4212 u96 96),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1257,(R Z5109 u107 107),Z1257,Z1257⟩,⟨(R Z2214 u44 44),(R Z5911 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3227 u94 94),(R (R Z7121 u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4536 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1371,(R Z5251 u106 106),Z1371,Z1371⟩,⟨(R u49 Z2548 49),Z6298,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R (R Z7312 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),Z4823,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1508,Z5435,Z1508,Z1508⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z6507 u94 94) u104 104),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩,⟨Z3651,(R (R Z7530 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u124 124),Z7764,(R u65 Z116 65)⟩,⟨(R Z1022 u88 88),(R (R Z5004 u76 76) u96 96),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z5705 u124 124),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z3073,Z6817,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5140 u96 96),Z1287,Z1287⟩,⟨(R Z2344 u111 111),Z5991,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3252 127),Z7180,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,(R Z4663 u106 106),Z586,Z586⟩,⟨Z1397,(R Z5297 u106 106),Z1397,Z1397⟩,⟨(R u113 Z2634 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R Z7370 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4857 u96 96) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5492 u106 106) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3724,(R (R Z7561 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4118 u76 76),(R Z7828 u104 104),(R Z167 u36 36)⟩,⟨Z1071,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1071,Z1071⟩,⟨(R u38 Z2033 38),(R (R Z5742 u96 96) u107 107),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4368,Z406,Z406⟩,⟨Z1303,(R Z5177 u106 106),Z1303,Z1303⟩,⟨(R u112 Z2390 112),(R (R Z6114 u24 24) u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,(R Z7216 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4728,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1413,Z5340,Z1413,Z1413⟩,⟨Z2700,(R (R Z6394 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3575,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z904,(R Z4905 u76 76),Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2907 u88 88),(R Z6638 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3799,(R Z7612 u104 104),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7635 u94 94),(R u1 Z6 1)⟩,⟨(R Z915 u114 114),(R Z4913 u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u38 Z1730 38),(R Z5569 u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2912,Z6663,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z186 100),Z4130,Z7851,(R u100 Z186 100)⟩,⟨Z1081,Z5061,Z1081,Z1081⟩,⟨Z2083,(R (R Z5817 u106 106) u107 107),Z2083,Z2083⟩,⟨Z3175,Z7047,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R Z4414 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,Z5184,Z1308,Z1308⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6134,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3328,(R (R Z7241 u94 94) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4737 u76 76),Z683,Z683⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5356 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2718 49),(R Z6406 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,(R (R Z7499 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7693 u94 94),(R u65 Z30 65)⟩,⟨Z967,(R Z4940 u76 76),Z967,Z967⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5602 u96 96) u107 107),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2961,Z6747,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z4180,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5085,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R (R Z5855 u107 107) u124 124),Z2141,Z2141⟩,⟨Z3203,(R (R Z7091 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z473,Z4504,Z473,Z473⟩,⟨(R Z1340 u94 94),(R Z5220 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2536 113),Z6198,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7282,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),Z4781,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1495 u94 94),(R Z5402 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2768,Z6462,Z2768,Z2768⟩,⟨Z3632,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3974 u76 76),Z7740,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R (R Z4980 u76 76) u96 96),Z1004,Z1004⟩,⟨(R u38 Z1925 38),(R Z5681 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z3013 u114 114) u124 124),(R (R Z6800 u24 24) u88 88),(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4250,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1265,(R Z5120 u106 106),Z1265,Z1265⟩,⟨Z2316,Z5939,Z2316,Z2316⟩,⟨(R u63 Z3234 63),Z7135,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R Z4552 u96 96),Z512,Z512⟩,⟨Z1382,(R (R Z5262 u96 96) u107 107),Z1382,Z1382⟩,⟨(R u49 Z2595 49),Z6318,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R (R Z7319 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R Z4836 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1513,Z5449,Z1513,Z1513⟩,⟨(R u63 Z2814 63),Z6535,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7543 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u76 76),Z7770,(R u65 Z128 65)⟩,⟨Z1045,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1045,Z1045⟩,⟨Z1984,(R Z5729 u96 96),Z1984,Z1984⟩,⟨(R Z3095 u44 44),Z6840,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,(R Z4328 u96 96),Z349,Z349⟩,⟨Z1292,(R (R Z5146 u96 96) u124 124),Z1292,Z1292⟩,⟨Z2354,Z6007,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4676 u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1402,Z5306,Z1402,Z1402⟩,⟨Z2652,(R (R Z6366 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3531,(R (R Z7399 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4883 u106 106) u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩,⟨Z3739,(R Z7567 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7646,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4919 u76 76) u124 124),Z935,Z935⟩,⟨(R Z1786 u36 36),(R Z5574 u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2921 49),Z6691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5067 u107 107),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2096,(R (R Z5826 u107 107) u124 124),Z2096,Z2096⟩,⟨Z3186,Z7072,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z441 65),(R Z4426 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5191,Z1322,Z1322⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7249,Z3357,Z3357⟩⟩,⟨⟨Z694,(R Z4743 u76 76),Z694,Z694⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z5362,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3598,(R (R Z7504 u24 24) u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R (R Z7705 u94 94) u104 104),Z35⟩,⟨Z973,(R (R Z4950 u76 76) u124 124),Z973,Z973⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5635 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2976,(R (R Z6765 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u70 Z281 70),Z4188,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1176 u88 88),(R Z5091 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R (R Z5862 u107 107) u124 124),Z2145,Z2145⟩,⟨Z3214,Z7097,Z3214,Z3214⟩⟩,⟨⟨Z482,Z4512,Z482,Z482⟩,⟨Z1356,(R Z5233 u124 124),Z1356,Z1356⟩,⟨(R (R u113 Z2540 113) u114 114),Z6218,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3451,(R (R Z7293 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R Z4806 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1501,Z5416,Z1501,Z1501⟩,⟨Z2781,Z6482,Z2781,Z2781⟩,⟨Z3639,(R (R Z7522 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,Z7747,(R u65 Z71 65)⟩,⟨Z1011,(R (R Z4991 u76 76) u96 96),Z1011,Z1011⟩,⟨(R u38 Z1930 38),(R Z5688 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3018,(R (R Z6805 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4266,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,Z5130,Z1273,Z1273⟩,⟨Z2326,Z5962,Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z7156 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4644 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,(R Z5285 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2608 49),Z6334,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R (R Z7346 u94 94) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),(R Z4843 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1517,(R (R Z5462 u96 96) u124 124),Z1517,Z1517⟩,⟨(R u63 Z2826 63),Z6547,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,(R Z4074 u76 76),(R Z7799 u104 104),Z146⟩,⟨Z1053,(R Z5035 u76 76),Z1053,Z1053⟩,⟨Z2016,(R (R Z5733 u96 96) u106 106),Z2016,Z2016⟩,⟨(R u63 Z3127 63),Z6846,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4346 u107 107),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1296,Z5167,Z1296,Z1296⟩,⟨(R u38 Z2365 38),Z6022,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3268 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4692 u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1406,(R Z5320 u106 106),Z1406,Z1406⟩,⟨(R Z2671 u36 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z885,(R (R Z4892 u107 107) u124 124),Z885,Z885⟩,⟨Z1629,(R Z5530 u124 124),Z1629,Z1629⟩,⟨(R Z2882 u24 24),(R Z6602 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3765,(R Z7590 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R Z7660 u104 104),(R u65 Z22 65)⟩,⟨Z949,(R (R Z4926 u76 76) u96 96),Z949,Z949⟩,⟨(R u100 Z1797 100),Z5585,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2943 113),Z6702,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z218 u6 6),Z4160,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u70 Z1112 70),Z5073,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2108,(R (R Z5838 u106 106) u107 107),Z2108,Z2108⟩,⟨Z3195,Z7080,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R Z4470 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,(R Z5197 u96 96),Z1329,Z1329⟩,⟨(R u49 Z2518 49),Z6166,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,Z7254,Z3393,Z3393⟩⟩,⟨⟨(R u70 Z702 70),(R Z4750 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1455,(R Z5368 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2743 113),Z6434,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z7509 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R (R Z7712 u94 94) u104 104),(R u1 Z43 1)⟩,⟨Z980,(R (R Z4959 u76 76) u106 106),Z980,Z980⟩,⟨(R u38 Z1875 38),(R Z5652 u124 124),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2981,Z6791,Z2981,Z2981⟩⟩,⟨⟨(R u70 Z290 70),Z4206,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨Z2155,(R (R Z5899 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3224,Z7108,Z3224,Z3224⟩⟩,⟨⟨Z491,(R (R Z4530 u96 96) u107 107),Z491,Z491⟩,⟨Z1366,(R Z5245 u124 124),Z1366,Z1366⟩,⟨(R u49 Z2545 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4819 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,(R Z5429 u124 124),Z1505,Z1505⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6495 u94 94),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3645,(R (R Z7527 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u96 96),Z7755,(R u1 Z92 1)⟩,⟨(R Z1018 u88 88),(R Z4999 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1938 38),(R Z5693 u107 107),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3057 127),Z6812,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4288 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,Z5135,Z1283,Z1283⟩,⟨Z2331,Z5982,Z2331,Z2331⟩,⟨(R u127 Z3248 127),Z7169,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,(R (R Z4652 u106 106) u107 107),Z567,Z567⟩,⟨Z1394,(R Z5293 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2624 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z7355 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4852 u96 96) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1523,(R (R Z5488 u106 106) u107 107),Z1523,Z1523⟩,⟨(R u127 Z2840 127),Z6559,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R (R Z7554 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4112 u76 76),Z7813,(R Z164 u36 36)⟩,⟨Z1064,(R (R Z5041 u76 76) u106 106),Z1064,Z1064⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5738 u96 96) u107 107),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3152 127),(R Z6867 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4362 u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1300,(R Z5173 u106 106),Z1300,Z1300⟩,⟨(R u112 Z2377 112),Z6027,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3292 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1410,Z5337,Z1410,Z1410⟩,⟨(R u100 Z2683 100),(R (R Z6386 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3560,Z7445,Z3560,Z3560⟩⟩,⟨⟨Z889,(R Z4901 u124 124),Z889,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5536 u96 96) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2886,Z6622,Z2886,Z2886⟩,⟨Z3793,Z7599,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7683,(R u65 Z26 65)⟩,⟨Z960,(R (R Z4935 u76 76) u124 124),Z960,Z960⟩,⟨(R u100 Z1847 100),(R Z5596 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2953 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4168 u107 107),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1141,Z5080,Z1141,Z1141⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5844 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3199,(R (R Z7085 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z463,(R Z4488 u106 106),Z463,Z463⟩,⟨(R Z1336 u94 94),Z5203,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7270,Z3412,Z3412⟩⟩,⟨⟨(R u70 Z715 70),Z4768,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1473,(R Z5390 u106 106),Z1473,Z1473⟩,⟨Z2753,Z6446,Z2753,Z2753⟩,⟨Z3617,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7722 u94 94),(R u65 Z63 65)⟩,⟨Z990,(R (R Z4972 u76 76) u106 106),Z990,Z990⟩,⟨(R Z1919 u102 102),(R Z5658 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2990,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z4225 u106 106),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1259,Z5112,Z1259,Z1259⟩,⟨Z2295,Z5915,Z2295,Z2295⟩,⟨(R Z3228 u94 94),(R Z7127 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4544 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1375,(R Z5256 u124 124),Z1375,Z1375⟩,⟨(R u49 Z2549 49),Z6302,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R Z4824 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1509,(R Z5436 u106 106),Z1509,Z1509⟩,⟨(R (R Z2805 u102 102) u114 114),(R Z6511 u94 94),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,⟨Z3672,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,Z7765,(R u65 Z117 65)⟩,⟨Z1023,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1023,Z1023⟩,⟨Z1977,Z5706,Z1977,Z1977⟩,⟨Z3082,(R Z6829 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),Z4310,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5141 u96 96) u106 106),Z1288,Z1288⟩,⟨(R Z2345 u111 111),Z5994,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3253 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4664 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1398,(R Z5300 u107 107),Z1398,Z1398⟩,⟨(R u113 Z2635 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,Z7371,Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4858 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),Z6578,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R (R Z7562 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4120 u76 76),(R Z7832 u104 104),(R u100 Z174 100)⟩,⟨Z1072,(R (R Z5046 u76 76) u107 107),Z1072,Z1072⟩,⟨(R u38 Z2034 38),(R Z5744 u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3163 127),Z6883,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4374,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5178 u107 107),Z1304,Z1304⟩,⟨(R (R Z2399 u102 102) u106 106),Z6118,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3318,(R Z7220 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4730 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1414,(R Z5341 u96 96),Z1414,Z1414⟩,⟨(R u49 Z2701 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3577,(R (R Z7491 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨Z907,(R Z4906 u76 76),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5559 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6650 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3800,(R Z7614 u104 104),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30099 ok30099)
