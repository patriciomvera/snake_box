import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s14957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 765688907835981836) (lf 57349) (lf 57349)) (lf 35737953443865) (lf 13724918087124272316500) (lf 136347495432208)) (node (node (lf 13624254603) (lf 107763145932836) (lf 13624254603) (lf 13624254603)) (lf 99740291179273090748661770) (lf 8658034753) (lf 4295327772)) (node (node (lf 352291) (lf 15570108496) (lf 352291) (lf 352291)) (lf 106994141370981130044981282) (lf 3227973) (lf 5637668908)) (node (lf 59927477723173) (lf 16712016101) (lf 10939269148) (lf 1080981565829988436))) (node (node (node (lf 1597575) (lf 828739302619283468) (lf 1597575) (lf 1597575)) (lf 137451571470514) (lf 16712130743) (lf 100059182235672)) (node (node (lf 5301739535) (lf 101166210285606) (lf 5301739535) (lf 5301739535)) (lf 1695823) (lf 3522833) (lf 113254932774940)) (node (node (lf 30239724216359) (lf 1044932977064804402) (lf 30239724216359) (lf 30239724216359)) (lf 1876069) (lf 3391835) (lf 1116988373153185838)) (node (lf 12550856883) (lf 16846250187) (lf 136350381572140) (lf 8707493781512778776584))) (node (node (node (lf 10000343173) (lf 738671708118220820) (lf 10000343173) (lf 10000343173)) (lf 1441222253865320504) (lf 136905708437736) (lf 113254932512792)) (node (node (lf 46731190542357) (lf 101167015591986) (lf 46731190542357) (lf 46731190542357)) (lf 7852433491) (lf 3326245) (lf 1116985074618040360)) (node (node (lf 57727112224777) (lf 8707908145663846449220) (lf 57727112224777) (lf 57727112224777)) (lf 15906676933) (lf 3285391) (lf 113254932774976)) (node (lf 12685090965) (lf 16175194343) (lf 117660831105108) (lf 127552476479496))) (node (node (node (lf 13356032135) (lf 7231925398996240449556) (lf 13356032135) (lf 13356032135)) (lf 1630279) (lf 2056381) (lf 117653516156952)) (node (node (lf 3959660571) (lf 12617121852) (lf 3959660571) (lf 3959660571)) (lf 8120885333) (lf 3506487) (lf 1116985074618302504)) (node (lf 1044936279962468488) (lf 16577781959) (lf 10938974224) (lf 1117005965339246668)) (node (lf 93696104730989123407855638) (lf 16175186156) (lf 927833887449874448) (lf 81373255860236)))) (node (node (node (node (lf 90119) (lf 107761535320076) (lf 90119) (lf 90119)) (lf 11511308765289750265880) (lf 1675403390463279188) (lf 131948912148496)) (node (node (lf 42333143965709) (lf 115459727441956) (lf 42333143965709) (lf 42333143965709)) (lf 1053955576127045770) (lf 3219847) (lf 117653515894812)) (node (node (lf 1400995) (lf 129756465823826) (lf 1400995) (lf 1400995)) (lf 1876163) (lf 3162439) (lf 113254932774956)) (node (lf 1433647) (lf 16712016041) (lf 131952334995484) (lf 666609717040283660))) (node (node (node (lf 7158066364012550996100) (lf 882782498147827724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35738222026781) (lf 16577781943) (lf 136347495137304)) (node (node (lf 1224988445433233416) (lf 127554489745446) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 15973605578) (lf 3326229) (lf 136347495530524)) (node (node (lf 8486322024707362447522) (lf 7748515317645549535288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7047258149) (lf 3260771) (lf 1116988373153251374)) (node (lf 8929061901273685835922) (lf 62129722662989) (lf 837769597188259894) (lf 666607517010395144))) (node (node (node (lf 11074117765) (lf 7231889370199221420052) (lf 11074117765) (lf 11074117765)) (lf 680003) (lf 136905574121656) (lf 95663149137944)) (node (node (lf 10182981046450943836164) (lf 127555295051826) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 64327135158293) (lf 3244331) (lf 819747496795750440)) (node (node (lf 92919941079177) (lf 1062960569982255178) (lf 92919941079177) (lf 92919941079177)) (lf 15369543845) (lf 3178869) (lf 131948912148544)) (node (lf 16443187349) (lf 16040943791) (lf 100059182202896) (lf 7231925392399170682888))) (node (node (node (lf 9739988966106397196292) (lf 8707691946493453205524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15503843527) (lf 1941693) (lf 113255335444504)) (node (node (lf 33537050976269) (lf 108864805060676) (lf 33537050976269) (lf 33537050976269)) (lf 189124053745748) (lf 3506491) (lf 1116985074618368040)) (node (lf 90068884478223274941366282) (lf 66528037642343) (lf 10939269136) (lf 136347495596108)) (node (lf 101167352135846) (lf 7852679251) (lf 102258474057744) (lf 6272631652368769122316)))) (node (node (node (node (lf 1106053) (lf 115458116829196) (lf 1106053) (lf 1106053)) (lf 16711622825) (lf 16712114405) (lf 113255738097680)) (node (node (lf 81000834017453136196747268) (lf 7453286336677250744356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 44535388921869) (lf 3260681) (lf 100059853537308)) (node (node (lf 10773348923201055662114) (lf 134156257230956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1892547) (lf 3162443) (lf 136347495530540)) (node (lf 11745444006) (lf 7315742763) (lf 95668450738220) (lf 778320))) (node (node (node (lf 4630585349) (lf 8707773006888699510796) (lf 4630585349) (lf 4630585349)) (lf 1548475) (lf 70926621122665) (lf 92364077334552)) (node (node (lf 1204243) (lf 103365502009386) (lf 1204243) (lf 1204243)) (lf 62127843434513) (lf 3490077) (lf 117653784674332)) (node (node (lf 31338833174565) (lf 1098979471933440056) (lf 31338833174565) (lf 31338833174565)) (lf 7852564549) (lf 3260777) (lf 100061195894838)) (node (lf 16443187379) (lf 13429720636300764741676) (lf 927843788759089210) (lf 91268592222216))) (node (node (node (lf 13221798021) (lf 101165002326036) (lf 13221798021) (lf 13221798021)) (lf 1728707) (lf 2056427) (lf 1116992771199516696)) (node (node (lf 5838675991) (lf 107764488110136) (lf 5838675991) (lf 5838675991)) (lf 64327135043605) (lf 3457325) (lf 92364077531176)) (node (lf 128104447402121) (lf 7047274535) (lf 3342709) (lf 131948912214080)) (node (lf 846777896962130068) (lf 1974385) (lf 5637341200) (lf 9002812823478508863496))) (node (node (node (lf 9740061028098951421956) (lf 91270471270436) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 15637995717) (lf 1056863) (lf 131948912214040)) (node (node (lf 1279055281468424204) (lf 129755526299716) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 778331) (lf 3408193) (lf 95663149137964)) (node (lf 1053944578863022218) (lf 13282160193960349040680) (lf 102265520603160) (lf 1117024657037197388)) (node (lf 135252212596902) (lf 16846332147) (lf 6040158224) (lf 738667310071709708)))) (node (node (node (node (lf 1597573) (lf 7748434228663000907788) (lf 1597573) (lf 1597573)) (lf 94905178124558541550665754) (lf 7986667575) (lf 117653784674320)) (node (node (lf 1155210) (lf 1062939679261327396) (lf 1155210) (lf 1155210)) (lf 59928820162629) (lf 3326221) (lf 1116994970222805020)) (node (node (lf 11342749829) (lf 891810588123512882) (lf 11342749829) (lf 11342749829)) (lf 1925283) (lf 3277139) (lf 1117024657037197356)) (node (lf 1466419) (lf 15906726091) (lf 10939367468) (lf 6789032397843495747592))) (node (node (node (lf 2483200005) (lf 8707908114877520871436) (lf 2483200005) (lf 2483200005)) (lf 516143) (lf 8121032761) (lf 1116985074618007576)) (node (node (lf 12013707411) (lf 134151828045866) (lf 12013707411) (lf 12013707411)) (lf 117661905731730) (lf 3195173) (lf 92364077367336)) (node (node (lf 57728185999399) (lf 909834882237677636) (lf 57728185999399) (lf 57728185999399)) (lf 16443580645) (lf 3244397) (lf 1116994970222854202)) (node (lf 12013838485) (lf 7584211023) (lf 13086851136) (lf 101164197019656))) (node (node (node (lf 4764803079) (lf 9932767252) (lf 4764803079) (lf 4764803079)) (lf 11953940561512599404548) (lf 16846332141) (lf 131948912050200)) (node (node (lf 1677893641) (lf 127555697705016) (lf 1677893641) (lf 1677893641)) (lf 14430126278) (lf 3162419) (lf 927833887450169384)) (node (lf 128105521160329) (lf 15638257863) (lf 3219847) (lf 1117024657037197376)) (node (lf 1098981675520786580) (lf 13577380161132323209296) (lf 5100503056) (lf 7453367386077380771848))) (node (node (node (lf 2885787659) (lf 8560054952304818077732) (lf 2885787659) (lf 2885787659)) (lf 15570878660) (lf 2056431) (lf 92361929850908)) (node (node (lf 778255) (lf 13556645962) (lf 778255) (lf 778255)) (lf 942181) (lf 3522881) (lf 927843783054671916)) (node (lf 33538124898317) (lf 136905372803303) (lf 136352529055768) (lf 8855401038958056620110)) (node (lf 66524816023607) (lf 16846315731) (lf 100059853537296) (lf 93467883945996))))) (node (node (node (node (node (lf 90117) (lf 8560054939110678544396) (lf 90117) (lf 90117)) (lf 66524816023593) (lf 1675405039932162148) (lf 5637767184)) (node (node (lf 13624500363) (lf 108862657576996) (lf 13624500363) (lf 13624500363)) (lf 99740291233316286277107722) (lf 8657969217) (lf 5100634140)) (node (node (lf 417827) (lf 15838576720) (lf 417827) (lf 417827)) (lf 1892581) (lf 3260741) (lf 117653516058668)) (node (lf 59926403915789) (lf 16712081641) (lf 10939367452) (lf 1117024657037197396))) (node (node (node (lf 1204363) (lf 7231970430594467725324) (lf 1204363) (lf 1204363)) (lf 137451571470506) (lf 16577880279) (lf 4295196696)) (node (node (lf 5301985295) (lf 107763280150566) (lf 5301985295) (lf 5301985295)) (lf 44535523139655) (lf 3178773) (lf 5637767196)) (node (node (lf 88859811120682653817520134) (lf 1098976173398556722) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7315726437) (lf 3318163) (lf 927837186387722286)) (node (lf 12282388627) (lf 16846250155) (lf 136352529055788) (lf 81372987424776))) (node (node (node (lf 11074084997) (lf 91269397528596) (lf 11074084997) (lf 11074084997)) (lf 565315) (lf 1121531563521933496) (lf 5637505048)) (node (node (lf 10182728842672787832836) (lf 103366038880306) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 5704933397) (lf 3162407) (lf 783718699776720936)) (node (node (lf 57728185999369) (lf 9003056050843736145988) (lf 57728185999369) (lf 57728185999369)) (lf 15906676901) (lf 3457393) (lf 5637767232)) (node (lf 16443220153) (lf 16175194319) (lf 136352529055828) (lf 129751499767816))) (node (node (node (lf 1122313) (lf 7453286327881157722132) (lf 1122313) (lf 1122313)) (lf 12027736546106338197510) (lf 2007277) (lf 6040420376)) (node (node (lf 6107144219) (lf 127555966140476) (lf 6107144219) (lf 6107144219)) (lf 5839167513) (lf 3178809) (lf 9150512894450206359592)) (node (lf 1044936279962452104) (lf 16577781927) (lf 92369915805712) (lf 117653516222540)) (node (lf 101717107957927) (lf 16175186152) (lf 92364614205456) (lf 6789068428839538032652)))) (node (node (node (node (lf 155655) (lf 108861046964236) (lf 155655) (lf 155655)) (lf 12416639145) (lf 1675405039932047444) (lf 136347495530512)) (node (node (lf 42334217707533) (lf 127554355527716) (lf 42334217707533) (lf 42334217707533)) (lf 128656485138570) (lf 3285391) (lf 131948911886364)) (node (node (lf 1466531) (lf 134154512400466) (lf 1466531) (lf 1466531)) (lf 1876131) (lf 3211591) (lf 5637767212)) (node (lf 11142328850567594852366) (lf 9150666052579048063144) (lf 136350381572124) (lf 765688908842614796))) (node (node (node (lf 1089541) (lf 8707745985290935238668) (lf 1089541) (lf 1089541)) (lf 33539064438813) (lf 16577650871) (lf 92361929850904)) (node (node (lf 1225023080250851340) (lf 129753513033766) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 15973605574) (lf 3424537) (lf 113255738097692)) (node (node (lf 8486285992611741450374) (lf 9002893914660080746552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7852630117) (lf 3342691) (lf 100060658925622)) (node (lf 12685090995) (lf 13429734148749317144652) (lf 100066497396790) (lf 8707529810309797806088))) (node (node (node (lf 13221601413) (lf 7453250299084138692628) (lf 13221601413) (lf 13221601413)) (lf 1614019) (lf 8255332411) (lf 100059853537304)) (node (node (lf 10182981046451145187332) (lf 129754318340146) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 7852433477) (lf 3260715) (lf 8855256902879259574312)) (node (node (lf 128104447402149) (lf 1099008059235991632) (lf 128104447402149) (lf 128104447402149)) (lf 7449944167) (lf 3195253) (lf 136347495530560)) (node (lf 12684927125) (lf 16040911055) (lf 4295163920) (lf 801715505831755784))) (node (node (node (lf 9740061023700435124228) (lf 7453367392674450538516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 13893165191) (lf 137455329968316) (lf 113255738097688)) (node (node (lf 10478020865789331144716) (lf 111063828348996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 189121772027928) (lf 3277117) (lf 8855401018067335692328)) (node (lf 90068884532266470469812234) (lf 66527500754985) (lf 10939367440) (lf 117653784674380)) (node (lf 1107986675685277862) (lf 7852679219) (lf 4295327760) (lf 90169349013516)))) (node (node (node (node (lf 1138821) (lf 127552744914956) (lf 1138821) (lf 1138821)) (lf 136351858475176) (lf 2040053) (lf 1117005965339246608)) (node (node (lf 9463480452) (lf 801730898994544676) (lf 9463480452) (lf 9463480452)) (lf 59928551710789) (lf 3293449) (lf 1116992771199516700)) (node (node (lf 88255274378863047984037892) (lf 8707709977384637136946) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1892515) (lf 3195211) (lf 131948912214060)) (node (lf 130853629149350) (lf 7181262891) (lf 100066497314860) (lf 5460866824533992112136))) (node (node (node (lf 1409392645) (lf 1062926485121794060) (lf 1409392645) (lf 1409392645)) (lf 532543) (lf 8121131113) (lf 92364614205464)) (node (node (lf 3422724115) (lf 107763548586026) (lf 3422724115) (lf 3422724115)) (lf 62127843418129) (lf 3359007) (lf 783718697226567720)) (node (node (lf 22542605918217) (lf 9002956965054864048184) (lf 22542605918217) (lf 22542605918217)) (lf 7852564517) (lf 3309929) (lf 1116992771199696950)) (node (lf 12685041829) (lf 16175177963) (lf 102265520865338) (lf 93467615510536))) (node (node (node (lf 1006706695) (lf 103364025614356) (lf 1006706695) (lf 1006706695)) (lf 1613893) (lf 2056379) (lf 5100797976)) (node (node (lf 5838921751) (lf 108863999754296) (lf 5838921751) (lf 5838921751)) (lf 1761367) (lf 3359023) (lf 92364614402088)) (node (lf 101716168319113) (lf 6912794663) (lf 3252619) (lf 136347495596096)) (node (lf 1098981675520901268) (lf 62129722695761) (lf 131948911722512) (lf 8707691939896383438856))) (node (node (node (lf 11342520455) (lf 93469494558756) (lf 11342520455) (lf 11342520455)) (lf 13356277897) (lf 1007727) (lf 136347495596056)) (node (node (lf 1279055281468375052) (lf 134153572876356) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 778327) (lf 3440961) (lf 100059853537324)) (node (lf 33538124898341) (lf 13282196222757368004648) (lf 13086916632) (lf 113255738146894)) (node (lf 1515577) (lf 16443662547) (lf 131948911886352) (lf 8560027917512914272268)))) (node (node (node (node (lf 1138823) (lf 8707664920497642422284) (lf 1138823) (lf 1138823)) (lf 94905178124558541550600218) (lf 16712130803) (lf 1080981565829988368)) (node (node (lf 9463480452) (lf 8707908128071660404772) (lf 9463480452) (lf 9463480452)) (lf 44535388872717) (lf 3408145) (lf 5100797980)) (node (node (lf 15369314469) (lf 909824986633027634) (lf 15369314469) (lf 15369314469)) (lf 1990851) (lf 3293523) (lf 819750795330633774)) (node (lf 11289668611578869858322) (lf 15906726059) (lf 113260637044780) (lf 7231754255613330292744))) (node (node (node (lf 4630683653) (lf 9003056020057410568204) (lf 4630683653) (lf 4630683653)) (lf 1441187619047702584) (lf 136905775554793) (lf 100059182366744)) (node (node (lf 14161191059) (lf 7453367404769078444074) (lf 14161191059) (lf 14161191059)) (lf 1089988771729391762) (lf 3227941) (lf 92364614238248)) (node (node (lf 57727112241161) (lf 8707773037675025088580) (lf 57727112241161) (lf 57727112241161)) (lf 15638241477) (lf 3260781) (lf 1080966172667183162)) (node (lf 16443138213) (lf 7584210991) (lf 113260637044800) (lf 103363220307976))) (node (node (node (lf 4765048839) (lf 127553281785876) (lf 4765048839) (lf 4765048839)) (lf 11953940565910645915652) (lf 2056437) (lf 136347495432216)) (node (node (lf 3825410069) (lf 129754720993336) (lf 3825410069) (lf 3825410069)) (lf 16510542034) (lf 3227955) (lf 92364614500392)) (node (lf 828755251310133384) (lf 15638257831) (lf 3416479) (lf 113255335444556)) (node (lf 1499191) (lf 132507192107241) (lf 136347495137296) (lf 8707745983091911983112))) (node (node (node (lf 5033271307) (lf 97867541135396) (lf 5033271307) (lf 5033271307)) (lf 13289160840) (lf 2023663) (lf 92364077334556)) (node (node (lf 10551960982613441822734) (lf 127556905664586) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 876647) (lf 3547567) (lf 1116994970222805036)) (node (lf 59927477723179) (lf 16175145191) (lf 92369915805724) (lf 1117005965339344974)) (node (lf 31339772715033) (lf 16846315699) (lf 1116992771199516688) (lf 6567806579146423091212))))) (node (node (node (node (node (lf 155653) (lf 101164465455116) (lf 155653) (lf 155653)) (lf 66524816023577) (lf 1675405039932162132) (lf 117653516156944)) (node (node (lf 15944059559947) (lf 111061680865316) (lf 15944059559947) (lf 15944059559947)) (lf 128656686538946) (lf 3162371) (lf 113254932512796)) (node (node (lf 1351843) (lf 16375513168) (lf 1351843) (lf 1351843)) (lf 1925349) (lf 3293509) (lf 131948912050220)) (node (lf 59927477723149) (lf 136905372803241) (lf 113260637044764) (lf 1080981565830021206))) (node (node (node (lf 1335435) (lf 7748479264659274694668) (lf 1335435) (lf 1335435)) (lf 1548349) (lf 16577880247) (lf 5100503064)) (node (node (lf 44531361898509) (lf 108862791794726) (lf 44531361898509) (lf 44531361898509)) (lf 100949364644900102929465358) (lf 3277077) (lf 117653516156956)) (node (node (lf 100617059377319) (lf 7453367412465659838520) (lf 100617059377319) (lf 100617059377319)) (lf 7852597349) (lf 3514795) (lf 963865983540953134)) (node (lf 16308953267) (lf 15772246187) (lf 837765199141748782) (lf 6567707497755597504520))) (node (node (node (lf 13221568645) (lf 93468420816916) (lf 13221568645) (lf 13221568645)) (lf 581699) (lf 136905708437688) (lf 131948911886360)) (node (node (lf 10182981046451145187346) (lf 107764085456946) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 64327135158341) (lf 3375401) (lf 819747495453573160)) (node (node (lf 10920940896786378440712) (lf 9003074065242245660740) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 16443547845) (lf 3482023) (lf 117653516156992)) (node (lf 12416491669) (lf 16175194287) (lf 1117010368419266646) (lf 134149546344456))) (node (node (node (lf 13745036271623) (lf 801722102901522452) (lf 13745036271623) (lf 13745036271623)) (lf 12027736550504384708614) (lf 16443613373) (lf 131948912148504)) (node (node (lf 6107389979) (lf 129754989428796) (lf 6107389979) (lf 6107389979)) (lf 8120885273) (lf 3309881) (lf 963862685006069800)) (node (lf 1400875) (lf 15503777959) (lf 10939105296) (lf 6040485964)) (node (lf 135802102669491) (lf 16175169768) (lf 1080956277062172688) (lf 6936642381429482881036)))) (node (node (node (node (lf 155659) (lf 111060070252556) (lf 155659) (lf 155659)) (lf 16711622839) (lf 16712114419) (lf 113255335444496)) (node (node (lf 42334217805837) (lf 129753378816036) (lf 42334217805837) (lf 42334217805837)) (lf 44535388921925) (lf 3178761) (lf 136347495268380)) (node (node (lf 1351717) (lf 129757942218856) (lf 1351717) (lf 1351717)) (lf 1925351) (lf 3260743) (lf 117653516156972)) (node (lf 11142328850567594819598) (lf 1925227) (lf 92369915838504) (lf 765693306889125908))) (node (node (node (lf 1409359877) (lf 9002893890470824935436) (lf 1409359877) (lf 1409359877)) (lf 35738221912093) (lf 9150697582724241866934) (lf 819747494782369816)) (node (node (lf 1225023080250851336) (lf 134151559610406) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 62127843434573) (lf 3391773) (lf 131948912214044)) (node (node (lf 8486322021408760414342) (lf 909828285167910968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7315693637) (lf 3178857) (lf 100061195796534)) (node (lf 12416606373) (lf 13429734148749317144620) (lf 102265520652346) (lf 90169080578056))) (node (node (node (lf 11074183301) (lf 8560054943508725055508) (lf 11074183301) (lf 11074183301)) (lf 1630403) (lf 8255135803) (lf 100060658843672)) (node (node (lf 10000416900) (lf 134152364916786) (lf 10000416900) (lf 10000416900)) (lf 5704818709) (lf 3326251) (lf 9150404808059149271080)) (node (node (lf 101716168335497) (lf 9003074085033454960744) (lf 101716168335497) (lf 101716168335497)) (lf 7986815079) (lf 3277173) (lf 113255738097728)) (node (lf 16443220133) (lf 16040911023) (lf 5100470288) (lf 7748434226463977652232))) (node (node (node (lf 9740061028098481635332) (lf 7748515297854340235284) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 15503909063) (lf 1056891) (lf 1080977167783411736)) (node (node (lf 1279038238836817932) (lf 13153992772) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 189124053729304) (lf 3350935) (lf 9150548923247225389096)) (node (lf 837765199679471754) (lf 66528037642281) (lf 10939105304) (lf 1080981565829988428)) (node (lf 135252279746738) (lf 7718199347) (lf 5100634128) (lf 6789140486433576091660)))) (node (node (node (node (lf 1204357) (lf 129751768203276) (lf 1204357) (lf 1204357)) (lf 33539064487979) (lf 16712114405) (lf 131948912214032)) (node (node (lf 9463480452) (lf 8560172045895129923620) (lf 9463480452) (lf 9463480452)) (lf 42336231399437) (lf 3326217) (lf 102259682131996)) (node (node (lf 10773348921001831055364) (lf 882803388868755506) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1990891) (lf 3490127) (lf 117653784674348)) (node (lf 15973343402) (lf 16040960235) (lf 102265520603180) (lf 76974940848136))) (node (node (node (lf 2483134469) (lf 1098955282677628940) (lf 2483134469) (lf 2483134469)) (lf 516155) (lf 66528306077753) (lf 963862685005709336)) (node (node (lf 5570207763) (lf 11409162282) (lf 5570207763) (lf 5570207763)) (lf 102158438002440724053245970) (lf 3490079) (lf 819747494782402600)) (node (node (lf 57727112241189) (lf 8707908139066776682552) (lf 57727112241189) (lf 57727112241189)) (lf 6778560549) (lf 3342697) (lf 102259682181178)) (node (lf 12685041813) (lf 16175177957) (lf 1116994973108994106) (lf 7231889363602151653384))) (node (node (node (lf 1543577607) (lf 107762072190996) (lf 1543577607) (lf 1543577607)) (lf 11953940565911115702338) (lf 16846315707) (lf 5637668888)) (node (node (lf 13745439023113) (lf 111063023042616) (lf 13745439023113) (lf 13745439023113)) (lf 5839151175) (lf 3408175) (lf 1080956277062369320)) (node (lf 128105521160357) (lf 16040927463) (lf 3449251) (lf 117653784674368)) (node (lf 1098979476094877844) (lf 70926084186193) (lf 136347495104528) (lf 7231970428395444469768))) (node (node (node (lf 11342520453) (lf 6936741473815424745508) (lf 11342520453) (lf 11342520453)) (lf 15637995657) (lf 115457138689183988937637950) (lf 117653784674328)) (node (node (lf 221199) (lf 13288210502) (lf 221199) (lf 221199)) (lf 778319) (lf 3473729) (lf 1116992771199516716)) (node (lf 24741897609229) (lf 13282196226605860044840) (lf 117658683621400) (lf 1080977167783460942)) (node (lf 35737953558569) (lf 16577880275) (lf 136347495268368) (lf 6272640659568023879692)))) (node (node (node (node (lf 1204359) (lf 7231952416195958210572) (lf 1204359) (lf 1204359)) (lf 138001394393259) (lf 16712130791) (lf 1117024657037197328)) (node (node (lf 1155204) (lf 93469628776486) (lf 1155204) (lf 1155204)) (lf 59928820162573) (lf 3457297) (lf 113254932676636)) (node (node (lf 1026913085091496068) (lf 9002920932959310135346) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1990819) (lf 3211609) (lf 95663149285422)) (node (lf 11289920813158002606098) (lf 16040943819) (lf 117658683621420) (lf 7453115184498247565320))) (node (node (node (lf 4630814725) (lf 9003074034455920082956) (lf 4630814725) (lf 4630814725)) (lf 11806492703664705601592) (lf 136905775456441) (lf 4295327768)) (node (node (lf 14161436819) (lf 1062942977796210730) (lf 14161436819) (lf 14161436819)) (lf 133055068520594) (lf 3260709) (lf 963862685005742120)) (node (node (lf 31338833158153) (lf 1062957271447371844) (lf 31338833158153) (lf 31338833158153)) (lf 15638241445) (lf 3309933) (lf 963872580879171642)) (node (lf 16443138197) (lf 7449731119) (lf 113260637044812) (lf 107761266884616))) (node (node (node (lf 11208302727) (lf 129752305074196) (lf 11208302727) (lf 11208302727)) (lf 97926681115943859833552900) (lf 2056429) (lf 113254932774936)) (node (node (lf 3825410057) (lf 134152767569976) (lf 3825410057) (lf 3825410057)) (lf 16510542022) (lf 3277107) (lf 963862685006004264)) (node (lf 1044936279962468516) (lf 16040911047) (lf 3383707) (lf 963883575726948428)) (node (lf 31339772796967) (lf 132507124990184) (lf 92361929850896) (lf 8707773004689676255240))) (node (node (node (lf 5033517067) (lf 101166076067876) (lf 5033517067) (lf 5033517067)) (lf 15570878600) (lf 16779231470) (lf 1080956277062172700)) (node (node (lf 303139) (lf 129755928952906) (lf 303139) (lf 303139)) (lf 942183) (lf 3178821) (lf 5100797996)) (node (lf 59926403964941) (lf 16712016103) (lf 10939105308) (lf 9150666037728258162766)) (node (lf 66524279136297) (lf 16309182643) (lf 102259682131984) (lf 6936741460621285212172))))) (node (node (node (node (node (lf 286725) (lf 103363488743436) (lf 286725) (lf 286725)) (lf 66524279021593) (lf 13724918087124272316500) (lf 6040420368)) (node (node (lf 24740957921293) (lf 11006509092) (lf 24740957921293) (lf 24740957921293)) (lf 113263322349706) (lf 3187075) (lf 5637505052)) (node (node (lf 1368227) (lf 127557442535506) (lf 1368227) (lf 1368227)) (lf 1990885) (lf 3342661) (lf 136347495432236)) (node (lf 11068532865973856059404) (lf 16175145129) (lf 10939482140) (lf 9127321608))) (node (node (node (lf 1335443) (lf 7453367388276404027404) (lf 1335443) (lf 1335443)) (lf 35738222026797) (lf 16577781975) (lf 5637373976)) (node (node (lf 44531361882121) (lf 11140726822) (lf 44531361882121) (lf 44531361882121)) (lf 13893189830) (lf 3293461) (lf 131948912148508)) (node (node (lf 100617059360903) (lf 882806687403638840) (lf 100617059360903) (lf 100617059360903)) (lf 7047258181) (lf 3162467) (lf 95663552102446)) (node (lf 16308986035) (lf 1941613) (lf 95668450885678) (lf 6936642379230459625480))) (node (node (node (lf 10000375941) (lf 6567806583544469602324) (lf 10000375941) (lf 10000375941)) (lf 614467) (lf 136905708339384) (lf 136347495268376)) (node (node (lf 10182981044251920580612) (lf 11946033202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 46734814781461) (lf 3162411) (lf 819747496258879528)) (node (node (lf 101716168335525) (lf 1044946171204337738) (lf 101716168335525) (lf 101716168335525)) (lf 16443547813) (lf 3539313) (lf 6040420416)) (node (lf 16443187365) (lf 16040943823) (lf 2952986640) (lf 6936777487219280986120))) (node (node (node (lf 22541666230281) (lf 8560090972305744085012) (lf 22541666230281) (lf 22541666230281)) (lf 14430101703) (lf 2007229) (lf 136347495530520)) (node (node (lf 15944730714125) (lf 134153036005436) (lf 15944730714125) (lf 15944730714125)) (lf 8120868889) (lf 3391803) (lf 1080956277062533160)) (node (lf 32438747504683) (lf 1908841) (lf 102265520603152) (lf 131948912214092)) (node (lf 135802102669479) (lf 1990771) (lf 1116985074618007568) (lf 8559955859918876213260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9395896332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 136901614297257) (lf 2007283) (lf 963883575726948368)) (node (node (lf 81000834017446539126980612) (lf 134151425392676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 59928820162635) (lf 3211529) (lf 95663149137948)) (node (node (lf 10773096719422698307588) (lf 134155988795496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1990887) (lf 3293511) (lf 131948912148524)) (node (lf 131403384971431) (lf 7315742795) (lf 837761900606865448) (lf 655423))) (node (node (node (lf 2483101701) (lf 909804095912099852) (lf 2483101701) (lf 2483101701)) (lf 1423171021246398492) (lf 2039929) (lf 92363272028184)) (node (node (lf 1225023080250834952) (lf 101166478721066) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 44535523155985) (lf 3473693) (lf 136347495596060)) (node (node (lf 1384489) (lf 945857082321141816) (lf 1384489) (lf 1384489)) (lf 7315693605) (lf 3211625) (lf 1116992771199598646)) (node (lf 12416606357) (lf 110016382146554406048989228) (lf 102265520750650) (lf 738665111048454152))) (node (node (node (lf 13221666949) (lf 97866467393556) (lf 13221666949) (lf 13221666949)) (lf 1663171) (lf 2056435) (lf 100061195714584)) (node (node (lf 3691192343) (lf 103366441533496) (lf 3691192343) (lf 3691192343)) (lf 7852433429) (lf 3375405) (lf 8855274917277769089064)) (node (lf 128105521160359) (lf 7047274567) (lf 3309941) (lf 117653516222528)) (node (lf 16443023509) (lf 16040714415) (lf 113254932348944) (lf 8707664918298619166728))) (node (node (node (lf 9740061028098951421958) (lf 8560199058696801173524) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 8486466157489704943750) (lf 1056879) (lf 6040485912)) (node (node (lf 1279055281468424212) (lf 127556503011396) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 12765696389844703002650) (lf 3375425) (lf 9150666016837537234984)) (node (lf 1053937981793255562) (lf 13282196226605860044900) (lf 13086588952) (lf 1117010363385823308)) (node (lf 135252279746726) (lf 16577896691) (lf 5637505040) (lf 6936714439023520940044)))) (node (node (node (node (lf 1335429) (lf 134149814779916) (lf 1335429) (lf 1335429)) (lf 67624059232307) (lf 2007269) (lf 136347495596048)) (node (node (lf 9463480452) (lf 8707745998485074772004) (lf 9463480452) (lf 9463480452)) (lf 59928551710733) (lf 3293453) (lf 927843783054671900)) (node (node (lf 10773348923200854310916) (lf 8707746006181656166450) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1925315) (lf 3162451) (lf 1080981565829988396)) (node (lf 15973343398) (lf 16846266603) (lf 10939269164) (lf 6567671468958578475016))) (node (node (node (lf 4630618117) (lf 8560235083095773691916) (lf 4630618117) (lf 4630618117)) (lf 516151) (lf 8121131065) (lf 1080956277062172696)) (node (node (lf 5570453523) (lf 129753781469226) (lf 5570453523) (lf 5570453523)) (lf 133055269986498) (lf 3178789) (lf 92363272060968)) (node (node (lf 31338833174537) (lf 9003074058645175894072) (lf 31338833174537) (lf 31338833174537)) (lf 15906709733) (lf 3178861) (lf 927843783054721082)) (node (lf 16443220147) (lf 131957302051044) (lf 10939367488) (lf 8707628889501600137224))) (node (node (node (lf 2617319431) (lf 111060607123476) (lf 2617319431) (lf 2617319431)) (lf 11953868503918561476612) (lf 16846250171) (lf 117653516058648)) (node (node (lf 31337759285257) (lf 12348686392) (lf 31337759285257) (lf 31337759285257)) (lf 135804116164807) (lf 3506479) (lf 1116985074618204200)) (node (lf 128104447385737) (lf 16577798375) (lf 3187075) (lf 1117010363385823296)) (node (lf 1098981675118133396) (lf 13577380161132323242064) (lf 2953019408) (lf 8707709954294892953608))) (node (node (node (lf 92368171745412) (lf 765702101975515172) (lf 92368171745412) (lf 92368171745412)) (lf 15637979273) (lf 2056439) (lf 1117024657037197336)) (node (node (lf 778267) (lf 129755660517446) (lf 778267) (lf 778267)) (lf 843877) (lf 3506497) (lf 102259682132012)) (node (lf 59926403964965) (lf 13282196226605860028456) (lf 117660831105048) (lf 963883575995449422)) (node (lf 35737953558553) (lf 16577880243) (lf 95663149137936) (lf 91268860657676)))) (node (node (node (node (lf 1335431) (lf 7453313345080875483148) (lf 1335431) (lf 1335431)) (lf 1126003273486450858) (lf 16712130775) (lf 2953019416)) (node (node (lf 3154255887) (lf 97867675353126) (lf 3154255887) (lf 3154255887)) (lf 59928551661581) (lf 3490065) (lf 136347495432220)) (node (node (lf 1368103) (lf 945853783786258482) (lf 1368103) (lf 1368103)) (lf 8929278100447367282850) (lf 3277145) (lf 95663149383726)) (node (lf 11289920815357025861650) (lf 16040943787) (lf 10939482156) (lf 8559919828922833928200))) (node (node (node (lf 9463472261) (lf 90169885884436) (lf 9463472261) (lf 9463472261)) (lf 1441222253865320508) (lf 136905641238713) (lf 5100634136)) (node (node (lf 1220629) (lf 8707908131370195288106) (lf 1220629) (lf 1220629)) (lf 5704933445) (lf 3309861) (lf 1080956277062205480)) (node (node (lf 57728185999397) (lf 1098986069003206724) (lf 57728185999397) (lf 57728185999397)) (lf 16443613413) (lf 3342701) (lf 1116994970223067194)) (node (lf 12685090981) (lf 16175194347) (lf 10939433036) (lf 9127460872))) (node (node (node (lf 13355786375) (lf 134150351650836) (lf 13355786375) (lf 13355786375)) (lf 125357547602052) (lf 16846266557) (lf 5637767192)) (node (node (lf 10330428896601853558792) (lf 107764756545596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 135254360342726) (lf 3309875) (lf 1080956277062467624)) (node (lf 1044928033423917192) (lf 16040911015) (lf 3408255) (lf 113255738097740)) (node (lf 30239992635415) (lf 132507124990184) (lf 92364077334544) (lf 9003074032256896827400))) (node (node (node (lf 11476770955) (lf 103365099356196) (lf 11476770955) (lf 11476770955)) (lf 15570862216) (lf 8658034801) (lf 1116985074618007580)) (node (node (lf 319523) (lf 14093533264) (lf 319523) (lf 319523)) (lf 942187) (lf 3195205) (lf 113254932676652)) (node (lf 33538124849165) (lf 16175145189) (lf 102265520603164) (lf 117653784674388)) (node (lf 66524279136281) (lf 2007157) (lf 5100797968) (lf 7453250294686092181516))))))
set_option maxRecDepth 524288 in
private def p14957 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27a6072844d0435277609980a89327264c07849c986b604aa4e3c0e3018203ba4dec267055611ec16e49a9890608fa294c49f09ed0f6629483d89337276420549998102026a4c6c2991011151e236823e89f313e42a34973859623424b3c20104751f961e781948d8b1b143f247bd8f7a0b2c3e244a1815a12841ec495f8a32140a266c13b111512ce26684b286b30d644a9c3370715194605583d7094312842a3462d87860aaa2afc01b00ed157619889dc87bb0f0c1ee455b84ce0b722acc8810662223a2abc7950f8605f43d9433f867e26622a6c32512cd151608389c88a8700b44cd45418666102212fc29f1351093e127825e8a5706044e34525847226f2291c62d0ca11456121895e89f700e44b9411581fa0452132c03b1319066e081819a821f03f40874241846609020c5c239031505ae080816a82d304040b44123848a099207fc0ff0245063611c818c8503091c140411181fa044208bc0fd022d067e081819e847b08cc11e423b846608ea12cc24304b10ad601d895284ab090c12a425d84860972124c2490569098e1228262854b0bd415244f989f613e2250c4fb094103ee29280fa8963149425844ed8a4a145224fc525093d130627684c0893313b424c449589da125224bc523092d146e291851a8a5315142a144d18a8a1342290c55b0a41139e2ad84e6890b1574242451f8a82153228ec5410a3d13ae2a084ea8a2f156428e400f8aae003a25ac5570a2d11d62af8474860314a418044b38a560c0207dc4b501f5121625980fa801f1214007498381fa0cac4c14235809e279a10cc2350431086e11a821a85df0bc41774283848e0a0a397c1490e5d272e08389ca92ab092c4aa49d184962742010c251004126ae1c989aa927b093c49e4977848625da4bcc32f12f1263e11a898e931309144c4416d821205b20b7c10902dd279e125825e850f093c1434285849e0a1215bc251056d04b6083812c8253041c0944171821205c215cc251057106a608581a884df09341374289849e0a22145c24f05150af612882bc93a709344e949bb821226ea2aac04f117512ae2aa84aa93cb00ec12d49e39346096a4b4c969033927864ec840693bf0f141ef49dd880e276e12d89d98a0a153a4ebc0b30d99131625684c493ab129c2a749d380c20d94137425b8486096a436c62f07b91b1616082cf059621b215dc2510575192e11480e101dd087e229821e8c5f0f041df831e8c5b192c362862f03f218b2362c20503fe1b12325c20703fa080c32549a186b60e2a485c05d104b010403b46fb86922682366c2430076031c4d1825a85770ff415d46518d9a194234cc6fb0d3e1a64113868c9047109c16e47e591e6217c163890a857702f415d4739904a1f9416388228df71ce438382290df51cbe021805d00ed133627684cc8d9b1cbc10081f70d991cbe36b81fb0e5d2746028825e8ca3194431c81f50cb5008605d82bc803300640108076939327244e549cf808203344e6c01d00ed272e02e812c93930d8c1af847c833b040c0ce4739845608b439c49c7830a1faa4e2c4530441270e12882ba93830d0c04e49bf869e01641b9806d0a66124e2918492937b027c0c649bb874a020c0b849b98ff2201c0bd8814936f0c9c1b949b583260f361e683c9063d095e12182569367040403c816a936318a42ea80870c8d1f8e06e80d90fc526be3dc80a7100926b642880d90f7126a601b89a89357040403e816a93530cb412e45058a4614124d3c971018d129e29184a6934b081c20349a38a0e12a627684a89343014404e493986ca24e24cfc3bb0472027c0c5499d86560ec221ec43d08f9266e06c82cf018d13662ab84d89333103418f41e1846e0782247c48f09fd265e19e809c92bf00c412c4949867a012404e493d81020a1a269c4ef095b157426944518ab612b2227c451089e0c7a08ec887114e04cc3df409d820a047204cc09900260272095c107025524e6083895e905f240c14988f8905320bc49e8829127120be4178295052620ca417c949053e20ba4cac339087e0e2a4c9c0f5015520a614b82931051264619b8399076d263e22680e50431149e18085270761263616880b30191262e10081fb0e550456194811493130d4c02d826480d7044c03589878972123e2ac848e930b0f141f049838302045a4c0c0fd022925fe29c84ba92fb050408945278a6e155c293497981fa00d44bc497b872205f41d745538a0214e62a985388917122c2a6840892f3060c08b4511885607b227ec5110aae13f24bbc33100760b4412e4975859202d406449738666045a4b8c4bd094b1504252443b887611f24b7c3c5032d01fe03f809292db093c1d28083051125ae06e84370ba9115e22b821e92c70bec1b84007800e00144b1496989b2155c2a44965879e0aa24b1c3eb0339143e291850e898f259426345098aae1442243c4870a1122ee12589628a27155c263450b8a16144a297c391071e22ea28cc48b0a311226244852e92cf0dcc17e840089bb122c26e450b8912142a4b2c5570a6d258e1a2825e8987155c26149618986155c27144c989b6154c264449d8a8a12724afc061025908fe119823e92bb021c054495b8ff2060c45b49598fd622340be887292af060c40b411381fa044a4aac04b04bd254e12182cd04ad25460c2817b0ff1253e0bd818110e5) (q (ReplayFast.packedGroup 6 0x22dc55d494f851e0a6447548b7929e22dc0b9888c916322c40be88e492a305e44a888b6957722c4472817710fd1bd637a863c8c431bd455d8646844708c411145f98c4217e256cc229045a1bda39ac22b0e69188610286208d270cdc1db411b82360eda300c48304810fee19a83fa83f307e4102864c87af120c1eb40b9817203322fdc03514b917e634981f70c5106a60d481d68bab0a54496405b80b603fa05ec0bd057917262ea85c9040a07fc2fc45d58c0217540fb85fa94af295c0364ad7802e009404a46218c4607e43104ad5890608f2569c48104792b4605d80cc86bb0d74137406b805e01aa39fc0e301c21cfa567c39d05112b361cf816e9597008c0664a8d951a09e2290c413088911d6290847495530e541db422187962aa20d3c1a7044129ce17387188deb29cc37a4ac98712111a2b7c56d0ade0c7a2d1c5a10b460c7a177c1a503d9039622680e505dd03ce06080f2824b04940ae4ac780be0a9a54bc34f14b9097601e825c92ff00bc54b453592fe14d2562c03d13010fee01e83fb155d2b0e1718716951f11e45474659840e1962365c6370daa07dc365406180c204aa560c47b088d2afe02e81f0854b0a5c1524abd85ca262255dc1f90c7529961f580b314c92ae61b685f4956f11ec2204ab587d615724d3c3eb0166067a064c37104b10036064800d012112ee01a89a689670a3c25d4247848e12ca069c2f301a5044e01a811294030c9c5004975865625d251cc0391471286e50d890c95670b2c4f84a7b806a29ea558c03913012a6601b8a9895130cb454449b382f626ca557c335155d25f6017897c84bf090c12f44fb81fa13ea2bbc0430aed2abe01e82588a2b0c9c28a49f18662096a0b6c9f102d92ab621582dc95570d541ab847c9443050c510457782ae265a2bac5750aee0c7a554c3c7063d2a9e25a8248954b0b5405b49b7941626da089c183022525a605983eb12d2294a287c50f097d2a8e0a480430139291605a8a4495430b242034a238072031a280c5010a720eaa500c03d1401274602b8a2289ff0d244e842638546098a1b7c36f09fd25f6194897c953f0e6c0b8436f89120dba131c05b06a6098a54ec0c7094a140c12b4a9b868208d254cc29504b927f6074862693ab031c4ea84088147028c4fe45178a2e13fa267c0a3077a133a1ecc48307720ac412083d909e92a5e52b80708917122c28149c5846227121b8ca0b06e1290e21c813906e528fe1928a428a37129c28d8a3e83c70d6c0f144bb80f60e3c25d4a9582fe045a549c39b076d2a061cc828894f30e941454113864629e44fc811294b7050452d4975950203a42a784a712e9078e0f1812c95230d3c1b949a7934e25e2547c41708d52a36137805f04fd287e01e8a1e95170cd401e8116948f0cd401e8a4695130a4c1c783b0950f00340cf4a65833a299426f4a8585fa067251fca3f018d29161618a4495070054011809495030b2453fc3e908112806500811494fb06c40ae4a7b8306044a4bfc4c102210ebe4bf83ae94f30d3c1e983708a17142c140410f930e043a53bc3f31385289606e8a2494eb03745354a67807a299a259c393096626aa539c1ff040a1bca538c49314d529be181830d076d29b616889d694d701640364a698072035c09e8a2294cf28044c04a658a0a096a4fdc329027e27ea531c01113cd29863338a5f8e6607dc0ff874a94a70c9452945198a32143252ec32913f727ec08a4a5b805e045252cc98700d9295e4c381128b970c9421989be8b9317240fc85ca94ab03640364a39816628e2529c3eb14852946246806c949f0e0c22044bb896e12fc25d8509092e14e4140808f05620eba526ca0501dd292e06e806c94930cec11a4a479402045a522c0db018d290e21982cf080d29061a28954947f0b9412449a58676255237ac70703ee1bd20fec3eb016607f40ce84df09b2129c2a489a5018d07f60fd81fd147b031c4ea8406936708541c889b294770d045154a39818e25c408a4a37869e28d602c812287db00e40638971130102de1f680b7049128ce08b8a31880e28be28f84bc945b0d14515c04513cd28a61f58406944f0fcc01043fb93de044a0c9c109020e064a1fbc3fb07ed043e01c810e944b00bc09e8333144701b44c38980891f123c12b45298a520902510c13d1115287e19a825a943b223409f890c90d31ee446c814110f91f4e3e980d910d1286e4098183111524de402818310f924d649b8935086e253249bc433087224da4abc88f12ae244250cc0110137006c04d4a09878628221e7c3cf0555285e43f880702ea22c24f4c22702ce27a250ac27304e2058a4c9c21b09ce13c2268c39b02dd133e269818a830f059c1138187099e134425684f5031611bc11f44e1870e0f9220cc0870fd5078624f84b11325034e069841901f613840f04127824e065a509c03f0125284602b80fe941f0f3c0cb4a0d874605c2023c04700fd282e24484fe905f20bc4764a0984d60aaa076c0c101d9281e11f80f1140b12c427b4a03814202aa500c9ef04b514fe4818181110d126624c853e93ff108c23e43f787ee11f24fec3bd031527ee1b989f9891212e2328c09f077619424fbc0e1045203c24fac09f015527ce0b3821a87bb0e1c1ee49f18322065c1e4817093df130428349ed808e02524f5c23f0a5202aa400c1831001) (ReplayFast.packedGroup 6 0xacc15685e088230b343af435f86be256c44b8323112910362068411063d1e1649482c112551dfe14d803704b11dee1988a6c8eef0fac0cf476f88f60f8a28dc2c30a3505ae10a8a8702d51d7e19a8a668a23018449c87e50a22274a1aec3c306b9153620f84468a5b241416588ec8a570fac296450d93c6031225dc22512a226e225cc52b111a05fc40a442b885607c225ac911102e05f445c4401838e06ec288434786a2290a190c05706410086010829f053a2452190c137149509261a3809c804312d425d829d10ca08d42aa8a4906420c1c49189210042247c091c2d5069e10cc16083e90492002c091850d0a3e100225ac29d097612d44328919046a155413983070692248c3e58893028210cc49d84bd0972147c244854d0582008448f44b5924209c448c424987d20cac16a8433049212d42a4840089770a5c27f875f09760054058802313ce0c141a280d90ede21d4145891c8edf0a2c44844bb8eee1d7c27f829d0ede224c48f80d9016a12ea3b7c76f05791dde3b782c3057a0a7448f477394e212fa3b7c30713ce004c18a829d052e0a2c48d475f853a1d7c3e584ff053a09dc0228893124222ec197892312f210cc25e851f08151d7e3af804511760b3c491475f8ebe22ec00a82c30f9a1dae1f982bc8ebf0b3c3e840e781ce02a2328c0890ca1131e0bd83b1098e26aa27cc2b109f11d660468a068eab0fa405a8a3c8e9b0ccc54a41a5884a06940f84455845226a40708992834f11540d3473d826204cc3dc471595de228237ac41308911ac6210844687170cbc1c545b98d6220f44168299106916de479881705362412014c5b90b6e00a2358c6b105360a7c4a546b1928a0a7449f46ab87320a2a2eac5d5103a2084146881e8bab175449382911249175614d85d48c43188437a4677865a0c9c198894c8cb3080c32c44b38cee08043ac438b806a060c25942f587160bd43b782e30ccd0bd617082f48717197c3b182e50ed10c36186830507150a0615182808ceb10840f641a3834607a2048c03301d202421d7c32f075e24ea335c391076114b61a881dd02720dcc29684c309b203fc005819c8cc301344cb461985aa28da140c28d05022aba308c2c51532276453f455b8c5e0f8a238c03f14650bd61738660857309e4515827c847b099c15540f988f6156a07bca05047903b656c831e817702ec0768b0505b6107c13382f505e21dea076c2f505e203dc23882f30eee1d543bf86b10c321dac33a82b301121e1407683c308a20aa4278842304461c54581873c81770bc417980f90efe0ae43588015004602ec30c8675012a1dac06080890f1103e617882f5160a099c3b9874d01ee03e423886ab0c221d7c335808901da12bc228849d09e202a406e8240960b0bd417882dd00e211ec155877b8ee61dec173866a896712cc4bc4acb80262b2a298c51d0a6129e616880c49467020401443ad86560eb2506c42108f9108e0418a78843b087450643f9866628ca1f8c3f907ea11f216fc42308fa0fe416f43ef87e20fbc23e4b03844e08fa1dec3bd02421492580c45109e208ea57fc41d08360c7a57ec0a109060ee415884a095ef107c2204af180ce14a629480ac95d70df4575426d88ee110420882dd04da113a575c381089d2b66012828a83ab10342204071883e0b72037c071000201ba065c0cb03aa04fc09c88708327064c014819780ba065a559c529015520a601c8981018725c406140cb91b220a443e40c5819600140624a7b866e0c341cb843d0715291e0c7812a92eb0b445234969806625d24adc33515d5088e229822285df1094177495980622aca49dc32f14f522fe21581ee80c30d94030451b816a146a44dc2010df907564548131111507460e8846503a920a609a88a08fdb236c468880510fa0cb43f689ef12f1209e41487fd8ffa0a6414e828f104d21de578889b10ee1d2a44dc203040e194a3f6c259155e00dc3f64899886e10e448748778402199a43ac2cf097520e602189c09067256457b895b02ea20523f8c7f110ee20cc0ba889889fb13f416582cd10bd1fbe42e890d119625a448847e98fd21fba418c6fd15b21a0a415c89b117e20e23fec7fd05220a6c49d47fd90560a3441847e9830a05ec0c087e88fdf21d43f781770ff921d60c1887495f7221c52388ec825701740954ae18e8608b435149db866200ec16889db081522f64438901026a229a43bc7f111790f5e1eb860090032b8436a413b8f72236409d88a08fe31fc40bb88008fe31fc40be88768d8f18c436881f70d8d2be635b862b040a1b0257bc95902ee256a57acaf5121921d60be818510e92bd63e18141111913e64d483d789f20f5a4cdc99b04b12bce1a08aa895e318c437082050da12bbe09e87b0858f02d416386cc95172a2c4f78aae956b00c455a4987805e01a44c3811695db0ccc4884aeb865a0c9c44d435f86520cbc19a894082570d7c0954ae992220b4442e4ae7826a29722acc55906660cd447944fd91e60b3c42a44cd899a1f0427e87ac899b2b9c266887095cf050409988a895cb1f0409f87ac89fb050409a87b0850313f41404ae3920605dc45a4ae18d9e08a433e447988f211ac547840f0c5d2b7e2098440917f05d445f4add88f61482452c03b05a215721fec05900ae229205ec3fd01792b6e19789809577221c0c1880e916f))) (q (q (ReplayFast.packedGroup 6 0x2a720c5c0db0d9902de16a818b0a3202da0c6c03b0a19062e16a8988830f00d41fc416786a60cd44f7825c821700e457340d58662278412e40bb862a0c1c1db409386820eda013c47b07960f1c00c8444804b004c2af401f82aa1bea00bc025004e04bc2c8801f020a041c08480170b8a15f4085857e804b009c0f58225020a009408380170b8a024c05d80e1107a159c2ca881f01aa10643fb849d026215d205dc027025e164400f8105020e042400b85c5017615942b3810b82ce2274439813300ee1eca05dc5c50176127c01280170126009c2c88105020e042404f80d50ae620d43f589dd0fed03562c8809f004a005c0498027020a041c2ca881f0832257409987f68177009400b8093004e07ac1128591020a041c27b80bb013e035420c808703161fdc2d68131047503560f582250b2e259c2b740bb89ee13a40f582250b2215942b480d50acd009e0f582250b22009c2e285690ace15842b280e1017613a427b80d58a8e27ca05dc4b1004e07ac2b085c50ace038411280f1004e15942b0808d0ad5009e2c8809f0512009c0f58225004a005c2e28093021602ec2be857f02ce035411f84ef095a267c2c485830116061c1d383dc81ab120c24085890b1608441c286f481770a240f585c5004a005c049810b0b22027c112831d06160c6418980bb0b2a038406a84d709d213dc11f823b08da11bc2408219031a168c0ee820f0b2503562e2859501c220d425881eb044a03c205dc2890b8a009400b80930216077c06a84f70176038c2d940d583d6089411f823b090216a40fb85708177021c2c8809f03d6089411c84b1093e03ac4ae89f5017603ec06a857083bf021c01280170126164408485168217164404f82390216041c0848597107a16042d6808702ce062c3c587fb0fea03ec0ef81e90b55062e2c8816703d6089426b84e9031611cc4f942898b1a158c2c880250212005c2e2858f012615cc2bd40a3883e1112014c4830a51009e2c887e9013e1d6401280170b8a024c01385850b7616c42cd808702ce061c012831902120a242de828f0ffd009e01280170fd21d64013801f055e16642d7802903d608942c884cf02ce11b405184d509ce27cc4f480e10b0d1fa63ac81eb0616009418c8017051215ac4f38ad708d21ff2267c1eb044a16440b384cf047d1d660848105004a005c04987590fe215f42b285990f230224407475988d207aa3a6c38106fa0c7a0f0c08903c10e9604389ea8107020c1d2816e812f108429040818102012c04b40018002002c063473d807a04f452c8352888711ec221437786b6041c19c843b07de0e8c18f437586ee0bdc1ba440d805a295200cc01908190de600c837888e3006423840ed803203b22adc0190ab5064e00c81928ceb0064575426d803209b2317c01915fd11e600c84788443006411043cd80320f322dac0190c5d169e00c89b4867f006419f444f8032113a18fc019063d168601c83eb07f115be18e830b06320c4c2b7459f8426148c184459d841a19d220dc0350e99075620d81d4848f02ec3c841018202091a069c23701a513e627c887110fa04dc3d6456d95c6221a178c2cd0a1905ce3fc81730fd5087e03380a883d7087c0f58025002e20742be421f8216042410f81eb0e7a16020f5c1eb0216042410f8025002e15943ac881c83d721940858109043e009400b80930b42167c41688650b4e038c1788591013e042c084821f047215b424280fb03d613bc26b84e90b2608fc11d898f08de0774292456d8216041c2da859308561674068856c8b6b033c2b645a7804a005c04985b48b3f20b44328025002e024c2d3859f0b6b164404f81050212021c3f481868b4f042c084821f0b43169c2ca41eb8b22027c11c810b020e121407d84ef09ae08fc11d846f090207cc0c581eb0b6a059c2d0482d8216042410f85ad004a005c049882d0b2d219643282290456165a432c10b0212087c39e85ac907b16b40708580906b02242cc482d8456169a2d4c5a90b6a083e0858107041e07aa40fc57f010e159a40ec0930b4d07a610581e88f0b028429447598ad2159c11485608e7b1cf42be82290b291cf6113822d0afd1c561008af08b2316442d2c107021206422c8cad70b2211a42d245918b22041408488328c03036451c45a58b4a164456b85a7820a042450b45a58b22169c11385c50b49037e03380de8b8b042c0848231043d170e1ad8151139507f601d833103f9140604089ec85f70bec28045c1826a28e22bcc2b3055a173a2bac4f5047515ce043851782ce1fe227cc73d0e290c6e21081ee862f038c1168758862308143004309915e21f40ba880484af0ee427c42518f0a0b2c15f8932849b0bb428b8256803315cc00c824d04a20c2416c85c086130c2440e85c486130c6c18483170622093412882e705b215d22b9c573003215e22b9c2e105ca15ca2bcc57905c6170a328c2b30ca1092e526823e8033092c126827b04f20e2400c481d849a094416c40ef81c603ba3e8c13d0ebd13260438a0686a70cd456241eb884207aa02dc4c300b5067e10a819f099226aa02dc35300b5128623b846a815b019c056447f88fe028415883b906da12820f3c1e7025919d60d086748c230cc4308437986060c3c1bc886c8f9b24e450747cb882a11221f8c3f105790e5e1ca839708f91e261f981d68bc3) (ReplayFast.packedGroup 6 0xdcc299850504aa20242fd888084c7098c0d581c109fa035412a85030a3e14ac09a888f145221ea295c843115a294c44f426384c623ba06ac88b11de243c46483eb01a9142e44c88d9086623720bac88f1172205c47981751515134623784c886db0884155403386da2024019885486db2a2c1b644c9910e2a2c47641af89fa06ba0bfc813111605fc471436d806e1faa0d7c1af08660db44798a01111d0fde10286ee86df21fc54588de86132a7c0b9407d8b362a2c47488eb114623b403e88b284c7228c09a888083df23bc545888a824f20e4093830904ee07bc291802504c623420f7c0790612254c1ad8357024e07ba184c3090df60c24022807700ba049c03c80cb06de148c36f86e10c62177c46b82e505621b744de86d886df011403b805d117e0fda184c025024e21dc468883904c721f4545844f0a560c220eac1d50d2506be1b7843304c5049e1098127121606bc21582f4824f118c51d846909fa20e409381730e1511e62e6860b05ca18121b8c0151399049e01288390426158c54f81a103ae01041b8807708f6049a221c90f11de216c53288c887f70fac43d43af8e1e1ae41b68710874b2a4c0b9437192160dc21b7c39506de228c440810b10a90e5617e83510a150dbe193836f04b50a7e1d0829e86e3010403b81ef035e2afa183c22d0749099601d826483fb0b440fe426d8cea09b216fc5a50b4d008e182828b00460c1c15e42c985921d5214ac22d099107b60c183ae83ab0e5453d412b83d611e203cc025142601e4095801703aa1662095c1ed00f2166400b8213025606942ad412b80f204ac1f141ed80f21dbc2cc8839004a07b4022858900ee282402e81ef150225bc06584d10a46167c14686b883db01e42cc8839004a005c1e881ed078604ac56783710502110c43b41ed87c601e603c859906f60e0c1ed80170b1a084a03cc025142609d4316859904ee0e0c41c802503da2a0443b8295073601e214ac38307b60cdc13a801705be0bd20f6c37b07060f6c19b801705020e640f685230b1d0a362ca88d685030a341fd88f9052a203a03cc87d100a234446988d7115e235403c82808b330f8409583e50aee09dc0128a1307c2261456688330b31168e44088f1030620222d0c83f10ba060c3f0409b910223ac478838b101100fe01f809b00ed16661f2837f0706005c1e88207053616842cc82128b4321f440288db11a216844574207840e2be22d0c335155e154c4bd459b91062214438888700fa21ca2ccc3e1034a16d214fc8f3118a22042d0885483eb262c0fa429b853620544c6880e85370a6c476829f12050a6e14e829b11e10a6614c88d68b2f1ba436982050c65165646a829110090a6646d829911a11106220863283eb194c0fa864c8b2708040fa864e8b1f235c468829b1009098e48785b7111e22b413188f2884f109c3ce82930f41109e14f82950fb90f7e21383de86eb0dd423e458d876a0f820eac1d50ab5162e1bf831e87270e0c3b783e3070616141c981ea8b130e0c26b4587840207d431d45858706109c1f1458188a611aa213c3bf0782109a137c01104dd081e10387070402191a103c203040e18f22bfc6b70c5607dc35a4443877e0f04221457b8c7e1c3417287108aeb089c11686948a17210c45188a51159110636981f70d910c2e185886885bf0b7c411831e87ef1b8431882e50db904ae1e2812a86e3201446b88d911a2032c1b888a08263221c453813111ad0e86404888102ea22ca1c9c44103862b02082c1050031098e01e835104c505de0bb81831005098e09a80c880fb0e4c03e82a30a16098a0f6c31f07420fdc0f64181919e21f40c088da8ae71fcc0be88788977201446d8185119d05e625d88b11371042e1a8810a82e7285c0b9817f02f221ca227c8cf100a05fc43e43b587660ed4227855e8ae312e443f880703062392140c3930501156e1da855a851b0fec14d828d101915be459880902fa23c22b5c327064623c22b4c32f15d907e6530841903f2194a20cc41914bd10a606d80dd0f45109621484248acf2aac4ca455d8aba1f4a2b2c47b0889158e01284d08ac30ca4414445f87660ed422f855f874211f20b8c3c9004a05c2298c6fb04fd0bc601d82f083e307bc0d581f0884f006455b437593fe109c18f42e985d214c41ba455d81ba036c3d544298fc6036c3c944258fc61e6220cc41903fe1caa1d0c429084a0c7a03fc3a108f9012e025807e8a8f0e6c18f40d381c6034a295c231153d14a60f5844f0a2d0f2e21a83ca86c7114c28b41e786c6079a28cc4ff04fd145e209846a8a1b012403f44e7829e26821f7c3ef07ee075a064c32701910dc61a8832706e21dfa26bcac107c5110e00c844289ab2aec48144cf910e203c0bf88e0898f11ec1f0400d8066129c24b800c894702d452282d5154e128a256c333156111ce49b88da88df203c4438175116911b61c884c6883307dc102873287f72024476829111d50fe6417894f11fa0a3447843dd82821d7a1e5c3250a550f1e19a89d6870b0b443af42498086092218ec33113c909961688265134627c218cc2110891044619781108617288457240f7845203dc3254289886e157212ec0370ab908fe02e81511391048e1928122847303643bd4219805e04cc4e8420f83060a7c1fd41e9805e015c099806c83c7053c0f141df8076)) (q (ReplayFast.packedGroup 6 0x9fc0bfc09902fe1bec1388473004a0a1a0bfc099053621dc02384730cc2073410e40cb8dde18dc17386e6808f011c0c68099019614c4185817f08721b5c31c867f01ba08b43dd40cb889e1bec4e0804d0195063604c857102f21bec19f84ba808f07ac0c68661008e0c6c19b8099089e01dc29183db08ba157a0c6c18d032202640ec86fb132e004c27e820300ee21dc1d9828b0501080e4678851135a27f4402419183020d7c04c88770df605e42118826831b118c0c08523081e0d7c37d894908020adc0c88429040618a4116818c86bf02642b841818302233c46d8949030a2012101c1910406165c1708634831b19cc4d887388197233c46c8851135a201446880cb064e06321aac39511ba23044688ab50f710cfe211882710ed011e45b80470ae10c6e1cd809902e50c5619b839b0c5e111422c8aab0031042608481fd00310c36019867514190a7e44387bf027a235a148c33b13410a3621489ac808708740bc84b5085206cc21b80430c71087640289ad11b608740c281b3119d0a1e0158876850b18e406e818284c7037406d855d084a06143d3425591e2237c0c28808849f002c0ef40438aae04dc02141838f861eb40c1879480d300c4034418d81d2063210ec85111a223743bd88c083fb0e7c1d1843a80e32ab403841f180c209ea0f3c06708fd068620582f908090276026809c80e324e40384197855a0acc30641938bfe0ac43a041918322064c17082e50ca9064e32d82e30ea506463ab865705ce1d3a0c3c2e70c6905c6219810a82db1d843ae82e50cb903b603f80ed04d205b20b7c75b0c060ac43b3400d807e00320b6c07f0509049e145831505790356332876d05ca1dc2041c3370105032e46882cd10a1020e317833f088901fe1ce807e80fb00ec01b87e080f323b4443890512ea216203bc30d0d2500a62108396804b05b4041400d830e0114012800d04e609dc1278029005622ec55b82ab050d00ae015807704c6205203bc29d051e2032015c80f11f20a5c4814029830e011403b805d049e09cc13b802900561bec065807d03fa0872015c187008a01dc02e8213034a09cc00b824f00560aac23d822103e22a3a015c029004a0a1a014c187008a01dc02e8277001a01e45638029051a049c45d850b005613fc065402b8cfe17843c885e68053061c13982770572061c0228077139e09cc1098aad00ba06941b889c306920d1418281db03e6093c0068ac7004a09dc03c806302e205bc41980d5032209540c9802b0051064e2f082b3157106460e081ab03ce1fba0b8c07700ba065c0c881710342064a131c29111f9093e51d8186843b15c410341fd840e20cc11889ba83df11a40b941af8a1e2622014c6f10e0217bc389809f0051061e012800d053605d63558280816f1f341e7409b8c7e226c35c4033816e15fa006c033001a09dc04d87cb1455049e093863707ee1b52093c6590965026e019809b008a0d244f3409b806601141398277001a049c03b805d019621dc03ec8db100a235c46c88d3022621f2021c89f1146210c0fe88ac806700cc2bb803304ea005c04d8355001a049c021856500320e7c1ce83c9106601f2019c09b001a2b04093807902ea026c0068ac1024e00ca0bac2490a1621dc3b888db11ae0f4c46c416d879e25b204dc00d024e0ebc3f6809b008502de2c386f303f618f204dc00d03ea108418d8447088a08fc1bb81948087049c006803390ee1fb2015c859059e2412006c02b085e049c03c802506e200341398277008a1bec03b807100ba010c2b8809b082a06c40e48a77049e00cc0f780d507a6216447f82c3016d026e37d8571156e0aac04d40438df6070c55b82ab0086026a06ac6450e2e0b8c3894033921a00cc42e409b8bda1c3c35c8709056222f2021c6fb106608c40b64033911a042c455400d805600941068127001a15dc1be83810b8606bc294843f002e10bc0d581c109fa05d410e843d073e2b343a68a0f07ce25b40c3809b0b4222944ab400d80560834217812704f2017c49c807701aa0104021857106be0dbc131841309fa00cc0068187097e14f417f8117133a223a0bac833053e05d40c38a8b07f506be26a84c881ab09d406a402b8056049c0d786fb0ae209cc1c5821284ab243c42d88e3121a204c4b48906801b141412a880910aa03a400641af835e0ebe021899704f2017c03b41af842600ac0938571035e09d41c5caad0af506be03c81ae84c7223454588f083cf079c0f7c88b1202204c1c588fa83cf0f4c42c8905059e02da0d7c3af035d03560e081c309fa06fc2ac81ab01a906be50d81ee83270dc40128077032611ec55f402b8056084c55682f48057084c0ed81c10356070c0df812700be09d4139807706be13f4015844303ce06bc06ac26301a9079e0e081c304e613f413a8127037e0d7c0d5821303b6017c03b802b08861fbc012807903ce107410e8a4708f91076419817509a210cc1e98718874311042c9872d03f619520fac1f50d8d01f611f807c872b25cc46e4187830e1fac447825d1101061e5458809030e23ca05bc8a711ea231c05b88fe824f0e5420e833704ea09dc41c8127085e005c209852115ba19d42ac8a0d0a8a18bc1cc839b00fa166c0ba83a1007a0b2c4cd441d80f207541cac127004a104c56f8ab71476107420f86ab05522a3206ac0d5072a) (ReplayFast.packedGroup 6 0x127c27682a501550066173847b0afa1a3407c83bf078200645274263855e1a0a07cc68d0d1603e43468413156d03e6134868501f2098a134c61f071219e42eb806706ce2bf434042638d12187c12cc2e30d0d09460068024849b07042b84027804e0aaa11fc32b09b6137426c8539060215241d5822b86d2100a113c1590019088e0a6800c841f00bc52b41fd8fd61e540a0881283eb2ba447841e583ca07d434b82270d3907d6115822d0e6d07c61a880fe80431e5c01087ce83d30b5c1b083f50859034e21380d283cb1bfc34282290df1076633b81d912860cac4a041d986460c944a2406986560ec42a98976806300c4247806883af287446d41d38662122a0d9c44d08a905de415857302ee20aa0d4c8f10ebe22320c6c23f03e1034e3ed87d9052e1e6a039c0d300e608440cb407388c601ca03ac18d11d901ce0d480d3025e05640a9807307a21dbc03a81b3041e13f20d9c2d303a606cc21982e883a7222c3af88ee836723cc3af888e80e7034c1088073032f118c0cb4073835206cc069807302b205fa0d9c0d30352056413c41a988c6034c0d48211032d06a6069838704fd034e0d480d30706005c33a8337155210f20d4c00d03fa034c1ed837b002e0ed410941a38b8e0abc320419788d201020c6c2cd10b1062e10880ba830f14b457d4033830e00ca0bec901110e04fc46b417581b207a208dc26906d90466249800b00d90336194853506e502ee1c4844881730c4c1bc40838586128a03bc2cd0315017e2ad83e48083020c02080771536017a020c083074e01041a181b9023604640e28aa90732026454d8acb019a2b4405c82a9017605d4128819704c505d604c828103f102e604c811b0732060405d86210ba901060418099153605d405c804104b209fa05ccacb01722714184417581062b2c3558a9b01320a040c04173836620c205dc3431526046c22b809903461cbc0ba81810366233c0c6817c810702ec03b80830426003413f83410df60edc0f281d681a7003413f40bb810602ec0aa81530a3102ee041820b0176034c1a08a9313ce088c0d440d383ae066404c8083041607cc05e86c501a62a4c211833705021da43858ae10499034e04c80d302e60b6413381d281a702640b980d303a71b140e9807881a702643f281730d8a01e406985ef05661c4a0cbc1f5032e2b820e9c1970e15020e0ec808310720092041c1d906862a4c0e980bb074e04644f380bd0d8a020c2bb828d0caa19bc31386730cbe190c2408316810704644f3827f0e5e0b7c28587530d5e1da43c187290106185a131c92f126224b449386111041096619b83a480bf09e413f805f104905be0cb816e830f061c37682e30c71061e17081868327064c3a441a9802a013c0d4409d8af202720f2c1e5072d03de06080f684af259403082a684ab0954172825705660abc3be42578c3a0ab4309425584aa0acc157877884ab186c156860e83eb065c301876703ea1d0a0b8c859120a221c4808171114d0936471843311cd0876108800c841f2b4416d420788e20a9a0cbc1970c2a0abc3ba420388b2159a0ffc887120205043df41a1945e06820f7c1ef05b507f613f835904f5034e351871f0c061d943988763013e034a0fac2570eb507be23b847b06e9073605e8789057906ce2ba87350d35064646d88d110fa083c402412b82560f820c6c80711c2029c3dd415b82b600920c0c63f0e160b9c388417f86ba0f8a0bec60b0bfe08142e641798f7e221c48083dd11d9042642e884502fa1f82064c387004901f604385f90d22188c0ff869e808f1a0404485ea8087096417d80c880671b9431982e50dd100a64f3801507e1009602383a7004a010c04c801700521bec1a0807d0d622b04223862f0736042418581950d6e1afc2ee86b3077600cc4d783d68213010c26b807d808e00a41a08043002e02640128383153601f4554830c805300a413f408389061942014c0430706011c19b8017013200945548675141a00cc014407f8aaa142a021c047008600941038a9b013201f646b828d135e171a023c025008e01f437d830b00fe153435e862b05c61aea03fc04700fa1bec18580250d82142c3158555051901f613f8047804a011c37d807d07062924146863f0c5619142e382b3053d01f602382710df6009403e829109f21afc35c820709f2236c3dc88d710fa0ea41fe82b300d501f601284c7040e0b7446d88d7013215ec14e8804808f010c00b837d004a011c019809b0842111400c807f07f1011e3dc82990bda1ae4033863e8087009410380990053163c46b89af0bd900960218047088e1124012802906821bec04c80170c5e0e6c2328172808f009401486fb0086026400b8046805300a413f4047862a07ba014c043004a026400b837d07060cdc0418991152600a40f7866108260a3427e865f07421752012c0250dea010a012c043085e011c01286fb039607340d9844509fa0d5421083a0804b0264419847300860e041c184d500fa09c411a8025051a00ac15381058cca02762e682b10cb901f61be829b03ea10840848444808f011c37d835e808f010c0c0837d070210bc04c81790ae2095414d809d00fa098c12684fd03fa0412021c04308d2011a021c047013205fc41986fb039607340d980430a2209ea0bfc09902fe063437d830b08e6286c21c8284831b)))) (q (q (ReplayFast.packedGroup 6 0x161f58004817304bc1c180b913be04a407240df80ce13cc27b84ab093e03ec07380de827704ec31282e70d4504ee354813b0b06161209dc6250d36076410085d900ce04ec4de81d28277176435384830d4204ec3c241d98d520764108867a83b31aa433d83890c4a15340e9c6a505c61a8a0dfc3e9010506b619281410231067e2198039095a297425e82fd0a3e28fa0c7c2cb12ad061600b85b482f722ec00a8a7682ef06242c883cc81f7091c07d416b881e105c11040d181160062061c32704b502ae01c80c3022d029605281f30c9205ec38e81f704021c6c11e86c2814b1c742fb80a5137a1c8c0c785f7014a26f439180a102d608ec34784f7093e05dc05540a582d608ec27b84b109de08cc052868f0bee078438f40a58c921c9406882f30bee1a3c052848501c61c9a0b5c16b0de105ee38e85f7030a1ca40bd8648830b02840c2818f855e1c7a0c2c6f10e5212042fb83070d1d05ee1728723137a1c920bbc0890e3d05ae116868e82ab0f0c032407d8c4201f42e4414594b600bc3b9413b8bb21a8415886a68273063c1bb4103840a2b4a080c2110a99031607480c508350396097800d099a04040728143026e22a2080c4cd0f621f0409c80e5800604ea069c1ed13f224ea058c14b1341024633e80870d7d01ee480834f11e901a619783291219012626989a880870cbc10c403f85c228e2010c815014e240a00fc27111ed000e081801f007e000c03488f08007012400180210472010a034c0030042010c024832b0121012602481c709fe23ca024c00300860084059803f038e0714129804915d2036436681df03b209a42dc4049865a010c00180210166036416686cc808700840fe803f000606fc0e380430fbe1f5c02487b7042a269c26f850504f213fc3ed4049837e00fc0fe80430fae000c0d681c7038a012427f8144809303a428687a0808707f40df87bb004207f401f800300860fac034804909fe1e6c0748185045e1ed421180d300f61f62024c003008600841f5806903fa06fc27f804880d300ec16880e4809314343da8177033e01243ec404383fa071c3e2402183fa00fc00181bf035a071c0818155008601a43e384ff119a1f244a4802080d3040c00f8069035a2312034c003005a06b40e388cd00860cac168825b0a06147403480d905d501a60d681bf000600b40e388cd00860cac13680d9058e0b4412d85070952150c05888c305a606b40e388cd00060b4407480e507ce01a44e1881880d309a40814043807e06b40818043003e245a021c1ad038e2334198800303fa00fc0d687cf020605540df826d12920402010c2d100d21e5c0108042820707f428c4091859e036401682aa80f706141c7807b133a12640484101922603a440d40f581d2203a034c797030a1f3a021c04305fe01a2072c1d313e1000e0e2800310ba00fe27f8072800b0b2c12e4003838e071442f8005007e000c1658043865610244ec825e8007071400187e0807f071427f8854800b071c0e2885f035a0fac427400389fe09a402481c7038a217c0fd817b035a000c12880f50a1a0fac195800510d62124297821502d6040429b854904560eb2002c29310ad000e02481c7038a217c0fd817b065606b42868235000619ac132853d10c2141428a87a502a600fa001c78d108e212c424824307d6040c195838f151208fc29385370a760d2c1a685090a3e102420182c508620dac1b480430006001400382830eee08dc10b847501c9099619583910cd614dc0b5c51309b205aa11ac86710de213410a846c82d70fac0b54049809226620fec153001907ee0df81c510a505ee0e281bf10a607140c2817b0a1a1f820bdc1bf038a214c0bd884482ef1f540bd87b4828b1eac3e787df04ca1f6a093c299108200b43d7412183f604840a2404580460a744804023804613fc3f9402384a2011441b80138046279c0098015024d011611a87e702ee20ec45d804505861e7c01c8287021a07f456d4287816a12fc253828e82ef08d43f3810d04a20e9c2118177050e13ea11ac251046a0c14565828a850f0cbc143428f81b2288a08cc039095a0fb408c84be84a309441478900855b04f41f642ab81660fac4ea419f81660fac0cf425184a2251a143c4bd0a3e12fc01c83e90a360a1a128c28f11f509260e3824883ab094c1fc40438646010a032c3e305020f82020c46900ca0e24140846300810196128806503a90a96097800c853300bc01c87a8852f050c21c80dd137d083e06e813d041d07b619483d3053a258c0f6406b814e01aa049c39901250a1e1f48aa0850b26f417a4281870e01961c1806504260942032c06507b6005c22f40658766019437d837b07b60cdc00b831f15360fba032c07304a1002e0058065105109e6168831c827f04fc208424f866600bc09e89808063093c018426d81b20bc2134c155129103164b880c4845f26cc10a84cb09d608ba131c1eb0cea145a07ac86305262182078c15d0019029607a80a501e104b60968a0e84b3058c01242498492009200cc0190c3d090610082408033006412c8688847b108456440f9801a1efa00cc0190afa03e4346841f04da11f207cc5d7003208f43428681090203e434582630142006438a8679070e0f8a07cc019047a1a1434183b901f2175a00cc61f00321a1a07cc0a1055a081418883d709ee) (q (ReplayFast.packedGroup 6 0x216401c812f001e24040088273029a01ec46b843914b9006e0078007120a070c0b1400183760002007c011001e09dc3df400f8096001442c800f11ae018c000801b017a23fa00dc04b001e006c46b8005110e216401680db00220b0c05a82ad05f2020c02d401b800a2164025800f11ae018c00d80008097003c0128010801f00440038905000a21640e3843f04ee221c3df812701fa0364027827111ea091402c8073052206c414088c7120602cc197804b022e02ac4c384b7001e0214520880e809700442b6804b09a901ce00882770f7e001c482804f000a216406c81c7110e229c02189030502080a027c00510b2004413b87bf01b2001c48281c7110e053c453804308c6240a008c00510b20044027807301b600340ac88d680e723b40398887000a01d4003890510b201e40d883c7118d01e60398887009e0044002885911da00ec03a88d700f212940638a45016623fc46382bb04ea2ab43af85c3026101e62818a1e80e7013c2bb8010809f001442c88ed007601d400389051202030c28384a9009e000c46b80db02b9013e008800500ea23b444382a50ebd004600389050022013c0dd88c6809f004409481990022001c482800510b20004124401b800e06ec4824011800a21643df80d900ea23b40038905110e0f1c46381b10fa2235a003c00510b20ffc1678007009e23b403980bf018a1efc0bc811d01b201e43bd88c703c606ac008801b012a133a062c2a5017f013c476800510b2001c1c2888680e7013c4768007110e001442c82cf0ebe001442c88d7000e221c167804f11da1f4415287be809f001c0278073017e09dc0be40bf800a21640038887009e235c21b82cf034212b2039c00510b2013c46b8437000e221c16787bf0342093a027c00510b2001c443804f025e12b425f84a7018a1efc039854311c202cc05f40c5800e001402783ff04ee05340b8404f809e231c0d588e101f201ce0028859000e221c16780d9009a24044d280c5101d013e00388870666001442c82cf0166013c25284a7097a153c25684fb1452294c217890104ee269419d811d09aa0a044d0404f800a21642a180f8809b036416781ac800f001442c800311ae10dc27f89db11d900160278005069201344f34005800e240c0398905065600143df804f11da14b44ac85030a3e071446b843714520502002c04f039e2414002890102a6013a002c04f039e071413b890511ae02640dc88ed086e203c00288c6800f013c0398905021e071446b84370cc204bc0a58157114e1efc06e81b9118e077410484e309ca136424980070641043e0398905009e0d0c48081b90006231c46b83cb114e2a8c54d827e80e7073c027c1671536059c039810f009e221c480832902da24142198111118e28a42a8854b0982122452d8a910f7e09cc47a411180e624040b689050866240c087804f110e06d4470853f034204420b6c55502cf013c476888700e61d7c087c12f001a07fa027c04f11da14b415f8a2711fd013e087804f11fd043e16085551209013e0278ad080e701cc47f810f057e2924476410f80e623fc443816d11ae043c48283e9066610dc0bb84070f7e153c13b8505143e23b2087c88702da235c03988ff037a231c0b388ed021e23d43e882750f7d059e19c816d11ae221c54d895504e209dc48184d511ea1efc197816682db05b444381c9120a01cc47f83e9044e1efc2a08887066600bc2a785510a0a13044ac811711da2a6c29f4177866610dc518824e82cf01641074073944e059c0398905110e235c00b8a9b11da00f429683370ebe0a240c3809902620f9c237835b0a8d01ce54d807282cf289c0b38a49110e23b401e852d1206241450f85070982260c0b6c1c111c1059e5138905110e235c0b388ed04ee1efc138816d1449059e5138905110e094c165816703aa140414d416782ce04bc006829e82db016447a415d8376031c05988c682a700343978153114e235c1e581418372231a094c00311ad01de03b80c2817f06ac4634077886626da000c8c7016602fc09787bf01ae0004443807711da0cd403a83ec80ef07cc00088870f7e00b4097812900ee2ac2094c00103e602fc443832f03a2240a03bc4bf092629d402dca1511e9000600088a7029613fc48088c7016601dc4764001918e02cc09781dd00021efc01680d700ae04845284001918e047c0f9812f00b60574443827703ba02cc05f88ed06a612dc25f84c309b2129c0ce82fd01fe01d406d800080b7055c480836703e6047c0ae8161118e0774097805b01b610e410484e309ca130c253800103e1016e0a488a702a6235c4638157120204bc0ee80bf00ea036c21c8273041223d402d84e2821f2a944af8a1e820b0d1c50580c281a3022406840938ba219c432a83d90cd101f60bb819480db038c14a405f8072043c0364023853a008a020c05f00e601f40498341008228ec13e8463032e29bc5798af7055209bc4f3407d80be01cc1a0801700820f8c1df8a9b08d20ae44f384ff002200540bf81cd03dd017e08280990082118c2858449002e11a402f81a70d32233c40382ef00f9041602084630892065a012c2770049035604e825501aa05b41588478813b041404e866d055e174a090c4c309b22a1450840fb81c203ec274821a81cf0ef4262812080ef0c9c03b40d38282034a072c23106c5) (ReplayFast.packedGroup 6 0xb840d7408590ba0034036812f03fa06c4042407990ba07f44468039044622ac006806d121a00ec13988f7025e232c08a8a970b8201e425b403b90ba23c4166803a80db05640ab827711b6223403688f0811301cc0eb406d827e0182033c039087227ea030c073121900ee42e803b001a04bc03088db082222340a481571156003c4864061801a04bc12981fd0351017e47882b500b7026414d400580b60184002405b800a016c064402f82c60c2c01740478906092a00bc0170e8a006c171800a802f002c00b804701121d2a023c3890201005e005801b137a1d0402082e70e96005c0c985ff01421d2436881e7015a1d2c24d808d08a2089409d8747138e002a019c0470082171c01982290bd203942fa82e70b8d011e023805502aa000415781a3006608940f2805f00d9011e159800080670064019804701e612bc24e82e30e0617ac03389bd0dfd00ce00c81f300662c04079403385ce024402a8393006502461e88091000e0002048c019018207cc56a84f7096203cc07780d10be1023e2b7810905a212d2046c08d08262b7c02084a0811b0104131406d80821602035c0d705590126019813b0e22021c3054017802e0122013c017004d008e1e98022805f00140364009805e029c004806a80b7016c006408985ce006a033c08900cd022e00188da810b2234488890d033e217203fc7c301b2217203dc163004901e62438abc80cf0abc5014029881e00a421f81c303d60104095806708b60b6c23e816b01aa0002033c43f0082070c095802900ce11dc1ab8567041610b416c827104ce0fe449e829a805310fc19c81b1044e070c02083f3056e04ac273842b00f211ec0f4802904f501e61f982b705ba010419c806704e20fcc3b580ed1506209a033c1c3087e006c09d800b05ce03043a5813b0392214c116871080cb168406c818280130024047403f80ca01b4338803f0ea10196032821100f501963a887830ce20814338878305ca1e044de816f0c2a19c43c182e50f0226f43ba80a109020194559403f8d5a002c30a8089007d019602a808b001500fe100803f093a13d411d822d0e2500fe30a8065014a019c05480a10eea0f3c0978017137a00fc135878105ca1e0c03c873b045227dc502896680f316740964065813e087a005c00100ca180c3b382b10eb626f4005807904220bd203cc00b00f201ee1c486f480f3000403286030ece0ac4142875a80cb002c02dc04109c101261c183de8017016c00586db001a006c3c380410e86180c10087b9000204ec10687310172033c3b380490562037c3ad809f016e029202dc6db0036019c301400b80f2001403c860300f61d6c36d801b00ce01941e280a5077e16fc1b3837f0016039c398805b034901ee0aa80798db61da400d876705ca1d8c03c89bd0eb501e60f3860280eb077407f8961041101ce04c800d008209dc097815702a205641c4829b0036064420c88bf05e901b62f286370dce19f406086d500e6089411886cf01220384075845109e2040c11d806d004901ce06584130c6e1b9c03980a305c61baa039c0cb03e601cc22980410a2d01ce36a86370dce19f406086cf10022c04325406d83e6025c3654061870e0e0c1bf828100c2016c10983e1034a0612030c2811309017e02081c30255017649a84490049016e4e48a630319015632287131586191400c80550826028c57b8211043a1c4c06086bf0be6019c3de8a490f450156539871280a71f8440b82d11011013e05981dd024100fe181803e80970cf405840498906090201fc30f023500ce06885f5011a176a012c67f0d82179c36b86e10dd218e401982af004a1b8a019c22d010e03cc22884f1047612bc24e80dd015d00964de8032803704ec00d86650b9a198c329863f01c6120c14a401b800a0e0c2e686530cce1204331863f00da04ea008c4ff002209cc00b804107ca000400d80f100ba0094520850b0ee2182c15887611506081a012c011001a04bc13980410002009443e88db11b2201408988d2804b0044078811f001a01041f2801b03f20494516850b0ee21d2c39083bb004a182c0248524804b12e4388401189fe006c008807f02c60c2c370401182c60c2c008401b8dea0e240124011851a18c2007c3270209002e1bd858a800f1bf42f582b30e09001602083e48003001c48280010492001c482801b03620044005827311ea001442c88870072003c48088d702fa10e454b400b801e24043df800510b203640ff801b110e0ca4003890500220d140db895511c2133c407805f12fe03a4005401b910e00040078901000e24140088345000a21643c788c7016600fc453810700361efc0ff804b01b2296c2b082c3028a12dc25f88ff11ea144c26c849312aa0fcc1b2806112721034037880f063e06240ed800900aa014c04380e9071a05a40cd819d089603ea025c887001e240400288590f7e07fc300403f800a21640078901007204d408a84bf0926006c0ba87be80370034000c00f120200440028859025e0004453801b110e057c01c827311ea012c4638115021612dc243898905ca00fa025c007120a003c0008a7d003713fc0084001800e241400288590036051c0a4800111ad006e097800f1202001c4828011068a001442c888700720ca402587bf003603644708115097e124c206806f0016255407a404b800a))) (q (q (ReplayFast.packedGroup 5 0x8600487c300e6008400f888d121a075c5004021801e24440e4801c801f007c446803d00121f0c16580211156003c46d800d044e04bc486835100ed003e01088ab0596007c446803d0012003c3e140218596007c44680090f86088c044875e803f007400487c303fa026446d881509fe23c401b81cf122200841988437003d003e0078060804313fc478801d059600c200fc9f10a06147c01340098012022c004801f03e6007404c81cf12221124010896a8013018c00f825901322054012801f111a01a40318af5121a00ec4be84bf092e0024000403b803a026412640398aaa0072012c09900b6007c0318af5003a1554488801f121a10cc01580210026242416085e30632185a00fc025003e016a018c1cf1221009e51481b91195009600f88f100160b2c488802911b6037400d401f9492007600e8025121a000c446801f005207d448888f100721f0c42e897500b6009c40a806504f2141c25489750062021c53c4027803a00944868003111a00e43e1885d003e23c40148911070a04cc45580d90ef6232c50c81e2804b217400f88f1004a223401c87c3059a0f72012c0030039007e00e8003004a00e4446801f15ea243442e87c3005a045425f8493004e24440378a410041009e44680390f86217400f804d1219009601c807e803f217401c87c301b2001442e801d005224442b4833b06ce07cc01c87c3005a086445582cf029e139c21782c91212004c12b8092803b00e4012815b00721f0c42e88db004a22ac09b805701ae0074486816108720d4402e80750376232a00ec0390f86217446d802d004a22ac19084950a0e017c00e801e804b00e442e87c311b6035c013801d11ee00e43e188db04e224340a1843909fe058c49c86b10049007642e80390f86236c06b802d00b200744468a69027a1cf417c82f70ad210344788083091a24242438a3505a605ea00ec03910ba1f0c46d80d7003a009e02d801a803b001401d890d04c200e442e87c311b6035c00e81371156012c02780270b9e2694010404f800a0004150809c803b001401d890d00721f0c02c826110ba236c06b840d091a121c00e89891156052c02580710c69007601c87c300b2217420684910a3a123401d890d11b6035c16982d51212007448882cf086e0bb200ec005067a236c01c87c310ba0fcc53b82bb003a232c02788ab02962724025813900f900ee42e80390f86236c06b802d052e050c53585cb0ad612344888487146e1864169817b121100e642e800d00da243401d827311ee0d3c01c88db00ce13fc446403990ba0034036890d007609cc47b812f03fa088c44688ab0072021403c8115152e) (ReplayFast.packedGroup 4 0x6cc303401380820264001800b003604ec060800d0ae2168c233818e801b026402084ff0ae216840e0846714920032001c003053500160028054800f00140034011800a1822007c0050ee1000e00180410011000e00283a700060264008800f102e0004015802300262044160803e802313fc51685550132004400a883f0fc21e8c0698000802b007445d80150132003c3b58810803b00140018099058600fc011800080230114001c005074e01cc524833b00020a744d287950fc200ac01680d90026204405a82c300061fac197806b100a00a440b81190592010c097842f13421fda001ca490fc201cc3ca802d00a209c400188bb101620140df8816801b026400e800104e601040048011053a00ac40b80130019007600e810d0892142c00f401d89fe000400e804100120f4c017887d111e10d42248273000a220c4478001007e0b044448013110a0a9c151877c803f0c2c03d401d80220104004825101020112007c29d0001003640888130246202a004c0090f86003c478800d04e623da006c0090f86003c4788277121a0d3c01089110866007c446800d11b627ec01a80991029003600487c3001e23c413b890d069e00844888433003e223400e800d03820264097857101990086007803911e1003e00e800f1222008415f8a271211)) (q (ReplayFast.packedGroup 2 0x264000800d0006002400280190dee001c005801b01360f5407b401188c2114c04680990006003e005801b0276030400b817305ce003c39f8046801b010404c8003003604ec0058013001a023400b822d05ce0124403400d8016006c09d80c1001a026402084670396023c0298165010e08c400885ff0bfa) (ReplayFast.packedGroup 1 0x8200340008413030202640014001802211ac11880090016003400c8001000a001c15985ef0b8e00cc17380bb0be9002e0c5800e8013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14957 : (runProg 6 (evenMask 217) (s14957,get4 s14957 0) p14957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h86 h88 h90 h100 h102 h104 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112) u128 128)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u112 (R u80 (R u79 Z788 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z791 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z793 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z794 79) 80) 112)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have good : Claims4 f s14957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6939 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1411,(R Z2986 u62 62),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u65 Z227 65),(R (R Z7205 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1894,(R u63 Z3271 63),(R (R (R Z5077 u78 78) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2524 49),Z3635,(R (R (R Z5366 u86 86) u96 96) u106 106)⟩,⟨Z1094,(R u100 Z2687 100),(R (R Z4146 u78 78) u96 96),(R Z5840 u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6975 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1496 u77 77) u95 95),(R u127 Z3051 127),(R (R Z4908 u76 76) u78 78)⟩,⟨⟨(R u15 Z309 15),(R (R Z7308 u24 24) u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1977,Z3399,(R (R Z5157 u78 78) u102 102)⟩,⟨⟨Z922,(R Z7615 u104 104),Z922,Z922⟩,Z2541,Z3735,(R Z5479 u102 102)⟩,⟨(R u90 Z1262 90),(R u113 Z2743 113),(R Z4306 u86 86),Z6729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7046 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1631 u16 16) u24 24),(R (R Z3118 u108 108) u128 128),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨Z472,(R (R Z7489 u24 24) u88 88),Z472,Z472⟩,(R u44 Z2139 44),Z3496,(R Z5206 u86 86)⟩,⟨⟨Z986,Z7766,Z986,Z986⟩,(R u113 Z2573 113),Z3823,(R (R Z5717 u96 96) u102 102)⟩,⟨(R u90 Z1326 90),(R u127 Z2837 127),(R Z4652 u106 106),(R (R Z6803 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7097,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1765,(R u126 (R u110 Z3213 110) 126),(R (R Z5023 u76 76) u102 102)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u44 Z2245 44),Z3578,(R Z5283 u102 102)⟩,⟨(R Z1021 u88 88),(R u113 Z2634 113),(R (R Z3978 u72 72) u78 78),(R Z5794 u102 102)⟩,⟨Z1364,(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z4776 u72 72),(R (R Z6887 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6949 u24 24) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1418 u26 26),(R (R Z2990 u26 26) u62 62),(R (R Z4873 u72 72) u102 102)⟩,⟨⟨Z262,(R (R Z7209 u24 24) u88 88),Z262,Z262⟩,(R Z1920 u102 102),Z3320,(R (R Z5082 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7555 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2528 113),Z3642,(R (R Z5382 u86 86) u102 102)⟩,⟨Z1129,(R u100 Z2693 100),(R Z4178 u78 78),Z6031⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6994 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1503,(R u127 Z3062 127),(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z7317 u24 24) u88 88),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R (R Z2027 u71 71) u104 104) u111 111),Z3420,(R (R Z5163 u78 78) u102 102)⟩,⟨⟨Z965,Z7646,Z965,Z965⟩,(R u49 Z2545 49),Z3771,(R Z5492 u106 106)⟩,⟨Z1287,Z2765,Z4422,(R Z6741 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7072,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z3123 u108 108) u128 128),(R (R Z4959 u76 76) u106 106)⟩,⟨⟨(R Z484 u26 26),(R (R Z7498 u24 24) u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2146,Z3521,(R Z5240 u106 106)⟩,⟨⟨Z999,(R Z7801 u104 104),Z999,Z999⟩,(R u113 Z2577 113),Z3842,(R (R Z5722 u96 96) u102 102)⟩,⟨(R u90 Z1330 90),(R u127 Z2847 127),(R (R Z4738 u72 72) u76 76),Z6808⟩⟩,⟨⟨⟨(R Z163 u36 36),Z7116,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u100 Z1797 100),(R u126 (R u110 Z3223 110) 126),(R (R Z5029 u76 76) u106 106)⟩,⟨⟨Z688,(R (R Z7522 u24 24) u88 88),Z688,Z688⟩,(R (R u44 (R Z2263 u36 36) 44) u48 48),Z3595,(R Z5296 u106 106)⟩,⟨Z1046,Z2652,(R (R Z4006 u72 72) u96 96),(R (R Z5800 u102 102) u106 106)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u49 Z2920 49),(R (R Z4787 u72 72) u86 86),Z6902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6953 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1435 90),(R u126 Z3002 126),(R (R Z4878 u72 72) u109 109)⟩,⟨⟨Z272,Z7219,Z272,Z272⟩,Z1928,Z3355,(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R Z886 u26 26),(R (R Z7566 u24 24) u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,(R u113 Z2532 113),Z3661,(R (R Z5388 u86 86) u102 102)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R u49 Z2707 49),(R Z4254 u86 86),(R (R (R Z6375 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u126 (R u90 Z1533 90) 126),Z3082,(R (R Z4928 u76 76) u102 102)⟩,⟨⟨Z406,(R (R Z7400 u24 24) u88 88),Z406,Z406⟩,Z2040,Z3456,(R (R Z5178 u78 78) u109 109)⟩,⟨⟨Z972,(R Z7672 u104 104),Z972,Z972⟩,(R u49 Z2549 49),Z3797,(R (R Z5618 u102 102) u106 106)⟩,⟨(R u90 Z1318 90),(R Z2778 u62 62),Z4482,(R (R Z6765 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7083 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 (R u126 Z3152 126) 127),(R Z4989 u76 76)⟩,⟨⟨(R u15 Z519 15),(R (R Z7502 u24 24) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2156,Z3531,(R (R Z5259 u96 96) u102 102)⟩,⟨Z1006,(R u49 Z2598 49),Z3849,(R (R Z5735 u96 96) u106 106)⟩,⟨(R u90 Z1335 90),Z2859,(R (R (R Z4744 u72 72) u76 76) u106 106),Z6817⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z7174 u24 24) u88 88),(R Z167 u36 36),(R Z167 u36 36)⟩,(R u100 Z1847 100),(R u63 Z3235 63),(R (R Z5039 u76 76) u106 106)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z7529 u24 24) u88 88),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u63 (R u15 Z2417 15) 63),Z3615,(R (R Z5320 u86 86) u106 106)⟩,⟨(R Z1074 u86 86),(R Z2670 u36 36),(R Z4074 u76 76),(R Z5814 u102 102)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u113 Z2943 113),(R (R (R Z4794 u72 72) u86 86) u109 109),(R Z6910 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1470,(R u63 Z3037 63),(R (R Z4889 u72 72) u109 109)⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z7276 u104 104),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,Z1936,Z3380,(R Z5136 u78 78)⟩,⟨⟨(R u90 Z904 90),(R Z7598 u104 104),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u113 Z2536 113),Z3703,(R Z5415 u86 86)⟩,⟨Z1235,(R u113 Z2732 113),(R (R Z4278 u86 86) u102 102),Z6719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7034,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u44 Z3091 44),(R Z4935 u76 76)⟩,⟨⟨(R u65 Z440 65),(R (R Z7410 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z2131 u106 106) u109 109),Z3489,(R (R Z5199 u86 86) u102 102)⟩,⟨⟨Z979,(R Z7741 u104 104),Z979,Z979⟩,(R u113 Z2569 113),Z3813,(R Z5661 u96 96)⟩,⟨(R u90 Z1322 90),(R u63 Z2814 63),(R (R Z4520 u96 96) u102 102),(R (R Z6794 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1735 u36 36),(R u126 Z3208 126),(R (R Z5009 u76 76) u96 96)⟩,⟨⟨(R u44 Z580 44),(R (R Z7509 u24 24) u88 88),(R u44 Z580 44),(R u44 Z580 44)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3553,(R Z5277 u102 102)⟩,⟨Z1016,(R u113 Z2623 113),Z3868,(R Z5750 u96 96)⟩,⟨(R u90 Z1340 90),(R Z2884 u24 24),(R (R (R Z4759 u72 72) u78 78) u102 102),Z6840⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7199,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R u100 Z1865 100) u104 104) u108 108),(R u127 Z3254 127),(R (R Z5057 u78 78) u86 86)⟩,⟨⟨(R u15 Z739 15),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u49 Z2511 49),Z3619,(R Z5355 u86 86)⟩,⟨Z1084,Z2678,(R Z4116 u76 76),Z5825⟩,⟨Z1401,(R u113 Z2955 113),(R (R Z4827 u72 72) u96 96),(R (R Z6932 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6943,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1412,(R (R Z2987 u26 26) u62 62),(R (R (R Z4869 u72 72) u102 102) u106 106)⟩,⟨⟨(R u65 Z239 65),(R (R Z7206 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1896,(R u63 Z3273 63),(R (R (R Z5079 u78 78) u86 86) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2525 113),Z3637,(R (R Z5367 u86 86) u96 96)⟩,⟨Z1095,(R u100 Z2690 100),(R (R Z4154 u78 78) u102 102),(R Z5850 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1497 u77 77) u95 95),(R u127 Z3056 127),(R (R (R Z4910 u76 76) u78 78) u96 96)⟩,⟨⟨(R u15 Z320 15),(R (R Z7310 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1978,Z3412,(R (R (R Z5158 u78 78) u102 102) u106 106)⟩,⟨⟨Z941,(R Z7617 u104 104),Z941,Z941⟩,(R u49 Z2542 49),Z3756,(R Z5481 u106 106)⟩,⟨(R u90 Z1264 90),(R u113 Z2744 113),(R Z4308 u86 86),(R (R Z6734 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7054 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3119 u128 128),(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R Z480 u26 26),(R (R Z7490 u24 24) u88 88),(R Z480 u26 26),(R Z480 u26 26)⟩,(R u44 Z2140 44),Z3498,(R Z5215 u106 106)⟩,⟨⟨Z990,Z7767,Z990,Z990⟩,(R u113 Z2574 113),Z3829,(R (R (R Z5718 u96 96) u102 102) u106 106)⟩,⟨(R u90 Z1327 90),(R u127 Z2840 127),(R Z4668 u106 106),(R (R Z6804 u24 24) u88 88)⟩⟩,⟨⟨⟨Z141,Z7099,Z141,Z141⟩,(R Z1788 u36 36),(R u126 (R u110 Z3220 110) 126),(R (R (R Z5024 u76 76) u102 102) u109 109)⟩,⟨⟨(R u15 Z622 15),(R (R Z7519 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u44 Z2246 44),Z3581,Z5290⟩,⟨(R Z1022 u88 88),(R u113 Z2635 113),(R Z3982 u72 72),(R (R Z5796 u102 102) u106 106)⟩,⟨Z1369,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z4777 u72 72) u106 106),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6950 u24 24) u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u90 Z1422 90),(R (R Z2991 u26 26) u62 62),(R (R Z4874 u72 72) u102 102)⟩,⟨⟨Z263,(R (R Z7212 u24 24) u88 88),Z263,Z263⟩,(R (R Z1922 u102 102) u109 109),Z3324,(R (R Z5085 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7556 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2529 113),Z3644,(R (R (R Z5383 u86 86) u102 102) u106 106)⟩,⟨(R Z1153 u24 24),Z2695,(R Z4182 u78 78),Z6043⟩⟩,⟨⟨⟨Z35,Z6999,Z35,Z35⟩,Z1508,(R u127 Z3063 127),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z7318 u24 24) u88 88),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R Z2028 u71 71) u104 104) u111 111),Z3434,(R (R Z5167 u78 78) u109 109)⟩,⟨⟨Z966,Z7651,Z966,Z966⟩,(R u49 Z2546 49),Z3774,(R (R Z5599 u96 96) u102 102)⟩,⟨(R u90 Z1315 90),(R Z2774 u62 62),(R Z4426 u96 96),Z6746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z3137 63),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R Z485 u26 26),(R (R Z7499 u24 24) u88 88),(R Z485 u26 26),(R Z485 u26 26)⟩,(R u44 Z2150 44),Z3522,Z5244⟩,⟨⟨Z1000,(R Z7832 u104 104),Z1000,Z1000⟩,(R u49 Z2595 49),Z3843,(R (R Z5723 u96 96) u102 102)⟩,⟨(R u90 Z1331 90),(R u127 Z2849 127),(R (R (R Z4740 u72 72) u76 76) u96 96),(R Z6811 u104 104)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z7129,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u100 Z1798 100),(R (R u126 Z3225 126) u128 128),(R (R Z5031 u76 76) u109 109)⟩,⟨⟨(R Z692 u16 16),(R (R Z7523 u24 24) u88 88),(R Z692 u16 16),(R Z692 u16 16)⟩,(R (R u44 (R Z2264 u36 36) 44) u48 48),Z3602,Z5300⟩,⟨Z1048,Z2656,(R (R Z4014 u72 72) u102 102),(R (R Z5802 u102 102) u109 109)⟩,⟨(R Z1389 u95 95),(R u49 Z2921 49),(R (R (R Z4788 u72 72) u86 86) u96 96),(R (R Z6903 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6956 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1445 u76 76) u96 96),(R u126 (R u90 Z3004 90) 126),(R Z4881 u72 72)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z7220 u104 104),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1930,Z3357,(R Z5125 u78 78)⟩,⟨⟨Z887,Z7586,Z887,Z887⟩,(R u113 Z2533 113),Z3663,(R (R Z5400 u86 86) u106 106)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u49 Z2719 49),(R Z4262 u86 86),Z6713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7020 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u44 Z3085 44),(R (R Z4930 u76 76) u106 106)⟩,⟨⟨(R u1 Z414 1),(R (R Z7401 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2046,Z3460,(R Z5193 u86 86)⟩,⟨⟨Z973,Z7677,Z973,Z973⟩,(R u49 Z2550 49),Z3799,(R Z5623 u102 102)⟩,⟨(R u90 Z1319 90),(R u126 Z2781 126),(R Z4494 u109 109),(R (R Z6779 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7084 u24 24) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1712,(R u127 (R u126 Z3154 126) 127),(R (R (R Z5003 u76 76) u96 96) u102 102)⟩,⟨⟨(R u15 Z531 15),(R (R Z7503 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2189,Z3536,(R (R Z5261 u96 96) u106 106)⟩,⟨Z1010,(R u49 Z2610 49),Z3854,(R (R Z5736 u96 96) u106 106)⟩,⟨(R u90 Z1337 90),Z2871,(R (R Z4748 u72 72) u76 76),Z6827⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z7188 u24 24) u88 88),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u100 Z1848 100),(R u63 Z3238 63),(R (R Z5040 u76 76) u106 106)⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R (R Z7530 u24 24) u88 88),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R u63 (R u15 Z2420 15) 63),Z3616,(R (R Z5341 u86 86) u96 96)⟩,⟨Z1081,(R Z2671 u36 36),(R (R Z4096 u76 76) u106 106),(R (R Z5818 u106 106) u109 109)⟩,⟨Z1394,(R u113 Z2946 113),(R (R Z4796 u72 72) u86 86),Z6914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6969,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1471,(R u127 Z3045 127),(R Z4891 u72 72)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z7290,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,Z1937,Z3393,(R (R (R Z5139 u78 78) u96 96) u102 102)⟩,⟨⟨(R u90 Z905 90),(R Z7605 u104 104),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u113 Z2537 113),Z3704,(R Z5436 u106 106)⟩,⟨(R Z1256 u26 26),(R u113 Z2733 113),(R Z4282 u86 86),Z6721⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7035,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1627 u16 16) u24 24),Z3099,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u65 Z441 65),Z7445,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z2133 u106 106),Z3491,(R (R Z5201 u86 86) u106 106)⟩,⟨⟨Z980,Z7746,Z980,Z980⟩,(R u113 Z2570 113),Z3814,(R Z5690 u106 106)⟩,⟨(R u90 Z1323 90),(R u63 Z2815 63),(R Z4522 u96 96),(R (R Z6795 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7092 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1736 u36 36),(R u126 (R u110 Z3209 110) 126),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨(R u44 Z581 44),(R (R Z7510 u24 24) u88 88),(R u44 Z581 44),(R u44 Z581 44)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3557,(R (R Z5278 u102 102) u106 106)⟩,⟨(R Z1017 u88 88),(R u113 Z2624 113),Z3875,(R (R Z5789 u102 102) u106 106)⟩,⟨Z1341,Z2886,(R (R Z4766 u72 72) u78 78),Z6846⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7202 u24 24) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R u100 Z1866 100) u104 104) u108 108),(R u127 Z3257 127),(R (R Z5064 u78 78) u102 102)⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R (R Z7543 u24 24) u88 88),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,(R u49 Z2514 49),Z3620,(R Z5361 u86 86)⟩,⟨Z1085,(R u100 Z2679 100),(R Z4122 u78 78),(R Z5830 u109 109)⟩,⟨Z1402,(R u113 Z2956 113),(R Z4836 u72 72),Z6933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6947 u24 24) u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1413,(R (R Z2988 u26 26) u62 62),(R (R Z4870 u72 72) u102 102)⟩,⟨⟨Z249,(R (R Z7207 u24 24) u88 88),Z249,Z249⟩,(R (R Z1918 u102 102) u109 109),Z3317,(R (R Z5080 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u113 Z2526 113),Z3639,(R (R Z5370 u86 86) u96 96)⟩,⟨Z1096,Z2691,(R Z4158 u78 78),(R Z5854 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6986,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1500,(R u127 Z3057 127),(R (R (R Z4912 u76 76) u78 78) u102 102)⟩,⟨⟨Z357,(R (R Z7311 u24 24) u88 88),Z357,Z357⟩,Z2001,Z3417,(R (R Z5159 u78 78) u102 102)⟩,⟨⟨Z948,Z7644,Z948,Z948⟩,(R u49 Z2543 49),Z3763,(R Z5488 u106 106)⟩,⟨(R u90 Z1265 90),(R u113 Z2745 113),Z4322,Z6735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7068 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3120 u108 108) u128 128),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R Z482 u26 26),(R (R Z7491 u24 24) u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,Z2144,Z3508,(R Z5236 u96 96)⟩,⟨⟨(R Z995 u24 24),Z7768,(R Z995 u24 24),(R Z995 u24 24)⟩,(R u113 Z2575 113),Z3830,(R (R Z5719 u96 96) u102 102)⟩,⟨(R u90 Z1328 90),(R u127 Z2841 127),Z4688,(R (R Z6805 u24 24) u88 88)⟩⟩,⟨⟨⟨Z146,(R Z7100 u104 104),Z146,Z146⟩,(R Z1789 u36 36),(R u126 Z3221 126),(R (R Z5026 u76 76) u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z7520 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u44 Z2252 44),Z3586,(R Z5292 u106 106)⟩,⟨Z1023,(R u113 Z2636 113),(R (R Z3986 u72 72) u86 86),(R (R (R Z5797 u102 102) u106 106) u109 109)⟩,⟨Z1371,(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z4781 u72 72),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6951 u24 24) u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u90 Z1424 90),(R u126 Z2992 126),(R (R Z4876 u72 72) u106 106)⟩,⟨⟨Z267,(R (R Z7213 u24 24) u88 88),Z267,Z267⟩,Z1925,Z3351,(R (R Z5086 u78 78) u86 86)⟩,⟨⟨Z864,(R (R Z7564 u24 24) u88 88),Z864,Z864⟩,(R u113 Z2530 113),Z3647,(R (R Z5384 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z2700,(R Z4190 u86 86),Z6111⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1514,Z3068,(R Z4924 u76 76)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z7319 u24 24) u88 88),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z2033,Z3452,(R (R Z5175 u78 78) u106 106)⟩,⟨⟨Z967,(R Z7660 u104 104),Z967,Z967⟩,(R u49 Z2547 49),Z3793,(R (R Z5601 u96 96) u106 106)⟩,⟨(R u90 Z1316 90),(R Z2775 u62 62),(R Z4470 u96 96),(R (R Z6750 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7079,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3140 63),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z7500 u24 24) u88 88),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u44 Z2151 44),Z3525,Z5245⟩,⟨⟨Z1004,Z7852,Z1004,Z1004⟩,(R u49 Z2596 49),Z3847,(R (R Z5727 u96 96) u109 109)⟩,⟨(R u90 Z1332 90),(R u127 Z2850 127),(R (R (R Z4742 u72 72) u76 76) u102 102),Z6812⟩⟩,⟨⟨⟨(R Z165 u36 36),Z7131,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u100 Z1799 100),(R u63 Z3232 63),(R Z5033 u76 76)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R (R u44 (R Z2268 u36 36) 44) u48 48),Z3613,Z5301⟩,⟨(R Z1070 u86 86),Z2665,(R (R Z4058 u76 76) u86 86),(R Z5804 u102 102)⟩,⟨(R (R Z1390 u75 75) u95 95),(R u49 Z2932 49),(R (R (R Z4790 u72 72) u86 86) u102 102),Z6905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6957 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1452,(R u90 Z3006 90),(R (R Z4886 u72 72) u106 106)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z7254,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1931,Z3359,(R (R Z5129 u78 78) u102 102)⟩,⟨⟨(R Z888 u26 26),(R Z7590 u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u113 Z2534 113),Z3686,(R (R Z5403 u86 86) u109 109)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R u113 Z2727 113),(R Z4266 u86 86),(R (R Z6717 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7021 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u63 (R u15 Z1569 15) 63),Z3086,(R Z4931 u76 76)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2107,Z3465,(R Z5195 u86 86)⟩,⟨⟨Z974,Z7685,Z974,Z974⟩,(R u49 Z2551 49),Z3800,(R (R Z5654 u96 96) u102 102)⟩,⟨(R u90 Z1320 90),(R u126 Z2790 126),Z4506,Z6783⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7085 u24 24) u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1733 u36 36),(R u127 Z3163 127),(R (R (R Z5005 u76 76) u96 96) u106 106)⟩,⟨⟨Z567,(R (R Z7504 u24 24) u88 88),Z567,Z567⟩,(R u44 Z2191 44),Z3538,(R Z5265 u96 96)⟩,⟨Z1011,(R u113 Z2621 113),Z3861,(R (R Z5738 u96 96) u109 109)⟩,⟨(R u90 Z1338 90),Z2873,(R (R Z4749 u72 72) u76 76),Z6829⟩⟩,⟨⟨⟨(R u100 Z183 100),Z7191,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u100 Z1854 100),(R u63 Z3247 63),(R (R Z5042 u76 76) u109 109)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3617,(R Z5350 u86 86)⟩,⟨Z1082,(R Z2672 u36 36),(R Z4098 u76 76),(R Z5820 u106 106)⟩,⟨Z1399,(R u113 Z2952 113),(R (R Z4797 u72 72) u86 86),Z6917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1482,(R u127 Z3049 127),(R Z4901 u72 72)⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R Z7293 u24 24) u88 88),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,Z1940,Z3395,(R (R Z5140 u78 78) u96 96)⟩,⟨⟨(R Z913 u86 86),Z7611,(R Z913 u86 86),(R Z913 u86 86)⟩,(R u113 Z2538 113),Z3726,(R (R Z5457 u96 96) u106 106)⟩,⟨(R Z1259 u26 26),(R u113 Z2738 113),(R Z4290 u86 86),Z6723⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1629 u16 16),Z3106,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨(R u65 Z452 65),(R Z7472 u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z2134 u106 106) u109 109),Z3493,(R Z5202 u86 86)⟩,⟨⟨Z984,(R Z7752 u104 104),Z984,Z984⟩,(R u113 Z2571 113),Z3816,(R Z5693 u109 109)⟩,⟨(R u90 Z1324 90),(R u63 Z2826 63),(R Z4590 u102 102),(R (R Z6796 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7093 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1737,(R u126 (R u110 Z3211 110) 126),(R (R Z5021 u76 76) u102 102)⟩,⟨⟨(R u44 Z585 44),(R (R Z7511 u24 24) u88 88),(R u44 Z585 44),(R u44 Z585 44)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3559,(R Z5279 u102 102)⟩,⟨(R Z1018 u88 88),(R u113 Z2632 113),Z3881,(R Z5790 u102 102)⟩,⟨Z1343,(R (R Z2906 u104 104) u128 128),(R (R Z4768 u72 72) u86 86),Z6861⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7203 u24 24) u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z5070 u78 78)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7544 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2515 49),Z3632,(R (R (R Z5364 u86 86) u96 96) u102 102)⟩,⟨Z1086,(R u100 Z2681 100),(R (R Z4126 u78 78) u86 86),Z5835⟩,⟨Z1403,(R u113 Z2958 113),(R (R Z4840 u72 72) u102 102),Z6935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6948 u24 24) u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1414,(R Z2989 u26 26),(R (R (R Z4871 u72 72) u102 102) u109 109)⟩,⟨⟨Z261,(R (R (R Z7208 u24 24) u88 88) u104 104),Z261,Z261⟩,(R (R Z1919 u102 102) u109 109),Z3318,(R (R (R Z5081 u78 78) u86 86) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7554 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2527 113),Z3641,(R (R Z5371 u86 86) u96 96)⟩,⟨(R Z1100 u24 24),(R u100 Z2692 100),(R (R Z4170 u78 78) u109 109),(R (R Z5973 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1502,(R u127 Z3061 127),(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨Z366,(R (R (R Z7313 u24 24) u88 88) u104 104),Z366,Z366⟩,(R (R (R Z2025 u71 71) u104 104) u111 111),Z3418,(R (R Z5162 u78 78) u102 102)⟩,⟨⟨Z960,(R Z7645 u104 104),Z960,Z960⟩,(R u49 Z2544 49),Z3765,(R (R Z5489 u106 106) u109 109)⟩,⟨(R u90 Z1268 90),Z2753,(R Z4326 u96 96),Z6737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7069,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z3122 u108 108) u128 128),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z483 u26 26),(R Z483 u26 26)⟩,Z2145,Z3517,(R Z5238 u102 102)⟩,⟨⟨Z998,(R Z7800 u104 104),Z998,Z998⟩,(R u113 Z2576 113),Z3832,(R (R (R Z5720 u96 96) u102 102) u109 109)⟩,⟨(R u90 Z1329 90),(R u127 Z2846 127),(R (R (R Z4735 u72 72) u76 76) u86 86),Z6807⟩⟩,⟨⟨⟨Z158,Z7104,Z158,Z158⟩,(R u100 Z1796 100),(R u126 (R u110 Z3222 110) 126),(R (R Z5027 u76 76) u102 102)⟩,⟨⟨Z676,(R (R Z7521 u24 24) u88 88),Z676,Z676⟩,(R u44 Z2258 44),Z3591,(R Z5295 u106 106)⟩,⟨Z1025,Z2647,(R Z4002 u72 72),(R (R Z5799 u102 102) u106 106)⟩,⟨Z1376,Z2912,(R Z4782 u72 72),Z6898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1429,(R u126 (R u90 Z2998 90) 126),(R Z4877 u72 72)⟩,⟨⟨Z270,(R (R Z7214 u24 24) u88 88),Z270,Z270⟩,Z1927,Z3352,(R (R Z5095 u78 78) u106 106)⟩,⟨⟨(R Z885 u26 26),(R (R Z7565 u24 24) u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u113 Z2531 113),Z3649,(R (R Z5387 u86 86) u102 102)⟩,⟨Z1168,(R u49 Z2706 49),Z4206,(R (R (R Z6373 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7009 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1525 u26 26) u62 62),Z3071,(R (R Z4926 u76 76) u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z7399 u24 24) u88 88),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z2034,Z3455,(R (R Z5176 u78 78) u106 106)⟩,⟨⟨Z970,(R Z7667 u104 104),Z970,Z970⟩,(R u49 Z2548 49),Z3794,(R Z5606 u96 96)⟩,⟨(R u90 Z1317 90),Z2776,(R Z4478 u102 102),(R Z6757 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7082 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 (R u126 Z3151 126) 127),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u15 Z518 15),(R (R Z7501 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u44 Z2152 44),Z3527,Z5255⟩,⟨Z1005,(R u49 Z2597 49),Z3848,(R (R Z5732 u96 96) u106 106)⟩,⟨(R u90 Z1334 90),(R u127 Z2852 127),(R (R Z4743 u72 72) u76 76),Z6816⟩⟩,⟨⟨⟨(R Z166 u36 36),Z7149,(R Z166 u36 36),(R Z166 u36 36)⟩,Z1817,(R u63 Z3234 63),(R (R (R Z5037 u76 76) u106 106) u109 109)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z7528 u24 24) u88 88),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z2318 u46 46),Z3614,Z5310⟩,⟨(R Z1072 u86 86),(R Z2668 u36 36),(R (R Z4060 u76 76) u86 86),(R Z5805 u102 102)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u113 Z2940 113),(R (R (R Z4792 u72 72) u86 86) u106 106),Z6906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6958 u24 24) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1454,(R u126 (R u90 Z3009 90) 126),(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z7255,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,Z1934,Z3378,(R Z5130 u78 78)⟩,⟨⟨(R Z889 u26 26),Z7595,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u113 Z2535 113),Z3697,(R Z5405 u86 86)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R u113 Z2731 113),(R (R Z4270 u86 86) u96 96),Z6718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7024,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u44 Z3087 44),(R Z4934 u76 76)⟩,⟨⟨(R u1 Z426 1),(R (R Z7409 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z2130 u106 106) u109 109),Z3488,(R (R Z5197 u86 86) u96 96)⟩,⟨⟨Z978,Z7687,Z978,Z978⟩,(R u113 Z2568 113),Z3810,(R Z5655 u96 96)⟩,⟨(R u90 Z1321 90),(R (R Z2802 u86 86) u102 102),(R (R Z4518 u96 96) u102 102),Z6791⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7087 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1734 u36 36),(R u127 Z3165 127),(R (R Z5006 u76 76) u96 96)⟩,⟨⟨Z579,(R (R (R Z7505 u24 24) u88 88) u104 104),Z579,Z579⟩,Z2229,Z3542,(R Z5266 u96 96)⟩,⟨Z1012,(R u113 Z2622 113),Z3866,(R Z5741 u96 96)⟩,⟨(R u90 Z1339 90),(R Z2883 u24 24),(R (R (R Z4752 u72 72) u78 78) u86 86),Z6837⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z7195 u104 104),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u100 Z1860 100),(R u127 Z3253 127),(R Z5054 u76 76)⟩,⟨⟨(R u15 Z734 15),(R (R Z7537 u24 24) u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u49 Z2509 49),Z3618,(R (R Z5354 u86 86) u102 102)⟩,⟨Z1083,(R Z2673 u36 36),(R Z4100 u76 76),(R Z5823 u109 109)⟩,⟨Z1400,(R u113 Z2953 113),(R (R Z4806 u72 72) u106 106),(R (R Z6918 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1495 u95 95),(R u127 Z3050 127),(R (R (R Z4905 u76 76) u78 78) u86 86)⟩,⟨⟨(R u15 Z308 15),(R (R Z7307 u24 24) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1943,Z3397,(R (R Z5146 u78 78) u96 96)⟩,⟨⟨Z917,(R Z7612 u104 104),Z917,Z917⟩,(R u113 Z2540 113),Z3729,(R (R Z5474 u102 102) u106 106)⟩,⟨(R Z1260 u26 26),(R u113 Z2739 113),(R (R Z4294 u86 86) u109 109),Z6728⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7039 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1630 u16 16) u24 24),Z3112,(R (R (R Z4943 u76 76) u86 86) u102 102)⟩,⟨⟨Z459,Z7486,Z459,Z459⟩,(R u44 Z2138 44),Z3495,(R Z5205 u86 86)⟩,⟨⟨Z985,(R Z7753 u104 104),Z985,Z985⟩,(R u113 Z2572 113),Z3817,(R Z5700 u109 109)⟩,⟨(R u90 Z1325 90),(R u127 Z2834 127),(R (R Z4594 u102 102) u106 106),(R (R (R Z6799 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7094 u24 24) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1763 u102 102) u106 106),(R u126 Z3212 126),(R (R (R Z5022 u76 76) u102 102) u106 106)⟩,⟨⟨(R Z586 u16 16),(R (R Z7512 u24 24) u88 88),(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z2241 u75 75) u111 111),Z3560,(R Z5282 u102 102)⟩,⟨(R Z1019 u88 88),(R u113 Z2633 113),Z3882,(R (R Z5791 u102 102) u109 109)⟩,⟨Z1355,(R (R Z2907 u88 88) u128 128),(R (R Z4775 u72 72) u102 102),Z6883⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7204 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R u100 Z1870 100) u104 104) u108 108),(R u63 Z3269 63),(R Z5071 u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2518 49),Z3633,(R (R Z5365 u86 86) u96 96)⟩,⟨Z1093,(R u100 Z2685 100),(R Z4142 u78 78),(R (R Z5838 u106 106) u109 109)⟩,⟨Z1404,Z2965,(R (R (R Z4850 u72 72) u96 96) u102 102),Z6938⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14957 ok14957)
