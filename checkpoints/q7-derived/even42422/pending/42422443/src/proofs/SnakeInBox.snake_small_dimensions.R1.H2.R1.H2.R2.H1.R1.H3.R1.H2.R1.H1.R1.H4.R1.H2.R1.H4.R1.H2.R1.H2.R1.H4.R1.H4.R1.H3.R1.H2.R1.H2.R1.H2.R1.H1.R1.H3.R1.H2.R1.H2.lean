import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s18640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664004112) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1826852) (lf 1368103) (lf 1368103)) (node (lf 999919527894007962) (lf 115461874925636) (lf 999919527894007962) (lf 999919527894007962)) (lf 8658067577)) (node (node (lf 79174032212100) (lf 524328) (lf 79174032212100) (lf 79174032212100)) (node (lf 16376021140) (lf 15571083368) (lf 16376021140) (lf 16376021140)) (lf 7315693605) (lf 3350935)) (node (node (lf 10403094675) (lf 1080987063388209216) (lf 10403094675) (lf 10403094675)) (node (lf 1035941177349128326) (lf 1099000918718709842) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906676909) (lf 3506545)) (node (node (lf 8043618171440365453450) (lf 1004411577682149384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132995625029) (lf 7969939277134040809492) (lf 51132995625029) (lf 51132995625029)) (lf 16577880279) (lf 11678277678))) (node (node (node (lf 1597575) (lf 774704900767809564) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 127550328922148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12839492374438441861148) (lf 134154915053656) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3285391)) (node (node (lf 24740957921293) (lf 783720897457799212) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738222026797) (lf 111057050353724) (lf 35738222026797) (lf 35738222026797)) (lf 16577798375) (lf 3227975)) (node (node (lf 10537312403) (lf 131955757547606) (lf 10537312403) (lf 10537312403)) (node (lf 1663117) (lf 7231790284410349322248) (lf 1663117) (lf 1663117)) (lf 16040911023) (lf 3359103)) (node (node (lf 720662262378037388) (lf 12818939916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119311307530437) (lf 107756703416356) (lf 119311307530437) (lf 119311307530437)) (lf 8255266875) (lf 963872585778118714))) (node (node (node (lf 4630814725) (lf 10469507100) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 1062940778773078054) (lf 59927477723179) (lf 59927477723179)) (node (lf 12987084341976450695200) (lf 127550328897596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 5301739535) (lf 9298113870836938735660) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 107758515617860) (lf 1564847) (lf 1564847)) (lf 131957033582820) (lf 3490135)) (node (node (lf 1237127) (lf 9298113889528636407886) (lf 1237127) (lf 1237127)) (node (lf 13893165199) (lf 81373255860236) (lf 13893165199) (lf 13893165199)) (lf 7852679251) (lf 981891930814890000)) (node (node (lf 1269903) (lf 1062926485121916940) (lf 1269903) (lf 1269903)) (node (lf 1761367) (lf 107763280150566) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804) (lf 14631329882))) (node (node (node (lf 11208302727) (lf 9298113862040845713436) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 14966882372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1876131) (lf 1098997064119582808) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 1224996691971784712) (lf 983094) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1459221259480481796) (lf 945866978798223434) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846250155) (lf 3490145)) (node (node (lf 1777825) (lf 122605479125012) (lf 1777825) (lf 1777825)) (node (lf 102158438020455122562727954) (lf 93468420816916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727597867093) (lf 123156241842216)) (node (node (lf 10805813393) (lf 909808494965243924) (lf 10805813393) (lf 10805813393)) (node (lf 66526426882133) (lf 11945869362) (lf 66526426882133) (lf 66526426882133)) (lf 2105595) (lf 963886879429279828)))) (node (node (node (node (lf 155655) (lf 9297942718657935556624) (lf 155655) (lf 155655)) (node (lf 95668720124038) (lf 122608700391460) (lf 95668720124038) (lf 95668720124038)) (node (lf 53332555817045) (lf 129755526299716) (lf 53332555817045) (lf 53332555817045)) (lf 8658034801)) (node (node (lf 5033385995) (lf 13825065000) (lf 5033385995) (lf 5033385995)) (node (lf 33539064487979) (lf 16375513183) (lf 33539064487979) (lf 33539064487979)) (lf 15906709733) (lf 3473729)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (node (lf 58829979639883) (lf 1062968266563772504) (lf 58829979639883) (lf 58829979639883)) (lf 7584211023) (lf 3277173)) (node (node (lf 51129505521677) (lf 74773166784520) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734814781461) (lf 93464662720548) (lf 46734814781461) (lf 46734814781461)) (lf 66528440295513) (lf 107214866432054))) (node (node (node (lf 1335443) (lf 10469310492) (lf 1335443) (lf 1335443)) (node (lf 102815948431499) (lf 12819152934) (lf 102815948431499) (lf 102815948431499)) (node (lf 778327) (lf 129757942218856) (lf 778327) (lf 778327)) (lf 3211529)) (node (node (lf 95118293049483) (lf 102266124582956) (lf 95118293049483) (lf 95118293049483)) (node (lf 68723570860077) (lf 14966030396) (lf 68723570860077) (lf 68723570860077)) (lf 16040911015) (lf 3195211)) (node (node (lf 10537312389) (lf 131956025983066) (lf 10537312389) (lf 10537312389)) (node (lf 1613965) (lf 97865662087176) (lf 1613965) (lf 1613965)) (lf 1657386792662171752) (lf 3506559)) (node (node (lf 87971467526284) (lf 882782499154460684) (lf 87971467526284) (lf 87971467526284)) (node (lf 117112149942421) (lf 1044942872669356068) (lf 117112149942421) (lf 117112149942421)) (lf 16980598971) (lf 1135009371618508858))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 14966669354) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153045214564909216) (lf 9002956971651933814852) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326229)) (node (node (lf 9731956875) (lf 11677466670) (lf 9731956875) (lf 9731956875)) (node (lf 1597507) (lf 1062972120760156228) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 3391835)) (node (node (lf 1237141) (lf 1008919574282502222) (lf 1237141) (lf 1237141)) (node (lf 1695889) (lf 9395732492) (lf 1695889) (lf 1695889)) (lf 16577896691) (lf 837759151358033948)) (node (node (lf 1564823) (lf 1004393986301149204) (lf 1564823) (lf 1564823)) (node (lf 65426781003847) (lf 127554489745446) (lf 65426781003847) (lf 65426781003847)) (lf 141304224719085) (lf 16107044931))) (node (node (node (lf 11208417415) (lf 94561624227880) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 13557555274) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990891) (lf 3162411)) (node (node (lf 9731956873) (lf 116560715481146) (lf 9731956873) (lf 9731956873)) (node (lf 14295801989) (lf 111057050501194) (lf 14295801989) (lf 14295801989)) (lf 68727060930605) (lf 3228003)) (node (node (lf 6107144219) (lf 630578720997998600) (lf 6107144219) (lf 6107144219)) (node (lf 118211795902611) (lf 108861583835156) (lf 118211795902611) (lf 118211795902611)) (lf 13724936101522781798484) (lf 107213926875180)) (node (node (lf 303139) (lf 972858889748545556) (lf 303139) (lf 303139)) (node (lf 1549291054346977364) (lf 11946131506) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2105535) (lf 1080981569252753494)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 122609103093796) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133398294557) (lf 129755928952906) (lf 51133398294557) (lf 51133398294557)) (lf 8657969217)) (node (node (lf 11476787339) (lf 15033172008) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109995) (lf 1004411580500721714) (lf 138001260109995) (lf 138001260109995)) (lf 15906676933) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12175328519691862294538) (lf 127550328922204) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7449731119) (lf 3449251)) (node (node (lf 51131384569869) (lf 1062972116733624328) (lf 51131384569869) (lf 51131384569869)) (node (lf 51133264076821) (lf 13288128548) (lf 51133264076821) (lf 51133264076821)) (lf 13872528070710259515496) (lf 116561319460918))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1004410480183771174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827031) (lf 97862709379122) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 11611021453) (lf 116559775957036) (lf 11611021453) (lf 11611021453)) (node (lf 68723839311901) (lf 891820484734795844) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3342667)) (node (node (lf 1745045) (lf 15033368672) (lf 1745045) (lf 1745045)) (node (lf 1695823) (lf 9127559176) (lf 1695823) (lf 1695823)) (lf 132507192107241) (lf 89619861667856)) (node (node (lf 778263) (lf 945832893937762316) (lf 778263) (lf 778263)) (node (lf 134704738771093) (lf 1044953867785797668) (lf 134704738771093) (lf 134704738771093)) (lf 9298289549712696230074) (lf 119857706909760))) (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (node (lf 15839109290) (lf 1062972119015325738) (lf 15839109290) (lf 15839109290)) (node (lf 942183) (lf 8707908145663846449220) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 13892706443) (lf 119858445107246) (lf 13892706443) (lf 13892706443)) (node (lf 680003) (lf 1004418178912763974) (lf 680003) (lf 680003)) (lf 7449960523) (lf 3277149)) (node (node (lf 1777815) (lf 981901275053113428) (lf 1777815) (lf 1777815)) (node (lf 16175079569) (lf 127552744914956) (lf 16175079569) (lf 16175079569)) (lf 16577880275) (lf 954852741669879836)) (node (node (lf 1318945) (lf 14966489108) (lf 1318945) (lf 1318945)) (node (lf 119311441748167) (lf 972868784883204134) (lf 119311441748167) (lf 119311441748167)) (lf 140754468946156) (lf 16912769148))) (node (node (node (lf 1122313) (lf 94566053412904) (lf 1122313) (lf 1122313)) (node (lf 63225878437907) (lf 14966997074) (lf 63225878437907) (lf 63225878437907)) (lf 1990819) (lf 3522863)) (node (node (lf 720655664502898824) (lf 14227767360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12027736550504854511682) (lf 1062972121162809418) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104396091627) (lf 3178861)) (node (node (lf 10537361547) (lf 1004393985495842824) (lf 10537361547) (lf 10537361547)) (node (lf 8929188018558074372242) (lf 127553281785876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980549861) (lf 13087637548)) (node (node (lf 1368227) (lf 1044916484390510612) (lf 1368227) (lf 1368227)) (node (lf 15101272277) (lf 13288128572) (lf 15101272277) (lf 15101272277)) (lf 2056383) (lf 123158389522528)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (node (lf 1333122667058085896) (lf 122610042732580) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 68725987057693) (lf 134154512400466) (lf 68725987057693) (lf 68725987057693)) (lf 141304157569248)) (node (node (lf 13624500363) (lf 1008922871206674472) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998078634) (lf 122607492628530) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7047274567) (lf 3293509)) (node (node (lf 1243039678521843730) (lf 14228062292) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 129207314800843) (lf 1099008066416705644) (lf 129207314800843) (lf 129207314800843)) (lf 16175194287) (lf 3375485)) (node (node (lf 85837127663781805736230924) (lf 122604942032908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 64327672045637) (lf 753700) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710125199448) (lf 102265520652346))) (node (node (node (lf 2483134469) (lf 95667980976156) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1004421475300212774) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332555800609) (lf 972888576092618812) (lf 53332555800609) (lf 53332555800609)) (lf 3326221)) (node (node (lf 6346382602072256233604) (lf 11543707692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516155) (lf 945863680263340100) (lf 516155) (lf 516155)) (lf 66527500738601) (lf 3227987)) (node (node (lf 14295408773) (lf 16912449656) (lf 14295408773) (lf 14295408773)) (node (lf 12322920488879339945998) (lf 74772965195784) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17248952557) (lf 89619861864464)) (node (node (lf 1319055) (lf 76972190040076) (lf 1319055) (lf 1319055)) (node (lf 1098997070630109332) (lf 1099008059235991588) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727329366109) (lf 14228414548))) (node (node (node (lf 4764917767) (lf 8265069172313467502620) (lf 4764917767) (lf 4764917767)) (node (lf 15839109260) (lf 1564732) (lf 15839109260) (lf 15839109260)) (node (lf 1892581) (lf 9002984000946279481426) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (node (lf 1728707) (lf 1044943972181205062) (lf 1728707) (lf 1728707)) (lf 15906726091) (lf 3375457)) (node (node (lf 14563844233) (lf 9298167939321234718810) (lf 14563844233) (lf 14563844233)) (node (lf 50033618214931) (lf 945832893736435724) (lf 50033618214931) (lf 50033618214931)) (lf 16309182643) (lf 94568939094056)) (node (node (lf 4362346513) (lf 882786897200971796) (lf 4362346513) (lf 4362346513)) (node (lf 9076798002144061472918) (lf 127554758180906) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056879) (lf 963883580894396494))) (node (node (node (lf 1188972292932182022) (lf 102258876825640) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1466517) (lf 1564764) (lf 1466517) (lf 1466517)) (lf 7047258181) (lf 3359035)) (node (node (lf 5570207763) (lf 16107044928) (lf 5570207763) (lf 5570207763)) (node (lf 98531217821735768159698950) (lf 122609640112210) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980517101) (lf 3375473)) (node (node (lf 14698111123) (lf 74773166522376) (lf 14698111123) (lf 14698111123)) (node (lf 51133264076883) (lf 81370034962452) (lf 51133264076883) (lf 51133264076883)) (lf 2023543) (lf 981891932693938220)) (node (node (lf 10773348923201055662114) (lf 122606686879780) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51133398212635) (lf 15570108476) (lf 51133398212635) (lf 51133398212635)) (lf 1958079) (lf 85771570872336))))) (node (node (node (node (node (lf 90117) (lf 1134986279256391696) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 122607492284452) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126021967331868826) (lf 118760409858116) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8658067569)) (node (node (lf 1138699) (lf 116553870213160) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 15839256684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7852564549) (lf 3375425)) (node (node (lf 12013707411) (lf 116562057658446) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575395639430) (lf 118753631895640) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980484269) (lf 3539313)) (node (node (lf 1286173) (lf 909801897895477256) (lf 1286173) (lf 1286173)) (node (lf 64327672045651) (lf 8560262109091584475156) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975) (lf 954870335063883822))) (node (node (node (lf 1204363) (lf 85765531172892) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 129749620613156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1826911) (lf 15570108508) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 9887652997285959254020) (lf 9297942734051098345516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738222026781) (lf 122609103093820) (lf 35738222026781) (lf 35738222026781)) (lf 15638257863) (lf 3293511)) (node (node (lf 1220755) (lf 14362280022) (lf 1220755) (lf 1220755)) (node (lf 15906463941) (lf 9127100424) (lf 15906463941) (lf 15906463941)) (lf 16040714415) (lf 3383707)) (node (node (lf 87971467575444) (lf 9396019212) (lf 87971467575444) (lf 87971467575444)) (node (lf 134704738771155) (lf 118753161871396) (lf 134704738771155) (lf 134704738771155)) (lf 8255135803) (lf 981886984287633466))) (node (node (node (lf 9463472261) (lf 954848888547180572) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1062972118746890278) (lf 59926403964941) (lf 59926403964941)) (node (lf 12987084341976450662432) (lf 1062977062656868412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3178773)) (node (node (lf 5301723147) (lf 963864886311043116) (lf 5301723147) (lf 5301723147)) (node (lf 11806492703664705601568) (lf 122608700588100) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15638249700) (lf 3539287)) (node (node (lf 1761431) (lf 8265105228598277226574) (lf 1761431) (lf 1761431)) (node (lf 8781650092016033906830) (lf 9395535884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219) (lf 774708756574732316)) (node (node (lf 1564827) (lf 1062972117002059788) (lf 1564827) (lf 1564827)) (node (lf 48934106587207) (lf 115459861659686) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658288700) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 8043744272225569259548) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 13289119814) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925351) (lf 9003056061838852423768) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 1224996691971768328) (lf 16912449590) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11953940565910645915652) (lf 1004418179181199434) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15772246187) (lf 3514795)) (node (node (lf 1777801) (lf 122606687084582) (lf 1777801) (lf 1777801)) (node (lf 102158438020456222074355730) (lf 97866467393556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 112434676557187077582389332) (lf 131952334995496)) (node (node (lf 15100813469) (lf 1004413777510744084) (lf 15100813469) (lf 15100813469)) (node (lf 66526963769431) (lf 107764085456946) (lf 66526963769431) (lf 66526963769431)) (lf 2105591) (lf 1008922877850550356)))) (node (node (node (node (lf 155659) (lf 9664200720) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 108858027065380) (lf 126455515504802) (lf 126455515504802)) (node (lf 68725987057755) (lf 134153572876356) (lf 68725987057755) (lf 68725987057755)) (lf 8658034785)) (node (node (lf 9597722763) (lf 14227767336) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 16376389748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443580645) (lf 3506497)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (node (lf 12175328519692063694914) (lf 1062972122102333528) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7584210991) (lf 3309941)) (node (node (lf 33537050976269) (lf 122604674056200) (lf 33537050976269) (lf 33537050976269)) (node (lf 64327135158293) (lf 11945787428) (lf 64327135158293) (lf 64327135158293)) (lf 70926621122665) (lf 10939269174))) (node (node (node (lf 1597587) (lf 954848888546983964) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 14966636582) (lf 102816082649227) (lf 102816082649227)) (node (lf 778319) (lf 134155988795496) (lf 778319) (lf 778319)) (lf 3227913)) (node (node (lf 10537246859) (lf 7822257251347178405932) (lf 10537246859) (lf 10537246859)) (node (lf 68723570860061) (lf 129749620613180) (lf 68723570860061) (lf 68723570860061)) (lf 16577781959) (lf 3244363)) (node (node (lf 1286293) (lf 14630715482) (lf 1286293) (lf 1286293)) (node (lf 1941645) (lf 9127297032) (lf 1941645) (lf 1941645)) (lf 1657395039200723052) (lf 3539327)) (node (node (lf 270363) (lf 1004411577950584844) (lf 270363) (lf 270363)) (node (lf 134704470319253) (lf 1062957271447273508) (lf 134704470319253) (lf 134704470319253)) (lf 16846315739) (lf 1597504))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 882798991828877354) (lf 59927477723149) (lf 59927477723149)) (node (lf 843877) (lf 972885277826285636) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 9731956871) (lf 113261375242286) (lf 9731956871) (lf 9731956871)) (node (lf 565315) (lf 1099000917779185732) (lf 565315) (lf 565315)) (lf 8255283307) (lf 3490139)) (node (node (lf 14563860629) (lf 8043744303011894837332) (lf 14563860629) (lf 14563860629)) (node (lf 1974497) (lf 107761535320076) (lf 1974497) (lf 1974497)) (lf 16846332147) (lf 89620667170844)) (node (node (lf 1826967) (lf 1004396185324437524) (lf 1826967) (lf 1826967)) (node (lf 47834326425623) (lf 129753513033766) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609606975724) (lf 16107724912))) (node (node (node (lf 13355901063) (lf 837764092583575592) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 14966931530) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925315) (lf 3244331)) (node (node (lf 88520417976457) (lf 131953878499386) (lf 88520417976457) (lf 88520417976457)) (node (lf 1026937276495052932) (lf 122609103241290) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788193594314408036) (lf 3309923)) (node (node (lf 3959644179) (lf 666607518017028104) (lf 3959644179) (lf 3959644179)) (node (lf 120410819158163) (lf 115458653700116) (lf 120410819158163) (lf 120410819158163)) (lf 13724936103172250566740) (lf 837764099630121004)) (node (node (lf 319523) (lf 1004421474092253204) (lf 319523) (lf 319523)) (node (lf 123709622509781) (lf 127555295051826) (lf 123709622509781) (lf 123709622509781)) (lf 2056439) (lf 1135024764781297750)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 115455096930340) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725718605853) (lf 14093615186) (lf 68725718605853) (lf 68725718605853)) (lf 8657838145)) (node (node (lf 13624270987) (lf 16107044904) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109979) (lf 1004413779524010034) (lf 138001260109979) (lf 138001260109979)) (lf 16443547845) (lf 3195205)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 14698537163) (lf 129749620613212) (lf 14698537163) (lf 14698537163)) (lf 16175194347) (lf 3539321)) (node (node (lf 85837127663781805736280084) (lf 1099000913752653832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327403610181) (lf 13556596772) (lf 64327403610181) (lf 64327403610181)) (lf 13872528070710259515480) (lf 119859854393398))) (node (node (node (lf 2483101701) (lf 7822194192156302082076) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1004411579695415334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1827023) (lf 972885277557686332) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 10537246853) (lf 117659287601196) (lf 10537246853) (lf 10537246853)) (node (lf 68723570745373) (lf 1004411581708681284) (lf 68723570745373) (lf 68723570745373)) (lf 66528037642343) (lf 3359055)) (node (node (lf 10537312389) (lf 138553498501216) (lf 10537312389) (lf 10537312389)) (node (lf 61028197556295) (lf 127552476479496) (lf 61028197556295) (lf 61028197556295)) (lf 16175194349) (lf 774708755769425936)) (node (node (lf 86441664369572614215221262) (lf 1004418175020449804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134704470204565) (lf 1098997064119549988) (lf 134704470204565) (lf 134704470204565)) (lf 2072701) (lf 123156241842240))) (node (node (node (lf 1543577607) (lf 10469965852) (lf 1543577607) (lf 1543577607)) (node (lf 129753983303820) (lf 1099000916034355242) (lf 129753983303820) (lf 129753983303820)) (node (lf 942187) (lf 9003074065242245660740) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 11745222791) (lf 123156980039726) (lf 11745222791) (lf 11745222791)) (node (lf 1614019) (lf 1004421477447696454) (lf 1614019) (lf 1614019)) (lf 8255266891) (lf 3293533)) (node (node (lf 1319061) (lf 9298140914424935563348) (lf 1319061) (lf 1319061)) (node (lf 131956429406352) (lf 129751768203276) (lf 131956429406352) (lf 131956429406352)) (lf 16577880243) (lf 963859940924637212)) (node (node (lf 2214830097) (lf 801722103908155412) (lf 2214830097) (lf 2214830097)) (node (lf 9076798002144061571270) (lf 11408998442) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105000128748) (lf 16912449603))) (node (node (node (lf 9740061023700435124228) (lf 1135001672419213352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920813158002606098) (lf 14497079384) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 8929278100447367282850) (lf 3162419)) (node (node (lf 1204243) (lf 14362001472) (lf 1204243) (lf 1204243)) (node (lf 12027664488512300269574) (lf 1099000918181838922) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175177963) (lf 3244397)) (node (node (lf 12550643867) (lf 860280996443275272) (lf 12550643867) (lf 12550643867)) (node (lf 8929206032956583854226) (lf 129752305074196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980549845) (lf 954857689941966892)) (node (node (lf 1400995) (lf 1062930883168428052) (lf 1400995) (lf 1400995)) (node (lf 123159866687700) (lf 14093533244) (lf 123159866687700) (lf 123159866687700)) (lf 2023663) (lf 131954482544752)))) (node (node (node (node (lf 1138823) (lf 8265069165716397735952) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 12818546724) (lf 1400875) (lf 1400875)) (node (lf 68725718556701) (lf 14496268376) (lf 68725718556701) (lf 68725718556701)) (lf 3162371)) (node (node (lf 1155085) (lf 116556286296104) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078618) (lf 1099000916571226162) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7047274535) (lf 3342661)) (node (node (lf 1243039678052057092) (lf 138552693194836) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8634058124478159274122) (lf 76974940848136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943823) (lf 3391869)) (node (node (lf 86322065875085) (lf 1004393985764278284) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132995510293) (lf 15570108452) (lf 51132995510293) (lf 51132995510293)) (lf 8389615707) (lf 12483584058))) (node (node (node (lf 4630618117) (lf 837755296893321244) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 91265841201190) (lf 24741897609229) (lf 24741897609229)) (node (lf 70925010313249) (lf 972892974139195452) (lf 70925010313249) (lf 70925010313249)) (lf 3375377)) (node (node (lf 1171471) (lf 138550008840236) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 1004418178778546244) (lf 516151) (lf 516151)) (lf 66528037642281) (lf 3277139)) (node (node (lf 5838659603) (lf 7896161339924160348238) (lf 5838659603) (lf 5838659603)) (node (lf 12322920488879339913230) (lf 1044909887320457224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17248952553) (lf 10939924496)) (node (node (lf 1564833) (lf 122604942491660) (lf 1564833) (lf 1564833)) (node (lf 9002984002601856041108) (lf 93469628776486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329366077) (lf 14228676692))) (node (node (node (lf 4765048839) (lf 927827293198991388) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1826876) (lf 1433647) (lf 1433647)) (node (lf 1925349) (lf 1098993765584699474) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 10035172900632860393480) (lf 8265069182209072152622) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1613893) (lf 1062958370959122502) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 3408225)) (node (node (lf 1777813) (lf 1080987063925211232) (lf 1777813) (lf 1777813)) (node (lf 102158438020456222141603906) (lf 9932406804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2007157) (lf 10939187240)) (node (node (lf 6509830161) (lf 1004410478975811604) (lf 6509830161) (lf 6509830161)) (node (lf 9076798001593970114710) (lf 129753781469226) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007727) (lf 963883583041880142))) (node (node (node (lf 1188972292932182020) (lf 12482723880) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 2007219) (lf 778332) (lf 2007219) (lf 2007219)) (lf 7047258149) (lf 3522875)) (node (node (lf 3422773267) (lf 983104) (lf 3422773267) (lf 3422773267)) (node (lf 127008023109831) (lf 1044950569250971730) (lf 127008023109831) (lf 127008023109831)) (lf 139104396091565) (lf 3441009)) (node (node (lf 12550627467) (lf 882810539452432392) (lf 12550627467) (lf 12550627467)) (node (lf 48933972369477) (lf 7748515297854340235284) (lf 48933972369477) (lf 48933972369477)) (lf 8121147479) (lf 1008900885470511148)) (node (node (lf 88255274378863047984037892) (lf 122606955348004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104576584825608357357961242) (lf 15838576700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1827007) (lf 7822122127965194256400))))) (node (node (node (node (node (lf 155653) (lf 94567664025616) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 14965768228) (lf 56628540137479) (lf 56628540137479)) (node (lf 1126021967331803290) (lf 13154091076) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067553)) (node (node (lf 2885787659) (lf 123151745286184) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503480342) (lf 15838576735) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7852564517) (lf 3408193)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 122610042765400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007368016167084) (lf 3178869)) (node (node (lf 51129237069845) (lf 1004418174752014344) (lf 51129237069845) (lf 51129237069845)) (node (lf 51132995624981) (lf 11140382756) (lf 51132995624981) (lf 51132995624981)) (lf 135805928259798) (lf 981891932828155950))) (node (node (node (lf 1335435) (lf 837755296490520604) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 129757338239012) (lf 102816082665643) (lf 102816082665643)) (node (lf 794719) (lf 15838576732) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 86321394720907) (lf 11543167020) (lf 86321394720907) (lf 86321394720907)) (node (lf 68723839311931) (lf 122609640030268) (lf 68723839311931) (lf 68723839311931)) (lf 15638257831) (lf 3342663)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (node (lf 13624713357) (lf 882780298319003656) (lf 13624713357) (lf 13624713357)) (lf 62129856946281) (lf 3408255)) (node (node (lf 87971467575436) (lf 14966423564) (lf 87971467575436) (lf 87971467575436)) (node (lf 119311307530389) (lf 6174507044) (lf 119311307530389) (lf 119311307530389)) (lf 16980599019) (lf 1008908582051905594))) (node (node (node (lf 13221568645) (lf 1134992876326354972) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 1099000915765919782) (lf 33538124849165) (lf 33538124849165)) (node (lf 17248821465) (lf 7969939303522319876164) (lf 17248821465) (lf 17248821465)) (lf 3277077)) (node (node (lf 5301723143) (lf 8265123224305089069100) (lf 5301723143) (lf 5301723143)) (node (lf 11806492703664705601568) (lf 1044942872669577284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16108036326) (lf 3211609)) (node (node (lf 14429642899) (lf 9298122896727891165262) (lf 14429642899) (lf 14429642899)) (node (lf 1843407) (lf 91268860657676) (lf 1843407) (lf 1843407)) (lf 8255332435) (lf 89620667088924)) (node (node (lf 1826971) (lf 81370236092436) (lf 1826971) (lf 1826971)) (node (lf 65426915254343) (lf 118758396592166) (lf 65426915254343) (lf 65426915254343)) (lf 114852675792889672121417788) (lf 15033983072))) (node (node (node (lf 11208351879) (lf 8265123215508996046876) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 13288333382) (lf 131403384971431) (lf 131403384971431)) (lf 1990887) (lf 3162407)) (node (node (lf 79724190736521) (lf 12482773050) (lf 79724190736521) (lf 79724190736521)) (node (lf 11953940565910645915652) (lf 972888576562495562) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9224444023324234301610) (lf 3539297)) (node (node (lf 972865490509791368) (lf 122608700391487) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 120410953392339) (lf 9932603412) (lf 120410953392339) (lf 120410953392339)) (lf 13724936103172250681444) (lf 10939727912)) (node (node (lf 1319057) (lf 945837291984273428) (lf 1319057) (lf 1319057)) (node (lf 66526963769429) (lf 115460666966066) (lf 66526963769429) (lf 66526963769429)) (lf 2105583) (lf 1080980471888609364)))) (node (node (node (node (lf 286739) (lf 954842291477413904) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 122608834625572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53332555816989) (lf 115462277578826) (lf 53332555816989) (lf 53332555816989)) (lf 8658034753)) (node (node (lf 10403029131) (lf 14362001448) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 122607492366386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638241477) (lf 3522881)) (node (node (lf 14161240211) (lf 13825409102) (lf 14161240211) (lf 14161240211)) (node (lf 12175256455500754599946) (lf 1099000919121363032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7449960527) (lf 3252619)) (node (node (lf 51129237020685) (lf 1062954524547579912) (lf 51129237020685) (lf 51129237020685)) (node (lf 51133264076869) (lf 491556) (lf 51133264076869) (lf 51133264076869)) (lf 66528306077785) (lf 1335350))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880736284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1004400584578973734) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1843423) (lf 134156257230956) (lf 1843423) (lf 1843423)) (lf 3260681)) (node (node (lf 9731940485) (lf 11543248940) (lf 9731940485) (lf 9731940485)) (node (lf 35738221912093) (lf 129757338239036) (lf 35738221912093) (lf 35738221912093)) (lf 16577781927) (lf 3260747)) (node (node (lf 14295474325) (lf 138553095848026) (lf 14295474325) (lf 14295474325)) (node (lf 15906414733) (lf 107761266884616) (lf 15906414733) (lf 15906414733)) (lf 1657395039200723048) (lf 116561319460899)) (node (node (lf 270351) (lf 909804096918732812) (lf 270351) (lf 270351)) (node (lf 134704738771141) (lf 1098986069003108388) (lf 134704738771141) (lf 134704738771141)) (lf 16846250203) (lf 116559171977280))) (node (node (node (lf 882786900221427845) (lf 119857237147676) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 130303739125901) (lf 1004410480452206634) (lf 130303739125901) (lf 130303739125901)) (node (lf 942181) (lf 9002983993249698086980) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 11745239183) (lf 116559910174766) (lf 11745239183) (lf 11745239183)) (node (lf 581699) (lf 909835982755938374) (lf 581699) (lf 581699)) (lf 7315742795) (lf 3178845)) (node (node (lf 1237129) (lf 8265123246295321624660) (lf 1237129) (lf 1237129)) (node (lf 1843345) (lf 118756651761676) (lf 1843345) (lf 1843345)) (lf 16443662547) (lf 10940022812)) (node (node (lf 1564815) (lf 12819005460) (lf 1564815) (lf 1564815)) (node (lf 103367511432038939215151174) (lf 134151559610406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975724) (lf 1597560))) (node (node (node (lf 13356032135) (lf 94562295316520) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 14094426194) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925283) (lf 3309867)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (node (lf 1630279) (lf 1044946171204460618) (lf 1630279) (lf 1630279)) (lf 13429734148749317144620) (lf 3211625)) (node (node (lf 6107389979) (lf 1004384089891045384) (lf 6107389979) (lf 6107389979)) (node (lf 8929206034056162730178) (lf 118757188632596) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980549875) (lf 94568939257900)) (node (node (lf 352291) (lf 81370236551188) (lf 352291) (lf 352291)) (node (lf 14564384981) (lf 129754318340146) (lf 14564384981) (lf 14564384981)) (lf 2056431) (lf 1008926176385433690)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 122609640030244) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725987057749) (lf 127557442535506) (lf 68725987057749) (lf 68725987057749)) (lf 17249050865)) (node (node (lf 11476885643) (lf 983080) (lf 11476885643) (lf 11476885643)) (node (lf 138001260044443) (lf 1004418177570586674) (lf 138001260044443) (lf 138001260044443)) (lf 1099008067021611204) (lf 3227973)) (node (node (lf 1243008891726479364) (lf 123159530176596) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15772278987) (lf 134155384815708) (lf 15772278987) (lf 15772278987)) (lf 16175194343) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 666609717040283660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933972254741) (lf 14093533220) (lf 48933972254741) (lf 48933972254741)) (lf 13872496543863466164312) (lf 123156241842230))) (node (node (node (lf 4630585349) (lf 8264916049926136627228) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1004413778718703654) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843297) (lf 1044942872669356092) (lf 1843297) (lf 1843297)) (lf 3260685)) (node (node (lf 11610988677) (lf 123156845821996) (lf 11610988677) (lf 11610988677)) (node (lf 11658900734477227884572) (lf 909834883244310596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 66527500754985) (lf 3490127)) (node (node (lf 117108525670533) (lf 16107110512) (lf 117108525670533) (lf 117108525670533)) (node (lf 43435743043599) (lf 129751499767816) (lf 43435743043599) (lf 43435743043599)) (lf 16175194345) (lf 89619861782544)) (node (node (lf 1319067) (lf 972854491702034444) (lf 1319067) (lf 1319067)) (node (lf 1098997070630109380) (lf 129749620588580) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 68727732019261) (lf 138549404860480))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303820) (lf 12819251250) (lf 129753983303820) (lf 129753983303820)) (node (lf 876579) (lf 972892974407680082) (lf 876579) (lf 876579)) (lf 3490079)) (node (node (lf 13892706439) (lf 131953073193006) (lf 13892706439) (lf 13892706439)) (node (lf 1630403) (lf 108858027245638) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3342685)) (node (node (lf 14563942549) (lf 1008922872817385556) (lf 14563942549) (lf 14563942549)) (node (lf 1728595) (lf 134149814779916) (lf 1728595) (lf 1728595)) (lf 16846315731) (lf 981874339434151964)) (node (node (lf 4362346525) (lf 1004400583371014164) (lf 4362346525) (lf 4362346525)) (node (lf 8191327264458147414166) (lf 115460130095146) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754468897004) (lf 16913031292))) (node (node (node (lf 1188959098322862084) (lf 11677319208) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11289920815357025861650) (lf 14496292952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315726437) (lf 3227955)) (node (node (lf 1543675923) (lf 14630469696) (lf 1543675923) (lf 1543675923)) (node (lf 12027736546106338197510) (lf 1004421478253002834) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726061) (lf 3260781)) (node (node (lf 14698127515) (lf 12818907144) (lf 14698127515) (lf 14698127515)) (node (lf 8929206034056095482002) (lf 134150351650836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16443547861) (lf 963864889196724268)) (node (node (lf 1466531) (lf 1062972117538930708) (lf 1466531) (lf 1466531)) (node (lf 51133398278219) (lf 14496235580) (lf 51133398278219) (lf 51133398278219)) (lf 2023615) (lf 702640709391581200)))) (node (node (node (node (lf 1204359) (lf 8265096187314162008080) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 6376095780) (lf 32438747504683) (lf 32438747504683)) (node (lf 12839492374438441861204) (lf 127557845188696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3187075)) (node (node (lf 15944059559947) (lf 1135023662652096552) (lf 15944059559947) (lf 15944059559947)) (node (lf 1126004372998013082) (lf 107758515421244) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 6912794663) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 119861129461846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663173) (lf 666607514057605128) (lf 1663173) (lf 1663173)) (lf 16040943791) (lf 3416479)) (node (node (lf 88521223348365) (lf 860280996711710732) (lf 88521223348365) (lf 88521223348365)) (node (lf 64327672045589) (lf 15838576676) (lf 64327672045589) (lf 64327672045589)) (lf 8389615675) (lf 13087752250))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 122606687322150) (lf 59926403964965) (lf 59926403964965)) (node (lf 12987084341976450695256) (lf 118753430536252) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3457297)) (node (node (lf 1140973575) (lf 8265069181109560524844) (lf 1140973575) (lf 1140973575)) (node (lf 516143) (lf 972885278027612228) (lf 516143) (lf 516143)) (lf 13282196222757368004648) (lf 3408215)) (node (node (lf 5838921751) (lf 8043735292514105196622) (lf 5838921751) (lf 5838921751)) (node (lf 13893198023) (lf 8560172030501967134728) (lf 13893198023) (lf 13893198023)) (lf 1153054011731837160) (lf 13087408144)) (node (node (lf 1826977) (lf 1044912086343999500) (lf 1826977) (lf 1826977)) (node (lf 1098995421161226388) (lf 97867675353126) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68727329235005) (lf 14362894422))) (node (node (node (lf 9597689991) (lf 8043735265026314502172) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 13154902084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1990885) (lf 1044953867785830488) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 1224988445433233416) (lf 524342) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1459221260487139394) (lf 1062972120894373958) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040943787) (lf 3440993)) (node (node (lf 1319049) (lf 1135030259722158176) (lf 1319049) (lf 1319049)) (node (lf 102157552558725185994768402) (lf 882786895388770324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727597867123) (lf 102265520603176)) (node (node (lf 6510092321) (lf 891794096455729172) (lf 6510092321) (lf 6510092321)) (node (lf 1777753) (lf 972870984175124522) (lf 1777753) (lf 1777753)) (lf 974959) (lf 981897981551394894))) (node (node (node (lf 9731907719) (lf 1008908577555300392) (lf 9731907719) (lf 9731907719)) (node (lf 16443138197) (lf 1826908) (lf 16443138197) (lf 16443138197)) (lf 7852630117) (lf 3178813)) (node (node (lf 5570453523) (lf 16912449600) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865442498) (lf 1062964968028889170) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175177901) (lf 3457393)) (node (node (lf 14698111115) (lf 882780300131205128) (lf 14698111115) (lf 14698111115)) (node (lf 64327403610195) (lf 7969876226739257507860) (lf 64327403610195) (lf 64327403610195)) (lf 8121147447) (lf 1135001675037114412)) (node (node (lf 10773348921001831055364) (lf 1564708) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410684874907) (lf 16375513148) (lf 120410684874907) (lf 120410684874907)) (lf 9445859000902036996286) (lf 774698303698042896))))) (node (node (node (node (node (lf 90119) (lf 95667175669776) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 107758515421220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224371956382669815962) (lf 127556503011396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067521)) (node (node (lf 5033271307) (lf 138546787123240) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 16376127604) (lf 1531963) (lf 1531963)) (lf 6778560549) (lf 3440961)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (node (lf 1663051) (lf 1044953867785855064) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3228021)) (node (node (lf 51129505521685) (lf 1004421473286946824) (lf 51129505521685) (lf 51129505521685)) (node (lf 64327135158341) (lf 11408850980) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833) (lf 102265520603190))) (node (node (node (lf 1597579) (lf 85766202261532) (lf 1597579) (lf 1597579)) (node (lf 96218878664843) (lf 134155384815652) (lf 96218878664843) (lf 96218878664843)) (node (lf 778331) (lf 16375513180) (lf 778331) (lf 778331)) (lf 3178761)) (node (node (lf 9731940491) (lf 94566053494828) (lf 9731940491) (lf 9731940491)) (node (lf 33539064438813) (lf 6376095804) (lf 33539064438813) (lf 33539064438813)) (lf 16040911047) (lf 3162443)) (node (node (lf 14295408787) (lf 123159932829786) (lf 14295408787) (lf 14295408787)) (node (lf 1941701) (lf 91268592222216) (lf 1941701) (lf 1941701)) (lf 70926084186217) (lf 3441023)) (node (node (lf 86321998758028) (lf 882810539720867852) (lf 86321998758028) (lf 86321998758028)) (node (lf 134704470319301) (lf 129749620326436) (lf 134704470319301) (lf 134704470319301)) (lf 16980599003) (lf 1080966176089964602))) (node (node (node (lf 10000375941) (lf 113260167282716) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 12819185706) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101272225) (lf 945863680062013508) (lf 15101272225) (lf 15101272225)) (lf 3293461)) (node (node (lf 5301985295) (lf 9298167914032467279916) (lf 5301985295) (lf 5301985295)) (node (lf 1441222253865320480) (lf 1062957271447494724) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16108036324) (lf 3277145)) (node (node (lf 14429642887) (lf 8265123242996786741326) (lf 14429642887) (lf 14429642887)) (node (lf 1974479) (lf 93467883945996) (lf 1974479) (lf 1974479)) (lf 7718199347) (lf 107212853133340)) (node (node (lf 1237135) (lf 747678908379611156) (lf 1237135) (lf 1237135)) (node (lf 48934106488855) (lf 11140825126) (lf 48934106488855) (lf 48934106488855)) (lf 139105067245805) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 981870488727535644) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 14966898758) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892515) (lf 3424553)) (node (node (lf 9731956877) (lf 1135009369000771642) (lf 9731956877) (lf 9731956877)) (node (lf 15369674949) (lf 1004421477716131914) (lf 15369674949) (lf 15369674949)) (lf 1941613) (lf 3162467)) (node (node (lf 3959660571) (lf 860264503768612872) (lf 3959660571) (lf 3959660571)) (node (lf 133605092925651) (lf 107762072190996) (lf 133605092925651) (lf 133605092925651)) (lf 13724918087124272316500) (lf 94568939175980)) (node (node (lf 1843361) (lf 1004418175557320724) (lf 1843361) (lf 1843361)) (node (lf 12691900407449987498068) (lf 118759201898546) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2105567) (lf 981902377450422358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487811166224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 111057050353700) (lf 126455045701766) (lf 126455045701766)) (node (lf 68725718605909) (lf 127556905664586) (lf 68725718605909) (lf 68725718605909)) (lf 8657969249)) (node (node (lf 11476770955) (lf 14630469672) (lf 11476770955) (lf 11476770955)) (node (lf 102816351084699) (lf 1004410480989077554) (lf 102816351084699) (lf 102816351084699)) (lf 16443613413) (lf 3547567)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (node (lf 12175328513094792527882) (lf 127556167467100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449927759) (lf 3424633)) (node (node (lf 51131384569877) (lf 1062924286098661384) (lf 51131384569877) (lf 51131384569877)) (node (lf 64327672078421) (lf 13153894436) (lf 64327672078421) (lf 64327672078421)) (lf 113643749955258445950943320) (lf 1597494))) (node (node (node (lf 872488965) (lf 1134992876326158364) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810658) (lf 882796792805621798) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1827035) (lf 882803388063383602) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 10537279629) (lf 954857684640202796) (lf 10537279629) (lf 10537279629)) (node (lf 68723839311917) (lf 134155384815676) (lf 68723839311917) (lf 68723839311917)) (lf 15503777959) (lf 3293515)) (node (node (lf 1220741) (lf 131956428636256) (lf 1220741) (lf 1220741)) (node (lf 129755929673868) (lf 118756383326216) (lf 129755929673868) (lf 129755929673868)) (lf 1657395039200706664) (lf 119859854393379)) (node (node (lf 221199) (lf 1004413776973873164) (lf 221199) (lf 221199)) (node (lf 119311307415701) (lf 118753430536228) (lf 119311307415701) (lf 119311307415701)) (lf 16846119099) (lf 117658683621440))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 11611226252) (lf 1004411579963850794) (lf 11611226252) (lf 11611226252)) (node (lf 876647) (lf 1098986069003305028) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 11745222795) (lf 117659421818926) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 1004413780866187334) (lf 614467) (lf 614467)) (lf 7315742763) (lf 3244381)) (node (node (lf 14563860617) (lf 8855419056655101018196) (lf 14563860617) (lf 14563860617)) (node (lf 1974417) (lf 9395994636) (lf 1974417) (lf 1974417)) (lf 16443662515) (lf 13087506460)) (node (node (lf 8191210140627507527822) (lf 9932890132) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 103367511432038939215151126) (lf 882796790993616934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140754468946164) (lf 16912449571))) (node (node (node (lf 7305658333200028598407) (lf 11543085096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 14093639762) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990851) (lf 3359023)) (node (node (lf 10805715081) (lf 13825065024) (lf 10805715081) (lf 10805715081)) (node (lf 47834057990151) (lf 1062960569982378058) (lf 47834057990151) (lf 47834057990151)) (lf 13429788191944845590572) (lf 3309929)) (node (node (lf 10537361555) (lf 74773166325768) (lf 10537361555) (lf 10537361555)) (node (lf 8043744303020015894674) (lf 9932865556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443662549) (lf 11544059948)) (node (node (lf 417827) (lf 122605479362580) (lf 417827) (lf 417827)) (node (lf 15101272279) (lf 13153894460) (lf 15101272279) (lf 15101272279)) (lf 2056415) (lf 1080987068958376032)))) (node (node (node (node (lf 1335429) (lf 9664659472) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 118753631862820) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332555767837) (lf 129756465823826) (lf 53332555767837) (lf 53332555767837)) (lf 17249050849)) (node (node (lf 13624369291) (lf 16912449576) (lf 13624369291) (lf 13624369291)) (node (lf 855786745484361882) (lf 1004421476105519154) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3260741)) (node (node (lf 10182981046450943836164) (lf 131955623329876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14698504331) (lf 1062977062656868447) (lf 14698504331) (lf 14698504331)) (lf 16175194319) (lf 3219847)) (node (node (lf 85837127663780156267462668) (lf 76972189581324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 64327403610133) (lf 14496235556) (lf 64327403610133) (lf 64327403610133)) (lf 13872528070710259417176) (lf 131952334995510))) (node (node (node (lf 1409392645) (lf 9297933718055750565916) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1004418176765280294) (lf 1417261) (lf 1417261)) (node (lf 70925010313305) (lf 1044943972181000252) (lf 70925010313305) (lf 70925010313305)) (lf 3293453)) (node (node (lf 11611119757) (lf 131952938975276) (lf 11611119757) (lf 11611119757)) (node (lf 532543) (lf 1004413780731969604) (lf 532543) (lf 532543)) (lf 66528037642341) (lf 3162451)) (node (node (lf 14295474325) (lf 138554572243056) (lf 14295474325) (lf 14295474325)) (node (lf 12322848423038629232654) (lf 134149546344456) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16175177961) (lf 837759150552727568)) (node (node (lf 1319063) (lf 1004421473555382284) (lf 1319063) (lf 1319063)) (node (lf 972894631594852500) (lf 1062977062656868388) (lf 972894631594852500) (lf 972894631594852500)) (lf 70926889492573) (lf 13826023502))) (node (node (node (lf 4764803079) (lf 7896134290838605381660) (lf 4764803079) (lf 4764803079)) (node (lf 129753983303820) (lf 14966734898) (lf 129753983303820) (lf 129753983303820)) (node (lf 106994141370981130044981282) (lf 8560262143176444936274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 13892968591) (lf 11677925422) (lf 13892968591) (lf 13892968591)) (node (lf 1663171) (lf 122608834805830) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 3318163)) (node (node (lf 1220745) (lf 1135023662652391508) (lf 1220745) (lf 1220745)) (node (lf 50033618231379) (lf 972854491232043020) (lf 50033618231379) (lf 50033618231379)) (lf 16846315699) (lf 1134996726765027356)) (node (node (lf 6509830173) (lf 81370236289044) (lf 6509830173) (lf 6509830173)) (node (lf 9076798002144061571222) (lf 11409260586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056887) (lf 954876383787122766))) (node (node (node (lf 1188972292462395396) (lf 102258474139688) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 14967046232) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7852597349) (lf 3424567)) (node (node (lf 3422724115) (lf 15033172032) (lf 3422724115) (lf 3422724115)) (node (lf 12027736550504384708614) (lf 115455097012306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177957) (lf 3285391)) (node (node (lf 12550627475) (lf 14966390792) (lf 12550627475) (lf 12550627475)) (node (lf 1744981) (lf 972858889278554132) (lf 1744981) (lf 1744981)) (lf 1135041812513980628) (lf 981879287706239020)) (node (node (lf 10773096719422698307588) (lf 1099000914557960212) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 67626206978123) (lf 753724) (lf 67626206978123) (lf 67626206978123)) (lf 1958111) (lf 6420169578360718196752)))) (node (node (node (node (lf 1335431) (lf 9298113855443775946768) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 14966030372) (lf 58827831894059) (lf 58827831894059)) (node (lf 12839366271999406669852) (lf 129756868477016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3219847)) (node (node (lf 15944059559941) (lf 6862972516317008347180) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227823600260169882) (lf 122608700391484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040927463) (lf 3211591)) (node (node (lf 1243039678521843716) (lf 123159664394326) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1941707) (lf 81372987424776) (lf 1941707) (lf 1941707)) (lf 16040911055) (lf 3539325)) (node (node (lf 720662262378037388) (lf 1004396184787566604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 64327135043605) (lf 16375513124) (lf 64327135043605) (lf 64327135043605)) (lf 8255332411) (lf 954865386523361338))) (node (node (node (lf 4630683653) (lf 9297996768450533867548) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 1044957720237375526) (lf 33538124898317) (lf 33538124898317)) (node (lf 106390194929471084095537184) (lf 1044953867785797692) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3490065)) (node (node (lf 3154255887) (lf 8043735273822407524396) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 1004421477313478724) (lf 1564859) (lf 1564859)) (lf 131957033582820) (lf 3424599)) (node (node (lf 1237139) (lf 8265096221399022469198) (lf 1237139) (lf 1237139)) (node (lf 16040714439) (lf 8707745983091911983112) (lf 16040714439) (lf 16040714439)) (lf 1990771) (lf 954870333050617872)) (node (node (lf 1269911) (lf 1062954524816015372) (lf 1269911) (lf 1269911)) (node (lf 1098997070629994644) (lf 11140562982) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68726792364093) (lf 14631067738))) (node (node (node (lf 10134560903) (lf 954848890963263516) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 13154115652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1876163) (lf 1062968266563747928) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 1224996691971784716) (lf 16107044918) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1459212463387459588) (lf 1099000917913403462) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16846250187) (lf 3473761)) (node (node (lf 14563942537) (lf 122604673818632) (lf 14563942537) (lf 14563942537)) (node (lf 102158438002440724053245970) (lf 91269397528596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727597867109) (lf 10939269160)) (node (node (lf 1319069) (lf 1004411578487455764) (lf 1319069) (lf 1319069)) (node (lf 53332287348821) (lf 1062942977796309034) (lf 53332287348821) (lf 53332287348821)) (lf 115457138689183988937637950) (lf 1008919579315667022))) (node (node (node (lf 9731907717) (lf 1135009369000722472) (lf 9731907717) (lf 9731907717)) (node (lf 2007189) (lf 15570821224) (lf 2007189) (lf 2007189)) (lf 7315693637) (lf 3277117)) (node (node (lf 10134659219) (lf 1135023662652096576) (lf 10134659219) (lf 10134659219)) (node (lf 963883583311200390) (lf 1062972121699680338) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980484325) (lf 3482023)) (node (node (lf 14698373275) (lf 1004410478170505224) (lf 14698373275) (lf 14698373275)) (node (lf 48933972369429) (lf 8560172037099036901396) (lf 48933972369429) (lf 48933972369429)) (lf 7986667575) (lf 107214061092910)) (node (node (lf 10773348923200854310916) (lf 778276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1126021967331868874) (lf 108864805060676) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105473) (lf 79169132494864))))))
set_option maxRecDepth 524288 in
private def p18640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe21adc2d106b50d8e168836286bb0b441ae433988560ce2329c68f0ca51a36347868c8cf71a3c33d46718d1e19c2320c68f0c8106ce37181b28c9b1b8c32646b58dc61ad2340c6e30d9518fe371863e8cc71a0433146398d0218e2318c6810c61003e36b800e8da71b5c36946378dae18da37ec6ff0df91afe38886be8e131c7438d46c98e3a1b22373c7230dcd188e39186228cf31c8c33c46f78dee1c22368c6f70da11b1e37b86c68cff1bdc33f46cf8e1a1b3a355c70d0d5518ce38686328d8b1c5c36246578e2a195a30dc7150c351ade38a86b68bbf1cac2ef47218e4a177a375c7290bbd1ba639385de8dcf1c842ef44578dd2115a32bc6e708ad19563758456836719540d946538cae06ca328c6530365188e32881b2801f188c007461b8c36003a656c1e908fa32b2145c2b905150a3615c828c87f7109c1fd43cd88520f321e7c429079d0cde2158336867710ac19d430d859e0c32188c2cf06210c2e167830a86c30b441b0443f884a10fa21ec425087934460ee8d1085330afc14c42eb85a60baa67fc1f119fd338e2188ce299ef0afc67b4cef815e33ba680c2d91a01335e0ed8cd68893184c2244cd38ab2334a649c2cb192532562408c949a47078c0d44c9b80c6326a65ac2cd196932161608c8498e312346384269858209a2137c2c104dd0d0e2198342845b07cc116423183e608c2117c1f3045d0ffe21783fe86370b5c18d436d85b20db214fc2bf053d0a5e15f8296841f07c4107420b83e2082a119c1f304650dd616c837486df0b641b7420983e20822181c2d506050f6e21883da87b310c41ec43d788620f5a13bc1f504ed08d60f9823486030b5418042fd85aa0bf217fc2d505fd0dce16c837287a710c41e943d588620f52203c42f080d100e2178402880310bc2004405885e1012182c2d5060933f616c8cfc99d707cc6754c8183e23202135c209041e12a41354d21807e0b8a68fc11d1a3b336c17146678e22199a68dc1431a0a0592360c6e30d8119de38886769a3305cc0cf4d178ace0b8c34c870a9a2b03dc683430580da12bc1824d1381a6033c01642e385960b8a688c4250c2610fa5becb6f17ee062c5a74b7b96fa0df41cb839316f52e061518d1096fb2e041c5838716f92e065c0839f1889344620b8d028327059c0c94d0f82fa03240e7464f8d1e193a681c1dd1a0505b60b685a306ae0fea14cc5a90531110e212844285d701141754d0d886210b41f94515894a130a289c5150a2611ca685c6dd0e1f1c443874d09884a075c20b843e9a0f0b2c01f811b19b60b8a054c1710152067a682c43118de33fc2c183d89833302c5ba83891831340e2128613087e32f4162429b857e0a6a680c10506e533fe030820e99fb10bc218836c99f712b425485fc84e707bc1394cf984962d0a1b8c2d9020a0dc267bc5a9053533d616c83708ddf01dc377862f8dae18ba679c2d509460c0263dc1f1094a082a337cc7b0cdd33c605f826099df0784676429d857e0a72676c173034933ae2718099046509b6160826c99d309a4290c5210a3a11ca16fc2cb05bd339e0f680850445339623c82e299c7050c1eb4ce180760b9266fc1b5037e0592172c47f05c91a6636b869899bb03e401e838b191a321c08d46478dae191a66dc69b0c931a0432445b188c611942d84c6f895e31ba66cc50b057a02fc12f42c38c0e0b0a66bc4250c1e1102657c2cb08fe0b8263cc47d006632ba629c47d18f119ce38a8672975b2eb4242848118a52eb65d5847d175933565c782111781334e087837480eb00d417080750c5318a43494449856e1122668c03505c132ee15b860f197633043418ccf8e4619ba666cb5b04222d7a665c6db0c971c743254cc98c1e1094284833b198f14b4359cc7b0d6508360f8820c98df07c46374cc58b4e1742661c50b0a593306285820304c132fe21281dd0892110465ec68b0dc31b8c3704cbb857611260ee82c681ff011c07f802c835310b422441a7834e06d40d446f188ae1bc42774cb9873e03dc08e4cb788f607f265ac49d00b60bda659c65b0c531c5c3144cb181da0202657c1e9195b091c0ff4cab80ae01da654c5a90bf9329e30a85ca994b1bcc32e4ca383d2085c0fe4ca1842e07ea64fc5b909dd327630e86909937117c22c83008de31bc438a86e6992b07a401c8c94833702e40cd819d039d326617084ef192f1a54379c70d0de5188631087090ad1325612481fe8d4f1a9c38a86909927120c01f839f05c932461c58c8f81f20472646c48503fd322e0eb81b3087e194439186d899130474643c65f0c8b1bdc3224c858a3209b2641c08f017132062528069041d040626684ee81ff040407f81ce98ff0b041354b898866148c1a145d584822e222e9c5d30bc2175263ec06b00591a8e36b86a298f71c8c37c469d8e2a1a9a30ec61d0d3919a638a866898f316ec2774c778286073a35dc6210d751bb624c82f48c3f187c3764c75897a11442b1469f8c3e1a7a639c4ef0d4e1c5437846af8c0614b2133c2c104cd189631286ae98e30ebc33a46658e2a199233ac2d305d519ae33a863d8e1a19aa0a3c6df028b1bfc31e4141828a051c016413f828204fc0164c6f80da083a162c2b7058931b65a3824917b531ae5a18b9d04862e1a634c1b7037e06920fdc1e903f5319e165839505bd31961208247170d) (ReplayFast.packedGroup 6 0x8f4195898c9c6b1a6c331896713fa38cc718c2170dc525ee51482371c2a27f44ce823d1c611396196832509ca38c24b3ca291bc227f40198039008225ec19489668cd70a243354e3394fe28a41608c7a9c6328a411b8e1514ba2a0c523832d0476268267ac54d19e938be24583ad0ce938b62dc8c749c5735741704e2984b2093c26d82349c4f38240fd4e15857e0b041178e15045938963178caa9c470e4c2c689189c43153408283ab19e9386615f82c10412082c00e8e189c3f023c11a44e58be20afc2fc82c1046e387c23184e5041a006c1164e1f857e0b0411b823d045e291a70ec4e3013208d270dc0330dc5386623282769c1b11dc7064d7388f635cc3714cb3996607ea6fac0f71be938362a18e0c9c2f17c40e183a708053856231801b0419329624081ff194a04026dcc0871b72028a709c4870082382a703c0871c0d36166c281fe9c2312641784e0f87a20c0e03183029c1b16341cb85669c1707fc704c6610d320b82703c6610c6e028a2b2c65f0dee1592702c54d0aed380e15f8e01821e156413b4d5181363542638c04b18e119ae0018005044619ac13a4df9857e0b046fc4dff857e0b046b24dfd810a028a6c6c04b1b1937ee24686749bf3023c1164df7831a04726fac11b190e1b8a6f9c03d0236321c0fe437187a20dc26f8c3d109460c0a6f7c493075a0baa6c6c4931b1937b637b865e9bd70ecc6f4c04b0ce9379e24982ea9bcb150c2b34de3891a0baa6f0c2c11bbf01841044ddd8a1614aa6edc2b90b3a1b9a6aac1d91aa9376634685de9baf010416e8d5b03f537560f981f104d1154e2ab85528b8b16742e24d8f805a344c6c741f7807a07da6e9c1e7028606a42f183d89aef190c08d40c7818e35da6e8c14302c9373e03b8cb303f9373602a803500ee18a416f4c7d839e042463e4dcb82fe16bc2014cdd8c0a3372064c0c9019600b20b8c17102de372603f807d0059371e69982c68517059c2ce828a9b8b185c28185d09b0f076c6c342858afe04f41424dc3890e0b8a07fc08f03e603fa6e0c57d050936fe5a882491735343e25d8d0e9b7b15ec2c94dbb82de067a084c10d0212073a6dcc413062136de15f8173039d36d609681649b6708ec4fe4db1971a2d2411d8bd29b5f023c6d6c4db046134c60ee8d309b5702dc12c44c783b233643088ccf0d060b1a262c4c508b2131a6d4cd69028e037a6d3c043017136961b283d69b47148c6cb4da1816e33b26cfc14307b1337621f8cdd0b853676174804c9b37344c136414182820d942f584029b330b6416b84009b2f035c136431782e6068a0a0c36508020f5c18b81409b2b05e40e74d9388f20b826c8c0470171363e1138c7e9a0b12bc036830282d705ac145466d81ae3412007c00f0cd9192e32581949b1b0ecc33a4d8b83ba34b26c4c2c5032a19343454d878182037a6c2cd5b05c50a360b3828c9b0705bc0b8802c851b0aac1464d758a1602fc36c86df199e051437e8cd91aea037a6c0c5e30bd617426bfc6170b5217426bec607054a35526bdc21d17a535e62c085fc9aef144419c45538aa617f26bac2430a5535ce25e861f0cb535c634586e1088535be30d865903fd32e605f850b197135b615882c29ad702fc06f4d69883218142204d678dbe1bf40a286d9199e02fc2858cc30e2a0854070428d8b3a0a326b2c4db045d31de2498674825310c463b4121825204840164d4382ea350a693cd270a55358e273832e826b02cc09a81a08a3b099c136851d0465351e2d38d469ac3121c6afc04105ba35760fe8d5b8cc61a6a6acc1e70351101e2d784069a5f075c0508cd71a5e1b7c0d7814501bd355e0f280f09aab0b1469980de9aa7089463f4d518436094a6a7c1b9038e05926a6c4a50419352e69982c49a9305d42024d4786ca0ffa6a2c5090671350e18984049a8312041248c951a7f32942774d2f83ae34ba69ec1df1a7704b40d04d39999e097a297c17f0b5e1012294c52f0bb214a269bc1d51a6b18441624d338c7e1a2a698c613058934be66b8ccb032934b630982c5197a1102695c48b098534a637e852c8e071a343814d278e02110a02fc05f010134960b4859b1a370d5c1fd4d0f8a1214b2380c6e10e0134162918c7e99f3079c60cc3f103512dee5bd8c1899e32cbc5968393166d190607086410a5933a635d869699cb166c1fd4cdd8e121b6a668ccd7028e038265fc2151735017e02e805f039d06ce0d986ea9973037c29586418c821c0a65bc0c101c132c65c78483173d327e28c826899332cd423f8b2c991b170c23e85c48337011c0cd4c8b884a322a63ac2cb1931319e23b8c7484d707c4135472b83e2346a394c2c119d101d616580748e4f07c4682472588fa327a391c2b7197d1c762178d0e82db109c0b6471b806a339238bc24719f11c5615e8cf085870adc161471183d23372172c2cb05c91c361658cd08ddb0b3437646ff807a3232371c1e9196d1b5e01f8cb88d97010c65841f783d207da163c2b7058d097e15e825e844707b4111422183da0882220c42508810bc616682f085ef0b3417b428585760a12103c1eb040d098615e826084bb0af412e430f859e0c3a141c2bb050507f60f481fc83f307a40fc41ff83d207fa13ac1ef04e90b8616582e08d1f00fc63342dd85960b721afc2d106bd0bce16682f285eb0b3417a42f9859a)) (q (ReplayFast.packedGroup 6 0x102c4ab83270b9510e61bb83c4886f10bc57a83f512550fe653e8359020a0f1c7318a8102b60fe421b84770b1a2bd42a083771502113c45f849b0871113e24c8439801a13341938b0a886f10b42178b0d16020fd44938431085e0f8c48e43f9885a10c421783f9161a2c041bc886487f32a042f785e7085e163457a838307ea0c9c2e58e6916150f1e5408af307f216341e343f995e6398c571838307890f1e0ad8ae6878b10b4217892b12622464206812d10a50d7e229844f06bd04160ad8104801b0fd416784e50d5a189435d8655001a0d82199c4310866126c24c8a31060a2aca082ca7d06b2041455b8157066506ce2168431084610bc21981b286672a045658abf0b1a25942168431084610bc219897f005e12f45188305156606ce48689311256248c19a8333087210dc1fc83f7078e0f140d944bd957e2b2c2c684770936085402a86ef0979216e3178076820b0d6453e8a8110c604142c68a76820b216c08248bf886210cc51c830515a5218e5408863093612642b54863950200ec23c886305c62bcc34d8631020a22fc42e84651292289c0ab8993042e32aa4a4c43108660bf456f48bf961a10b4218842f076a2c04432c3f5129a0f8c4a5486387320e34586485b807611e4216842f08a2126c24c856b10b60e641da82e312a2255434b840b1cbd216e01d8e5106ee345a2b5c431086629141828ade820b00ec23c82cb086210bc0828af3161a0e3417186910d3a15ac43182d919a6394454d81ef0cae24ac216843306122524206812d10b5218e21783b516020fd44a8485d886210bc72a456b886210bc229853f09ca39545804105807611e4216842f07320b8c34b86f7020a0ed44a88955081615aa082c39908f210c4217810512f60dd2248c4910ce91a4e21884330936126451e830515ad0d6654088631ca62744462885d15f22b0c23c803b06b20dec582815913160b8434d8663143e085c0fd824515510d664318a8113a22314432885d158600ec23c8e5315f2021c17186910d6e0d644d3895286b322fc7298af9059e0d64349495384fa2a621acc3590c36254c56b83c300ae2c140ac898a92a7013c218843305fd22fe0f48a1e90bb217445f838114c122fe7298a7090bb2194729885d07ea29c242ec42f013606f40e288bf034a217245fc09b065e394c0c888bf154a2812432ce5315c62bac55b847900760e0417186910d6e254c4ac89a710c925665758e5315c60e045788959085a24524accaeb013606f40e2840b081a25640d2886092b3026c0de81c50a0606945518a11048a20ca4a9c09b1ac523162498de8917f10b421788c5129a22fc20c850312a52316216842f082e106c462850312b12a4e23d803903fd218e43189d090cb09f4549486387560ecc1bb8a8110c6282450f8a15142211e401d82e307ea1a4435b89a704fa280a431ca8106ee0ecc1d583b1154a026c21881bd038a10bc0d28e0b157e2aec55b8ac3153e0fd40c8886510c5382e01c847b05c611ec34d86631c152a9601c847b048a2a7c5548aa515460fd417186910d6e269c13e8a8c9ceb016c24e82f49ce70fd44264e71874a3942737c5430ad139b635382e49cd7192408b4e698b72254a67ec36f19fa005422e86749ccf0e9c7294e65886210cc72648678c421a5a31ac0a30c6a191408f4865885a10bc43283e310cd398e1d48e5092cf090c4b34e6188d20dd2271c42f0866026604c84e3063538de01f8e3719250f261e583c9066a0ccc0d940c5803602e2061c0c3018a186a72fc6f70ac53976218842f1c9d396e218842f08660bf417f846300360c6a6e6c2111b9938de71b869a9cb3393c1de46c589f20d4a349c43112210fa61f486c50d2534a6308850903b21a2634482c699af183c66b87018e0214b2344cd290d11395e659807a9cab04141ba4e51886210bc7284e538a9a33f2728c10506dd393e16c8cd29c9b018c17f4d238c2e348a14ec5af02fe0a72725c3a705d532a630a8ca89c93191c08d4e47894a083a37fc2490dfd391622983609c87191431a4e418cc632521afc35f00120bda71fc24503fd38f62d383fe9c7705840a881ce861f021c1874e398932015c17a430f899a0c3a673c4cf0486339a71bc649023531ce04384cd18e60c3a13ac0fd04ea38dc0ff4dc38082370a71bc6730cb138d669f81fc9b1307546c449a781fa269a707c4871c1701040ff4d85890e26fe0208d84934f151c1b0499d94b227f470789a70082121c70582370472091c4ce8dff137d383e4fe8a5d0082121c70786610d3238ce243804105c1383e0ff8237047237e45234e09899e13ba389c68d0e25373e30685930e261a341634db98c1a0b1a6bec1d91af928a62518e0e931b01541088dce92f714fc2b34973849207ea4b3c4cf0e49139604383f5062104064b98329020238cc4fe8a29042e3822080ce3309ca259c4fe847b03f61964330865d0d3a18dc379897b09ca25cc4b389fd1c6611ec4d0831d14d229e408084cd1b7125ee541832712e513964b982db13fa28a471a84e512f525ce4b9898d134238d651482371c2a27f411d8a46931b259c4fe8e3308f607fc4b389fd1c6611ec330869905c229724b9ca5d12e6259c4c64e099bc225d24c6c9fd1c6611ec70489fd1c6611ec0ff4973945237844b38a5d145208dc70a89fd1c6611ec1708e3512e6) (ReplayFast.packedGroup 6 0x6ce17a827b14c20ccc23c8d0701e606cc13ec0f901ee2a520d9c431085e15341ba411b807a32240fe4089811212d453040898112046c538408989a611e4199803f01f20b8c34d8649023a29f40c78a5a801b06cc51c84d3147a0ccc182800d1462114423c82e30d2a1bcc34d86490d221adc34e827d146e15ac4b1842306be0eac51a83f506ba0d84229854506220c2c044832b1486045c0c383c90a4e16dc27543ab86660034518845108f20b8c34d864906420d7e2b58df7133504161fa8e4509c9003613e8a37066606cc51c810506be0eb45228a3d08ee1504194899b063a0c9c51a8a43099a00321afc1b31a1a28e213ec333036628e41fc8a3108f20fe4518856b1a0d06ce0e581bd09620f7413e8a3106be044c0d9816486bf0164194899a84fb0c141ee810508f2114425e89d113f207a413e8a371ca20eac1bb8a3d08aa0f1213ec2cd07860dec17186910c3a1adc1af86570a82151c522827d145912f625e8a3c8ad710c421780f901ee28dc7278a2c897b1144182847906660b8c34d86490d221874082842d086210bc25e891d123e0bdc20684d98012045a25ec30508f20ccc218842f078628dc16c8cd31a2a28b2228c04113f106ce089842d086206f40e2842f147a06cc51a8325133606840c6884b109e21341f1844e83670c144b18113086206f40e28a3d0366291424984511c96266c0d08a37031a0f0c42541b38b1a06ca228c325146a10c42178493147a392c2288a3688ab29142c68a3888a30f0c1fa891c88773894330433386ee343419943c79c721a8c330433386ee0ccc72983c7162a0e5c58243c7873a0e44586433386660e441c28af486672be41bf8b04860b10c42198a67060a28aa08dc3a31ca5041624c849b097a22fc0b1843b09a6126424d84d90ad612f445f84510666112c218842f0062041465186610c8e046c1e38454823703e41c5811a89b311441998499093612f445f84b5875a3432228c499093613642288377073e0e242b58e5308a9114626c84990936112c218843308a215ac25a83051a2a09ec51644b589b2112c24c849b08a215ac68a827b1521114626c803f020a112c22884b489b3126424d84bd117e134e0ad89d0896b345c17184b51ab913466f681fc897b126424d84bd0ad6163426884d313a2041409881571136085c21d44d38932126c1ee84970226072c0de84d302c912f626884990936112c218842f09b211541848e53074e153425e833306ea03cc6834567807a046a26cc4d10932126c225849704fe041425e803d01f2046c322865f03fa085c21d84d39cca33fc51944d18932126c26984d10ad5134e1c7869289a30ddc24c849b1ca611541bc869288ab10c42198a37060a2b4221dc4310866260418289708873085c70d44378cca189a082c431086604121fbc08f04610c8e0208e2a86130eac72842f584fe2742168c99f09c626ba041caf107ea2bfa02cc05905a20c8c184842f0866136418d80830646138c5408a611b261a6c31c82f50146296c0c88a7c86b3064405142d193a20d64168805909c62a044fd8a1f07ee0c7450443f7899e090c0428475059600ec1fb8a27086e28647388a1507023384348869b0d2a1adc31c86f304fa028c2778a030826269a21bc3f7144e00ec2678243010a11d4216842f071a31d417086910d361adc31c827d0146280c2098419134e25341d58a1487ef0b2c1cc8967192e33821acca2505a30164540835905a227d427183cd007211ec0ab899103de198434c870d063a2b22168c9d107ee133c02c84e306b20f3401c8a8108f60b445388e631ca229841d58a7d1c5a2a2a168c1e908f600e41688e5b14cd0b4616884cf09320c745308a7d18ea0b842dc86911516195c13e854714ad0fde02c84e314910f36124823b14a10d6602c84e306b208ec524435980722a0423d83cd0d360b841ac43cd9502198c549435980b20c8c5304335848a2a4a184c03b14c10bd652d823f1491081e24d8055042a081a0f7c47b1941062626d8232820b126c24c89f9060a283207dc1dd0c260b1c65e8d1080b3026c5408431037a07142198359020a27bc4f181a113ee11dc21b89db00760e64171869b0c6210e402c89df060a39944e4896d00aa085403b405993ee27bc4ed839908ee00ec17186910d3a021c04d81bd038a06841ee80590622134c268845508a60c341678431085e0cd40c4891d073211dc01d82e30d220bbc07d861a831327dc4f789db073210bc1aa83bd122503ee09d839908ee00ec17186970da21bdc4b08431084610bc4f382d919a6275407d81890af6159a0c4c3cf0d861afc32986e9031210ec20f4059897a0e6423b803b05c61a5c37b86910c3a0b3c4b08431084610bc1fa83f713ce0b6466989d503de150c6f285870b16195c26883090dd61b0431283cd079e016417a4625885a10c42198943081a215a25ec4310866126c24c89c9060a277a21cc9f713de276c1cc8a81085a10bc4f583bf0b1a12f44a8443793ee2a04216843713d616342278438897b2554206885e889f214c2068930887310bc495443788ee0fe44f38541070610e44ef8499086d10e6218843305fa125c21bc00d064e13344fa43f9886210bc1e3c3a119f904161ac8a7d020a0f1c1fc815b1cc610bc21b8439089e0fd41bc8950889f17bc2f3842d085e2c041c7895112aa))) (q (q (ReplayFast.packedGroup 6 0x3054603838916e135c66028c1307122dba26bc4d70a0935b62b985d29ad702dc0d3411f81122a0208cc0f91be5001608f8005023135a605b80af033520961528824991306340c88b64910f21ec41482a3110121e64138887055621e2106c265041908ee5a8823b17b131f60f2812b02e2067a5dbc487176d26462738c889203182448048638902218a1b3c58106cd24c6257899092470b5463e491181f239220a0cd99028121f6488887d12620f7c4914d2782620efa636c92f125210344284c6b98d6349c636823b16a530ce1098bca90fb24441f2887c9223245448c83e312212dd65998393072a2dd25e8c0ed04b12e8e6198bd106462e8a61fc14d039d2f4661f8bd104262e8a5e2cb97183a084c5e2420d80c20832201c1bf0805358e20e8d5d8d9e1a52191c48706452d165a88213168934fe69f8bf89ab7356c5ba839916cd356e1ce839b181534fe5c68213177d12a6254820a9a6b21dc15188229a6322b41e488b49a5b22041e488909a4f31ac11e8c6c9a4b30a4690cb35042e2e7268bc1e51a23175c0b24d03910221bc15688288a5714ac69a470383ba075c420452b8e0614aa67ec1f304a133ce07c83891a0d33866c28b2c976f11fc23c8bb698a311ec240848718a10836254820c99bb30b41cf8b7299a7126c1098d72996332c4242848718153306610839f16d92cce6058c03072e2d9a593ccbf16662c9c5914cbf998232fc5c24cc1842e08445e44b27842e084c5934cb38a8215a2597c27f02c9221625d893090fb0f8448f407380aa01ca2b8cb2f172e085c60e456d87e6050c1ed45138ae215b4289482d910a20b4151887c9953225444883e31119328e4408963112132864458891082e20a264bc2491a7d264e2ac8992964300f45904c8988fe2eb22dbc0350b6e356c7184b2598ca2c9263acb9b17b208f4614483d907a210445682a711c931966328bdb04722e72592cbd317f608f45c6483d907a0ab415188a8907b20c4150883c962b18441634b059806081c5cb452b8c2214aa57cc60f1a4d2bd63818d3495e7043c1dd43fb8b3605a420983fa954708941284a03816209622fbc36707da280a26ec5f90bee137411a8aa30122073a578c56107ca105466e4aeb89fa094a573c1f3049d2b8e09b81a691b7030405f88da95af07742214993821e0dca103c487040d016e02d8992958732cc03b4aa3812a2a8a55fc5730b9d2aa6152883c9203182c3068900954b393c1dc4aa389ba08d24b2c4a705f9175e0db89648a9f153c2eb425383e6094a54dc60d0c2224d254cc8f311f60f8447848cf87c6233a4aec3e311e50236303895c8117023404581ce9527012405c497b929625ea529c095039d294649a83e31241175e2eb83ba94931dc43b7847292c312c44b04a3f83b6110a161c1d505620b0c3898592897b12f41ed4a3d883220c251cc955034128d62f685e50ba1135626a8504945b02bc0d347219a16165238ccddb0b3a0aac38c85c28d8710a4361859b0a3f1b24390449f893e12fa1fcc51f07f10d9e1f683668b2718042b085929407280c2394a1f916622e41f088b0941b05cc67b4a0385b20b541e945d783ea0b642ac84728b3307cc0f8895686cf0d9c67145958b32175c2ca49f982ea06824f7c5610b8527ae0488230937f0abc16149bb81f2046a1e7c60b088504f609e83ce936f181420a843e836b06d420149af88320ac468149a78c1e110a4cfc04105c5266e0198e5685cf15d41734993893a0be221bc17f02ee0dca103c0411c4d06ae21b820683331b243424197832e06ac0cc4495873e3612173c2e709292646036820c931701a410740c5802203124bdc163029a0f624b1c1dd12c525ce1f78d9e806300c45924965838e03c24b1c6131ae234c24b0c57d0b2d1c360318cf28c5318a4386495982e60a6a4abc0cd04cd21ae4368873054a21aa4aac1b5038203c24a9c887055221e24a5c06306010cfe19f84bc929309fc0d3490d8016028a039c03300e509d62a38274917f37546c7489b890e375a432c03d1be911560eb845490c700e44b9485f807a07f242bc4791a411c8e15f8ca88dff07a437f471b80760b8a377c1d91ad51ba60ed8d2c8d87104469246c1857a33020f7c03303dd1a8e2498e4a874b0fbc6e9428b85560a2a1b8c3a506e11a4e2d48dc48ccb07546b6465583ae35a231cc2cb19c118c6165871a8c4b09346d7400d801a28fa2dbc4790e19162e243839b137d161e24182e28a3b1474116456b891614522a2c49f094217f2293c2250539146e0ba840289d7077c6da44e5837e06dc0d044bd894e0c02033c067039d01ce1088cb300e512d6080821112e91156206843e86bf0f8c1af44518d9e1ae21fcc51b08e50f26309872286770304284833a878b023c11943ab83ca1c746e4842f1b290d7e3058dbc86671b94346844885eb2bcc2718a5284e7150c13941b3885a10bc493884d083224b2044c1bd038a12c404481b31cce0bd419989b715ea016408981a109620164582818d085e0c747398ae6866706cc733833315f206cc2498deb060a0f0c4e882f5066610c40de81c513760684425818b15510cce18282f5036612c41af83c3086206f40e283ab1096068408983b300b20ccc1fa831d135d0eae1e1842d086210bc48e840d123d0d7e0d98e6714e10cce218842f07860de44a542f58652) (ReplayFast.packedGroup 6 0xd3c3a081db08861b7438787cd0fda182c1af8e8905aa0b642b685f30a7a25843c944b78c1612dc1a78740896f3a2451f86e50d1a330c3d542d389660b4c3e2446b86be1eea169c35f0f7613e4143835f004e11ac16982d7081212dc19780b704662ed47448e8717ba2ebc11e8c5e896f2b5c3a744b38f961fbc2d982b90f9a3a24164878f0e5e1fb474a84250a5a1f7462a83490f0a1d0428581db0cde32f472a86d915f212cc25b86e70b3e1684378452d884a3a5415c85091d2e1b9c2cf85a10a592b5e3d58e89170114b6284872f0b661eac7448ad70dca1a3436f86fd03ba0b241628af90a5a0a8425984b70de13a5e74486d915ae1eaa3c7c78f0f8904f61ab813c8f1f0d7c7448e970e7a0d243c785090fae102407d87aa8f1f0d7c3c787ba8f2315f43c8478f8fde168c21382b90f9a3a24204843d0db21b9c2be878e9d2f3a240ed86c90f553a562be87929d1f15e42b6433386662b5a6ccce89079e35d6372868d08921eaa1afc35f05a60b642b98d6982620ef222ac60b08a932f60ed8d7486bf0b4c16c813106be0fc41db46058c0a35a465e8a3e86bf1f543e28e950f9a0d7c0ee87aa86bf3a3c3de8d990c0a04c474482d305b21f04205843f0dba1c3c1af855b07793a563a787c51d1226bc3d54e8f87da3a3a0c9c2ab03253a261ee8e8f1d123a543de4e8985b20f74744452b8a1214aa74ac7cd07c21eea749c21116513a462cd86070b853a3e16a82d91d013a360508d889d1719943d5429782e60a5a1b1c429084e0d8a6b7c1e90072021c6b74e8985a604c41db4e879d0e384c5cb4e8785a6300a314c62900ed3a1615d82bd0efd1fce0a187f28fbf02c412746418c12030428484bb0c811f6e16a82d9084a10a421587df0fb60fbc74047f385aa0b641f783d48fe30b5c16c879d080e1f023f7c7ef0fe2183c3f947ef8c12182c3f74147828e361a30dc61b0c4e01da741c22504a93a060a183d48b8b0aac2e24c6185ae0b6471e4c558a460b5416b80d70685312e0df81b703452f7e62a8c4b070e31825dacd811d0117565ef85d517693a0616a82d90ad92f7e11c824717bd36660ba8d989713035c5c44e7f83be04ac0d1416f82de04940d14e7d83be36da4fcc1df13f12bc61528af09cf70e546c24e798aa20dca73bc19f02e638a2671c3ed19c5252e1a4894a98a3140427a8472976f0e546b04bab8a9a0dca5d4cc51176e2eac23a8ba89ce700fc1704e7184b2023c1284e6989f60942488c37f1221336e66d80049a3f00fc1cd8d1e8883075c2068440879f076c1e74d1d9a3a001238bc717173a09145a94d37867a36d263dc20f18f6019463f443b83de085c21d4d3387c2165a06ecd3301b919ce1518d3686b3059c155819484e7021c1ac420587321c6a0f5c67303d6150c07b86570c3608141394d79886235e272fc46508ba130a72dc3651b9538fe2a9827682f305e41b58400835b121471f40e383c2068a06ec0dd035a038a72bc60702d2104c6c44cc981823322529c22d0122294a72ac50b0e03183c380866e9aeb183c6ba866e843312ec10c4e5388f607e2728c46708c212fa260c46308b61302137c1f304dd32266c1819e8e1b0cf43864b4199122d040c78b4883db07b4042861a996710c421982fc89a312142688cb29c7315041b049d782f20442364c66f197a2c5235ec40f02d916be36486bc85fb128c17e417d82fa38e22a5c1df02c9146e5538a9d0736275a18cc5ab08e60c64202429b8a96153428d417f82fe16bc14d4e4b8e3e392634682c48607128c1814e45891615da71cc1790059101e0bf84068b5716ac2d684729c63109c2128926927b10ac2138425128e0fac49e4e2d894216042394e2b809219d2713c03b1bea1a9c1704dd78616375c6fd44398cc610e2712c69705b937d621584271be9386e1cf80049c230e4c1cc8b029bf7109c2128dfa9c17109c214854106b5114621384290a820e0c705845106b5382e21384250b720e0c20e4dfb8b721072185c42b084e13341854df7885610a47084df5810e0c32674cce906b937b60c6835d08a2107a6f5c18d083d0d76213842901f20d726f2c30d1baf1a743664dd3884a10ac4844dc780ae0bca188c4cd0621371620c82b10dd136d603684af060136be2c183d8819f146464280cf04d11556231845b098515462aa85510bf9033e06782328a93152c2a485fc8b83166c20785c09ad3076415782c49987076415082c48d8307646e380e08cdf183c51f407b8976182405f8cc30cde1b0203cc07b000201e26a5c0491bf530866108c27071a302a255c4ab0bf934162a284be92cb3414136852312c90dbe095836e9a9337540168d1300c209b21b7c36f034d09be0f8826e990f371c06f41fd807a07f408acc870229036e0ec8d4b01b533062a6836c9667119425f477196ea3304599476f8ede1dc4016436f8696078c2168d690352178c2f085e9068a0ca41908d49025602bc0598db50102017c6d7806306ee367c1b74db58256337c0d14daf810200740318d9f102236561df83b70ade0dd26b4c34b03c610b41f783f1068a0ca4057812b10220dbc0d14d5b9ab63014613839f16dd0dbe0df81c102ea05bc1b78d711ad22dac6c9c39b1801204648189191022245c478888b097634a26c7c45908c614126b9c063010135a60558381070a29746b48b66982b)) (q (ReplayFast.packedGroup 6 0x95c1508299002e101c22486870d161a0c33b863f199e0974377809b15ce1d9a12ec0bf0406097438a82890bba0a0a21ec2030885101e0ca8257054204f421e834b0ef50a6612b80b9032a07cc39c82a11cd21cca12bc1f503e602e414c819504ae1dac27c8b24853f2d1c11c8b4284af04f40c181f503e602e414c84fb053e095a1bcc12d1ad50656728819506f2101c3af437986f2065472884070ec90de60ca8e5103ea07cc05c8299080e1d8c1bc875c880f07c40b18b2686f304f4150843f0976101c3ac419588ae02e472881f503e60a6400b81950f32110c3af82030f15065609e80b91a460de40fa81f301720a6400b81950f4a1cdc3ae80bf19750656308801703e60a8422182030ec21cc43ac81dd15ce094404d819486f3005c0f887950e6a1d6c05f8cbf06f1115e05c81f503e60a6400b87a70ec6110c1018796887f07d40f98beb05122f62137c1f503e602e414c879a84a7185c662413d827a02e42818cfd027b07c4129813d177e1d9c00b82030eb104f60fa81f301720a6409e876c84a7094c0fa81f301720a6400b821d0e9209bc156879884a710fc0fa81f301720a6412984570ed910fe0fa81f301720a6421f845f0f3110fe0f9843f054e2f4a21fc43f05421d2a22fc23703ea07cc05c829908af04f45e9443f83e62f4a137c26f065610fa05cc0b9065609be1378454817302e421f845481731f4422a823703ea07cc15782b301720a5c3a54455803e094e0f98252888707d40f881f317760a245de42bb83be04b40d1429f816e1d22129c25315cd09d62a3866b04e909be0f98b24832b139c65c402b84222caa012c1f30055005e3c081f103e6255c3c08025002e06541a9426788121eb20cac1f103e6327a0b6c3e5136d04f609e874305461daa09ec2a1055a1d2205cc76d0f6a0aa43cc402983b214aa012c0d70a4609ba00bc36f03e611c4230846d08ce005c18f832108a9005e3c085990e761e046ea85e503e607c413381b90bda07040d483dd080a110c0fa829f002e1d343c6857f0f7e1ee43cd813d082216bc0b6401f88e2118423684671491005e3c08dd503e2368c0f98c9f04ce06e42218461002e17942f681c10cea007c0e381a908e200a4202837308ae0f740fa829f0a0e1f643f087530fce10440128195065e140c3ba80a1169d00963c081f30b32009400b80b904a70cac128419588be094c3a287490eaa1d440ca875684a7094c3d187870f3e1e9c3d482bb0afe180c361425388c211b40f98253049e1412129c1f318d6094c3bb877d0ece1dcc0cac57f0329117e0f987eb0f421d4c15581d308be31ac129877488bf1fa4273852b0f5d115e2f984bc88ab31ac1298a488887179460c443f83e636c221ec0b715d5101e05b8ae686fb07cc3ef435f89760d7a1bcc6130d810d7e0ee850903d50d5e29985390a910d46499884f0826249a199cb9706fe2e5216cc48708f22e6a16bc21310c90b56022808085a70e4c1be8c4685930e3c1c6837918910ae65a08b7c8517075c0ea81d3101d087e44c882b110626bc44e41eb8c221a2207ac613066500ae27e8250804f15fc09e4021806a18a200cc0210e9e3a243e680190f8a03d43f88d7508a9008601080f519de1e72010c0190f9a1f146cc873c80331fcc00c80f506be087c3dd401983d603d41af802b0042009c00c82d9069a1eec3f8873d0f3a0dbc34980b90e9e1dbc20880a116b107ae3ea81eb08d6103c14541eb83d61f143f9846b0f9a1584235846f08be0d7c2bb80f505b2087c62d428b81ea1fc20f5ce890f9a11ac3ea841503d61b7438780f505160ae43c4428b9d121f3423587d5082a07ac36e870f05720b6416b84071d121f3423587d5082a07ac36d87090516182c3c9859b0b82170c27382c90f560ac415787470ed202dc74142c988de117c1af857705161f3430587d508d63a2420a81eb0db61c242e0859b0b860b4c3708435059210ac16a82d91d0a1dfc2888e8f0dd50a2e3e6828b08d50b2623587cd051612dc3e2846b01ea1f34744860b0faa105416481eb0db61c242e087f0859303d43f88e890f9a11ac20a81eb0db61c2436e870f0c1612dc237845f06be15dc2cd85c305a60b2423542d39d123a1c1238bb285931f341af8e8905aa0b642b685790b250ae62be8592851715843ea421f8f7a0d5c3f841eb8c1610f20c9c1731cfd03d60c9836f01ea1d3a0c9c7c506be1eec3e681930f5606c62ce81dd15e1065609e85af0d79064e16987d481eb0b4c3ea835f01ea106c3dd40f581ea07543d540f581ea1f6c259835f0fae110c3e686010f56064c284850d0a1e06541af84b30fca1eac39682ab0f9a18042ce81671d120b24372871f087e170c64685c50fc6157422b83510de61cfc74684ec832b0aac72441938c02167415c85df0d1a199207ac4b308860aac3e686010b3a059c15c835f059231541a483470f061cfc3f281d3017e142c28f81b10bbe1c6432786710cf6157c0ca819319b209841458085006e03d410f81eb1aed147e7448c8b068a1f8a259c7cd0c020aac2ce85610b861c7c3468e8a85a731841af87bb05a61f0425987cd0a5a0d2c20887f30b46109c15c87cb0f7a1824284857b0a3e05b2296c2d306de1d3a25bc3450f6d12ce3db834505a5110e3e6835f0f210b4e3e68e890966185416987ed0c1612dc743877909f6) (q (ReplayFast.packedGroup 6 0x32044c0c30112002c04184d30a9e044c1de8e5d14ae2a0423c8a8b0a9e0ddc16e86970dee1a6c32485430dae15a40c185b30019030e044800b04020c144bf805714122a0410b80330dc6216c33040898016020c2a78431085e12940ad85151cbe12341de8375003a083a041c2010bf617bc2f384bd1a56047a005ca010016153c1bb8089150232cc041818501860ec41d683a313b628c4559897f157600f407c8211195618b432285668187030c53b4185830a030e0418089150232cc00583dd0186061c7338a6714e210c421783c3123a0fd40d940c387ba153c0e5842d086206f4217816509d638841d98abb15660f0c48e891f081a212a041c00b01122a04245854f06ee072c0de82db090e0b74348861d05fa030c1ee818702ca0c2404180571b9a28dc26183c3092e0bda0c3c54f086210bc0ab84c51b2a005400e834f0101030e061818582c629da061c2fd0016022453b854f0ab60ec41d18a2b0a9e0ddc24382dd0d361924348861d00820b2c0f4842d084610bc65a8e751b9a257c4b6898504fa03e41e58183030a061c06186510e1e165417a42fd81122a04659854f06ee28cc17e8ad302c60c4217ec54f06ee121c16e869b0c920b6c1ee82fd02ae0c466e6898085fb153c1bb8431085e36544ef80f30acd09f64b68c8f130906ce18e8a6a8113002c0d982fd04f6399c2a783ad007a044c0448377085a10c4217827d05ae2a5c188840f1522247448f8cb5081a39ac3524311839606f473281648367002c04482130a9e0ddc6b0800b0a9e0bf4044837704f606ca17ec00b0a9e27441d88089042610b42188ca914ed0bd6227892a847b00fc68e41b394120b5c5474083930e25c44c283c319690036216842f06a206cc206840b10a9002e041800b02ae0032041c00b0a9e0efc0b1800d945628044bb82110a9e0ddc6588a011abe2982005c327001a10c4219808300160bf456f400b8106280411e85e70bde172c006854f06ee121417a849d1966277c56e8e63075e16e45688ad30a8214ac2b187050e0e1a7435b86f3064a2b3c1fa8311001638e2192c4e3064a293c4b389aa893b10c421982fd15650bd6041800d086210cc17a85b905fa2b7217aca01090a153c1bb899f0d2e1bdc16d8083001a0b446b484310866397417e8a9085a312147374083940208f42a7837701060b4417a8485093a056c4ed83bd133e39742bf854313a91276166854f076a14fc266849d148628c40208510899b12140f4854f06ee15fc4cf8ac90ad21c1432b84cd099e2adc2718a4c8aff121443342f5847a280404182cd03d2153c1bb8a4513ee2c64565849d1322267c348815b076a14fc17a42d1847a15fc16889f68aff08f42dc89f505a3056c11e8a0101060b340f4854f06ee0ed429f82d1132216e45228acb093a267c34882f58cae133426782f485a30b4458c40838bce17bc2e5854f085a10c404189f51cc60ebc57f8b0b0786164c2bc40838a9e0b340f485e70bde172c21784810afe0ebc1d089f71392279c2dc849d0a8224b44f383f513c6138c1928083139515fe2f385ef0b9610b4218857f13ee2c34731857916020f0c2c9c5930816247a2c9c431085e24722bfc5b90af1020e04184cf0de115e62a7842d038a10bc499892d081a21541948d3c8abf24e4295c4310a5615761f189248a5710b4499423d9516179c2f785cb14b6044c0de81c5031e16f408dc1a310a9016612381f90cbe197437b86f30ad2114c629400d801a0164540852b0a9e0ddc5008a610426357a02cc329150214ac2a78377086210bc50089a5042601640c6811b01ee03e411e8a568a3f147c42a454f9a1a29dc216843110f9103e54a83c315210f36207893285a316f455642438bde179c55f423d9c9e29c2041c23d0106138c1e68a25048627ea041c0830492153a11ec9c3133226cc11e83f505a1153e50883f5142914b600d8080876b0efc42e83b48a5711dc23d8a268a430f94684451f95522102289c09502ba30fa288c483073216e443382e48a1f02846d440df83b6037a239c0bf08e5066620981988a0f0d941ea4489827e0592035c4890a09019e035806689db02846aa41e183c202bc23344bd840233ec252811e896f035401644b582ea39fa259c2ad1b150aee0ba82ba895710dc67b419982d233940cc8664894f018c16a447383b633421b0c0f906c106de1f581a9036e3692238c4a70955006600c8c5088df00646cd431980320c62236c0190b5511ae00c8e2c82fb00640be44678032322222fc0191a91115e00c8d8288ab006463e44438032144a1fcc01907f10eae00c83aa887f00646e44171803205c221ec019117d032600c80c88243006409040ff803203fa203c0190a410df600c8728827f006409f402d803200b216fc01908e50b4e229872480eb11fc03a402588ba009214cc1d9058d0a0e1c782d284df00ec16f42678562395a12ec5a70b95095e0ee86c8840b12d44fe41ad807206b20cac483040904f60ec8b148173006412d80171a250096232854e803f005c0f9801f04de35ec22a401f8172007c1378017043a009409e81f3015e06541228b46832b07cc5c340b986fa00960ca825704ba02e415080250eb102e605c81950c2a099c3d884f91989099e0ca80250eda0d2c3d980b903e613e42e985d50ae6099a12ec257002e097421e878a84bb) (ReplayFast.packedGroup 6 0x1c7e15c88488e330ac4472471596be2f041c48bc28e0f30843838c030732306a383c393071e3012199c33316b51c165e38c2304262e62282c45d0a09180630088ac89db13b460346f1880e09b2375cb51173609145fc460b80762d0a2abcb8d1c262fba276cbc104262e3a135cde100c2377c066826a88df2e5c5a6824517e901a670a8068855b0ab42764467803e119a22ac01f08a90df66ea846e804b11a401240d5803e0df202ec0d500b90f0e16083c28a43182c29042938aae0a4a36ec01f05bd06ce10081b28daf12b40c342cf859e35ba304c6091a1d1b261568e8c8d8f0e8c70245958b2a2fd2361cb971c26300a184c091061114b6009852c8a23007c0908510823f090c1eb410b8216047a2f3c5e71122362c44046c19052225c158888085471b0443c82b1054621fa360c82f104a209a35ec5c105011a9647d83e511e115462a882808d270a441404689854623b2101c8d70406238233dc57b1a6511965988bc704222e6221bc20b08c6119421b82348ce30edc0848d9485fb042417e40ef81de03a408f44bd897a061a015cb8d00562efa337c8b501ea22b2335cb5b04262d7a207c8bb116a28f4207465d8a9a0a02328cb8d1b0a2fba327cc031b0a2e5a321c1d5058d18d60bd81288c5b22c445a83e5117118a62d48ca68c0322ec15888308bfb04bc091802c8bf704241b9417782ee10fa0d9c101036517be10188a4881f22b407d88b481d7010c075802c86a30d442078855081a24b22f3c89711221064414417d82fa10022efcba51672085c620400d96ee30f461d8b5718720e1400645d5912e0abc44042938526042c13b45c58502346413b45c3883221222e0c20f0aed16be5a28b428b573354596407580ae01d2159c45908ca15da10ec21d10f50aa60a6811e854f0a9c159883b055221122d1c4e1030d168644080f511210f7e446888b07be22422cdc9a1150609244fe4599971a2fe410b8b2a8b0b12842c242b385420abc41f42a7855a0acc15388e68b2f165c47e82a911c9165e15782a111d9165660f8247172d164e5c6832317dd0a7e523823913f908fe6d8829f048a08fc5c34579846e37fc2bc457f8e2e2e345a4824917f515e65238db3134115a623c84751811157e01f8b5a838f071c640826c8aa70e7c71b4095812a08ca26fc6090b2d08ae241848713222ee20b8c4a31b5d049e093802c81d704fc26f40a581ca03ac0218171014a08aa2a8ce010779153e6d684db13d60c222a4c16102b606820e6c1bb039a03c21d8c3b1041115162be82c283fb11ec0fe445f8036117a22bc48708ad117e008845e897b35e42c182de86231fec406881d135e207a180cceb065d096e1888300845704fc08f401784b6005c131822b097914fe2c281868a57136c16f4517812a0622289c18d19b514460ef819e89d7028442044e38296055408f44df82ee047a22fc01d08bd134e2aa823288e307040dc81a28397072c238884083970abc1568854833b067415782ad10c1067647f82b3108501a604780691b21066e42882ad11f103fe10781cb050101a6047819b033a01a407f44cd83be04a225ec13f05e9127e2e4820e88e30acc47e446d82ba053404544578736357a217c457023d0f9e2dc85bf17f90c6e23683fe85ab121442f42958d8e0f9a12ac4df0635017602282d506520c9c216811d06a614ec238806100ba3214217848d098607a42aa801b04aa08d414a815d00bd1276043818d006e18d224bce43000910be1938329003612342f8842f04a911c621682d500c2017408e8353190a378c09883270652006c2aa8231089f31ac219c1a708630ae4418442f898615540f482bf046904761a584c4801b03e40c68037001a190c08e442d869e13120f0c12d03c10b56262834f05a9108e45c88b307c622d2207c4190816213206ac48d081e011418e834906860354040440f8a2e127a14ec29d13250f2e091812f01710f0e0f280cd023d0ed630b81a88237106c08d43b180d2019408f43af842e3582147c28f023d0dd62438d1486af2e7c6158217166d0c96599857680cf12040fc400b8016019a188c00b08e10c260058512860b002c1ab42fd801639e217ac00b1cf90b760058e3a8597002c529427d801638fa13ac00b1a09022e005808a8487002c2a8420f8016152202fc00b00bd07a60058544839f002c39141cb8016154a0e2c00b124506f60058db681ff002c07f4109801604220cdc00b033506ce0058cfa830f002c2fe411f8016073a08dc60113dd002e0058a7c820b01846a640898562362a041c0331319008e0118232801b1a7435b81048017022400581f10a9e020c2d9811b05d2061c08f806105aa0784006411f839606f40b2411b8a9e002c08f80890235047e100811e823706cc1df40838a9e06f40e28243010607a4089818f023507a60c389d0836704dc00641878a9e04dc0c340838a9e090c0418377036609fc13c8aaf151a1214168870b0d32267c2bc8a9e8367002c100854f0366047e08f85750a2906ce044854f086210bc5528280830f090c00640838106061c5048a27064e28942dc8083011228642f785e70b96157a0c3c0830112153c1bb82db076a14fc513848305ba1a5c37b85690b7a2812041c0830015061614482748187398418d408982c6002c041854f01120ebc19481bd038a06842f785e70b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae0bd83b905020426701810883eb04044fe8a55139a0b5c53f40959bbe33fc13583c308c60252084c1f5054e393a075c0e5014e0aa4075810903010a9e0f2836b0e3a10fa075c0e5011603aa0bdc2a7076628b20bbc17b02ed0a9e1a682a685d3177c5d28c3116f2219462042a7803e09ec2b983ad074e0ecc0f282e9029a01f424c84af09520d4425e80e50162029c21180eb054e2fda263c1011436084c587424389aa363c12144bd864e2f442bf842289530e9c1d98e17095112be00f8a7309520d4460d449999c6126474044a983ca1c744eb843e85d3007c174446b910a24ba174c3ad076607946a782e908d512662c1894a88d71d1c244446985420abc43f42d985b22e3c23d8c06847708ec5cd4455981635845cf429f853e296221ec86d10d22084439854510e110ee21284290856250a203c32706ff13f400c4239841612a42d886d6801318bc004807680b316ec02c418584720612083c1070bed0de61ee8b74852b185c2e74275803e1bc2126c5790b3507ce0f9852a81d70afc07542459bfe153a02cc47d00b1090e23484d70c3214fa092c243171d043e08785590249090e5f78245169508366dd85c48047008c0c3412f973e2ff41228b54824b02e42038c7e815302a473b41078bc61d82032cc6f1712019206ac3270033131400c816302ae140c11b843b01aa02c422a824f020e04bc1e585570d8213b42d782d90529041e03e807f02c605740ab8cff041a0dfc1db82b281ab10ec00c816302ba055c281852d024a123c11b812f0aae03543b482370aae13d410d824d046a041c68c84ed04861cf206acda3102215bc1bc827501a9049603082090102010c092824e887700640ab8d6b0032055c0b18503046e1dc42ab8d270e7910de26e834286ff37841048263021210f2199cb9911363012097c48f06ee38141bf8333182a084c38a412382ca048c097851e87b70e646b043cb96b636145b3437f960a0ccc103837e85ef11ac6cf4275844a0a1a00cc4c50031099613683cb1a9d08a62e385c904e906662a8852f0e4904ce5c28d851781006600c836f0a0604cc11b827b04fe155c3608287096e1af40bf8e1305b22e6c5ad84bb19e623ec4958853033224e2099c019069a0cac00c850304ca0dbc0f38237049e0f6c10d82010876041c17b8101050e1cf435e813304520e1c70983b1086e2e52132c01906de140c11b8265049d0f6e1278b270436041a1ebce130d790f4e48c888b0976245a092c237024a155a1e0c23704cb08943b34125849a08941328125050d089e6b883851b25024601a803f163900663b4824d003225542eb8d570786024406585110a06082438c40198ed2136c126821b0032041c35e85030c160b6428082e10d22187411382f7820e1af411b824395c6155c70984b7173612ec46b88fb098e205a113c21b020e1af41028b27126207cc11b8619044e0fcc0a88161041212f41ed83b1003610da113c9311c261b0c5c88b23173621f402b849907820bda083c88111262004263887480db0f5c48d40198ed2089c16081f30a0618640938265020e090c03684af0031049e6d18352820f140428186190ed2089416081f304ca098c083812704870d4c18f8b88824f0b044b284af04860f4a00cc12701fe0062092c125034d1af65c78c07042e2cb2083c15b02c2186408386bc82672e7c7098c0a824b0494099843c8ed30cac1274767850e155a21dc931171a2cac0198b8d17f22cac21d8bf08ecb081c5ff475f838206e40cf4719964e1d02344cb991846085c598451f8192355a143c51f0d121c6414382ab0a3d12de47c893705622142032c931041212a4032834281a3034425b402584f20092083c10704f91c9672c82808acb12142b281fe853b0a0414e8b7a85931634669428385920a0a344c68911f90b26164872507321d7a392c2c90e4a31321ebc40b12250dee0a183d70bc612f2141cbdf0506313c1bd8c5a880305d4200424384860062149ce1905251d8e44c80f5110512f62f585f309790a4e10583b1052606ca3b0c5eb0be617d425e475f8706311214ec29d1c0119764c9865d06e5008e2708291004609f23a0c6c10bcd143e0ed850e89d713ac6c587408c0b220444b889110021814437475d87ee2c9207dc41701f51d6e05980ab027d052e0a58759811636422cbc597115a22a415288ba8bab1754437460183961802275c4eb10151d5e15588a88eab2ff45fd85b917ed1d4e3ff87f50562200a2d1cdf90b460f1208fc17105be11ac08f475184860db23a7c20f1c891d36246851486fb14641be474b891a37a2014c8011102222401488928e93224c27488968e8f029c6ab43cf9a06328a0a3c147079d1d166708b228e8707a416f4741902602844274505826e0efa1eac4a518f50a560c5823c82731a5c2c68294824f04e409343d398de0f4c1ea84ad13150b1e58a82c71202256a234c4690a091cfe47d84bb11f11026204841512591cf6478891b0562212239dc19d118222bc1588832881f072c207410b8a0635b2083c10702151ce643788b9097622da12ac5a704aa0cba39bcb6707022daa39ac2131799040e0818af286ff0dfc5b3473383720d0a1bfc37f18011cc63368ceb1711182e020860a8d27138434982328e5f105c20a88548e5b1dc41df88b08e5330cc5ce472587023162391c1a71ab6) (ReplayFast.packedGroup 6 0x2c6a097c0250051049630a848b0b8e13c4298849f0e85048e5c58e931779043e0b48d1a81ff133c11140f189160c92077c01b00260206012808081d70e046e140e986ca06dc0d485eb0369039e2b08721136d038e01c81fa80d3098c03440cd80662b0a032c5bf09dd013640b80a110a500a6195800d801a101c15f81bb0386069441e8a58801b003429b84c4801b0cac014800d1b460c7c032400d809a101c006827f01c500a6203800d091e09fc13d832700520d4c36285390a6617041bb81a70199007600a801d0101038e0d38245019708fc218400d809a058c02683270052003436280cb0a5a05340ab815d0502038c33680d7051e0622071c32702ae032c122823f0e59032e27d8018801b01340b1800d080e013419381570196363c1df8cff0ee2368c45883d3048a08ea065c347001b101c014804d064e0d4c18f84f309ee14e429981631a4e055c00f8281034e032c22f8081002a09f4297899306f60a0c43e873b0019032e0d38245053a1c7a014c04d02c6101c02684e706960d140f3836f076a363c67f86011a7e00a2026c32b009a13e4065404d809a032c182848f080e09fc13d857706ee0c9c57180cd8c0202b2065c04d080e09fc0d382b903ea1bac41840b18c2e356203ac2fb07b1013619580750162101c06680e30a7214cc073832709ee0d1c6da84f3003e013407f828105be032c25681610526043c1de856c81cf0d2c071c0cd01c60c7c032835281c702c403a80e281cb2fac59482171715038e19380e2819b02c420380cd01ca0f7459384f90c0903961a580cd81620f7403a832701c60ecc6ad80cc81c70fc46ad83d3019b30ac5b88b511846301c2898194819707cc256802281630c9c03a83bf0e4501d6195840702b60334058813102560c9c065862d0ae213e403a40cd869602c2065c46f024a04bc71186ea8163101c0ad8131064e02c42378125025e1bac1c983d281631ce44588c07183a0e4c61540af99ba3022053c231045a13844ac40a591f221444948267126d01fe27282cb09ca06f203ec5bd07ce30b2039cc250b76309a012c025025601cc0e180e3004901ce039802500fa007c052407d80e6055c03f807d004a0794233407380e60094095802503ca28e2039c0af0049012e2408c9710c500961a784c5004a012c1a7807301da29fc126873880e700940258101057e17e42f485f501b20734102897514fe27f42d1847b035601cc10e8a46804b10b4053807f0196012c53985f10bd2070c2fa802501620c9c33a8349069a0c7422c8493080a172c4bd8351098e0f7a058c277014f012c05881cc8097032c01281e5014e012c6f1848d065237a4688404b804a029c065834f009603b40748157029a0bac1a4845d08c2124c64d81991d0203340bd80ea819b012c053832717a1012e01280a703ca039c194822b009603940788329019a0782072c0a701ce0ca41a683270456009446280cb069e18b439c85d31162039462e40eb8e72287c13540e7814e03ac073820881d702c46ab40a7869e131412180a701da0534077834f003e05dc41e80eb0e722fe2075c57f0a2e08fa053c34f098a0d34065802503ca0d3c0538149165e0d2438380eb1115029e0658123004a07940b282a9164e07c405341238196007c09142a9994234b2091c1e50bae048a13bc34f00322f42121c0b1069e0e9a115c1e50196344210fcd0b09bd035649584bb1251032e065834f01aa280c06541f59052214c25d885083c3124433a8c6b08b627aa065c1630195066601281e5075617ea0bdc3270afd032e065834f07ba0d34195866f098a0f742d0836918522e6c1238bf881970d3406540e581ca105c20a883682a308ac5d640eb91e2245448c891706be240a072c8c7083620d203ac43d043d009603a802502f6039404d801f133a0292072c02500ea01f40f2812d00fe119a03ac075015e009203ac02512aa34f2012c07502ae058c00f8025013605ec4ce83b7029a039403e81e5075603aa03ac025016201d2094cb8d17de00ac6b040758262009403a801f03ca029c0b240c9907a33dc30040ad96ca2e345f7837517c1029e05380ad027d01d601280e7069e13140a8813107e20fb41ee809b02f60ddc0f280d9133a022c16e82a918de06641d1827b0ae6032420782e906a20dac03a8b250e7104263a4886e82070d4434440c9891e15cc121409588d62242012c17b069e0e9c1a6834f098a07840ab8377004a09ec0fa81e1029a03bc00f81e1004a15d42b7814d02ae07940e08177012a09d4165823f10622d046984025803e01fc0a6815702c605ec0f282810776009408182770212380c06481770251078609881e087670da42d04075988630d459d8075186d07860f28d1102f60d3c0f083a7803209620f0c3f101970f740f2834f098a032a0ccc3bd0e4a0ff40cc40c3821a025c1fe80c282f70e9c03f817b00fa007c0f043a782f602bc0bd812d1a2e05ec4aa8548854f11dc153417b826205ea0c2c4cf03090dae6e58ceb046616b41ff436988d603d439f417b82f602c4104c32704b105ee1a7817b098a058c1f881e507ba0ca4065c3cf01e22c9c06580cd04110aa659383ce835706ac03c42a78b1a158a0bdc1e502f6353c19480f084d7315c6318b830e222ec20bdc07f029a05ec0f283b9003e09ac1b480c9087e0a0470186351c01)) (q (ReplayFast.packedGroup 6 0x84e01c874e841f00e417e420b807219c2104c03909c5081601c825a840700e41d8400b8072002a0fdc03905b9022e01c808a83db00e410741e9807207a20c3c039030d03c61d180f083cb00e430a85a703d1075e6d283650805072603186ca8363397c722412d96ca2fdc5f78457171902560128881112a225c04a88011b8a07d40e4809b03ae21ec0d882a511161ba4096840b13f2223a0ebc1df19d9072644b8881012a20046e281f503be072443d8d2d112e102c20a888f1116396c6d08ca90c09072601c8897012a07240fa8881054a009440086e91afa328c20580bb1952223c0ba84cc839f101c12c41c98832075c32a8ccb06b1070e1d68c76836b06d445b405796b62da45b88b1f0106015a0ddc3c5060106d6050885083531cfc44041999736091c61440f38eba15fa05cc03903be10ba044c419011102a62bf843280ff172459a8b2b04fe02a45968c9900fe2cc458f839b007e0b8c34d86631c1e2c8a054c0a916622cac13f8b1f031e172459a8573017201fc41840b9892638ac0d340a9892617242b98e2b04b101fe1238b2280cb01fc032812f173631d40da8b2702c62f140548e7b09d902a6032807f025e31d40da8b2702c62f14194831d0e0a16bc60783910939019605c81b500ca16bc05484ed05b21c140c6823c817302a40da80650b5e00dc03f80b90e0a06341938c6b092e37f2054c1b5164e058c5e28377072e0e540548de709d901960da8b2702c62f1403283910e090196097832905b213b40da803f05c61a543798d3f00fe02e43948c65099e019438240b99776084c5c340a9973e1cd4615407f836a01fc01e80f280ff00e40cc80b91a7e2c9c18481b502ba055c5cd81a9015236b40dd85af00fe062c38b8830815302e40cc8b9b035202a412c81bb9a7e06ec1948b8e837706d45938163178a0e5411e818f0e0902a659380b9173634fc0da815d02ae18942d780a9031613f40fa41a98972080a079c039033202e469f8b270612084c0d480f305b20c9c04141a9846e091c6d68c2881e703cc69f4199807202e469f8b27061206d45c28bc9007a11ec0cc80f383fe198432380f2833308dc1238dad179503ce0da8b2702c62f140cc870481732c9c079845f010202e2079cb2702c6368c0ae80250bca14640d48352817309b469f8b2702c62f140da84ed072a0b64683823d01e6062c05c80430b5d06d659381570cd62dc20cfce1d086d04de079855280070a2424085bf099e0ad433e867f0cd2197c111800303fd040631484d281bf073c2d14083890211ec614404b817e037a01cc10113fa00e4109819f14fd00e652c8137150e012c0418def14e627f401c89cd007a06d453f86e30cc2191c0cc8a78810727f40da8a7f08f604040418974836b00e402581c9037606d402e8164836b04dc543804b1c5e0794009824d134200e415f81bb03860b040d18e29045504de01c89cd026e0e7453c41378072273408089fd026e29fc10981b514da380c52a80f7090a37ca0dac10113fa04dc53f82130072273401e86e30cc2191c32c86b70a820e2c26883611922104c53c413793fa00e44e68485033e04dc52a8e0314da03e40da413793fa00e44e6819f090a03dc09b8a6d036b0e2c6f94137820204dc539816312ea01544fe8039139a067c16a865900961234242803d057e0b041d08d4b0cea26841268011059e37c45348a631c3a0b340f68a46826f27f401c89cd090a0e5c09b8a7f033e0b5410e8a6d1c06295407b8df2833f012c02e8204826f27f401c89cd007a040410986e30cbe087437b8a6d1c1a380c52a4039826e00e454341379b1a012a01cc9fd041604dc53f89a1007204040ad82c914e504de02585f1057e17a452c827f0e960c9c09b85cd050d038e1a782148097067c52e82bf0376070c1608a59148e387453481b51aca37e41178a831342132423f824b047e092c15f820913fa038c3ab804a836b0dfc0da899c833f07ec10d81bb0386267414f809b033e093c11541fb84362974104829f03f508fe0cf822b906208ac4e6423b87a233d2118c6110c8508b607b8bec822f243408b422b8316296203fc75f00fd035606a888e8453142c1304045808a05520c2c4810309002601e82d51be60024330421d8cc200f4488414b8416052a087c411021d071630b825c80eb160c03a40e987d603a202ec02500b906e622482c682f3171c12a413584161d62068c175003e350c18985ed0be210040bc80d10686077c00f8135038a02ac69d40d1837204d40684215805214f2010c05508fe08540104057842e015c0664081808a0202108c45f0101032e0d380ca80fb13e42e940738eaa01f4039420b8652297413f820913fa2a1c1ed8a788413055c10241fb840e27f20b5c59f04e205aa0f9c0f703e3063c68f4125891e049411441e5875a352a0f0c1e107360e5460d41e196da0e345b741cd803e1d6a0dec46910d506de012837306da340400e8dd0836717ac2f181b3041506d604d82588357184415b857d1bb204f20d2c493075a38aa0ccc391031e00120c4c0251ae5018603086ca82ab0184040414b82aa00940a5405d894e0172051c0850c7a18cc3798ce701460aac70440dd81ba04f20bdc5031b5505de306859081db015410880cc80bf010c076805e81330d1404c41619aba0b8a071c0391c0e038a0a6c0390066) (ReplayFast.packedGroup 6 0xb6c2138425036216cc210818b0a35057e0ac8161018503c60ac80c301e2057c0b0c395071a27b20afc9a302be37d434e869104de030a0afc0f107ba056406189a3084e109457489e102fa063420f86d10d2e1a3a078c1591346030c0168427084a057c57489e115ca06341cd8161083e1b4434b88570c722bb45778537024a03c20afc1591346030c01d802d084e10a46fa86ad0d3a1aec36886910342075c0d682451b86057c226835b03c614dc09280f11425078e06189a3048a11e40ac8b11049627c20ebc9a31bea1a74348815901860ddc0eb81e313e211e471341e381860b6c0f1802c83af0ddc06182db005a0e6c0eb8b1103c706c4092832e83af030c23c8e728343056406189a3160627a41cd824a83230e241ae417d82b2030c0be89e0829f053c043c427084a249c06182db010e10ac1a38425034221644d1834f1036028445e84fd04aa0cba043c02506a60c4c0d08425010e062c427408782b2030c16d89a315422d9428d8087154d062e0ac89a3031606444f641a182b2069a0cac159018627cc1cd8b1282fb0e54572415984fe00b2074c0e90bc6056207ec42b085203f20afc15f13e50586213842515d227846f68ae082bf2c4c0438aee82b317840eb4139870a0d7209bc48b0a7607a426140fd868a2412061c0c301fa27644d1813702722b0209bc0c30856109c0ac81e3034205d409b41598186109c21289f9124d03f6061802d0856109c2148425092603f418e8159124e242448f87c3053605d418c83f903420bec399415981fa078c0d08175029f10ac2138137868a241a07ec9a301fa04dc0c68a7a81fb0c7419389ed13e627846fa86ad0da203f45b24139831a04de2158425108e0d1442740fd884e10940c885bf0841030e52f8d8d005902662a380fd06c500d623c82e2805b026401a89b9013200d40618995032a27040168a89073a375c18e89ac818700d404c80c3136206544e08a8908a226e2061c0c3005a02640ca803513822a2418e89b91bae26b2061c099006a2a244cb80c312d226e41c781591369030e04c8035005a0ea43a589bd032a270418e89ad061610e43584035865200b604c8195151200b401a89a9158e281c061865918f22a72061c69d06420c2c55a4035806a00b40ca8a8907320e1c7088b1315ee287406186590c3a1a74117830b15aa002c57440c398f22a9a01ac0c3005a00d41248195064204dc58981ad15d104de544848305c61a5c3688195084e10940b0841d0b7a2aaa061c099032a2a244d48ac7026e2b02016c099032a2a2401689a9158e2b0406181379bae0c8455a40c3805a25f45608a89071e0e7455e815913b100b6544802d073208cc7088159131100b612e8195005a2c4c50e8041035a096a016c25d032a2a24131803f02c2263c01680c3161100b60ca8a89007e05840168b1700c229040218113026e2b6c127805a826f007c21384250e1a28a40318303077a05f41f7894c805b010c544803f02c2007c0ca813904862c2456d8063029e057c04581370059098e0ca826313e6055c4c742639512120c6fd86d11c490976544809913720e641248041132d096e1908ae882c3120c0b0424f993a324a126c321130509265448483013206544e089b902c305846fd41ad9cda0c2a04cc24f01322a240d6824c847310ac2128915068a240a0d6c03b08fa0b8c34b86d11bf61a6c3318c9514390266127824d1512096c04c831d035a044c11c41ad95120934127825b01320c745748dfb0da61c2c36886f50b7209744f083a90e9606b45768a0f15ca092416982a68473283c57489e11bf608e437f425d84b6093c1268a8904ba2b8470586b90d9e37ec574425d863a0266544824d04ba096c55a824f049a0654544842b08522b042dc8dfb0da21bd44b38a4b04c602640e28313128a0d944a042639c620c4c215842508760d9449f425d95721144560425b849e2a24126842b061e1ab43688dfb143a10ac1878e410d61016e215842900b5093e1278a7a84ab109c2128dd30626249a127c3771512093423e842b0b720e641c1839d04aa06b455c831d1426093c5704255871e0e642dc847d08562af418e8a17049e2b920d6c24d151216e423e809b085606b412d825d138a0c7412a425d88560c746f4845d06e2282c1278acc84b70654558800b065d06b62dc847d14be0c7421581ad138a09564f0824f849231ca0d6c74b13fe10ac1248c7315da055c4c183c70359021e043842b084e3794125424d832a2a12061ca89072610a421283e90b0d002e1e8833d05fe10ec0618447001506b612481ee82730e4c09c4195864e09345448195065626a46fa86b10cc6281c0d68a9c849b065454484831c4e0cac4d14195864e0c7c1958a89135a2ad457481950b7a2a8209cc429084a04e2125c427084a37aa0cac427084a06541cc8d62848b37d4353871a8487161c11fcc9d1bed04e609c85868473198c36a423387320e7c4f6422f885610a46e341ff8b720e3c1684115807a04540ff422b83b2321a0cfcb89033d049600f8124802708bc11585731c56004c28182588197120471a4013845e08ac30b8329064e36342e885a50b52032c11980130ae619d2117c3270ba508ae27f84930ba5088e2ad85d2807300e423641258072049202fc03900bd008e01c8022843b00e411c411f8072047a10ac0390ea1))) (q (q (ReplayFast.packedGroup 6 0x131472f853b015214d400f855502c6051c245827f026e084c28a827508e209ec1bb81c1019204a20a3c4c50a6e0d3c1ee811d068e06ac04d85d300e6243c40c8933028e24e20d5c57f0cdd04e62e98138820f0fb40834115837e080a048c3ad01210106020811481d30fac07440a38482028a0d2ca51125d068631d85d91a71066618a8342832b22ec45a8089115905f60be810d0ca216ec5ce8495181106463038e4b1d2106360ab832703170ca40b04185874634ac0d88bab03ca1312048cd2b0946128415980130ad900f60208090806300fc01e803081530c9c194825918e20c9c19480a882c30964054400d885a0ca40b0800d04b1058619385d3065201cc2bf88ba822f06f44a9886a81df18dc323818d022d008e01185190a6e0844067c04304b1008e72f85550a32117c36580ef0a7606140ae805d02ae14dc00f8e470b0a09b464f8161019e061c01181c11a321a4c2bf81b106ee032432841858a32117c02e8157038e14dc00f81710a761b2c2aa800706961dc42bf864f1a4e18b20becb9f1b0a302a0bdc20302ea0872022c04500c9058664f853709a615542d48137194d02063a6808104c904de0038137094a16a4067408188be0202073c3e501cd057e095854a820f007c08384a305ed002623b8217001105660328740829f1834115414183c22d9c1c88c02827301cc45d400b80162e3a090c65f08a6188208ac0331641043601483ca81d730046b08b948173023c6d340ad840e2e72043c0bf045501fe24080f70229015e0f88b8e80532d6c5b9824716c9000e25a812b03be021c014857302f609ec5068003065a05bc32e804d11d202b447882a11161000e014827b141a12d409581df010e15cc0bd836f0b66060c05c8615189611c40b7808b0cba000c67583c50a3a118c2608c6f19fe152c03f83dd021a015c5ad8b9917262e6c1c283f50ec6254425d894e80af015c090824703322dcc69080ea82432fe45b2821701d703e40fe4057810603ac02b410d972a2fcc60b8c0d0066091c65240b9805209ec50684b50256077c043857302f6060c51a8d8108e2083c2d18003964a02e40868b9517e6305c5f2800317a904365928139021a2d6c5c68b8702422e2a09ccb7317f62fb45ed8121870a0a24455410d890203ac5b18b6500062d82075c0f9022902e65cc8c13184a2f5c5fb818517d102ce05980b8800300040d540c38002376a055c0010c4502860008652813300043734087929200a2031c0630abe2e3a031c041007a2d9a02dc0ab024100a601280290ba5013611387371ae100ee14584eb096623f440586550a1e1b6c0d7864a804318041a780211266204c42788f7116a02843038d5501820d1c48440218c020d3c01084191176206447e80a10c2635540608347121d0086381802106a218041a7885510621fe442089bf12c61a2c31f805b00760384038809b07ba007c02683e30262212c66f8d9d028100ee1a787f9018200ea02dc34f0ff2361c01dc347108d00b64998813109e23dc45a8607055a06bc3644021804224cc427841b1229008639785c31235002e1238bee800f122c0f682de8003008453a8001010e00b424584a3097e0264000801f010e128c016848b001610ac213842506420d2c1a3831b128d0006000800b000e00ec1948ab0807700040038ad900b616dc50540078076016c0108063160e285c010802d000e09fc4f440078042001c1d74063805a10ac214827f00c62c444f8839b01862bec1d183d1047624ec086834103f5030e51081910d761a5c0754063805a09fc02d809914de030c4f6838100c50266016842b08520e8c1e88905068a0fca02dc02d084e109402d809912de09fc4c4896b0736370c34b86d1083e063c4bc405b80b6058c02d800b005a06944be40fd873603c60c7823c81870e24674863080b700840058329157900860618021144200b40b080868043016c01d83950041030e02d803b072a00fc214842507d200d204cc0870392002a043c00114c900ee01d8a5e80c700b431886910d6e026413d89d280b705644e74021885210941f48dc2800f0e6c5814001800200ec005802d06560c845638ab506161aa434f805b1bee28bc2b58ac480030004350861d0d561a44719802114460c2c7198a0f0642002a000c42b084e10a411782f305e2001c000804f08960b84348869d061a018c126800a80c71b2c005403b8652002a010c32b0017021c005815f029e00840748238804303f4043400b82be03c44d180c3084e109453d803b0042063420f86cd0da21adc34b81390c720c7c0788adb00162bf2010c0f102b2030c01689dd1a6e0c7c03189c713e625ac01089f102c3122c25184c28077268c06180f102b200b40be803b13e20c7c4f9863903421a4201dc9a3018600ec2158427085210940c6841f0d9a1b54368861d0c921a5c38d844b09b20be2031c087088a03c4016833d00c60cfc7268c9b040a07b41f5893d0b4e15da0afc0c302be05841cd838916062bdc0c58ad5032a05f45884195818605841cd815f16060e2457b818b15aa00b41bb89a3007606c40928195035a18743488cae835b00b402d856b147505860af8159018600b44f689e9070227940c589dd02fa27c40b086cd0343187402d856b138d062e00580f082fb030c23c89a3007608fc1704161805a056406189ed06ee) (ReplayFast.packedGroup 6 0xbd2003c12b1ad6005c1b780070256077c09a8597030604bc0d38e7f16ca2fe40b78175007601f41ee81630652168459585df042e009c5d08377047901f60978bf9007639fc0ba812b16ca312c0d381df0306057c021818d031201845d1807d07b23a042c081b71c020ddc11e8ba1179e0b5c617407f83b201fa064c0d30e06213a052c1df034502860678154813f027c00180a480d71b74064819880830af405f80a0807b142c0354019807a010400c40ad815a3022012c025024d008601280208023009400840b9804a02e206fc0251525007e00f85fc81b700943a940c5804a031206cc0250621035600f848881a7009414540d1804a2042064c01f07f1031e0128da68183009464140bb803e04fa059c02506a5029e01287fc814b00943fb409f804a202204ec025101502460128818811700944004087804a201a040c025103d015e0978b9d1812015c612406d825e35b202bc12f00ae30b46e1869b0c922fec0c78e1a80af370c34d8649090e3614097827b021a015c123822d03e1015e5f080f70acd0076026801d066604b4075818f01f226ec02b4017825e174c30a801f0886005c071403b88f611d45d3402780da249c1e68914801f04bc0078917004a205447c89351536237c44981d91b721a1c34586850d7e1b843268709010e2144290892f0116079c0138937096e106c2b08545010206441ee83e111d624a44908527036a00ea013c1e7001e245c12983b512520f741f78026810f009440a81d91b721a2c370800f122e0dbc497816d010d009e0138920810f000c49b400f8122003c571809c801f021c497800f125224dc20588f90136029405b88b7055e362a04ec087125e003c4948937081623e425b8d8a8123000c0128815010e24bc47c8613001e24a44288c6d02d21b24059408786de214447c8087126e2a6c1a68815068a242c06082ad0165021e47c836f10a20754007892908260ac433281910d160fc42ad868107f604c41aa83b8801f021c074892101220d1448580c1014e21440e980bb126e23e425b82b70c0e1994345868319f20fc431f86b50bc235541568cb7013606d404e809f00e204bc0078307080a0cbc1ff83a919bd003e33c87c70f92031c19b833911aa0bbc286852711d6059c14680ab044204ec00740bb810e169c09b40a786de021e47c8091125e184c05380bb126e12dc15282af11d622dc2938ae311aa026c04340bb814e0aec0cd80b3821622da053c92f12c6029c0598937062638f41b281a48167029c048892f03b6184c162868b0dc219540688850814f024406c83528123009440a406d881201b2045c025102a235405f84c503a624d409788f91b722a6c03286870d161a0c10081b312621c3c3408ccf12e6098449085dd0bb60f846de867b021e0b0c2ad80d5038a24da040c59d023501fe57a852880d702fc14c822b00d61a0a034c57d0101006e00d84c4803b2d6c44d8b668037005413f827b003604bc0348bf518362f9c60f8b9716da063c03f401b8916005c0d88555020e145400a834b011609fc13d8025025e32a401c80071ce2006c11a817f06a2119402e801d00f9022e0ef801704fe00542458e7f034e312c2388175098606c41948171041502060bb87131b7100c60608509198e351200cc03116b9005600a8163091612c42628515025e09fc0348018807304bc01c40158386024400a8184807736240cb81af0226036c0388dd0805b16642c940218c0200840168d3100760f24420407d9b2a21f2037c1e102823012035cccf1aa2097a02fce531c1e07dc5bf403984a2001a011c537000e096405b8007002e14dc12c825106520f0200dc00709fa005c13d848b0a32071c0038515190a09fc0e080d304b21b2c13286c7022202d41be4017800e13ec258825900fa0ca402f4007803e02a429b80690696001c30a85350cde15542118143023e122c2e940078696001c29b8069032a20c2008c0391b4d001e054801f000e1d6c634400782be077c008808b000e041402e8003025614dc0348557002e09ec053829701e6045c0d883770bde04ca00bc0030ee214140be88c0802304ac0ef84b100d6397c10640078a32071c054802302be001c054853700d214640408556800f004400380a90a6e008c28c84b104ca391c00d806b02021802008c51907aa09a2003c53700d2146400884a50a76007c2aa80070271004628c82690aaa14dc04d834f00d2004464280bb100a22e40a788ac80230f14723834f0022005c06240698afe2c9411b855507ee02a40118595065214ec28c834f04ca0fdc00f84a500d2001c1bc85d3005701cc1df891a8033017c13d8019005604b4035801f1a56128c3608c4b08e201bc059405f80d60d3c2458019000618542e88d81146a14542d485a704f609fc06480df02ba14b400e818100bd037e0158887025900ae0158122819308dc06f8b24805700ac2d584650192333407b81f10b1611fc5ce406b803209fc0b04019803214dc0924019864e0064035812584f60c9c13f814680d71554092806a828f308c6038bf917d62dc416c81f2826f15cc14a413582560c5a08ec02502a6052409a405b803e016a079c89f11460a9445040df8c2a037a054c555098a14dc054811d01e604e208ec0a9098a14dc2aa83dd04fe05841fb8b25023a19ba064cb23165a2cc42c58b1e8153)) (q (ReplayFast.packedGroup 6 0x9e413d8d5b000600546c2874500822d9c0048c06804b000c709401582ae0052011cd610022302c02c8650802b00c4001886f004200c4001812f010607e432c861d002a009c0978071004a028401140258016017400281cf013604b406e80da8047009c005800300ba008c01280c90662001c0e7850b0d9607240f5804f0dda00da018c039025e0964001805702ae05740b1800b00e2009c41882310d0e199c33b803100ae0804395821911860a14453403980c200c60108064805f086c1128cd9000d00a60ee812f0afa088c6e740178b12149404c4007810e002c00b88d310ea001c46b84bb1a520d144654017800e002c43a8029119a005c46b40298052009c41c40298016021c04484350046095c1e4840d11b2234418988d71a8e233a00bc1dd09760f94073825701f6027a00ac32904b1004e2e9802e801723ec00980270192027402280211102001c47b801507ba1a944ae814306ce237403d88c9004604bc03a80d7001631bc173806a802b022c0034013800a00bc00a88f111f6158402280070c060274440834511de004c30482ed0df60e9438788f3153215ec2c7401586de001c0028881002a33e402285ff013a00bc42088fb082623d41a280e911de23cc28480310c1215ec18386f90a5e030c47240158042011461140138a120cec35986ae801701944404005801601b430b8013068a140c1298a35016201dc10a815b0009002e0978d7f0c2e17442d2801303760d14129806d06de01dc6ac800b018a016c00180811161002e2e98179065e025c0498209089d00160268038800704bc2bf8b25011e005c11b800300fe031c021832103be0dbc0d1847102e6008c0c4819e8007000c097857f0652001400b801b0052004403782d9005a091c5c780f117310016001812f0afe2c940478017046e001400a877100920efc2e9819d0015012600b8003000a337c05240158092037c0ef80d48017005c0018771025e00444c88005005215fc11b8bef005a04a411e8e4703060312002c017000604bc2bf8b25011e00a40088237018e060c19480630ee20014322869705ca002a001c017025e00a4592857f002208dc194804b000602e42e9801505b200b41238b8f01fa2e62025c12f0095005e11b807d002d012e008802f09d2001a020c35708a900ae02a802a805f001c49c802f0976225a017c8fd0122001c01789331a520d14487402f91c624e4048800703b6225c25d807b011623641ee855d07ca050c48d802f00e21c9c3208da3121d00be0a18091000e057c42a802f125a369428385f305da31bc6cb8cc9121d00be0c180070122103401781cb1a5d00be04880070c1e1104372868d086a1f4c3e788bb005e2364011852301ae354c476867311f900be30784410dbe1bf40a286d90cf2333c3728169081a076c28580bf008208a466c804b08e6359c6ee8cd700a6126c23a802e810301346608d5a801f2cdc58f8c931659001e003800e804b001c012405d800e224a02bc007116d011e00381f4808b001c0d4403f800e1ce201dc007037100e600380d0806f1d945c84035973600d460e803706522d44615812f0022325432f86f704f2308c0ff8bea806f00d460e8329025e00446df8b9b16a230ac5b886ff072e198401b8c22806b2e6c1948b51185604bc008815b16e200ec6114023800e02ca008c023166a055c0084023804615fc01080711a4a02b401a831d182100d65ce8021185207bc330863700462d4c0198c2504e62fea011c01102b600840388d25002200d401180ac806b307c0088021184a2e740388d251852008c0f7865f0cb61bdc30f8035185a16341c7807318cd00d66c68010804704ac023823701822c92010c007098900460c580111852006c5b980af00ad00460c58c09173a00446908322802300440b18c1e802300840118c09173a2dcc01a801b004e30b424a8237002215fa01ac395173a00fc6148065006a018434d8b530cc60cd45fd4021973a008c6048b7300422edc60f4021804630245ce848716e6217c010866080472dcc022805d1852058c60f8023185a163444a4023808a01745ce80831bce1a8c1bb8119182d008634c8c0916e600fc6498c2d002a30a42b482e0801b006c0064017825e15fa003c00700460d2c00b80208047008c0e7402b817a0382011c02302c6008c003834b00c2005c015801b02b100ae0118329002e04bc38381570055008e04680a3010a0ca400d8017013604bc3838039004601cc10d88cd0102025447f408d82b60214194801b1ab6008c1a580850146005c1ee80a9016e03641a3808d11e1028e042853b0a6a006c72f85550146033c01c8e1f01a60a04148818707da1612069c15b0145033e011808481470214194801b1a4d02161a58007002e028c0678287010a040a067c5990147001c00b85e7002e1b02046c0f511b6023204ac0bf0dde0684115408d8136005c0a7808d04550216190852e80b7016c0a5404580ba011201dc5b9073a00ea02ac05300aa370203bc3ef1ab100be2678085005e01dc30d86270c5619a432b80a302d603fa045c701134e177410f403d8c2200f203fc1cd017101f6095811c806f00dc077403b890232540908d40804f04bc6d5836f000e02cc26280030c3200ec0328c6f004e064c398403b801e0424440808b012a175403f402783be0454101817b0382) (q (ReplayFast.packedGroup 4 0x2e0978073002500060008b9a801300045ad400780022e62002cb8d000304bc0018009002a001402b80110002056c13f8017000e0034361802517c62cb46058bef006632b432f86f703fe3012003c27f0006002400a80e506ae150c2cc80070b760ca4014814d09761592000c0210002000c00a818b07ad000601080050006029c00581d9112a21a40b0801100ae00541948019001e156c034802d0a4a00c4000400f800a0584194800300ae029c005813d0d1618fc34386770022019c330869903b222544348481002a003c01580cc802f000c437800584b200141948021000f000c00a83d6800b09647388005003e013c194827f02a2056c001801500460334678400584b202d473880bb0006002400a828100360ca400c805f0cc218bc002816503a2079c0058259016e094402e8003002a00ec1918683165a005c667802f00f100161ee825900120a0400d80b706522ea444a800b00ba000c00a802d003a0e8c2a680050546036c551803d000d001600480050956009a00bcba9001601743088895056e0054064803b0d0e1a0c33b803516562cfc59e80270062005a01ac0ed056e2254066899b00a2014c0ec8dc1015621dc0b388228063132c2da80ca8053003401a400980120ca4097827902c1009e0058d35054600a441640098042) (ReplayFast.packedGroup 0 0x108003000200fc0108001001609fc0028009039e02dc023818f000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18640 : (runProg 6 (evenMask 217) (s18640,get4 s18640 0) p18640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z6180 u24 24) u82 82) u88 88),Z917,Z917⟩,⟨(R Z2343 u110 110),(R (R Z7525 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z6392 u24 24) u88 88),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u49 Z2548 49),Z3613⟩,⟨⟨(R u65 Z437 65),(R Z5747 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1814 u100 100),Z6672,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u102 Z2798 102),Z3831⟩,⟨⟨Z669,Z5996,Z669,Z669⟩,⟨Z2141,Z7158,Z2141,Z2141⟩,(R u127 Z3056 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5057 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z6223 u82 82),Z1046,Z1046⟩,⟨(R Z2372 u38 38),(R (R Z7560 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3324⟩,⟨⟨Z261,(R Z5316 u96 96),Z261,Z261⟩,⟨Z1502,(R Z6503 u94 94),Z1502,Z1502⟩,(R u113 Z2622 113),Z3645⟩,⟨⟨(R u76 Z486 76),(R (R Z5776 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6738,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z2850 127),Z3880⟩,⟨⟨(R Z719 u110 110),(R (R Z6046 u24 24) u88 88),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2164,(R (R Z7238 u82 82) u94 94),Z2164,Z2164⟩,(R u63 Z3139 63),Z4490⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1085,Z6287,Z1085,Z1085⟩,⟨(R Z2478 u40 40),(R (R Z7727 u94 94) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3399⟩,⟨⟨(R u15 Z309 15),Z5402,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6555 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2695 u84 84) u124 124),Z3722⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5822,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u104 Z2010 104),(R (R Z6887 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u49 Z2920 49),Z4032⟩,⟨⟨(R u79 Z748 79),Z6095,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2189,(R (R Z7310 u24 24) u88 88),Z2189,Z2189⟩,Z3198,(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5177,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z6364 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2529 113),(R Z7845 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R (R Z5615 u36 36) u91 91) u100 100) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6607,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2744 113),Z3762⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z5882,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z2108,(R (R Z7068 u24 24) u88 88),Z2108,Z2108⟩,Z2977,(R Z4238 u84 84)⟩,⟨⟨(R u79 Z786 79),Z6139,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2245,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2245,Z2245⟩,(R u127 Z3248 127),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4812,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z6196 u82 82),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2349,(R (R Z7529 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z212 1),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1452,(R (R Z6399 u24 24) u88 88),Z1452,Z1452⟩,(R u113 Z2568 113),Z3617⟩,⟨⟨(R u65 Z447 65),(R (R Z5764 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1885,Z6683,Z1885,Z1885⟩,(R u63 Z2814 63),Z3847⟩,⟨⟨Z686,(R Z6015 u110 110),Z686,Z686⟩,⟨Z2145,(R (R Z7198 u82 82) u110 110),Z2145,Z2145⟩,Z3079,(R Z4424 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,(R (R Z6238 u24 24) u88 88),Z1057,Z1057⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7564 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3352⟩,⟨⟨Z281,(R (R Z5353 u36 36) u100 100),Z281,Z281⟩,⟨Z1509,(R (R Z6520 u94 94) u110 110),Z1509,Z1509⟩,(R u113 Z2633 113),Z3663⟩,⟨⟨(R u76 Z496 76),(R (R Z5780 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6793 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R (R Z2882 u24 24) u40 40),Z3885⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z6063,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z2171,(R Z7254 u82 82),Z2171,Z2171⟩,(R u127 Z3154 127),Z4510⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5150 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z6296 u24 24) u88 88),Z1095,Z1095⟩,⟨(R Z2503 u110 110),Z7758,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3420⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1659,Z6564,Z1659,Z1659⟩,Z2700,Z3735⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5833 u124 124),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u113 Z2940 113),Z4142⟩,⟨⟨(R u79 Z752 79),Z6108,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2203,(R (R Z7317 u24 24) u88 88),Z2203,Z2203⟩,Z3214,(R (R Z4579 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5195 u84 84) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R (R Z6370 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2534 113),Z3517⟩,⟨⟨(R u104 Z386 104),(R (R Z5665 u36 36) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u102 Z1756 102),(R Z6615 u110 110),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2768,Z3769⟩,⟨⟨(R u15 Z622 15),Z5955,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2113,(R (R Z7086 u24 24) u88 88),Z2113,Z2113⟩,(R Z2990 u26 26),(R Z4264 u91 91)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6151,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z7497 u24 24) u88 88) u110 110),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u127 Z3252 127),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4861 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z6204 u82 82),Z973,Z973⟩,⟨Z2355,(R (R Z7544 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1491,Z6416,Z1491,Z1491⟩,(R u113 Z2573 113),Z3632⟩,⟨⟨Z455,(R (R Z5768 u36 36) u100 100),Z455,Z455⟩,⟨(R Z1896 u38 38),(R Z6691 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨Z691,Z6024,Z691,Z691⟩,⟨Z2149,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2149,Z2149⟩,(R Z3093 u28 28),(R Z4444 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5078 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,Z6256,Z1072,Z1072⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7584 u94 94) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨(R u102 Z289 102),(R (R Z5375 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1516,Z6535,Z1516,Z1516⟩,Z2647,Z3670⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1977,(R (R (R Z6802 u24 24) u88 88) u110 110),Z1977,Z1977⟩,Z2886,(R Z3982 u84 84)⟩,⟨⟨(R u15 Z737 15),Z6079,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2178,(R Z7284 u82 82),Z2178,Z2178⟩,Z3175,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5154 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z6344,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u49 Z2515 49),Z7766,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u79 Z341 79),(R (R Z5468 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2712 49),Z3746⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z5845 u124 124),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u104 Z2076 104),(R (R Z6956 u24 24) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u113 Z2952 113),Z4162⟩,⟨⟨Z758,(R (R Z6116 u24 24) u88 88),Z758,Z758⟩,⟨Z2217,(R Z7348 u94 94),Z2217,Z2217⟩,(R (R Z3227 u94 94) u110 110),(R (R Z4586 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5206 u84 84) u124 124),Z141,Z141⟩,⟨Z1254,(R (R Z6380 u24 24) u88 88),Z1254,Z1254⟩,(R u113 Z2538 113),Z3543⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5710 u36 36) u96 96) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1786 u36 36),Z6624,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2781,Z3810⟩,⟨⟨(R u79 Z646 79),Z5968,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2133,(R (R Z7092 u24 24) u88 88),Z2133,Z2133⟩,(R u90 Z3009 90),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6159,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u76 Z2281 76),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u127 Z3256 127),(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4867 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z6216 u82 82),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2364,(R (R Z7556 u24 24) u88 88),Z2364,Z2364⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u65 Z239 65),(R Z5294 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1495 u94 94),(R Z6436 u110 110),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u49 Z2597 49),Z3639⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R (R Z5772 u36 36) u100 100) u124 124),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1911,Z6712,Z1911,Z1911⟩,(R u127 Z2841 127),Z3873⟩,⟨⟨Z697,(R Z6036 u82 82),Z697,Z697⟩,⟨Z2153,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z2153,Z2153⟩,(R Z3097 u28 28),(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5092 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,Z6276,Z1081,Z1081⟩,⟨Z2467,(R Z7707 u94 94),Z2467,Z2467⟩,Z3380⟩,⟨⟨Z294,(R (R (R Z5380 u36 36) u100 100) u124 124),Z294,Z294⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6547,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2662,Z3701⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z2001 u40 40),(R (R Z6835 u94 94) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u104 Z2899 104),(R Z4006 u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z6087 u110 110),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2185 u110 110),(R Z7292 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3194,(R (R Z4562 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5168,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2525 113),Z7836,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨Z353,(R (R Z5472 u36 36) u100 100),Z353,Z353⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6591,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2732 113),Z3758⟩,⟨⟨(R u76 Z606 76),Z5865,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z2096,(R Z7023 u110 110),Z2096,Z2096⟩,(R u113 Z2958 113),(R Z4190 u84 84)⟩,⟨⟨(R u15 Z766 15),Z6131,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2240,(R (R Z7408 u24 24) u88 88),Z2240,Z2240⟩,(R u63 Z3234 63),Z4626⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5247 u84 84) u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2544 49),Z3589⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1791,(R Z6660 u110 110),Z1791,Z1791⟩,(R u102 Z2793 102),Z3826⟩,⟨⟨(R u79 Z657 79),(R Z5987 u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2137,(R (R Z7124 u94 94) u110 110),Z2137,Z2137⟩,Z3018,Z4296⟩,⟨⟨(R Z886 u26 26),(R Z6172 u82 82),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2304,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2304,Z2304⟩,(R u127 Z3261 127),(R (R Z4758 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4783 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z6184 u82 82),Z922,Z922⟩,⟨(R Z2344 u110 110),(R (R Z7526 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3266 63)⟩,⟨⟨Z194,(R (R Z5261 u84 84) u96 96),Z194,Z194⟩,⟨(R Z1363 u28 28),(R (R Z6394 u24 24) u88 88),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u49 Z2549 49),Z3614⟩,⟨⟨(R u65 Z440 65),(R (R Z5761 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1815 u100 100),(R Z6675 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2799 102),Z3832⟩,⟨⟨Z671,Z5999,Z671,Z671⟩,⟨Z2142,Z7164,Z2142,Z2142⟩,(R u127 Z3061 127),Z4344⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5060 u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,(R Z6227 u82 82),Z1048,Z1048⟩,⟨Z2401,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2401,Z2401⟩,Z3325⟩,⟨⟨(R Z272 u38 38),Z5326,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1503,(R Z6504 u94 94),Z1503,Z1503⟩,(R u113 Z2623 113),Z3649⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u102 Z1956 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2852 127),Z3881⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z6047 u24 24) u88 88),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2165,(R (R Z7243 u82 82) u94 94),Z2165,Z2165⟩,(R u63 Z3140 63),Z4494⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5141 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,Z6288,Z1086,Z1086⟩,⟨(R Z2479 u40 40),(R Z7730 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3412⟩,⟨⟨(R u15 Z315 15),(R Z5406 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1629 u28 28),(R Z6556 u110 110),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3724⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5824,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z2029,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2029,Z2029⟩,(R u49 Z2921 49),Z4126⟩,⟨⟨(R u79 Z749 79),Z6096,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2191,(R (R Z7314 u24 24) u88 88),Z2191,Z2191⟩,Z3200,(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5178,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z6366 u24 24) u88 88),Z1167,Z1167⟩,⟨(R u113 Z2530 113),Z7847,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5616 u36 36) u91 91) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1736 u36 36),Z6608,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2745 113),Z3763⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z5890,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2109,(R (R Z7082 u24 24) u88 88),Z2109,Z2109⟩,Z2986,(R Z4242 u84 84)⟩,⟨⟨(R u79 Z788 79),Z6140,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2248,(R (R Z7491 u24 24) u88 88),Z2248,Z2248⟩,(R u127 Z3249 127),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z965 u84 84) u91 91),(R Z6199 u82 82),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2351,(R (R Z7530 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,(R (R Z6400 u24 24) u88 88),Z1470,Z1470⟩,(R u113 Z2569 113),Z3618⟩,⟨⟨(R u65 Z449 65),(R (R Z5765 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1892 u38 38),Z6684,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z2815 63),Z3848⟩,⟨⟨Z688,(R Z6016 u110 110),Z688,Z688⟩,⟨Z2146,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2146,Z2146⟩,Z3082,(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5066 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,(R (R Z6240 u24 24) u88 88),Z1063,Z1063⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7565 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3353⟩,⟨⟨(R u102 Z282 102),Z5356,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1510,(R Z6527 u94 94),Z1510,Z1510⟩,(R u113 Z2634 113),Z3665⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R (R Z2883 u24 24) u40 40),Z3886⟩,⟨⟨(R u15 Z726 15),Z6068,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2172,(R Z7255 u82 82),Z2172,Z2172⟩,(R u127 Z3162 127),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5151 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z6311,Z1096,Z1096⟩,⟨(R u49 Z2509 49),(R Z7759 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z331 79),(R (R Z5465 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6568,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2705 49),Z3739⟩,⟨⟨(R u76 Z595 76),Z5838,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6949 u24 24) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u113 Z2943 113),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z753 79),Z6112,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2204,(R (R Z7318 u24 24) u88 88),Z2204,Z2204⟩,(R Z3224 u110 110),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5196 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R (R Z6372 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2535 113),Z3521⟩,⟨⟨Z390,(R (R Z5669 u36 36) u100 100),Z390,Z390⟩,⟨(R Z1762 u100 100),(R Z6616 u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2774 u38 38),Z3773⟩,⟨⟨(R u15 Z630 15),Z5959,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2116,(R (R Z7089 u24 24) u88 88),Z2116,Z2116⟩,(R Z2991 u26 26),Z4266⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6152,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2269,(R (R Z7498 u24 24) u88 88),Z2269,Z2269⟩,(R u127 Z3253 127),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4864 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R Z6211 u82 82),Z974,Z974⟩,⟨Z2358,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2358,Z2358⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,Z6420,Z1492,Z1492⟩,(R u113 Z2575 113),Z3633⟩,⟨⟨Z459,(R (R Z5769 u36 36) u100 100),Z459,Z459⟩,⟨(R u102 Z1899 102),(R Z6695 u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2834 127),Z3864⟩,⟨⟨Z694,Z6028,Z694,Z694⟩,⟨Z2150,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2150,Z2150⟩,(R Z3094 u28 28),(R Z4452 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5081,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z6260,Z1074,Z1074⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7692 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3375⟩,⟨⟨(R u102 Z291 102),(R (R Z5376 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1520,Z6536,Z1520,Z1520⟩,Z2652,Z3680⟩,⟨⟨(R u90 Z502 90),(R (R Z5785 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1989,(R (R Z6803 u24 24) u88 88),Z1989,Z1989⟩,(R u104 Z2888 104),Z3986⟩,⟨⟨(R u15 Z741 15),Z6080,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2182,(R Z7286 u82 82),Z2182,Z2182⟩,Z3177,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6348,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u49 Z2518 49),Z7768,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨(R u79 Z343 79),(R (R Z5469 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6584,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2717 49),Z3747⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z5846,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6957 u24 24) u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u113 Z2953 113),Z4166⟩,⟨⟨(R u15 Z760 15),Z6119,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2236,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2236,Z2236⟩,(R (R Z3228 u94 94) u110 110),(R (R Z4587 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5207 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1259 u26 26),(R (R Z6382 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2540 113),Z3553⟩,⟨⟨Z406,(R (R (R Z5711 u36 36) u96 96) u100 100),Z406,Z406⟩,⟨(R Z1787 u36 36),Z6628,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u102 Z2782 102),Z3813⟩,⟨⟨(R u79 Z647 79),Z5970,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2134,(R (R Z7093 u24 24) u88 88),Z2134,Z2134⟩,(R u90 Z3010 90),Z4286⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6163,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z7516 u24 24) u88 88) u94 94),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u127 Z3257 127),(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z6218 u82 82) u110 110),Z1023,Z1023⟩,⟨Z2367,(R (R (R Z7557 u24 24) u88 88) u110 110),Z2367,Z2367⟩,Z3317⟩,⟨⟨Z247,(R (R Z5296 u84 84) u124 124),Z247,Z247⟩,⟨(R Z1496 u94 94),Z6448,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2598 49),Z3641⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5773 u36 36) u100 100),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1923,(R (R Z6717 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨Z702,Z6040,Z702,Z702⟩,⟨Z2154,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2154,Z2154⟩,(R u63 Z3127 63),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5127 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z6279 u110 110),Z1082,Z1082⟩,⟨Z2470,(R Z7718 u94 94),Z2470,Z2470⟩,Z3392⟩,⟨⟨Z300,(R (R Z5381 u36 36) u100 100),Z300,Z300⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6548,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2665,Z3703⟩,⟨⟨(R u15 Z525 15),Z5817,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z2002 u40 40),(R Z6836 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u104 Z2902 104),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z6088 u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2186,(R (R Z7293 u24 24) u88 88),Z2186,Z2186⟩,Z3195,(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5170 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1129,Z1129⟩,⟨(R u113 Z2526 113),(R Z7839 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R Z374 u24 24),Z5484,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1712,Z6595,Z1712,Z1712⟩,(R u113 Z2733 113),Z3759⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z5869 u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z2104,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2104,Z2104⟩,Z2965,(R (R Z4202 u84 84) u91 91)⟩,⟨⟨(R u15 Z767 15),Z6132,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2241,(R (R Z7409 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3238 63),Z4628⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u49 Z2545 49),Z3596⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1808,Z6663,Z1808,Z1808⟩,Z2794,Z3828⟩,⟨⟨(R u79 Z658 79),Z5990,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2138,Z7131,Z2138,Z2138⟩,(R u63 Z3024 63),Z4298⟩,⟨⟨Z887,(R Z6176 u82 82),Z887,Z887⟩,⟨Z2318,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2318,Z2318⟩,(R u127 Z3262 127),Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4789 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,(R (R Z6192 u82 82) u94 94),Z937,Z937⟩,⟨(R Z2345 u110 110),(R (R (R Z7527 u24 24) u88 88) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z200 1),(R (R Z5264 u84 84) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1366 u28 28),(R (R Z6395 u24 24) u88 88),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2550 49),Z3615⟩,⟨⟨(R u65 Z441 65),(R (R Z5762 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R Z6676 u110 110),Z1817,Z1817⟩,Z2801,Z3842⟩,⟨⟨Z678,Z6008,Z678,Z678⟩,⟨Z2143,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2143,Z2143⟩,(R (R Z3068 u91 91) u124 124),Z4352⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5061 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z6228 u82 82),Z1051,Z1051⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨Z275,(R (R (R Z5342 u36 36) u91 91) u100 100),Z275,Z275⟩,⟨Z1504,(R Z6512 u94 94),Z1504,Z1504⟩,(R u113 Z2624 113),Z3651⟩,⟨⟨(R u90 Z491 90),(R (R Z5778 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1957 102),(R Z6754 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2860,Z3882⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z6048 u24 24) u88 88),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2166,(R (R (R Z7244 u82 82) u94 94) u110 110),Z2166,Z2166⟩,(R u127 Z3152 127),Z4498⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5147 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z6292,Z1093,Z1093⟩,⟨(R u104 Z2497 104),Z7754,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3417⟩,⟨⟨(R u15 Z318 15),Z5408,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1630 u24 24),Z6559,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3726⟩,⟨⟨(R u79 Z551 79),Z5827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6918 u24 24) u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u49 Z2929 49),(R Z4138 u91 91)⟩,⟨⟨(R u79 Z750 79),(R Z6103 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2197,(R (R Z7315 u24 24) u88 88),Z2197,Z2197⟩,Z3201,(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5183,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z6367 u24 24) u88 88),Z1168,Z1168⟩,(R u113 Z2531 113),Z3498⟩,⟨⟨Z380,(R (R (R Z5653 u36 36) u96 96) u100 100),Z380,Z380⟩,⟨(R Z1737 u38 38),Z6611,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2750,Z3764⟩,⟨⟨(R u76 Z613 76),Z5914,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2110,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2110,Z2110⟩,(R Z2987 u26 26),(R (R Z4246 u84 84) u124 124)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6147,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2254,(R (R Z7495 u24 24) u88 88),Z2254,Z2254⟩,(R u127 Z3250 127),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4852 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z6200 u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2352,(R (R Z7540 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1471,(R Z6408 u94 94),Z1471,Z1471⟩,(R u113 Z2570 113),Z3619⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1893 u38 38),Z6688,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z2820 63),Z3854⟩,⟨⟨Z689,Z6022,Z689,Z689⟩,⟨Z2147,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z2147,Z2147⟩,Z3085,(R (R (R Z4430 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5069 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z6244,Z1070,Z1070⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7566 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3355⟩,⟨⟨(R u102 Z286 102),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1514,(R Z6528 u94 94),Z1514,Z1514⟩,(R u113 Z2635 113),Z3666⟩,⟨⟨(R u76 Z498 76),(R (R Z5782 u36 36) u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u102 Z1969 102),(R (R Z6796 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z2884 u24 24) u40 40),Z3946⟩,⟨⟨(R u15 Z728 15),Z6071,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2176,(R Z7256 u82 82),Z2176,Z2176⟩,(R u127 Z3164 127),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5152 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1112,Z6312,Z1112,Z1112⟩,⟨(R u49 Z2511 49),Z7762,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3456⟩,⟨⟨(R u79 Z334 79),(R (R Z5466 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6571,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2706 49),Z3742⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z5843,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6954 u24 24) u88 88),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u113 Z2946 113),(R (R Z4150 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z6114 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2210,(R (R Z7319 u24 24) u88 88),Z2210,Z2210⟩,(R Z3225 u94 94),(R (R (R Z4584 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5197 u84 84) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R (R Z6378 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2536 113),Z3524⟩,⟨⟨(R u104 Z392 104),(R (R Z5671 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1765,Z6619,Z1765,Z1765⟩,(R Z2776 u38 38),Z3794⟩,⟨⟨(R u15 Z634 15),Z5960,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2130,(R (R Z7090 u24 24) u88 88),Z2130,Z2130⟩,(R u90 Z2998 90),(R Z4270 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6155 u110 110),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u76 Z2272 76),(R (R Z7499 u24 24) u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u127 Z3254 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4865 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z6212 u82 82),Z980,Z980⟩,⟨Z2360,(R (R Z7554 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5275 u36 36) u84 84) u100 100) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1493,Z6428,Z1493,Z1493⟩,(R Z2593 u82 82),Z3635⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5770 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u102 Z1900 102),(R Z6700 u110 110),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨Z695,Z6031,Z695,Z695⟩,⟨Z2151,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2151,Z2151⟩,(R Z3095 u28 28),(R Z4454 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z6264,Z1075,Z1075⟩,⟨Z2454,(R Z7694 u94 94),Z2454,Z2454⟩,Z3376⟩,⟨⟨(R u102 Z292 102),(R (R Z5378 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1525 u26 26),Z6539,(R Z1525 u26 26),(R Z1525 u26 26)⟩,Z2656,Z3686⟩,⟨⟨Z503,(R (R (R Z5786 u36 36) u100 100) u124 124),Z503,Z503⟩,⟨Z1990,(R (R Z6804 u24 24) u88 88),Z1990,Z1990⟩,(R u104 Z2891 104),(R Z3998 u91 91)⟩,⟨⟨(R u79 Z742 79),Z6083,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2183 u110 110),(R (R Z7288 u82 82) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3186,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5156 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6350 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2520 49),(R Z7833 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3465⟩,⟨⟨(R u79 Z344 79),(R (R Z5470 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6587 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2727 113),Z3749⟩,⟨⟨(R u76 Z604 76),(R Z5848 u124 124),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z2083,(R (R Z6958 u24 24) u88 88),Z2083,Z2083⟩,(R u113 Z2955 113),Z4170⟩,⟨⟨(R u15 Z761 15),Z6120,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2237,(R (R Z7405 u24 24) u88 88),Z2237,Z2237⟩,(R (R Z3229 u94 94) u110 110),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1260 u26 26),(R (R Z6383 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2542 49),Z3557⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1788 u36 36),Z6656,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u102 Z2789 102),Z3814⟩,⟨⟨(R u79 Z648 79),(R (R Z5974 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2135,(R (R Z7094 u24 24) u88 88),Z2135,Z2135⟩,(R u90 Z3011 90),Z4290⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6164,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2300,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2300,Z2300⟩,(R u127 Z3259 127),(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z6219 u82 82) u110 110),Z1025,Z1025⟩,⟨(R Z2369 u38 38),(R (R Z7558 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3318⟩,⟨⟨Z249,(R Z5297 u84 84),Z249,Z249⟩,⟨(R Z1497 u94 94),(R Z6495 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2610 49),Z3642⟩,⟨⟨(R Z484 u26 26),(R (R Z5774 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6731 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z2847 127),Z3875⟩,⟨⟨Z708,Z6042,Z708,Z708⟩,⟨Z2155,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2155,Z2155⟩,(R u63 Z3128 63),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5128 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,(R Z6280 u110 110),Z1083,Z1083⟩,⟨(R Z2475 u40 40),(R (R Z7723 u94 94) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3395⟩,⟨⟨(R u15 Z305 15),Z5393,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6551,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2671 u36 36),Z3718⟩,⟨⟨(R u15 Z531 15),Z5818,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2004 104),Z6845,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z2907 u88 88),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z746 79),Z6091,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2187 u110 110),(R (R Z7307 u24 24) u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3196,(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5173,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2527 113),(R Z7843 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6596,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2739 113),Z3760⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5871 u124 124),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z2105,(R Z7043 u82 82),Z2105,Z2105⟩,Z2966,(R Z4206 u84 84)⟩,⟨⟨(R u15 Z768 15),Z6135,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2242,(R Z7479 u110 110),Z2242,Z2242⟩,(R u63 Z3241 63),Z4632⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5254 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1324 90),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2546 49),Z3598⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1812 u100 100),Z6667,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u102 Z2795 102),Z3829⟩,⟨⟨(R u79 Z659 79),Z5991,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2139,Z7132,Z2139,Z2139⟩,(R u63 Z3025 63),Z4310⟩,⟨⟨(R Z888 u26 26),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2339,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2339,Z2339⟩,(R u127 Z3263 127),(R Z4768 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4803 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R Z6195 u82 82),Z940,Z940⟩,⟨Z2347,(R (R Z7528 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5267 u84 84) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,(R (R Z6398 u24 24) u88 88),Z1447,Z1447⟩,(R u49 Z2551 49),Z3616⟩,⟨⟨(R u65 Z446 65),(R (R Z5763 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1871,Z6679,Z1871,Z1871⟩,Z2806,Z3845⟩,⟨⟨Z684,Z6012,Z684,Z684⟩,⟨Z2144,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2144,Z2144⟩,Z3073,(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5062 u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1052,(R Z6232 u82 82),Z1052,Z1052⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3351⟩,⟨⟨(R u102 Z277 102),(R (R Z5350 u91 91) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1508,(R (R Z6519 u94 94) u110 110),Z1508,Z1508⟩,(R u113 Z2632 113),Z3661⟩,⟨⟨(R u90 Z495 90),(R (R Z5779 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6765 u24 24) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z2870,Z3883⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z6062,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z2170,(R (R Z7246 u82 82) u94 94),Z2170,Z2170⟩,(R u127 Z3153 127),Z4502⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5149 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1094,(R (R Z6294 u24 24) u88 88),Z1094,Z1094⟩,⟨(R u104 Z2498 104),(R Z7755 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3418⟩,⟨⟨(R u15 Z320 15),Z5414,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6563,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3729⟩,⟨⟨(R u79 Z556 79),Z5828,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6932 u24 24) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u49 Z2932 49),(R Z4140 u91 91)⟩,⟨⟨(R u79 Z751 79),Z6107,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2198,(R (R (R Z7316 u24 24) u88 88) u110 110),Z2198,Z2198⟩,Z3208,(R (R Z4577 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5185 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R (R Z6368 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2533 113),Z3510⟩,⟨⟨(R u104 Z383 104),(R Z5662 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u102 Z1755 102),Z6612,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2753,Z3765⟩,⟨⟨(R u15 Z621 15),Z5954,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2112,(R (R Z7085 u24 24) u88 88),Z2112,Z2112⟩,(R Z2989 u26 26),(R Z4262 u91 91)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6148,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2263 u36 36),(R (R Z7496 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3251 127),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4855 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z6203 u82 82),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2354,(R (R Z7543 u24 24) u88 88),Z2354,Z2354⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1490,Z6412,Z1490,Z1490⟩,(R u113 Z2572 113),Z3620⟩,⟨⟨(R u65 Z452 65),(R (R Z5767 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1894 u38 38),(R Z6690 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z2823 63),Z3860⟩,⟨⟨Z690,Z6023,Z690,Z690⟩,⟨Z2148,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2148,Z2148⟩,Z3092,(R (R (R Z4432 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5072 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1071,Z6255,Z1071,Z1071⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7578 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R u102 Z288 102),(R Z5366 u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1515,(R Z6532 u94 94),Z1515,Z1515⟩,(R u113 Z2636 113),Z3668⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z5783 u36 36) u100 100),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6801 u24 24) u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R Z2885 u24 24) u40 40),Z3954⟩,⟨⟨(R u15 Z732 15),Z6072,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2177,(R (R Z7283 u82 82) u110 110),Z2177,Z2177⟩,(R u127 Z3166 127),(R Z4530 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5153 u36 36) u100 100),Z88,Z88⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z6316,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u49 Z2514 49),(R Z7765 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3458⟩,⟨⟨(R u79 Z340 79),(R (R Z5467 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2707 49),Z3745⟩,⟨⟨(R u76 Z600 76),Z5844,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u113 Z2947 113),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R Z6115 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2212,(R Z7343 u94 94),Z2212,Z2212⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4585 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5198 u36 36) u84 84) u100 100),Z139,Z139⟩,⟨Z1181,(R (R Z6379 u24 24) u88 88),Z1181,Z1181⟩,(R u113 Z2537 113),Z3536⟩,⟨⟨(R u104 Z397 104),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1783,Z6623,Z1783,Z1783⟩,(R Z2778 u38 38),Z3799⟩,⟨⟨(R u79 Z645 79),(R Z5963 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2131,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2131,Z2131⟩,(R u90 Z3001 90),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6156 u110 110),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u76 Z2275 76),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3255 127),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z6215 u82 82),Z986,Z986⟩,⟨Z2361,(R (R Z7555 u24 24) u88 88),Z2361,Z2361⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1494 u94 94),Z6432,(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z2594,Z3637⟩,⟨⟨(R Z481 u12 12),(R (R Z5771 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u102 Z1906 102),Z6703,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨Z696,(R Z6035 u82 82),Z696,Z696⟩,⟨Z2152,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2152,Z2152⟩,(R Z3096 u28 28),(R Z4458 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5087,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z6272,Z1076,Z1076⟩,⟨Z2466,(R Z7702 u94 94),Z2466,Z2466⟩,Z3378⟩,⟨⟨(R u102 Z293 102),(R (R Z5379 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6540,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2658,Z3697⟩,⟨⟨(R u90 Z504 90),(R (R Z5787 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1999 u40 40),(R (R Z6805 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u104 Z2897 104),Z4002⟩,⟨⟨(R u79 Z743 79),Z6084,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2184 u110 110),(R Z7290 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3191,(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z6352 u24 24) u88 88),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u49 Z2524 49),Z7834,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6588 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2731 113),Z3756⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5852 u124 124),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z2084,(R Z6987 u94 94),Z2084,Z2084⟩,(R u113 Z2956 113),Z4186⟩,⟨⟨(R u15 Z762 15),(R Z6127 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2238,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2238,Z2238⟩,(R u63 Z3233 63),Z4624⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5235 u84 84) u91 91),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1287 u91 91),(R (R Z6384 u24 24) u88 88),(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u49 Z2543 49),Z3575⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1789 u36 36),(R Z6659 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u102 Z2791 102),Z3823⟩,⟨⟨(R u79 Z656 79),(R (R Z5976 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2136,(R Z7123 u94 94),Z2136,Z2136⟩,(R Z3012 u124 124),Z4294⟩,⟨⟨(R Z885 u26 26),Z6168,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2303,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),Z2303,Z2303⟩,(R u127 Z3260 127),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z6220 u82 82) u110 110),Z1038,Z1038⟩,⟨(R Z2370 u38 38),(R (R Z7559 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3320⟩,⟨⟨Z258,Z5315,Z258,Z258⟩,⟨Z1499,(R Z6496 u94 94),Z1499,Z1499⟩,(R u113 Z2621 113),Z3644⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5775 u36 36) u100 100),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6734 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z2849 127),Z3879⟩,⟨⟨(R Z718 u94 94),Z6044,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2156,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2156,Z2156⟩,(R u63 Z3137 63),Z4486⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5137,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,Z6284,Z1084,Z1084⟩,⟨Z2477,(R Z7724 u94 94),Z2477,Z2477⟩,Z3397⟩,⟨⟨(R u15 Z308 15),Z5398,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6552,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2694 u100 100) u124 124),Z3719⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5819,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u104 Z2009 104),Z6846,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2912,Z4024⟩,⟨⟨(R u79 Z747 79),Z6094,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2188 u110 110),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3197,(R (R Z4570 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5176 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R Z6363 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2528 113),(R Z7844 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5614 u36 36) u91 91) u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6600,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2743 113),Z3761⟩,⟨⟨(R u76 Z609 76),Z5874,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z2107,(R (R Z7054 u24 24) u88 88),Z2107,Z2107⟩,Z2976,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6136,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2243,(R Z7484 u110 110),Z2243,Z2243⟩,(R u63 Z3247 63),Z4636⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5257 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z6390 u24 24) u88 88),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u49 Z2547 49),Z3602⟩,⟨⟨(R u65 Z434 65),(R Z5737 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1813 u100 100),Z6668,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u102 Z2796 102),Z3830⟩,⟨⟨(R u79 Z660 79),Z5992,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2140,Z7134,Z2140,Z2140⟩,(R u63 Z3037 63),(R Z4320 u91 91)⟩,⟨⟨(R Z889 u26 26),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2342 u110 110),(R (R Z7522 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3264,(R (R Z4773 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18640 ok18640)
